package jvm2lean;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;

import jvm2lean.Analysis.Status;
import jvm2lean.Ir.MethodIr;

/** Command line entry point of the converter. */
public final class Main {
    private Main() {}

    public static void main(String[] args) throws Exception {
        if (args.length == 0) usage();
        switch (args[0]) {
            case "census": census(args); break;
            case "convert": convert(args); break;
            case "harness":
                harness(args);
                // (threads of runs that did not end in time may still be there)
                System.out.flush();
                System.exit(0);
                break;
            case "invoke": invoke(args); break;
            // how strong the specifications are: mutants of the subject's bytecode they admit (SpecCover)
            case "speccover": SpecCover.main(Path.of(args[1]), Path.of(args[2]), Path.of(args[3]), jars(args, 4)); break;
            // record exchanges with other machines, to replay (Recording)
            case "record":
                Recording.main(Path.of(args[1]), Path.of(args[2]), args[3], args[4], List.of(args).subList(5, args.length));
                System.exit(0);
                break;
            // two versions of a class compared through observer methods (Compare.java)
            case "compare": System.exit(Compare.run(Path.of(args[1]))); break;
            case "randjava":
                new RandJava(Long.parseLong(args[3])).run(Path.of(args[1]), Path.of(args[2]), Integer.parseInt(args[4]));
                break;
            case "ir": {
                Analysis a = analyse(Path.of(args[1]), jars(args, 3));
                java.nio.file.Files.writeString(Path.of(args[2]), Emit.irText(a, args[1]));
                // ids of every method (also abstract ones) and class, for diagnosis
                StringBuilder names = new StringBuilder();
                for (Ir.MethodIr m : a.program) if (m != null) names.append("M ").append(m.id).append(' ').append(m.key()).append('\n');
                for (int i = 0; i < a.classOrder.size(); i++) if (a.classOrder.get(i) != null) names.append("C ").append(i).append(' ').append(a.classOrder.get(i)).append('\n');
                java.nio.file.Files.writeString(Path.of(args[2] + ".names"), names.toString());
                break;
            }
            case "settings":
                java.nio.file.Files.writeString(Path.of(args[1]), Harness.settings());
                break;
            case "modelled":
                // the native methods (one name a line, on standard input) that the converter does
                // not take for implemented by the model: scripts/nativecov.py compares with the model
                for (String key : new String(System.in.readAllBytes(), java.nio.charset.StandardCharsets.UTF_8).split("\n")) {
                    String k = key.strip();
                    // (also what is no native method of the JDK and is the model's all the same)
                    if (!k.isEmpty() && !Transcriber.modelledNative(k) && !Transcriber.INTRINSICS.contains(k)
                        && !Transcriber.INEXACT_MATH.contains(k) && !k.equals("java/lang/Object.<init>:()V")) System.out.println(k);
                }
                break;
            case "randgen":
                new RandGen(Long.parseLong(args[2])).run(Path.of(args[1]), Integer.parseInt(args[3]), Integer.parseInt(args[4]));
                java.nio.file.Files.writeString(Path.of(args[1]).resolve("conf.env"), Harness.settings());
                break;
            default: usage();
        }
    }

    private static void usage() {
        System.err.println("usage: jvm2lean census <classes-dir> [dep.jar ...]");
        System.err.println("       jvm2lean randgen <out-dir> <seed> <classes> <inputs-per-method>");
        System.err.println("       jvm2lean randjava <src-dir> <classes-dir> <seed> <packages>");
        System.err.println("       jvm2lean ir <classes-dir> <out.ir> [dep.jar ...]");
        System.err.println("       jvm2lean invoke <classes-dir> <requests-file> [dep.jar ...]   (lines: <key><TAB><arg>;<arg>...)");
        System.err.println("       jvm2lean harness <classes-dir> <out-dir> <seed> <cases-per-method> [dep.jar ...]");
        System.err.println("       jvm2lean compare <description>   (two versions of a class, through observer methods: Compare.java)");
        System.err.println("       jvm2lean convert <classes-dir> <repo-root> <label> [--exclude <file>] [--lib <dep.jar>]... [--lift-only <regex>] [--lift-lib <regex>] [--package <Lean package>]");
        System.exit(2);
    }

    /**
     * Ids come from the registry named by the system property {@code jvm2lean.ids}, if set (it is
     * only read: the program must be the one {@code convert} last wrote).
     */
    static Analysis analyse(Path classes, List<Path> jars) throws Exception {
        String ids = System.getProperty("jvm2lean.ids");
        return analyse(classes, jars, ids == null ? null : Path.of(ids), false);
    }

    static Analysis analyse(Path classes, List<Path> jars, Path idRegistry, boolean update) throws Exception {
        Transcriber t = new Transcriber();
        t.classes.addSubjectDir(classes);
        for (Path j : jars) t.classes.addJar(j);
        t.transcribeAll();
        return new Analysis(t, idRegistry, update);
    }

    private static List<Path> jars(String[] args, int from) {
        List<Path> out = new ArrayList<>();
        for (int i = from; i < args.length; i++) out.add(Path.of(args[i]));
        return out;
    }

    /** Lines of the exclusion file: {@code <method key><TAB><reason>}. */
    static Map<String, String> readExclusions(Path f) throws Exception {
        Map<String, String> ex = new TreeMap<>();
        if (f == null || !java.nio.file.Files.exists(f)) return ex;
        for (String line : java.nio.file.Files.readAllLines(f)) {
            if (line.isBlank() || line.startsWith("#")) continue;
            int t = line.indexOf('\t');
            ex.put(t < 0 ? line.trim() : line.substring(0, t), t < 0 ? "equivalence proof failed" : line.substring(t + 1));
        }
        return ex;
    }

    /** Reproduce outcomes on the real JVM: one request per line, one rendered outcome per line. */
    private static void invoke(String[] args) throws Exception {
        Path classes = Path.of(args[1]);
        List<Path> deps = jars(args, 3);
        Analysis a = analyse(classes, deps);
        for (String line : java.nio.file.Files.readAllLines(Path.of(args[2]))) {
            if (line.isBlank()) continue;
            int t = line.indexOf('\t');
            String key = t < 0 ? line : line.substring(0, t);
            List<String> specs = new ArrayList<>();
            if (t >= 0 && !line.substring(t + 1).isBlank()) {
                for (String x : line.substring(t + 1).split(";")) specs.add(x);
            }
            String out;
            try {
                out = Harness.invokeOnce(classes, a, key, specs, deps);
            } catch (Exception e) {
                out = "error " + e.getMessage();
            }
            System.out.println(out);
        }
    }

    private static void harness(String[] args) throws Exception {
        Path classes = Path.of(args[1]);
        Path out = Path.of(args[2]);
        long seed = Long.parseLong(args[3]);
        int per = Integer.parseInt(args[4]);
        List<Path> deps = jars(args, 5);
        java.nio.file.Files.createDirectories(out);
        Analysis a = analyse(classes, deps);
        // a recording of exchanges with other machines to replay (Recording): the model's
        // environments answer with it, and on HotSpot it is served from the loopback interface
        String rec = System.getProperty("jvm2lean.recording");
        Recording recording = rec == null ? null : Recording.read(Path.of(rec));
        if (recording != null) {
            Recording.active = recording;
            recording.serve();
        }
        java.nio.file.Files.writeString(out.resolve("subject.env"), Harness.settings(true) + (recording == null ? "" : recording.settings()));
        // the program the cases refer to (the same text `convert` writes as program.ir)
        java.nio.file.Files.writeString(out.resolve("subject.ir"), Emit.irText(a, "subject"));
        new Harness(classes, a, seed, per, deps).run(out.resolve("subject.cases"), out.resolve("subject.expected"),
            out.resolve("subject.summary.tsv"));
    }

    private static void convert(String[] args) throws Exception {
        Path classes = Path.of(args[1]);
        Path root = Path.of(args[2]);
        String label = args[3];
        Path exclude = null;
        java.util.regex.Pattern liftOnly = null;
        java.util.regex.Pattern liftLib = null;
        List<Path> libs = new ArrayList<>();
        for (int i = 4; i + 1 < args.length; i += 2) {
            if (args[i].equals("--exclude")) exclude = Path.of(args[i + 1]);
            else if (args[i].equals("--lib")) libs.add(Path.of(args[i + 1]));
            else if (args[i].equals("--lift-only")) liftOnly = java.util.regex.Pattern.compile(args[i + 1]);
            else if (args[i].equals("--lift-lib")) liftLib = java.util.regex.Pattern.compile(args[i + 1]);
            // the Lean package to write: Gen (the subject) or the name of a second codebase's
            else if (args[i].equals("--package")) Emit.PKG = args[i + 1];
            else usage();
        }
        Analysis a = analyse(classes, libs, root.resolve(Emit.PKG + "/ids.tsv"), true);
        Emit e = new Emit(a, root, readExclusions(exclude));
        e.liftOnly = liftOnly;
        e.liftLib = liftLib;
        e.writeAll(label);
        long defs = a.program.stream().filter(m -> m != null && m.inProgram).count();
        System.out.println("program: " + defs + " methods and " + a.classOrder.size() + " classes written under "
            + root.resolve(Emit.PKG));
    }

    private static void census(String[] args) throws Exception {
        Analysis a = analyse(Path.of(args[1]), jars(args, 2));
        Map<Status, Integer> subj = new TreeMap<>();
        Map<Status, Integer> lib = new TreeMap<>();
        long instrs = 0;
        for (MethodIr m : a.methods.values()) {
            (m.fromJdk ? lib : subj).merge(a.status.get(m.key()), 1, Integer::sum);
            instrs += m.code.size();
        }
        System.out.println("subject methods: " + subj);
        System.out.println("library methods reached: " + lib);
        System.out.println("classes: " + a.classOrder.size() + ", instructions: " + instrs);
        System.out.println("reachable unsupported instructions, by category [instructions, methods]:");
        List<Map.Entry<String, int[]>> cs = new ArrayList<>(a.census(false).entrySet());
        cs.sort(Comparator.comparing((Map.Entry<String, int[]> e) -> -e.getValue()[1]));
        for (Map.Entry<String, int[]> e : cs) {
            System.out.printf("  %-24s %6d %6d%n", e.getKey(), e.getValue()[0], e.getValue()[1]);
        }
    }
}
