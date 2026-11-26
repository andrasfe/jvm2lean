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
            case "census": census(Path.of(args[1])); break;
            case "convert": convert(args); break;
            case "harness": harness(args); break;
            case "invoke": invoke(args); break;
            case "randgen":
                new RandGen(Long.parseLong(args[2])).run(Path.of(args[1]), Integer.parseInt(args[3]), Integer.parseInt(args[4]));
                break;
            default: usage();
        }
    }

    private static void usage() {
        System.err.println("usage: jvm2lean census <classes-dir>");
        System.err.println("       jvm2lean randgen <out-dir> <seed> <classes> <inputs-per-method>");
        System.err.println("       jvm2lean invoke <classes-dir> <requests-file> [dep.jar ...]   (lines: <key><TAB><arg>;<arg>...)");
        System.err.println("       jvm2lean harness <classes-dir> <out-dir> <seed> <cases-per-method> [dep.jar ...]");
        System.err.println("       jvm2lean convert <classes-dir> <repo-root> <label> [--only <regex>] [--exclude <file>]");
        System.exit(2);
    }

    static Analysis analyse(Path classes) throws Exception {
        return analyse(classes, null);
    }

    static Analysis analyse(Path classes, java.util.regex.Pattern only) throws Exception {
        Transcriber t = new Transcriber();
        t.loadSubjectDir(classes);
        t.transcribeAll();
        return new Analysis(t.methods, only);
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
        java.net.URL[] deps = new java.net.URL[args.length - 3];
        for (int i = 3; i < args.length; i++) deps[i - 3] = Path.of(args[i]).toUri().toURL();
        Analysis a = analyse(classes);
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
        java.net.URL[] deps = new java.net.URL[args.length - 5];
        for (int i = 5; i < args.length; i++) deps[i - 5] = Path.of(args[i]).toUri().toURL();
        java.nio.file.Files.createDirectories(out);
        Analysis a = analyse(classes);
        new Harness(classes, a, seed, per).run(out.resolve("subject.cases"), out.resolve("subject.expected"),
            out.resolve("subject.summary.tsv"), deps);
    }

    private static void convert(String[] args) throws Exception {
        Path classes = Path.of(args[1]);
        Path root = Path.of(args[2]);
        String label = args[3];
        java.util.regex.Pattern only = null;
        Path exclude = null;
        for (int i = 4; i + 1 < args.length; i += 2) {
            if (args[i].equals("--only")) only = java.util.regex.Pattern.compile(args[i + 1]);
            else if (args[i].equals("--exclude")) exclude = Path.of(args[i + 1]);
            else usage();
        }
        Analysis a = analyse(classes, only);
        new Emit(a, root, readExclusions(exclude)).writeAll(label);
        System.out.println("program: " + a.program.size() + " methods written under " + root.resolve("Gen"));
    }

    private static void census(Path classes) throws Exception {
        Analysis a = analyse(classes);
        Map<Status, Integer> subj = new TreeMap<>();
        Map<Status, Integer> jdk = new TreeMap<>();
        Map<String, Integer> skip = new TreeMap<>();
        for (MethodIr m : a.methods.values()) {
            Status s = a.status.get(m.key());
            (m.fromJdk ? jdk : subj).merge(s, 1, Integer::sum);
            if (!m.fromJdk && s == Status.SKIPPED) skip.merge(m.skipReason == null ? "no code" : m.skipReason, 1, Integer::sum);
        }
        System.out.println("subject methods: " + subj);
        System.out.println("jdk methods pulled in: " + jdk);
        System.out.println("skipped (subject): " + skip);
        System.out.println("program size: " + a.program.size());
        System.out.println("reachable unsupported instructions in subject methods, by category [instructions, methods]:");
        List<Map.Entry<String, int[]>> cs = new ArrayList<>(a.census(true).entrySet());
        cs.sort(Comparator.comparing((Map.Entry<String, int[]> e) -> -e.getValue()[1]));
        for (Map.Entry<String, int[]> e : cs) {
            System.out.printf("  %-24s %6d %6d%n", e.getKey(), e.getValue()[0], e.getValue()[1]);
        }
        System.out.println("MODELED subject methods:");
        for (MethodIr m : a.methods.values()) {
            if (!m.fromJdk && a.status.get(m.key()) == Status.MODELED) {
                System.out.println("  " + m.key() + "  [" + m.code.size() + " instrs"
                    + (a.mayDiverge(m) ? ", loops" : "") + "]");
            }
        }
    }
}
