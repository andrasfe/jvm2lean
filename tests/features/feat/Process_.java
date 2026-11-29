package feat;

import java.io.IOException;

/** Starting processes: what a process does is the environment's; that a missing program cannot be started is not. */
public class Process_ {
    public static String runTrue(int a) throws Exception {
        Process p = new ProcessBuilder("true").start();
        int code = p.waitFor();
        return code + " " + p.isAlive() + " " + p.exitValue() + " " + p.getInputStream().readAllBytes().length + " " + (p.pid() > 0)
            + " " + p.getErrorStream().read() + " " + a;
    }

    public static String missing(int a) {
        try {
            Process p = new ProcessBuilder("/no/such/dir/program-" + a, "arg").start();
            return "started " + p.waitFor();
        } catch (IOException e) {
            return e.getMessage() + " | " + (e.getCause() == null ? null : e.getCause().getMessage());
        } catch (InterruptedException e) {
            return "interrupted";
        }
    }

    public static String inSandbox(int a) throws Exception {
        java.nio.file.Path dir = java.nio.file.Path.of("procdir").toAbsolutePath();
        java.nio.file.Files.createDirectory(dir);
        String r;
        try {
            new ProcessBuilder(dir.toString()).start();
            r = "started a directory";
        } catch (IOException e) {
            r = e.getMessage().replace(dir.toString(), "DIR");
        }
        try {
            new ProcessBuilder(dir.resolve("absent").toString()).redirectErrorStream(true).directory(dir.toFile()).start();
            r += " / started";
        } catch (IOException e) {
            r += " / " + e.getMessage().replace(dir.toString(), "DIR");
        }
        java.nio.file.Files.delete(dir);
        return r + " " + a;
    }

    public static String builder(int a) {
        ProcessBuilder pb = new ProcessBuilder("prog", "x" + a).redirectErrorStream(true);
        pb.environment().put("K", "v" + a);
        try {
            new ProcessBuilder().start();
            return "started nothing";
        } catch (IndexOutOfBoundsException | IOException e) {
            return pb.command() + " " + pb.redirectErrorStream() + " " + pb.environment().get("K") + " " + pb.redirectInput() + " " + e.getClass().getSimpleName();
        }
    }
}
