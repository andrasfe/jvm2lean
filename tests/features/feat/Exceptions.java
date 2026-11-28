package feat;

/** Exceptions: try/catch/finally, custom exceptions, try-with-resources, causes, suppressed. */
public final class Exceptions {
    private Exceptions() {}

    static class AppException extends Exception { final int code; AppException(String m, int code) { super(m); this.code = code; } AppException(String m, Throwable cause) { super(m, cause); this.code = -1; } }
    static class Fatal extends RuntimeException { Fatal(String m) { super(m); } }
    static final class Res implements AutoCloseable { final StringBuilder log; final String name; final boolean failClose; Res(StringBuilder log, String name, boolean failClose) { this.log = log; this.name = name; this.failClose = failClose; log.append("open ").append(name).append(';'); }
        @Override public void close() { log.append("close ").append(name).append(';'); if (failClose) throw new IllegalStateException("close " + name); } }

    static int risky(int a) throws AppException { if (a % 3 == 0) throw new AppException("div3", a); if (a % 5 == 0) throw new Fatal("div5"); if (a < 0) throw new IllegalArgumentException(); return a; }
    public static String basic(int a) { try { return "ok " + risky(a); } catch (AppException e) { return "app " + e.getMessage() + e.code; } catch (Fatal | IllegalArgumentException e) { return "rt " + e.getMessage() + " " + e.getClass().getSimpleName(); } }
    public static String finallyOrder(int a) { StringBuilder sb = new StringBuilder(); try { try { sb.append("try;"); risky(a); sb.append("after;"); } finally { sb.append("finally1;"); } } catch (Exception e) { sb.append("caught ").append(e.getMessage()).append(';'); } finally { sb.append("finally2"); } return sb.toString(); }
    @SuppressWarnings("finally")
    static int finallyReturn(int a) { try { if (a > 0) throw new Fatal("x"); return 1; } finally { if (a % 2 == 0) return 2; } }
    public static int finallyOverrides(int a) { try { return finallyReturn(a); } catch (Fatal f) { return 3; } }
    public static String resources(int a) { StringBuilder log = new StringBuilder(); try (Res r1 = new Res(log, "a", a % 2 == 0); Res r2 = new Res(log, "b", a % 3 == 0)) { log.append("body;"); if (a % 5 == 0) throw new Fatal("body"); } catch (RuntimeException e) { log.append("caught ").append(e.getMessage()).append(" suppressed=").append(e.getSuppressed().length); for (Throwable t : e.getSuppressed()) log.append('[').append(t.getMessage()).append(']'); } return log.toString(); }
    public static String cause(int a) { try { try { risky(a * 3); } catch (AppException e) { throw new AppException("wrapped", e); } } catch (AppException e) { return e.getMessage() + "<-" + (e.getCause() == null ? "none" : e.getCause().getMessage()) + e.code; } return "no"; }
    public static String toStr(int a) { return new AppException("m" + a, 1).toString() + "|" + new Fatal(null).toString() + "|" + new IllegalStateException("s", new Fatal("c")).getCause(); }
    public static String jvmExceptions(int a, int[] arr, String s) { StringBuilder sb = new StringBuilder(); try { sb.append(arr[a]); } catch (RuntimeException e) { sb.append(e.getClass().getName()).append(':').append(e.getMessage()).append(';'); } try { sb.append(10 / a); } catch (ArithmeticException e) { sb.append(e.getMessage()).append(';'); } try { Object o = s; sb.append((Integer) o); } catch (ClassCastException e) { sb.append("CCE;"); } try { sb.append(((String) null).length()); } catch (NullPointerException e) { sb.append("NPE;"); } return sb.toString(); }
    public static int rethrow(int a) { try { try { return risky(a); } catch (Exception e) { if (a % 2 == 0) throw e; return -1; } } catch (AppException e) { return -2; } catch (RuntimeException e) { return -3; } }
    public static int nestedFinally(int a) { int r = 0; for (int i = 0; i < 4; i++) { try { if (i == Math.floorMod(a, 4)) continue; r += i; } finally { r += 100; } } return r; }
    public static String uncaught(int a) { if (a % 2 == 0) throw new Fatal("uncaught " + a); return "fine"; }
    public static String checkedUncaught(int a) throws AppException { return "" + risky(a); }
    public static int stackTrace(int a) { try { risky(0); return 0; } catch (Exception e) { return e.getStackTrace().length > 0 ? 1 : 0; } }
    public static String requireNonNull(String s, int a) { try { return java.util.Objects.requireNonNull(a % 2 == 0 ? null : s, "must not be null"); } catch (NullPointerException e) { return e.getMessage(); } }
    public static String assertion(int a) { assert a > 0 : "not positive"; return "passed"; }
    public static int throwNull(int a) { try { RuntimeException e = a % 2 == 0 ? null : new Fatal("f"); throw e; } catch (NullPointerException e) { return 1; } catch (Fatal e) { return 2; } }
    public static int deepRecursion(int a) { return a <= 0 ? 0 : 1 + deepRecursion(Math.min(a, 2000) - 1); }
}
