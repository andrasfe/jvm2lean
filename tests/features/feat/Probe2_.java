package feat;

import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.nio.file.attribute.GroupPrincipal;
import java.nio.file.attribute.UserPrincipal;
import java.nio.file.attribute.UserPrincipalLookupService;

/**
 * Parts of the JDK that go to native methods of their own and that a program meets seldom:
 * a file written from, and read into, several buffers at once; users and groups by name;
 * objects made without a constructor; what the system says of its load and the JVM of its
 * arguments; a channel the process was started with.
 */
public class Probe2_ {
    static final class NoDefault {
        final int x;
        final String s;
        NoDefault(int x) {
            this.x = x;
            this.s = "made";
        }
    }

    private static sun.misc.Unsafe unsafe() throws Exception {
        java.lang.reflect.Field f = sun.misc.Unsafe.class.getDeclaredField("theUnsafe");
        f.setAccessible(true);
        return (sun.misc.Unsafe) f.get(null);
    }

    /** A file written from several buffers at once, and read into several. */
    public static String gathered(int a) throws IOException {
        Path p = Path.of("gathered" + (a & 7));
        StringBuilder sb = new StringBuilder();
        try (FileChannel ch = FileChannel.open(p, StandardOpenOption.CREATE, StandardOpenOption.WRITE, StandardOpenOption.READ)) {
            ByteBuffer[] out = {ByteBuffer.wrap("abc".getBytes()), ByteBuffer.allocateDirect(4), ByteBuffer.wrap(new byte[0]),
                                ByteBuffer.wrap(("xyz" + (a & 7)).getBytes())};
            out[1].put("1234".getBytes()).flip();
            sb.append(ch.write(out)).append(' ').append(ch.position()).append(' ').append(out[3].remaining());
            out[0].rewind();
            out[3].rewind();
            sb.append(' ').append(ch.write(out, 3, 1)).append(' ').append(ch.write(out, 0, 1)).append(' ').append(ch.size());
            ch.position(1 + (a & 3));
            ByteBuffer[] in = {ByteBuffer.allocate(2), ByteBuffer.allocateDirect(5), ByteBuffer.allocate(40)};
            long n = ch.read(in);
            sb.append(' ').append(n).append(' ').append(new String(in[0].array(), 0, in[0].position()));
            in[1].flip();
            byte[] mid = new byte[in[1].remaining()];
            in[1].get(mid);
            sb.append('|').append(new String(mid)).append('|').append(new String(in[2].array(), 0, in[2].position()))
              .append(' ').append(ch.read(in)).append(' ').append(ch.read(new ByteBuffer[] {ByteBuffer.allocate(3)}));
        }
        return sb.append(' ').append(Files.readString(p)).toString();
    }

    /** Users and groups by their names: the user the program runs as, and one nobody has. */
    public static String principals(int a) throws IOException {
        UserPrincipalLookupService lookup = Path.of(".").getFileSystem().getUserPrincipalLookupService();
        Path p = Files.writeString(Path.of("principal" + (a & 3)), "x");
        UserPrincipal owner = Files.getOwner(p);
        StringBuilder sb = new StringBuilder();
        sb.append(lookup.lookupPrincipalByName(owner.getName()).equals(owner));
        try {
            sb.append(' ').append(lookup.lookupPrincipalByName("no-such-user-" + (a & 7)).getName());
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        try {
            sb.append(' ').append(lookup.lookupPrincipalByGroupName("no-such-group-" + (a & 7)).getName());
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        GroupPrincipal wheel = lookup.lookupPrincipalByGroupName("wheel");
        return sb.append(' ').append(wheel.getName()).append(' ').append(lookup.lookupPrincipalByName("root").getName())
            .append(' ').append(lookup.lookupPrincipalByName("0").getName()).toString();
    }

    /** An object made without its constructor, and an exception thrown without a {@code throws}. */
    public static String withoutConstructor(int a) throws Exception {
        sun.misc.Unsafe u = unsafe();
        NoDefault made = (NoDefault) u.allocateInstance(NoDefault.class);
        StringBuilder sb = new StringBuilder();
        sb.append(made.x).append(made.s).append(new NoDefault(a).x == a);
        for (Class<?> c : new Class<?>[] {Runnable.class, Number.class, int[].class, int.class, Class.class, String.class, Thread.State.class,
                                          String[][].class, void.class, java.util.AbstractList.class, Probe2_.class}) {
            try {
                Object o = u.allocateInstance(c);
                sb.append(' ').append(o.getClass().getSimpleName());
            } catch (Throwable e) {
                sb.append(' ').append(e.getClass().getSimpleName()).append(':').append(e.getMessage());
            }
        }
        try {
            u.throwException(new IOException("thrown " + (a & 7)));
            sb.append(" not thrown");
        } catch (Throwable t) {
            sb.append(' ').append(t.getClass().getSimpleName()).append(':').append(t.getMessage());
        }
        return sb.toString();
    }

    /** What the system says of itself: its load, the arguments of the JVM, a channel the
     *  process was started with (none). */
    public static String system(int a) throws Exception {
        java.lang.management.OperatingSystemMXBean os = java.lang.management.ManagementFactory.getOperatingSystemMXBean();
        double load = os.getSystemLoadAverage();
        java.util.List<String> args = java.lang.management.ManagementFactory.getRuntimeMXBean().getInputArguments();
        return (load >= 0 || load == -1) + " " + (args != null) + " " + os.getName()
            + " " + (os.getAvailableProcessors() > 0) + " " + (a & 3);
    }

    /** A channel the process was started with: there is one if its standard input is a socket
     *  (which is the case or not as the tests are started). */
    public static String inherited() throws IOException {
        java.nio.channels.Channel ch = System.inheritedChannel();
        return ch == null ? "none" : "a channel";
    }
}
