package feat;

import java.io.BufferedReader;
import java.io.BufferedWriter;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.File;
import java.io.FileInputStream;
import java.io.FileNotFoundException;
import java.io.FileOutputStream;
import java.io.FileReader;
import java.io.FileWriter;
import java.io.IOException;
import java.io.PrintWriter;
import java.io.RandomAccessFile;
import java.util.Arrays;

/** Files through java.io: what the program creates, writes, reads back and removes. */
public class Files_ {
    public static String writeRead(int a, String s) throws IOException {
        File f = new File("w" + (a & 3) + ".txt");
        try (FileOutputStream out = new FileOutputStream(f)) {
            out.write(String.valueOf(s).getBytes("UTF-8"));
            out.write(10);
            out.write(a);
        }
        StringBuilder sb = new StringBuilder();
        try (FileInputStream in = new FileInputStream(f)) {
            int c;
            while ((c = in.read()) >= 0) sb.append(c).append(',');
        }
        return f.exists() + "/" + f.length() + "/" + f.isFile() + "/" + f.isDirectory() + "/" + sb;
    }

    public static String append(int a) throws IOException {
        for (int i = 0; i < 3; i++) {
            try (FileOutputStream out = new FileOutputStream("log.txt", i > 0)) {
                out.write(("line " + (a + i) + "\n").getBytes());
            }
        }
        StringBuilder sb = new StringBuilder();
        try (BufferedReader r = new BufferedReader(new FileReader("log.txt"))) {
            String l;
            while ((l = r.readLine()) != null) sb.append(l).append('|');
        }
        return sb.toString();
    }

    public static String overwrite(int a) throws IOException {
        try (FileOutputStream out = new FileOutputStream("o.bin")) {
            out.write(new byte[] {1, 2, 3, 4, 5, 6, 7, 8}, 1, 6);
        }
        long before = new File("o.bin").length();
        try (FileOutputStream out = new FileOutputStream("o.bin")) {
            out.write(a);
        }
        return before + ">" + new File("o.bin").length();
    }

    public static String writers(int a, String s) throws IOException {
        try (PrintWriter pw = new PrintWriter("p.txt")) {
            pw.println(s);
            pw.printf("%d %s%n", a, "é");
        }
        try (BufferedWriter bw = new BufferedWriter(new FileWriter("p.txt", true))) {
            bw.write("tail");
            bw.newLine();
        }
        StringBuilder sb = new StringBuilder();
        try (BufferedReader r = new BufferedReader(new FileReader("p.txt"))) {
            String l;
            while ((l = r.readLine()) != null) sb.append(l.length()).append(':').append(l).append('|');
        }
        return sb.toString();
    }

    public static String missing(int a) {
        StringBuilder sb = new StringBuilder();
        try {
            new FileInputStream("nope" + a).close();
        } catch (FileNotFoundException e) {
            sb.append(e.getMessage());
        } catch (IOException e) {
            sb.append("io");
        }
        new File("dir").mkdir();
        try {
            new FileOutputStream("dir").close();
        } catch (IOException e) {
            sb.append('|').append(e.getClass().getSimpleName()).append(':').append(e.getMessage());
        }
        try {
            new FileOutputStream("no/such/dir/f" + a).close();
        } catch (IOException e) {
            sb.append('|').append(e.getMessage());
        }
        try {
            new FileInputStream("dir").close();
        } catch (IOException e) {
            sb.append('|').append(e.getMessage());
        }
        return sb.toString();
    }

    public static String directories(int a) throws IOException {
        File d = new File("x/y" + (a & 1) + "/z");
        StringBuilder sb = new StringBuilder();
        sb.append(d.mkdir()).append(d.mkdirs()).append(d.mkdirs()).append(d.isDirectory());
        File f = new File(d, "f.txt");
        sb.append('|').append(f.createNewFile()).append(f.createNewFile()).append(f.length());
        new File("x/top.txt").createNewFile();
        String[] names = new File("x").list();
        Arrays.sort(names);
        sb.append('|').append(String.join(",", names)).append('|').append(new File("x/top.txt").list() == null);
        sb.append('|').append(d.delete()).append(f.delete()).append(f.delete()).append(d.delete()).append(d.exists());
        sb.append('|').append(new File("x").listFiles().length).append(new File("nothing").delete());
        return sb.toString();
    }

    public static String randomAccess(int a) throws IOException {
        StringBuilder sb = new StringBuilder();
        try (RandomAccessFile raf = new RandomAccessFile("r.bin", "rw")) {
            raf.writeInt(a);
            raf.writeUTF("héllo");
            raf.writeLong(-1L - a);
            sb.append(raf.getFilePointer()).append('/').append(raf.length());
            raf.seek(0);
            sb.append('/').append(raf.readInt()).append('/').append(raf.readUTF()).append('/').append(raf.readLong());
            raf.seek(2);
            raf.write(0x7f);
            raf.seek(30);
            raf.write(1);
            sb.append('/').append(raf.length());
            raf.setLength(6);
            sb.append('/').append(raf.length()).append('/').append(raf.getFilePointer()).append('/').append(raf.read());
            raf.seek(0);
            sb.append('/').append(raf.readInt());
        }
        try (RandomAccessFile ro = new RandomAccessFile("r.bin", "r")) {
            byte[] b = new byte[10];
            sb.append('|').append(ro.read(b)).append(Arrays.toString(b));
            try {
                ro.write(1);
            } catch (IOException e) {
                sb.append('|').append(e.getMessage());
            }
        }
        try {
            new RandomAccessFile("absent.bin", "r").close();
        } catch (FileNotFoundException e) {
            sb.append('|').append(e.getMessage());
        }
        return sb.toString();
    }

    public static String rename(int a) throws IOException {
        File f = new File("old.txt");
        try (FileWriter w = new FileWriter(f)) {
            w.write("content " + a);
        }
        File g = new File("new.txt");
        boolean ok = f.renameTo(g);
        StringBuilder sb = new StringBuilder().append(ok).append(f.exists()).append(g.exists()).append(g.length());
        sb.append(new File("absent").renameTo(new File("other")));
        try (BufferedReader r = new BufferedReader(new FileReader(g))) {
            sb.append(r.readLine());
        }
        return sb.toString();
    }

    public static String closed(int a) throws IOException {
        FileOutputStream out = new FileOutputStream("c.bin");
        out.write(a);
        out.close();
        StringBuilder sb = new StringBuilder();
        try {
            out.write(1);
        } catch (IOException e) {
            sb.append(e.getMessage());
        }
        FileInputStream in = new FileInputStream("c.bin");
        sb.append('|').append(in.available()).append(in.skip(5)).append(in.read());
        in.close();
        try {
            in.read();
        } catch (IOException e) {
            sb.append('|').append(e.getMessage());
        }
        return sb.toString();
    }

    public static String paths(int a) throws IOException {
        File f = new File("a/../b/./c" + (a & 7) + ".txt");
        File abs = f.getAbsoluteFile();
        String cwd = new File("").getAbsolutePath();
        return f.getPath() + "|" + f.getName() + "|" + f.getParent() + "|" + f.isAbsolute() + "|" + abs.isAbsolute() + "|"
            + abs.getPath().substring(cwd.length()) + "|" + f.getCanonicalPath().substring(cwd.length()) + "|"
            + new File(cwd).isDirectory() + new File(cwd).getParentFile().isDirectory() + f.exists();
    }

    public static String data(int a, long b, double d) throws IOException {
        try (DataOutputStream out = new DataOutputStream(new FileOutputStream("d.bin"))) {
            out.writeInt(a);
            out.writeLong(b);
            out.writeDouble(d);
            out.writeUTF("x" + a);
            out.writeBoolean(a > 0);
        }
        try (DataInputStream in = new DataInputStream(new FileInputStream("d.bin"))) {
            return in.readInt() + "/" + in.readLong() + "/" + Double.doubleToLongBits(in.readDouble()) + "/" + in.readUTF() + "/"
                + in.readBoolean() + "/" + in.available() + "/" + new File("d.bin").length();
        }
    }

    public static int largeFile(int a) throws IOException {
        byte[] block = new byte[1000];
        for (int i = 0; i < block.length; i++) block[i] = (byte) (i * 7 + a);
        try (FileOutputStream out = new FileOutputStream("big.bin")) {
            for (int i = 0; i < 20; i++) out.write(block, i, block.length - i);
        }
        int sum = 0;
        try (FileInputStream in = new FileInputStream("big.bin")) {
            byte[] buf = new byte[333];
            int n;
            while ((n = in.read(buf)) > 0) for (int i = 0; i < n; i++) sum += buf[i];
        }
        new File("big.bin").delete();
        return sum;
    }
}
