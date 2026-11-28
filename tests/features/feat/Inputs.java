package feat;

import java.io.BufferedReader;
import java.io.File;
import java.io.FileInputStream;
import java.io.IOException;
import java.io.InputStreamReader;
import java.util.Scanner;

/** Reading: standard input (the harness supplies the same bytes to every run), files. */
public class Inputs {
    public static String scanner(int a) {
        Scanner sc = new Scanner(System.in);
        int x = sc.nextInt();
        int y = sc.nextInt();
        String w = sc.next();
        boolean d = sc.hasNextDouble();
        return (x + y + a) + w + d + sc.nextDouble() + sc.nextLine() + "|" + sc.nextLine() + "|" + sc.hasNextInt();
    }

    public static String scanAll(int a) {
        Scanner sc = new Scanner(System.in);
        StringBuilder sb = new StringBuilder();
        int n = 0;
        while (sc.hasNext() && n++ < (a & 15)) sb.append(sc.next()).append(',');
        return sb + (sc.hasNextLine() ? sc.nextLine() : "<end>");
    }

    public static String bufferedReader(int a) throws IOException {
        BufferedReader r = new BufferedReader(new InputStreamReader(System.in));
        String l1 = r.readLine();
        String l2 = r.readLine();
        return l1 + "/" + l2 + "/" + r.read() + a + r.ready();
    }

    public static String lines(int a) throws IOException {
        BufferedReader r = new BufferedReader(new InputStreamReader(System.in));
        StringBuilder sb = new StringBuilder();
        String line;
        int n = 0;
        while ((line = r.readLine()) != null) sb.append(++n).append(':').append(line.length()).append(' ');
        return sb.toString() + r.readLine();
    }

    public static String readAll(int a) throws IOException {
        byte[] all = System.in.readAllBytes();
        return all.length + ":" + System.in.read() + ":" + new String(all, 0, Math.min(all.length, a & 15));
    }

    public static String oneByOne(int a) throws IOException {
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < (a & 7); i++) sb.append((char) System.in.read());
        return sb.toString();
    }

    public static String closed(int a) throws IOException {
        System.in.close();
        try {
            return "" + System.in.read();
        } catch (IOException e) {
            return e.getMessage();
        }
    }

    public static String missingFile(int a) {
        try (FileInputStream f = new FileInputStream("no-such-file-" + a + ".txt")) {
            return "opened " + f.read();
        } catch (IOException e) {
            return e.getClass().getSimpleName() + ":" + e.getMessage();
        }
    }

    public static String fileNames(int a) {
        File f = new File("dir" + a, "name.txt");
        return f.getName() + "|" + f.getPath() + "|" + f.isAbsolute() + "|" + f.getParent() + "|" + new File("/a/b/../c").getPath()
            + "|" + f.toString().length() + "|" + new File("x").compareTo(new File("y"));
    }

    public static String fileExists(int a) {
        File f = new File("no-such-" + a);
        return f.exists() + "/" + f.isDirectory() + "/" + f.isFile();
    }
}
