package demo;

import java.io.FileDescriptor;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.IOException;

/** The other program (issue #17): it reads one byte of the request from its standard input and,
 *  if one came, writes the next byte value as the reply to its standard output. */
public final class PipeServer {
    public static int run() throws IOException {
        int q = new FileInputStream(FileDescriptor.in).read();
        if (q < 0) {
            return 0;
        }
        new FileOutputStream(FileDescriptor.out).write(q + 1);
        return 1;
    }

    public static void main(String[] args) throws IOException {
        System.exit(run());
    }
}
