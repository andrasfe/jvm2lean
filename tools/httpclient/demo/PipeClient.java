package demo;

import java.io.FileDescriptor;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.IOException;

/** One of two programs connected by pipes (issue #17): it writes the request byte '?' to its
 *  standard output, reads one byte of the reply from its standard input, and returns it
 *  (-1 if the reply is empty). */
public final class PipeClient {
    public static int run() throws IOException {
        new FileOutputStream(FileDescriptor.out).write('?');
        return new FileInputStream(FileDescriptor.in).read();
    }

    public static void main(String[] args) throws IOException {
        System.exit(run() < 0 ? 1 : 0);
    }
}
