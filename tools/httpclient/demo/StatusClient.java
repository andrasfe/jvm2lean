package demo;

import java.net.URI;
import java.net.http.HttpClient;
import java.net.http.HttpRequest;
import java.net.http.HttpResponse;

/** A small client of the JDK's HTTP client (issue #16): the status code of a GET of a URL. */
public class StatusClient {
    public static int status(String url) throws Exception {
        try (HttpClient c = HttpClient.newBuilder().version(HttpClient.Version.HTTP_1_1).build()) {
            HttpRequest q = HttpRequest.newBuilder(URI.create(url)).build();
            return c.send(q, HttpResponse.BodyHandlers.discarding()).statusCode();
        }
    }
}
