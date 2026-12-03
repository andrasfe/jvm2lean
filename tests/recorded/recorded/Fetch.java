package recorded;

import java.net.HttpURLConnection;
import java.net.Proxy;
import java.net.URI;
import java.nio.charset.StandardCharsets;

/** A client of a public HTTP endpoint, for the replay of recorded exchanges (scripts/replay_test.sh,
 *  tests/recorded/example.rec): the same recording in the model and on HotSpot. */
public class Fetch {
    /** GET http://example.com/: the status, the content type, the length of the body and its title. */
    public static String example() throws Exception {
        HttpURLConnection c = (HttpURLConnection) URI.create("http://example.com/").toURL().openConnection(Proxy.NO_PROXY);
        c.setRequestProperty("Connection", "close");
        int code = c.getResponseCode();
        String type = c.getContentType();
        String body = new String(c.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
        int a = body.indexOf("<title>"), b = body.indexOf("</title>");
        return code + " " + type + " " + body.length() + " " + (a >= 0 && b > a ? body.substring(a + 7, b) : "?");
    }
}
