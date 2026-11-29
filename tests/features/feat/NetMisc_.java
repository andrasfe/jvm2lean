package feat;

import java.net.CookieManager;
import java.net.CookiePolicy;
import java.net.HttpCookie;
import java.net.IDN;
import java.net.Inet6Address;
import java.net.InetAddress;
import java.net.URI;
import java.net.URISyntaxException;
import java.net.URL;
import java.net.URLConnection;
import java.net.URLDecoder;
import java.net.URLEncoder;
import java.nio.charset.StandardCharsets;
import java.util.List;
import java.util.Map;

/** Names and addresses of the network, without a network: URIs, URLs, encodings, cookies. */
public class NetMisc_ {
    static final String[] URIS = {"http://user:pw@example.com:8080/a/b/../c/./d.html?x=1&y=%20z#frag", "mailto:someone@example.org", "file:///tmp/a%20b/c", "../up/./over?q", "urn:isbn:0-486-27557-4",
        "HTTP://EXAMPLE.com/%7Euser/", "//host/path", "a b", "http://[::1]:80/x", "http://host:port/", "", "jar:file:/x.jar!/a/b.class", "https://über.example/ä?ö", "/a/b/c/../../d"};

    /** The parts of a URI, and what does not parse. */
    public static String uri(int k) {
        String s = URIS[Math.floorMod(k, URIS.length)];
        try {
            URI u = new URI(s);
            return u.getScheme() + "|" + u.getUserInfo() + "|" + u.getHost() + "|" + u.getPort() + "|" + u.getPath() + "|" + u.getRawPath() + "|" + u.getQuery() + "|" + u.getFragment()
                + "|" + u.isAbsolute() + "|" + u.isOpaque() + "|" + u.normalize() + "|" + u.getSchemeSpecificPart() + "|" + u.toASCIIString();
        } catch (URISyntaxException e) {
            return e.getIndex() + " " + e.getReason() + " " + e.getMessage();
        }
    }

    /** One URI against another. */
    public static String resolve(int a, int b) {
        URI base = URI.create("http://example.com/a/b/c?q#f");
        String[] refs = {"d", "../d", "/d", "?x", "#y", "//other/z", "g;x=1/../y", "", "./", "../../../../e", "http://else/"};
        String r = refs[Math.floorMod(a, refs.length)];
        URI other = URI.create("http://example.com/a/" + refs[Math.floorMod(b, 3)].replace("../", "x/"));
        return r + " -> " + base.resolve(r) + " | " + base.relativize(other) + " | " + other.compareTo(base) + " " + base.resolve(r).equals(base.resolve(URI.create(r)));
    }

    /** Text in a URL and back. */
    public static String encode(String s, int k) throws Exception {
        String[] fixed = {"a b&c=d/e?f", "éè €", "100% sure+plus", "~-_.*", "😀", ""};
        String t = s + fixed[Math.floorMod(k, fixed.length)];
        String e = URLEncoder.encode(t, StandardCharsets.UTF_8);
        String bad;
        try { bad = URLDecoder.decode("%zz" + k, StandardCharsets.UTF_8); } catch (IllegalArgumentException x) { bad = x.getMessage(); }
        return e + " " + URLDecoder.decode(e, StandardCharsets.UTF_8).equals(t) + " " + URLEncoder.encode(t, "ISO-8859-1") + " " + URLDecoder.decode("a+b%2Bc", StandardCharsets.UTF_8) + " " + bad;
    }

    /** URLs: parts, comparison, what a name says of the content. */
    public static String url(int k) throws Exception {
        String s = URIS[Math.floorMod(k, URIS.length)];
        String parts;
        try {
            URL u = new URI(s).toURL();
            parts = u.getProtocol() + "|" + u.getHost() + "|" + u.getPort() + "|" + u.getDefaultPort() + "|" + u.getFile() + "|" + u.getRef() + "|" + u.getAuthority() + "|" + u.toExternalForm();
        } catch (Exception e) {
            parts = e.getClass().getSimpleName() + ": " + e.getMessage();
        }
        String[] names = {"a.html", "b.png", "c.txt", "d.unknownext", "e.pdf", "f.json", "g", "h.JPG", "i.xml", "j.zip"};
        return parts + " " + URLConnection.guessContentTypeFromName(names[Math.floorMod(k, names.length)]);
    }

    /** Cookies: what a header says, and what a store keeps and gives back. */
    public static String cookies(int k) throws Exception {
        String[] headers = {"id=a3fWa; Max-Age=2592000; Path=/; Secure; HttpOnly", "sid=38afes7a8; Domain=example.com; Path=/docs", "a=1, b=2; Version=1", "bad cookie", "q=\"quoted value\"; Path=/x", "empty=; Max-Age=0"};
        String h = headers[Math.floorMod(k, headers.length)];
        StringBuilder sb = new StringBuilder();
        try {
            for (HttpCookie c : HttpCookie.parse("Set-Cookie: " + h)) {
                sb.append(c.getName()).append('=').append(c.getValue()).append(' ').append(c.getPath()).append(' ').append(c.getDomain()).append(' ').append(c.getMaxAge()).append(' ')
                  .append(c.getSecure()).append(c.isHttpOnly()).append(c.hasExpired()).append(c.getVersion()).append("; ");
            }
        } catch (IllegalArgumentException e) {
            sb.append(e.getMessage());
        }
        CookieManager m = new CookieManager(null, CookiePolicy.ACCEPT_ALL);
        URI site = URI.create("http://www.example.com/docs/page");
        m.put(site, Map.of("Set-Cookie", List.of(h)));
        Map<String, List<String>> back = m.get(URI.create("http://www.example.com/docs/other"), Map.of());
        return sb + "| " + back + " " + m.getCookieStore().getCookies().size() + " " + HttpCookie.domainMatches(".example.com", "www.example.com") + HttpCookie.domainMatches("example.com", "www.example.com");
    }

    /** Names in other scripts, and addresses given by their numbers. */
    public static String names(int k) throws Exception {
        String[] hosts = {"bücher.example", "例え.テスト", "plain.example", "xn--bcher-kva.example", "MiXed.Example", "a..b"};
        String host = hosts[Math.floorMod(k, hosts.length)];
        String ascii;
        try { ascii = IDN.toASCII(host); } catch (IllegalArgumentException e) { ascii = "[" + e.getMessage() + "]"; }
        InetAddress v4 = InetAddress.getByAddress("named.example", new byte[] {10, (byte) k, (byte) (k >> 8), 1});
        InetAddress v6 = InetAddress.getByAddress(new byte[] {0x20, 1, 0xd, (byte) 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (byte) (k >> 8), (byte) k});
        InetAddress mapped = InetAddress.getByAddress(new byte[] {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (byte) 0xff, (byte) 0xff, 127, 0, 0, 1});
        InetAddress literal = InetAddress.ofLiteral(new String[] {"192.168.1." + (k & 255), "::ffff:10.0.0.1", "fe80::1", "2001:db8::" + Integer.toHexString(k & 0xffff)}[Math.floorMod(k, 4)]);
        return ascii + " " + IDN.toUnicode(ascii.startsWith("[") ? "x" : ascii) + " " + v4 + " " + v4.isSiteLocalAddress() + " " + v6.getHostAddress() + " " + (v6 instanceof Inet6Address) + " " + mapped.getHostAddress()
            + " " + mapped.isLoopbackAddress() + " " + literal.getHostAddress() + " " + literal.isLinkLocalAddress() + " " + literal.isAnyLocalAddress() + " " + InetAddress.getByAddress(new byte[4]).isAnyLocalAddress();
    }
}
