package feat;

import java.util.List;
import java.util.concurrent.StructuredTaskScope;
import java.util.function.Supplier;

/** Preview APIs of Java 25: structured concurrency (JEP 505), stable values (JEP 502), keys
 *  and certificates as PEM text (JEP 470). */
public class PreviewApis {
    /** Two subtasks in a scope; the scope waits for both. */
    public static String scope(int a) throws Exception {
        try (var scope = StructuredTaskScope.open()) {
            StructuredTaskScope.Subtask<Integer> x = scope.fork(() -> a * 2);
            StructuredTaskScope.Subtask<String> y = scope.fork(() -> "s" + a);
            scope.join();
            return x.get() + " " + y.get() + " " + x.state() + " " + y.state();
        }
    }

    /** A subtask that fails: join throws, with the failure as the cause. */
    public static String scopeFails(int a) throws Exception {
        try (var scope = StructuredTaskScope.open()) {
            scope.fork(() -> a);
            scope.fork(() -> { throw new IllegalStateException("no " + a); });
            try {
                scope.join();
                return "joined";
            } catch (StructuredTaskScope.FailedException e) {
                return e.getCause().getClass().getSimpleName() + ": " + e.getCause().getMessage();
            }
        }
    }

    /** The first result wins. */
    public static String anySuccess(int a) throws Exception {
        try (var scope = StructuredTaskScope.open(StructuredTaskScope.Joiner.<Integer>anySuccessfulResultOrThrow())) {
            scope.fork(() -> a + 1);
            Integer r = scope.join();
            return "got " + r;
        }
    }

    /** A stable value is set once; suppliers and lists compute their content on demand, once. */
    public static String stable(int a) {
        StableValue<String> v = StableValue.of();
        boolean before = v.isSet();
        String first = v.orElseSet(() -> "first" + a);
        String second = v.orElseSet(() -> "second" + a);
        boolean again = v.trySet("third");
        int[] calls = new int[1];
        Supplier<Integer> s = StableValue.supplier(() -> { calls[0]++; return a * a; });
        int sum = s.get() + s.get();
        List<String> names = StableValue.list(3, i -> "n" + (i + a));
        return before + " " + first + " " + second + " " + again + " " + v.isSet() + " " + sum + " " + calls[0] + " " + names;
    }

    /** A key as PEM text and back; a private key encrypted with a password.  (Once: the
     *  encryption derives its key from the password in thousands of rounds.) */
    public static String pem() throws Exception {
        java.security.KeyPair kp = java.security.KeyPairGenerator.getInstance("Ed25519").generateKeyPair();
        java.security.PEMEncoder enc = java.security.PEMEncoder.of();
        java.security.PEMDecoder dec = java.security.PEMDecoder.of();
        String pub = enc.encodeToString(kp.getPublic());
        String priv = enc.encodeToString(kp.getPrivate());
        java.security.PublicKey back = dec.decode(pub, java.security.PublicKey.class);
        java.security.DEREncodable any = dec.decode(priv);
        char[] password = "pw".toCharArray();
        String locked = enc.withEncryption(password).encodeToString(kp.getPrivate());
        java.security.PrivateKey opened = dec.withDecryption(password).decode(locked, java.security.PrivateKey.class);
        String wrong;
        try {
            dec.decode(locked, java.security.PrivateKey.class);
            wrong = "opened";
        } catch (RuntimeException e) {
            wrong = "refused";
        }
        String both = enc.encodeToString(kp);
        return pub.lines().findFirst().get() + " " + pub.lines().count() + " " + back.equals(kp.getPublic()) + " " + priv.lines().findFirst().get() + " "
            + (any instanceof java.security.PrivateKey k && java.util.Arrays.equals(k.getEncoded(), kp.getPrivate().getEncoded())) + " "
            + locked.lines().findFirst().get() + " " + java.util.Arrays.equals(opened.getEncoded(), kp.getPrivate().getEncoded()) + " " + wrong + " "
            + (dec.decode(both) instanceof java.security.KeyPair);
    }
}
