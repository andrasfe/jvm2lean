package feat;

import java.security.KeyFactory;
import java.security.KeyPair;
import java.security.KeyPairGenerator;
import java.security.SecureRandom;
import java.security.Signature;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.SequencedCollection;
import java.util.SequencedMap;
import java.util.SequencedSet;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.concurrent.atomic.AtomicReference;
import javax.crypto.KEM;
import javax.crypto.SecretKey;
import javax.security.auth.Subject;
import javax.security.auth.x500.X500Principal;

/** What newer releases of the JDK have added: collections with a first and a last element,
 *  values bound for the time of a call, key encapsulation, the simple class for input and
 *  output, the subject a piece of code runs as, events of the flight recorder that nobody
 *  records. */
public class Newer_ {
    /** Collections with an encounter order: both ends, and the view in reverse. */
    public static String sequenced(int a) {
        SequencedCollection<Integer> list = new ArrayList<>(List.of(a, a + 1, a + 2));
        list.addFirst(-1);
        list.addLast(99);
        SequencedSet<String> set = new LinkedHashSet<>(List.of("b", "a", "c"));
        set.addFirst("c");
        set.addLast("b");
        SequencedMap<String, Integer> map = new LinkedHashMap<>();
        map.put("x", a);
        map.put("y", a * 2);
        map.putFirst("z", 0);
        map.putLast("x", 7);
        TreeSet<Integer> tree = new TreeSet<>(List.of(3, 1, 2));
        TreeMap<String, Integer> tm = new TreeMap<>(map);
        String refused;
        try {
            tree.addFirst(0);
            refused = "added";
        } catch (UnsupportedOperationException e) {
            refused = "refused";
        }
        return list + " " + list.reversed() + " " + list.getFirst() + " " + list.removeLast() + " | " + set + " " + set.reversed() + " " + set.removeFirst()
            + " | " + map + " " + map.reversed() + " " + map.firstEntry() + " " + map.pollLastEntry() + " " + map.sequencedKeySet().reversed()
            + " " + map.sequencedValues() + " " + map.sequencedEntrySet().getFirst() + " | " + tree.reversed() + " " + tree.getLast() + " " + refused
            + " " + tm.reversed().firstEntry() + " " + List.of(1, 2, 3).reversed() + " " + new java.util.ArrayDeque<>(List.of(4, 5)).reversed()
            + " " + java.util.Collections.unmodifiableSequencedCollection(list).reversed();
    }

    static final ScopedValue<String> USER = ScopedValue.newInstance();
    static final ScopedValue<Integer> DEPTH = ScopedValue.newInstance();

    static String who() {
        return USER.isBound() ? USER.get() : "nobody";
    }

    /** A value bound for the time of a call: seen by what the call calls, rebound for an
     *  inner call, gone afterwards; not seen by another thread, and not by one that is
     *  started inside. */
    public static String scoped(int a) throws Exception {
        StringBuilder sb = new StringBuilder(who());
        String r = ScopedValue.where(USER, "u" + a).where(DEPTH, 1).call(() -> {
            String outer = who() + DEPTH.get();
            String inner = ScopedValue.where(USER, "inner").call(() -> who() + DEPTH.get() + USER.orElse("x"));
            AtomicReference<String> other = new AtomicReference<>();
            Thread t = new Thread(() -> other.set(who()));
            t.start();
            t.join();
            return outer + " " + inner + " " + who() + " " + other.get();
        });
        sb.append(' ').append(r).append(' ').append(who()).append(' ').append(DEPTH.isBound()).append(' ').append(USER.orElse("else"));
        try {
            USER.get();
        } catch (java.util.NoSuchElementException e) {
            sb.append(" unbound");
        }
        try {
            ScopedValue.where(USER, "t").run(() -> { throw new IllegalStateException("out"); });
        } catch (IllegalStateException e) {
            sb.append(' ').append(e.getMessage()).append(' ').append(who());
        }
        ScopedValue.where(USER, null).run(() -> sb.append(' ').append(USER.isBound()).append(USER.get()));
        return sb.toString();
    }

    static int depthOf(int n) {
        return n == 0 ? DEPTH.get() : ScopedValue.where(DEPTH, DEPTH.get() + 1).call(() -> depthOf(n - 1));
    }

    /** Bindings nested deep. */
    public static int nested(int a) {
        return ScopedValue.where(DEPTH, 0).call(() -> depthOf(20 + (a & 7)));
    }

    /** The subject a call runs as. */
    public static String subject(int a) throws Exception {
        Subject s = new Subject();
        s.getPrincipals().add(new X500Principal("CN=user" + a));
        s.getPublicCredentials().add("public");
        String inside = Subject.callAs(s, () -> {
            Subject c = Subject.current();
            return c.getPrincipals().iterator().next().getName() + " " + (c == s) + " " + c.getPublicCredentials().size();
        });
        s.setReadOnly();
        String after;
        try {
            s.getPrincipals().add(new X500Principal("CN=other"));
            after = "added";
        } catch (IllegalStateException e) {
            after = "read-only";
        }
        return inside + " " + (Subject.current() == null) + " " + after + " " + s.isReadOnly() + " " + s.getPrincipals(X500Principal.class).size();
    }

    /** Key encapsulation: what the receiver takes out of the message is the sender's key. */
    public static String kem(int a) throws Exception {
        StringBuilder sb = new StringBuilder();
        for (String alg : new String[] {"ML-KEM-768", "X25519"}) {
            KeyPairGenerator g = KeyPairGenerator.getInstance(alg);
            KeyPair kp = g.generateKeyPair();
            KEM kem = KEM.getInstance(alg.startsWith("ML") ? "ML-KEM" : "DHKEM");
            KEM.Encapsulated enc = kem.newEncapsulator(kp.getPublic()).encapsulate();
            SecretKey theirs = kem.newDecapsulator(kp.getPrivate()).decapsulate(enc.encapsulation());
            sb.append(alg).append(' ').append(Arrays.equals(enc.key().getEncoded(), theirs.getEncoded())).append(' ')
                .append(enc.key().getEncoded().length).append(' ').append(enc.encapsulation().length).append(' ').append(enc.key().getAlgorithm()).append(' ');
        }
        return sb.toString().trim();
    }

    /** A signature of the module-lattice kind: made, checked, and not that of another message. */
    public static String mldsa(int a) throws Exception {
        KeyPair kp = KeyPairGenerator.getInstance("ML-DSA-44").generateKeyPair();
        byte[] msg = ("message " + a).getBytes();
        Signature s = Signature.getInstance("ML-DSA");
        s.initSign(kp.getPrivate());
        s.update(msg);
        byte[] sig = s.sign();
        Signature v = Signature.getInstance("ML-DSA");
        v.initVerify(kp.getPublic());
        v.update(msg);
        boolean ok = v.verify(sig);
        v.initVerify(kp.getPublic());
        v.update("another".getBytes());
        boolean other = v.verify(sig);
        KeyFactory f = KeyFactory.getInstance("ML-DSA");
        boolean same = Arrays.equals(f.generatePublic(new java.security.spec.X509EncodedKeySpec(kp.getPublic().getEncoded())).getEncoded(), kp.getPublic().getEncoded());
        return ok + " " + other + " " + sig.length + " " + kp.getPublic().getEncoded().length + " " + kp.getPublic().getAlgorithm() + " " + same;
    }

    static class Step extends jdk.jfr.Event {
        @jdk.jfr.Label("Number")
        int number;
        String text;
    }

    /** An event of the flight recorder, in a JVM that records nothing: nothing happens. */
    public static String event(int a) {
        Step e = new Step();
        e.number = a;
        e.text = "t";
        e.begin();
        e.end();
        boolean should = e.shouldCommit();
        e.commit();
        return should + " " + e.isEnabled() + " " + jdk.jfr.FlightRecorder.isInitialized() + " " + e.number;
    }

    /** java.lang.IO: lines to standard output. */
    public static String simpleIo(int a) {
        IO.println("line " + a);
        IO.print("no end");
        IO.println();
        IO.println(a);
        return "printed";
    }
}
