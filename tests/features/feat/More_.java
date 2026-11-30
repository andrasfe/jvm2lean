package feat;

import java.io.ByteArrayOutputStream;
import java.io.StringReader;
import java.nio.ByteBuffer;
import java.nio.channels.AsynchronousFileChannel;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.Flow;
import java.util.concurrent.SubmissionPublisher;
import java.util.concurrent.TimeUnit;
import java.util.logging.Level;
import java.util.logging.LogRecord;
import java.util.logging.Logger;
import java.util.logging.MemoryHandler;
import java.util.logging.StreamHandler;

/** More of the JDK that is bytecode over what the model has: signatures of XML documents,
 *  reactive streams, a file read and written asynchronously, logging to a stream. */
public class More_ {
    /** An XML document signed with a secret key (HMAC), the signature checked, and checked
     *  again after the document was changed. */
    public static String xmlSignature(int a) throws Exception {
        javax.xml.parsers.DocumentBuilderFactory dbf = javax.xml.parsers.DocumentBuilderFactory.newInstance();
        dbf.setNamespaceAware(true);
        org.w3c.dom.Document doc = dbf.newDocumentBuilder().parse(new org.xml.sax.InputSource(new StringReader("<order id=\"" + a + "\"><item>tea</item><n>" + (a & 7) + "</n></order>")));
        javax.xml.crypto.dsig.XMLSignatureFactory f = javax.xml.crypto.dsig.XMLSignatureFactory.getInstance("DOM");
        javax.xml.crypto.dsig.Reference ref = f.newReference("", f.newDigestMethod(javax.xml.crypto.dsig.DigestMethod.SHA256, null),
            List.of(f.newTransform(javax.xml.crypto.dsig.Transform.ENVELOPED, (javax.xml.crypto.dsig.spec.TransformParameterSpec) null)), null, null);
        javax.xml.crypto.dsig.SignedInfo si = f.newSignedInfo(
            f.newCanonicalizationMethod(javax.xml.crypto.dsig.CanonicalizationMethod.INCLUSIVE, (javax.xml.crypto.dsig.spec.C14NMethodParameterSpec) null),
            f.newSignatureMethod("http://www.w3.org/2001/04/xmldsig-more#hmac-sha256", null), List.of(ref));
        javax.crypto.SecretKey key = new javax.crypto.spec.SecretKeySpec(("secret key number " + a).getBytes(StandardCharsets.UTF_8), "HmacSHA256");
        f.newXMLSignature(si, null).sign(new javax.xml.crypto.dsig.dom.DOMSignContext(key, doc.getDocumentElement()));
        org.w3c.dom.Node sig = doc.getElementsByTagNameNS(javax.xml.crypto.dsig.XMLSignature.XMLNS, "Signature").item(0);
        String value = doc.getElementsByTagNameNS(javax.xml.crypto.dsig.XMLSignature.XMLNS, "SignatureValue").item(0).getTextContent();
        boolean good = f.unmarshalXMLSignature(new javax.xml.crypto.dsig.dom.DOMValidateContext(key, sig)).validate(new javax.xml.crypto.dsig.dom.DOMValidateContext(key, sig));
        doc.getElementsByTagName("item").item(0).setTextContent("coffee");
        boolean changed = f.unmarshalXMLSignature(new javax.xml.crypto.dsig.dom.DOMValidateContext(key, sig)).validate(new javax.xml.crypto.dsig.dom.DOMValidateContext(key, sig));
        return good + " " + changed + " " + value.length() + " " + value.substring(0, 8) + " " + doc.getDocumentElement().getChildNodes().getLength();
    }

    /** A publisher and a subscriber that asks for the items one at a time. */
    public static String flow(int a) throws Exception {
        List<String> got = Collections.synchronizedList(new ArrayList<>());
        CountDownLatch done = new CountDownLatch(1);
        try (SubmissionPublisher<Integer> pub = new SubmissionPublisher<>(Runnable::run, 4)) {
            pub.subscribe(new Flow.Subscriber<>() {
                Flow.Subscription s;
                public void onSubscribe(Flow.Subscription s) { this.s = s; s.request(1); }
                public void onNext(Integer item) { got.add("n" + item); s.request(1); }
                public void onError(Throwable t) { got.add("error"); done.countDown(); }
                public void onComplete() { got.add("done"); done.countDown(); }
            });
            for (int i = 0; i < 4; i++) pub.submit(a + i);
        }
        done.await(5, TimeUnit.SECONDS);
        return got.toString();
    }

    /** A file written and read through a channel that answers later. */
    public static String asyncFile(int a) throws Exception {
        Path p = Files.createTempFile("jvm2lean", ".bin");
        try (AsynchronousFileChannel ch = AsynchronousFileChannel.open(p, StandardOpenOption.READ, StandardOpenOption.WRITE)) {
            int wrote = ch.write(ByteBuffer.wrap(("asynchronous " + a).getBytes(StandardCharsets.UTF_8)), 3).get(5, TimeUnit.SECONDS);
            ByteBuffer buf = ByteBuffer.allocate(64);
            int read = ch.read(buf, 0).get(5, TimeUnit.SECONDS);
            String[] handled = new String[1];
            CountDownLatch latch = new CountDownLatch(1);
            ch.read(ByteBuffer.allocate(8), 5, "att" + (a & 3), new java.nio.channels.CompletionHandler<Integer, String>() {
                public void completed(Integer n, String att) { handled[0] = n + att; latch.countDown(); }
                public void failed(Throwable t, String att) { handled[0] = "failed"; latch.countDown(); }
            });
            latch.await(5, TimeUnit.SECONDS);
            return wrote + " " + read + " " + buf.get(0) + " " + new String(buf.array(), 3, read - 3, StandardCharsets.UTF_8) + " " + handled[0] + " " + ch.size();
        } finally {
            Files.delete(p);
        }
    }

    /** Records through a handler that keeps them until one is severe enough, to a stream. */
    public static String logging(int a) {
        ByteArrayOutputStream out = new ByteArrayOutputStream();
        StreamHandler target = new StreamHandler(out, new java.util.logging.Formatter() {
            @Override public String format(LogRecord r) { return r.getLevel() + ":" + formatMessage(r) + ":" + r.getLoggerName() + ":" + r.getSequenceNumber() % 1 + ";"; }
        });
        target.setLevel(Level.ALL);
        MemoryHandler memory = new MemoryHandler(target, 2, Level.WARNING);
        Logger log = Logger.getLogger("feat.more." + (a & 3));
        log.setUseParentHandlers(false);
        log.setLevel(Level.FINE);
        log.addHandler(memory);
        try {
            log.fine("one");
            log.log(Level.INFO, "two {0} {1}", new Object[] {a, "x"});
            log.finest("never");
            log.info("three");
            log.warning("four");
            log.fine("five");
            target.flush();
            return out.toString(StandardCharsets.UTF_8) + " " + log.isLoggable(Level.FINER) + " " + log.getParent().getName().isEmpty() + " " + Level.parse("800").getName();
        } finally {
            log.removeHandler(memory);
        }
    }
}
