package feat;

import java.math.BigInteger;
import java.security.KeyFactory;
import java.security.MessageDigest;
import java.security.PrivateKey;
import java.security.PublicKey;
import java.security.SecureRandom;
import java.security.Signature;
import java.security.spec.EdECPrivateKeySpec;
import java.security.spec.NamedParameterSpec;
import java.security.spec.RSAPrivateKeySpec;
import java.security.spec.RSAPublicKeySpec;
import java.util.HexFormat;
import javax.crypto.Cipher;
import javax.crypto.Mac;
import javax.crypto.SecretKeyFactory;
import javax.crypto.spec.GCMParameterSpec;
import javax.crypto.spec.IvParameterSpec;
import javax.crypto.spec.PBEKeySpec;
import javax.crypto.spec.SecretKeySpec;

/** The JDK's cryptography, run as it is: digests, MACs, ciphers, key derivation, signatures. */
public class Crypto_ {
    static byte[] data(int k, int n) {
        byte[] b = new byte[n];
        for (int i = 0; i < n; i++) b[i] = (byte) (i * 31 + k * 7 + (i >> 3));
        return b;
    }

    static String hex(byte[] b) { return HexFormat.of().formatHex(b); }

    /** Message digests. */
    public static String digest(int k) throws Exception {
        String[] algs = {"SHA-256", "MD5", "SHA-1", "SHA-512", "SHA3-256", "SHA-384", "SHA-512/256", "SHA3-512", "MD2", "SHA-224"};
        String alg = algs[Math.floorMod(k, algs.length)];
        MessageDigest md = MessageDigest.getInstance(alg);
        md.update(data(k, Math.floorMod(k, 300)));
        md.update((byte) k);
        byte[] first = md.digest();
        return alg + " " + md.getDigestLength() + " " + hex(first) + " " + hex(md.digest("abc".getBytes())).substring(0, 16);
    }

    /** Message authentication codes. */
    public static String mac(int k) throws Exception {
        String[] algs = {"HmacSHA256", "HmacSHA1", "HmacSHA512", "HmacMD5", "HmacSHA3-256"};
        String alg = algs[Math.floorMod(k, algs.length)];
        Mac m = Mac.getInstance(alg);
        m.init(new SecretKeySpec(data(k, 20), alg));
        return alg + " " + hex(m.doFinal(data(k + 1, Math.floorMod(k, 200))));
    }

    /** AES in several modes, there and back. */
    public static String aes(int k) throws Exception {
        String[] modes = {"AES/GCM/NoPadding", "AES/CBC/PKCS5Padding", "AES/CTR/NoPadding", "AES/ECB/PKCS5Padding"};
        String mode = modes[Math.floorMod(k, modes.length)];
        SecretKeySpec key = new SecretKeySpec(data(k, (k & 4) == 0 ? 16 : 32), "AES");
        byte[] plain = data(k + 3, Math.floorMod(k, 70));
        Cipher c = Cipher.getInstance(mode);
        Cipher d = Cipher.getInstance(mode);
        if (mode.contains("GCM")) {
            c.init(Cipher.ENCRYPT_MODE, key, new GCMParameterSpec(128, data(k, 12)));
            c.updateAAD(data(k, 5));
            d.init(Cipher.DECRYPT_MODE, key, new GCMParameterSpec(128, data(k, 12)));
            d.updateAAD(data(k, 5));
        } else if (mode.contains("ECB")) {
            c.init(Cipher.ENCRYPT_MODE, key);
            d.init(Cipher.DECRYPT_MODE, key);
        } else {
            c.init(Cipher.ENCRYPT_MODE, key, new IvParameterSpec(data(k, 16)));
            d.init(Cipher.DECRYPT_MODE, key, new IvParameterSpec(data(k, 16)));
        }
        byte[] enc = c.doFinal(plain);
        byte[] back = d.doFinal(enc);
        return mode + " " + hex(enc) + " " + java.util.Arrays.equals(plain, back);
    }

    /** A message that was changed is not accepted. */
    public static String tampered(int k) throws Exception {
        SecretKeySpec key = new SecretKeySpec(data(k, 16), "AES");
        Cipher c = Cipher.getInstance("AES/GCM/NoPadding");
        c.init(Cipher.ENCRYPT_MODE, key, new GCMParameterSpec(128, data(k, 12)));
        byte[] enc = c.doFinal(data(k, 20));
        enc[Math.floorMod(k, enc.length)] ^= 1;
        Cipher d = Cipher.getInstance("AES/GCM/NoPadding");
        d.init(Cipher.DECRYPT_MODE, key, new GCMParameterSpec(128, data(k, 12)));
        try {
            return hex(d.doFinal(enc));
        } catch (javax.crypto.AEADBadTagException e) {
            return e.getClass().getSimpleName() + ": " + e.getMessage();
        }
    }

    /** ChaCha20-Poly1305. */
    public static String chacha(int k) throws Exception {
        SecretKeySpec key = new SecretKeySpec(data(k, 32), "ChaCha20");
        Cipher c = Cipher.getInstance("ChaCha20-Poly1305");
        c.init(Cipher.ENCRYPT_MODE, key, new IvParameterSpec(data(k, 12)));
        return hex(c.doFinal(data(k + 1, Math.floorMod(k, 50))));
    }

    /** A key from a password. */
    public static String pbkdf2(int k) throws Exception {
        SecretKeyFactory f = SecretKeyFactory.getInstance((k & 1) == 0 ? "PBKDF2WithHmacSHA256" : "PBKDF2WithHmacSHA1");
        byte[] key = f.generateSecret(new PBEKeySpec(("password" + k).toCharArray(), data(k, 8), 3 + (k & 3), 256)).getEncoded();
        return hex(key);
    }

    static final BigInteger N = new BigInteger(
        "a8b3b284af8eb50b387034a860f146c4919f318763cd6c5598c8ae4811a1e0abc4c7e0b082d693a5e7fced675cf4668512772c0cbc64a742c6c630f533c8cc72" +
        "f62ae833c40bf25842e984bb78bdbf97c0107d55bdb662f5c4e0fab9845cb5148ef7392dd3aaff93ae1e6b667bb3d4247616d4f5ba10d4cfd226de88d39f16fb", 16);
    static final BigInteger E = BigInteger.valueOf(65537);
    static final BigInteger D = new BigInteger(
        "53339cfdb79fc8466a655c7316aca85c55fd8f6dd898fdaf119517ef4f52e8fd8e258df93fee180fa0e4ab29693cd83b152a553d4ac4d1812b8b9fa5af0e7f55" +
        "fe7304df41570926f3311f15c4d65a732c483116ee3d3d2d0af3549ad9bf7cbfb78ad884f84d5beb04724dc7369b31def37d0cf539e9cfcdd3de653729ead5d1", 16);

    /** RSA signatures with a key given by its numbers (a 1024-bit key that is only this test's:
     *  PKCS #1 v1.5 signatures are a function of key and message). */
    public static String rsa(int k) throws Exception {
        KeyFactory kf = KeyFactory.getInstance("RSA");
        PrivateKey priv = kf.generatePrivate(new RSAPrivateKeySpec(N, D));
        PublicKey pub = kf.generatePublic(new RSAPublicKeySpec(N, E));
        String alg = (k & 1) == 0 ? "SHA256withRSA" : "SHA1withRSA";
        Signature s = Signature.getInstance(alg);
        s.initSign(priv);
        s.update(data(k, 40));
        byte[] sig = s.sign();
        Signature v = Signature.getInstance(alg);
        v.initVerify(pub);
        v.update(data(k, 40));
        boolean ok = v.verify(sig);
        v.initVerify(pub);
        v.update(data(k + 1, 40));
        return alg + " " + hex(sig).substring(0, 40) + " " + ok + " " + v.verify(sig);
    }

    /** Ed25519 with a key given by its bytes: the signature is a function of key and message. */
    public static String ed25519(int k) throws Exception {
        KeyFactory kf = KeyFactory.getInstance("Ed25519");
        PrivateKey priv = kf.generatePrivate(new EdECPrivateKeySpec(NamedParameterSpec.ED25519, data(k, 32)));
        Signature s = Signature.getInstance("Ed25519");
        s.initSign(priv);
        s.update(data(k, 10));
        return hex(s.sign());
    }

    /** A generator of random numbers that is a function of its seed, and the system's (the
     *  environment's). */
    public static String random(int k) throws Exception {
        SecureRandom r = SecureRandom.getInstance("SHA1PRNG");
        r.setSeed(k);
        byte[] b = new byte[12];
        r.nextBytes(b);
        byte[] sys = new byte[16];
        new SecureRandom().nextBytes(sys);
        return hex(b) + " " + r.nextInt() + " " + sys.length;
    }
}
