package feat;

import java.awt.image.BufferedImage;
import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.util.Arrays;
import java.util.TreeSet;
import javax.imageio.ImageIO;
import javax.imageio.ImageReader;
import javax.imageio.stream.ImageInputStream;
import javax.sound.sampled.AudioFileFormat;
import javax.sound.sampled.AudioFormat;
import javax.sound.sampled.AudioInputStream;
import javax.sound.sampled.AudioSystem;

/** Pictures and sound as files, written to memory and read back: the formats the JDK's own
 *  code writes and reads. */
public class Media_ {
    static BufferedImage picture(int type, int a) {
        BufferedImage img = new BufferedImage(6, 4, type);
        for (int y = 0; y < 4; y++) {
            for (int x = 0; x < 6; x++) {
                img.setRGB(x, y, 0xFF000000 | (((x * 40 + a) & 0xFF) << 16) | ((y * 60) << 8) | ((x ^ y) * 30));
            }
        }
        return img;
    }

    static String roundTrip(String format, int type, int a) throws Exception {
        ImageIO.setUseCache(false);
        BufferedImage img = picture(type, a);
        ByteArrayOutputStream out = new ByteArrayOutputStream();
        boolean ok = ImageIO.write(img, format, out);
        if (!ok) return format + " no writer";
        BufferedImage back = ImageIO.read(new ByteArrayInputStream(out.toByteArray()));
        int same = 0;
        for (int y = 0; y < 4; y++) {
            for (int x = 0; x < 6; x++) {
                if (back.getRGB(x, y) == img.getRGB(x, y)) same++;
            }
        }
        return format + " " + back.getWidth() + "x" + back.getHeight() + " " + back.getType() + " " + same;
    }

    /** PNG, with and without transparency, and in grey. */
    public static String png(int a) throws Exception {
        return roundTrip("png", BufferedImage.TYPE_INT_ARGB, a) + " " + roundTrip("png", BufferedImage.TYPE_INT_RGB, a) + " "
            + roundTrip("png", BufferedImage.TYPE_BYTE_GRAY, a) + " " + roundTrip("png", BufferedImage.TYPE_3BYTE_BGR, a);
    }

    /** BMP, GIF, TIFF and the black-and-white format of old telephones. */
    public static String others(int a) throws Exception {
        return roundTrip("bmp", BufferedImage.TYPE_INT_RGB, a) + " " + roundTrip("gif", BufferedImage.TYPE_INT_RGB, a) + " "
            + roundTrip("tiff", BufferedImage.TYPE_INT_RGB, a) + " " + roundTrip("wbmp", BufferedImage.TYPE_BYTE_BINARY, a) + " "
            + roundTrip("bmp", BufferedImage.TYPE_INT_ARGB, a);
    }

    /** JPEG: the JDK's reader and writer are native code. */
    public static String jpeg(int a) throws Exception {
        return roundTrip("jpeg", BufferedImage.TYPE_INT_RGB, a);
    }

    /** What the JDK reads and writes; a reader looked at by itself. */
    public static String formats(int a) throws Exception {
        ImageIO.setUseCache(false);
        TreeSet<String> r = new TreeSet<>(), w = new TreeSet<>();
        for (String n : ImageIO.getReaderFormatNames()) r.add(n.toLowerCase());
        for (String n : ImageIO.getWriterFormatNames()) w.add(n.toLowerCase());
        ByteArrayOutputStream out = new ByteArrayOutputStream();
        ImageIO.write(picture(BufferedImage.TYPE_INT_RGB, a), "png", out);
        try (ImageInputStream in = ImageIO.createImageInputStream(new ByteArrayInputStream(out.toByteArray()))) {
            ImageReader reader = ImageIO.getImageReaders(in).next();
            reader.setInput(in);
            return r + " " + w + " " + reader.getFormatName() + " " + reader.getNumImages(true) + " " + reader.getWidth(0) + " "
                + reader.getImageMetadata(0).getNativeMetadataFormatName() + " " + ImageIO.read(new ByteArrayInputStream(new byte[] {1, 2, 3}));
        }
    }

    /** Sound: samples written as a WAVE file, an AU file, an AIFF file, and read back. */
    public static String wave(int a) throws Exception {
        AudioFormat f = new AudioFormat(8000f, 16, 1, true, false);
        byte[] pcm = new byte[320];
        for (int i = 0; i < pcm.length; i++) pcm[i] = (byte) (i * 7 + a);
        StringBuilder sb = new StringBuilder();
        for (AudioFileFormat.Type type : new AudioFileFormat.Type[] {AudioFileFormat.Type.WAVE, AudioFileFormat.Type.AU, AudioFileFormat.Type.AIFF}) {
            AudioInputStream in = new AudioInputStream(new ByteArrayInputStream(pcm), f, pcm.length / f.getFrameSize());
            ByteArrayOutputStream out = new ByteArrayOutputStream();
            int n = AudioSystem.write(in, type, out);
            byte[] file = out.toByteArray();
            AudioFileFormat ff = AudioSystem.getAudioFileFormat(new ByteArrayInputStream(file));
            AudioInputStream back = AudioSystem.getAudioInputStream(new ByteArrayInputStream(file));
            // (the samples as they were given: little-endian)
            AudioInputStream little = AudioSystem.getAudioInputStream(f, back);
            byte[] samples = little.readAllBytes();
            sb.append(type).append(' ').append(n).append(' ').append(file.length).append(' ').append(ff.getType()).append(' ').append(back.getFormat())
                .append(' ').append(back.getFrameLength()).append(' ').append(Arrays.equals(samples, pcm)).append(" | ");
        }
        return sb.toString();
    }

    /** The same sound in other encodings: eight bits, the logarithmic ones, two channels. */
    public static String converted(int a) throws Exception {
        AudioFormat f = new AudioFormat(8000f, 16, 1, true, false);
        byte[] pcm = new byte[64];
        for (int i = 0; i < pcm.length; i++) pcm[i] = (byte) (i * 11 + a);
        StringBuilder sb = new StringBuilder();
        for (AudioFormat.Encoding e : new AudioFormat.Encoding[] {AudioFormat.Encoding.ULAW, AudioFormat.Encoding.ALAW, AudioFormat.Encoding.PCM_UNSIGNED,
                AudioFormat.Encoding.PCM_FLOAT}) {
            AudioInputStream in = new AudioInputStream(new ByteArrayInputStream(pcm), f, pcm.length / 2);
            sb.append(e).append(' ').append(AudioSystem.isConversionSupported(e, f)).append(' ');
            if (AudioSystem.isConversionSupported(e, f)) {
                AudioInputStream c = AudioSystem.getAudioInputStream(e, in);
                byte[] bytes = c.readAllBytes();
                sb.append(c.getFormat()).append(' ').append(bytes.length).append(' ').append(Arrays.hashCode(bytes)).append(' ');
            }
        }
        AudioFormat stereo = new AudioFormat(8000f, 16, 2, true, true);
        sb.append(AudioSystem.isConversionSupported(stereo, f)).append(' ');
        AudioInputStream s = AudioSystem.getAudioInputStream(stereo, new AudioInputStream(new ByteArrayInputStream(pcm), f, pcm.length / 2));
        byte[] two = s.readAllBytes();
        return sb.append(two.length).append(' ').append(Arrays.hashCode(two)).append(' ').append(Arrays.toString(AudioSystem.getAudioFileTypes())).toString();
    }
}
