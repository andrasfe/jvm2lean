package feat;

import java.awt.Color;
import java.awt.Dimension;
import java.awt.Point;
import java.awt.Rectangle;
import java.awt.geom.AffineTransform;
import java.awt.geom.Area;
import java.awt.geom.Ellipse2D;
import java.awt.geom.Line2D;
import java.awt.geom.Path2D;
import java.awt.geom.PathIterator;
import java.awt.geom.Point2D;
import java.awt.geom.Rectangle2D;
import java.awt.image.BufferedImage;
import java.beans.PropertyChangeSupport;

/** java.desktop without a display: geometry, colours, images in memory, beans. */
public class Desktop_ {
    /** Points and rectangles. */
    public static String geometry(int a, int b) {
        Point p = new Point(a % 100, b % 100);
        Rectangle r = new Rectangle(a % 50, b % 50, 30 + Math.floorMod(a, 20), 40);
        Rectangle s = new Rectangle(10, 10, 60, 25);
        p.translate(3, -4);
        return p + " " + p.distance(0, 0) + " " + r.intersection(s) + " " + r.union(s) + " " + r.contains(p) + " " + r.intersects(s) + " " + new Dimension(r.width, r.height) + " " + r.getCenterX()
            + " " + Line2D.linesIntersect(0, 0, a % 10, b % 10, 0, 5, 5, 0) + " " + Point2D.distance(a % 7, b % 7, 3, 4) + " " + new Rectangle2D.Double(0.5, 0.5, 2, 3).createIntersection(new Rectangle2D.Double(1, 1, 5, 1));
    }

    /** Transformations of the plane and outlines. */
    public static String shapes(int k) {
        AffineTransform t = AffineTransform.getRotateInstance(Math.toRadians(90 * (k & 3)));
        t.translate(k % 10, 2);
        t.scale(2, 0.5);
        Point2D q = t.transform(new Point2D.Double(1, 1), null);
        Path2D.Double path = new Path2D.Double();
        path.moveTo(0, 0);
        path.lineTo(10, 0);
        path.quadTo(15, 5, 10, 10);
        path.curveTo(8, 12, 2, 12, 0, 10);
        path.closePath();
        int segments = 0;
        double[] c = new double[6];
        for (PathIterator it = path.getPathIterator(null, 0.5); !it.isDone(); it.next()) segments += 1 + it.currentSegment(c);
        Area area = new Area(new Rectangle2D.Double(0, 0, 10, 10));
        area.subtract(new Area(new Ellipse2D.Double(2, 2, 6, 6)));
        area.intersect(new Area(new Rectangle2D.Double(0, 0, 5 + (k & 3), 20)));
        return Math.round(q.getX() * 1000) + "," + Math.round(q.getY() * 1000) + " " + t.getType() + " " + Math.round(t.getDeterminant() * 1000) + " " + path.getBounds2D() + " " + path.contains(5, 5) + " " + segments
            + " " + area.getBounds() + " " + area.contains(1, 1) + " " + area.contains(5, 5) + " " + area.isRectangular() + " " + area.isSingular();
    }

    /** Colours. */
    public static String colors(int rgb) {
        Color c = new Color(rgb, true);
        float[] hsb = Color.RGBtoHSB(c.getRed(), c.getGreen(), c.getBlue(), null);
        return c + " " + c.getAlpha() + " " + Integer.toHexString(c.brighter().getRGB()) + " " + Integer.toHexString(c.darker().getRGB()) + " " + Integer.toHexString(Color.HSBtoRGB(hsb[0], hsb[1], hsb[2]))
            + " " + Color.decode("#" + String.format("%06x", rgb & 0xffffff)).equals(new Color(rgb)) + " " + Color.RED.getRGB() + " " + c.getTransparency();
    }

    /** An image in memory: pixels, sub-images, kinds of storage. */
    public static String image(int k) {
        int[] types = {BufferedImage.TYPE_INT_RGB, BufferedImage.TYPE_INT_ARGB, BufferedImage.TYPE_BYTE_GRAY, BufferedImage.TYPE_3BYTE_BGR, BufferedImage.TYPE_USHORT_565_RGB};
        BufferedImage img = new BufferedImage(8, 6, types[Math.floorMod(k, types.length)]);
        for (int y = 0; y < 6; y++) for (int x = 0; x < 8; x++) img.setRGB(x, y, 0xff000000 | (x * 30 + k) << 16 | (y * 40) << 8 | (x * y + k) & 0xff);
        BufferedImage sub = img.getSubimage(2, 1, 4, 3);
        long sum = 0;
        for (int y = 0; y < 3; y++) for (int x = 0; x < 4; x++) sum += sub.getRGB(x, y) & 0xffffff;
        return img.getType() + " " + img.getWidth() + "x" + img.getHeight() + " " + Integer.toHexString(img.getRGB(3, 2)) + " " + sum + " " + img.getColorModel().getPixelSize() + " " + img.getRaster().getNumBands()
            + " " + img.getRaster().getDataBuffer().getSize() + " " + img.getColorModel().hasAlpha();
    }

    /** Listeners of a bean's properties. */
    public static String beans(int k) {
        StringBuilder sb = new StringBuilder();
        PropertyChangeSupport s = new PropertyChangeSupport("source");
        s.addPropertyChangeListener(e -> sb.append(e.getPropertyName()).append(':').append(e.getOldValue()).append("->").append(e.getNewValue()).append(' '));
        s.addPropertyChangeListener("size", e -> sb.append("[size] "));
        s.firePropertyChange("size", k, k + 1);
        s.firePropertyChange("size", k, k);
        s.firePropertyChange("name", "a", "b" + k);
        s.fireIndexedPropertyChange("items", 2, false, true);
        return sb + "" + s.hasListeners("size") + " " + s.getPropertyChangeListeners().length;
    }
}
