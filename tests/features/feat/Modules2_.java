package feat;

import java.awt.geom.AffineTransform;
import java.awt.geom.Area;
import java.awt.geom.Ellipse2D;
import java.awt.geom.Line2D;
import java.awt.geom.Path2D;
import java.awt.geom.PathIterator;
import java.awt.geom.Point2D;
import java.awt.geom.Rectangle2D;
import java.util.ArrayList;
import java.util.List;

/** More of the JDK's modules that are its own code throughout: plane geometry, names of
 *  directories and of security mechanisms, data flavours, channels a system may not have. */
public class Modules2_ {
    /** Shapes, transformations, and the area two shapes share. */
    public static String geometry(int a) {
        AffineTransform t = AffineTransform.getRotateInstance(Math.PI / 2, 1, 1);
        t.translate(a, 2);
        t.scale(2, 0.5);
        Point2D p = t.transform(new Point2D.Double(3, 4), null);
        Rectangle2D r = new Rectangle2D.Double(0, 0, 4, 3);
        Path2D path = new Path2D.Double();
        path.moveTo(0, 0);
        path.lineTo(4, 0);
        path.quadTo(5, 2, 4, 4);
        path.curveTo(3, 5, 1, 5, 0, 4);
        path.closePath();
        Area area = new Area(r);
        area.intersect(new Area(new Rectangle2D.Double(2, 1, 5, 5)));
        area.subtract(new Area(new Rectangle2D.Double(3, 1, 0.5, 0.5)));
        StringBuilder segments = new StringBuilder();
        double[] c = new double[6];
        for (PathIterator it = path.getPathIterator(null); !it.isDone(); it.next()) segments.append(it.currentSegment(c)).append(c[0] > 2 ? "+" : "-");
        int flat = 0;
        for (PathIterator it = new Ellipse2D.Double(0, 0, 2, 1).getPathIterator(null, 0.25); !it.isDone(); it.next()) flat++;
        AffineTransform inv;
        try {
            inv = t.createInverse();
        } catch (java.awt.geom.NoninvertibleTransformException e) {
            inv = null;
        }
        Point2D back = inv.transform(p, null);
        return Math.round(p.getX() * 1000) + " " + Math.round(p.getY() * 1000) + " " + r.intersects(3, 2, 5, 5) + " " + r.contains(4, 3) + " "
            + r.createUnion(new Rectangle2D.Double(-1, -1, 1, 1)) + " " + path.contains(2, 2) + " " + path.contains(4.6, 2) + " " + path.getBounds2D().getWidth()
            + " " + area.getBounds2D() + " " + area.isRectangular() + " " + area.contains(3.2, 1.2) + " " + segments + " " + flat + " "
            + Line2D.linesIntersect(0, 0, 2, 2, 0, 2, 2, 0) + " " + Line2D.ptSegDist(0, 0, 4, 0, 2, a) + " " + Math.round(back.getX() * 1000) + " " + t.getType()
            + " " + new Ellipse2D.Double(0, 0, 4, 2).contains(1, 1);
    }

    /** Names: of entries in a directory, of security mechanisms and their principals. */
    public static String names(int a) throws Exception {
        javax.naming.ldap.LdapName dn = new javax.naming.ldap.LdapName("CN=Steve Kille" + a + ",O=Isode Limited, C = GB");
        javax.naming.ldap.Rdn rdn = new javax.naming.ldap.Rdn("OU=Sales+CN=J. Smith\\, Jr");
        javax.naming.CompositeName cn = new javax.naming.CompositeName("a/b/c" + a);
        org.ietf.jgss.Oid krb = new org.ietf.jgss.Oid("1.2.840.113554.1.2.2");
        org.ietf.jgss.GSSManager gss = org.ietf.jgss.GSSManager.getInstance();
        List<String> mechs = new ArrayList<>();
        for (org.ietf.jgss.Oid o : gss.getMechs()) mechs.add(o.toString());
        java.util.Collections.sort(mechs);
        javax.security.auth.kerberos.KerberosPrincipal kp = new javax.security.auth.kerberos.KerberosPrincipal("user" + a + "@EXAMPLE.COM");
        return dn.size() + " " + dn.getRdn(dn.size() - 1) + " " + dn.getPrefix(1) + " " + dn.get(0) + " " + rdn.size() + " " + rdn.toAttributes().get("cn").get() + " "
            + javax.naming.ldap.Rdn.escapeValue("a,b+c") + " " + cn.size() + " " + cn.getSuffix(1) + " " + krb + " " + java.util.Arrays.toString(krb.getDER()) + " "
            + mechs + " " + org.ietf.jgss.GSSName.NT_HOSTBASED_SERVICE + " " + kp.getRealm() + " " + kp.getNameType() + " " + kp.getName();
    }

    /** The kinds of data a program can hand to another: their types and parameters. */
    public static String flavours(int a) throws Exception {
        java.awt.datatransfer.DataFlavor text = new java.awt.datatransfer.DataFlavor("text/plain; charset=utf-" + (a % 2 == 0 ? 8 : 16) + "; class=java.io.InputStream");
        java.awt.datatransfer.DataFlavor string = java.awt.datatransfer.DataFlavor.stringFlavor;
        java.awt.datatransfer.StringSelection sel = new java.awt.datatransfer.StringSelection("picked " + a);
        return text.getPrimaryType() + "/" + text.getSubType() + " " + text.getParameter("charset") + " " + text.getRepresentationClass().getName() + " "
            + text.isMimeTypeEqual("text/plain") + " " + string.getHumanPresentableName() + " " + string.isFlavorTextType() + " "
            + sel.getTransferData(string) + " " + sel.isDataFlavorSupported(java.awt.datatransfer.DataFlavor.imageFlavor) + " " + sel.getTransferDataFlavors().length
            + " " + text.equals(string) + " " + java.awt.datatransfer.DataFlavor.javaFileListFlavor.getMimeType();
    }
}
