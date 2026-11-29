package feat;

import java.beans.BeanInfo;
import java.beans.Introspector;
import java.beans.PropertyChangeSupport;
import java.beans.PropertyDescriptor;
import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.HexFormat;
import java.util.List;
import java.util.random.RandomGenerator;
import java.util.random.RandomGeneratorFactory;

/** Libraries of the JDK that are bytecode from end to end: beans, the models of Swing without
 *  a screen, row sets, the random generators by name, scripting without an engine, names. */
public class Libs_ {
    public static class Point {
        private int x;
        private String label = "p";
        private boolean on;
        private final PropertyChangeSupport changes = new PropertyChangeSupport(this);
        public Point() { }
        public int getX() { return x; }
        public void setX(int v) { int old = x; x = v; changes.firePropertyChange("x", old, v); }
        public String getLabel() { return label; }
        public void setLabel(String s) { label = s; }
        public boolean isOn() { return on; }
        public void setOn(boolean b) { on = b; }
        public int getReadOnly() { return 7; }
    }

    /** The properties of a bean, found by the names of its methods; listeners of a property. */
    public static String beans(int a) throws Exception {
        BeanInfo info = Introspector.getBeanInfo(Point.class, Object.class);
        StringBuilder sb = new StringBuilder();
        for (PropertyDescriptor p : info.getPropertyDescriptors()) {
            sb.append(p.getName()).append(':').append(p.getPropertyType().getSimpleName()).append(':')
                .append(p.getReadMethod() == null ? "-" : p.getReadMethod().getName()).append(':')
                .append(p.getWriteMethod() == null ? "-" : p.getWriteMethod().getName()).append(' ');
        }
        Point pt = new Point();
        List<String> heard = new ArrayList<>();
        pt.changes.addPropertyChangeListener("x", e -> heard.add(e.getPropertyName() + "=" + e.getOldValue() + ">" + e.getNewValue()));
        pt.setX(a);
        pt.setX(a);
        pt.setX(a + 1);
        info.getPropertyDescriptors()[0].getWriteMethod();
        return sb + heard.toString() + " " + info.getBeanDescriptor().getName() + " " + info.getMethodDescriptors().length;
    }

    /** A bean written as XML and read back. */
    public static String beanXml(int a) {
        Point pt = new Point();
        pt.setX(a);
        pt.setLabel("l<" + (a & 7) + ">");
        pt.setOn((a & 1) == 0);
        ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        try (java.beans.XMLEncoder enc = new java.beans.XMLEncoder(bytes)) {
            enc.writeObject(pt);
            enc.writeObject(new int[] {a, 2});
            enc.writeObject(List.of("x").toArray(new String[0]));
        }
        String xml = bytes.toString(StandardCharsets.UTF_8);
        try (java.beans.XMLDecoder dec = new java.beans.XMLDecoder(new ByteArrayInputStream(bytes.toByteArray()))) {
            Point back = (Point) dec.readObject();
            int[] ints = (int[]) dec.readObject();
            return back.getX() + " " + back.getLabel() + " " + back.isOn() + " " + ints[0] + " " + xml.contains("<void property=\"label\">") + " "
                + xml.lines().filter(l -> !l.contains("<java version")).count();
        }
    }

    /** The models behind Swing's components, which need no screen. */
    public static String swingModels(int a) throws Exception {
        javax.swing.DefaultListModel<String> list = new javax.swing.DefaultListModel<>();
        StringBuilder events = new StringBuilder();
        list.addListDataListener(new javax.swing.event.ListDataListener() {
            public void intervalAdded(javax.swing.event.ListDataEvent e) { events.append('+').append(e.getIndex0()); }
            public void intervalRemoved(javax.swing.event.ListDataEvent e) { events.append('-').append(e.getIndex0()); }
            public void contentsChanged(javax.swing.event.ListDataEvent e) { events.append('~').append(e.getIndex0()); }
        });
        list.addElement("a" + a);
        list.add(0, "b");
        list.set(1, "c");
        list.remove(0);
        javax.swing.table.DefaultTableModel table = new javax.swing.table.DefaultTableModel(new Object[] {"n", "sq"}, 0);
        for (int i = 0; i < 3; i++) table.addRow(new Object[] {i + a, (long) (i + a) * (i + a)});
        table.setValueAt("x", 1, 0);
        return list + " " + events + " " + table.getRowCount() + "x" + table.getColumnCount() + " " + table.getValueAt(1, 0) + table.getValueAt(2, 1);
    }

    /** A tree of nodes, a bounded range, edits that can be taken back. */
    public static String swingTrees(int a) {
        javax.swing.tree.DefaultMutableTreeNode root = new javax.swing.tree.DefaultMutableTreeNode("root");
        javax.swing.tree.DefaultMutableTreeNode kid = new javax.swing.tree.DefaultMutableTreeNode("kid" + (a & 3));
        root.add(kid);
        kid.add(new javax.swing.tree.DefaultMutableTreeNode("leaf"));
        root.add(new javax.swing.tree.DefaultMutableTreeNode(a));
        javax.swing.DefaultBoundedRangeModel range = new javax.swing.DefaultBoundedRangeModel(5, 2, 0, 10);
        range.setValue(a);
        javax.swing.undo.UndoManager undo = new javax.swing.undo.UndoManager();
        int[] state = {0};
        for (int i = 1; i <= 3; i++) {
            int was = state[0], now = a + i;
            state[0] = now;
            undo.addEdit(new javax.swing.undo.AbstractUndoableEdit() {
                @Override public void undo() { super.undo(); state[0] = was; }
                @Override public void redo() { super.redo(); state[0] = now; }
            });
        }
        undo.undo();
        undo.undo();
        undo.redo();
        return root.getDepth() + " " + root.getLeafCount() + " " + java.util.Collections.list(root.preorderEnumeration()) + " " + kid.getLevel() + " "
            + java.util.Arrays.toString(kid.getLastLeaf().getPath()) + " " + range.getValue() + " " + range.getExtent() + " " + state[0] + " " + undo.canUndo() + " " + undo.canRedo();
    }

    /** A row set kept in memory: rows inserted, changed, sorted out by a filter of the program's. */
    public static String rowSet(int a) throws Exception {
        javax.sql.rowset.CachedRowSet rs = javax.sql.rowset.RowSetProvider.newFactory().createCachedRowSet();
        javax.sql.rowset.RowSetMetaDataImpl md = new javax.sql.rowset.RowSetMetaDataImpl();
        md.setColumnCount(2);
        md.setColumnName(1, "id");
        md.setColumnType(1, java.sql.Types.INTEGER);
        md.setColumnName(2, "name");
        md.setColumnType(2, java.sql.Types.VARCHAR);
        rs.setMetaData(md);
        for (int i = 0; i < 3; i++) {
            rs.moveToInsertRow();
            rs.updateInt(1, a + i);
            rs.updateString(2, "n" + i);
            rs.insertRow();
            rs.moveToCurrentRow();
        }
        rs.beforeFirst();
        StringBuilder sb = new StringBuilder();
        while (rs.next()) sb.append(rs.getInt("id")).append('=').append(rs.getString(2)).append(';');
        return sb + " " + rs.size() + " " + rs.getMetaData().getColumnName(2) + " " + rs.isAfterLast() + " " + java.sql.Types.VARCHAR;
    }

    /** The random generators by the names of their algorithms: the same seed, the same numbers. */
    public static String generators(int a) {
        StringBuilder sb = new StringBuilder();
        for (String n : new String[] {"L64X128MixRandom", "Xoshiro256PlusPlus", "L32X64MixRandom", "Xoroshiro128PlusPlus", "L128X256MixRandom", "Random", "SplittableRandom"}) {
            RandomGenerator g = RandomGeneratorFactory.of(n).create(a);
            sb.append(n.charAt(0)).append(HexFormat.of().toHexDigits(g.nextLong())).append(':').append(g.nextInt(100)).append(':').append(g.nextDouble() < 1.0).append(' ');
        }
        RandomGeneratorFactory<RandomGenerator> f = RandomGeneratorFactory.of("L64X128MixRandom");
        return sb + f.group() + " " + f.stateBits() + " " + f.isSplittable() + " " + f.isJumpable() + " " + RandomGeneratorFactory.all().filter(x -> x.name().startsWith("L64")).count();
    }

    /** No scripting engine comes with the JDK; names of a directory are parsed without one. */
    public static String scriptsAndNames(int a) throws Exception {
        javax.script.ScriptEngineManager m = new javax.script.ScriptEngineManager();
        javax.naming.ldap.LdapName dn = new javax.naming.ldap.LdapName("CN=Steve " + a + ",OU=Eng\\, R&D,O=Example,C=US");
        javax.naming.CompositeName cn = new javax.naming.CompositeName("a/b" + (a & 3) + "/c");
        String noContext;
        try {
            new javax.naming.InitialContext().lookup("x");
            noContext = "found";
        } catch (javax.naming.NamingException e) {
            noContext = e.getClass().getSimpleName();
        }
        return (m.getEngineByName("javascript") == null) + " " + m.getEngineFactories().size() + " " + dn.size() + " " + dn.getRdn(dn.size() - 1) + " " + dn.getRdn(1).getValue()
            + " " + dn.getPrefix(2) + " " + cn.size() + " " + cn.get(1) + " " + cn.getSuffix(1) + " " + noContext;
    }
}
