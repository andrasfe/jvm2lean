package feat;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.BitSet;
import java.util.Collections;
import java.util.ConcurrentModificationException;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import java.util.PriorityQueue;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;

/** The collections framework. */
public final class Collections_ {
    private Collections_() {}

    public static String arrayList(int a) { List<Integer> xs = new ArrayList<>(); for (int i = 0; i < Math.floorMod(a, 20); i++) xs.add(i * a); if (!xs.isEmpty()) { xs.remove(0); xs.add(0, 99); xs.set(xs.size() - 1, -1); xs.remove(Integer.valueOf(99)); } return xs + ":" + xs.size() + xs.contains(-1) + xs.indexOf(5) + xs.subList(0, Math.min(2, xs.size())); }
    public static String linkedList(int a) { LinkedList<String> l = new LinkedList<>(); l.add("a"); l.addFirst("b" + a); l.addLast("c"); l.add(1, "d"); l.removeFirst(); return l + l.getFirst() + l.peekLast() + l.size(); }
    public static String deque(int a) { Deque<Integer> d = new ArrayDeque<>(); for (int i = 0; i < Math.floorMod(a, 40); i++) { if (i % 3 == 0) d.push(i); else d.offerLast(i); } StringBuilder sb = new StringBuilder(); while (d.size() > 3) sb.append(d.pollFirst()).append(d.pollLast()); return sb + d.toString(); }
    public static String hashMapInts(int a) { Map<Integer, Integer> m = new HashMap<>(); for (int i = 0; i < Math.floorMod(a, 30); i++) m.merge(i * a % 7, 1, Integer::sum); m.put(null, 5); m.remove(3); return m + ":" + m.size() + m.getOrDefault(100, -1) + m.containsKey(0) + m.containsValue(2); }
    public static String hashMapStrings(String s, int a) { Map<String, Integer> m = new HashMap<>(); for (String w : (s + " a bb ccc a " + a).split(" ")) m.put(w, m.getOrDefault(w, 0) + 1); m.computeIfAbsent("new", k -> k.length()); m.computeIfPresent("a", (k, v) -> v * 10); StringBuilder sb = new StringBuilder(); for (Map.Entry<String, Integer> e : m.entrySet()) sb.append(e.getKey()).append('=').append(e.getValue()).append(' '); return sb.toString() + m.keySet().size() + m.values().size(); }
    public static String hashMapResize(int a) { Map<Integer, String> m = new HashMap<>(2); for (int i = 0; i < 100; i++) m.put(i * 37 + a, "v" + i); int h = 0; for (int k : m.keySet()) h = h * 31 + k; return h + ":" + m.size(); }
    public static String treeMap(int a) { TreeMap<String, Integer> m = new TreeMap<>(); for (int i = 0; i < 8; i++) m.put("k" + (i * a % 13), i); return m + m.firstKey() + m.lastEntry().getValue() + m.headMap("k5") + m.ceilingKey("k3") + m.descendingMap(); }
    public static String sets(int a) { Set<Integer> h = new HashSet<>(); Set<Integer> t = new TreeSet<>(); for (int i = 0; i < 12; i++) { h.add(i * a % 9); t.add(i * a % 9); } h.retainAll(t); return h.size() + ":" + t + h.contains(a % 9) + t.equals(h) + new TreeSet<>(t).descendingSet(); }
    public static String linkedHashMap(int a) { Map<Integer, String> m = new LinkedHashMap<>(); for (int i = 5; i > 0; i--) m.put(i * a, "v" + i); m.remove(3 * a); m.put(100, "x"); return m.toString(); }
    public static String lruCache(int a) { Map<Integer, Integer> m = new LinkedHashMap<>(4, 0.75f, true) { @Override protected boolean removeEldestEntry(Map.Entry<Integer, Integer> e) { return size() > 3; } }; for (int i = 0; i < 6; i++) { m.put(i, i * a); m.get(0); } return m.toString(); }
    public static String priorityQueue(int a) { PriorityQueue<Integer> q = new PriorityQueue<>(); PriorityQueue<int[]> r = new PriorityQueue<>((x, y) -> y[0] - x[0]); for (int i = 0; i < 9; i++) { q.add(i * a % 17); r.add(new int[] {i * a % 13, i}); } StringBuilder sb = new StringBuilder(); while (!q.isEmpty()) sb.append(q.poll()).append(' '); while (r.size() > 5) sb.append(r.poll()[0]).append(','); return sb.toString(); }
    public static String utilities(int a) { List<Integer> xs = new ArrayList<>(); for (int i = 0; i < 6; i++) xs.add(i * a % 10); Collections.sort(xs); String s = xs.toString(); Collections.reverse(xs); Collections.swap(xs, 0, 5); return s + xs + Collections.max(xs) + Collections.min(xs) + Collections.frequency(xs, 0) + Collections.nCopies(2, "z") + Collections.emptyList() + Collections.singletonList(a); }
    public static String unmodifiable(int a) { List<Integer> xs = Collections.unmodifiableList(new ArrayList<>(java.util.Arrays.asList(1, 2, a))); try { xs.add(4); return "added"; } catch (UnsupportedOperationException e) { return "UOE" + xs; } }
    public static String iteratorRemove(int a) { List<Integer> xs = new ArrayList<>(); for (int i = 0; i < 10; i++) xs.add(i + a); for (Iterator<Integer> it = xs.iterator(); it.hasNext();) if (it.next() % 2 == 0) it.remove(); return xs.toString(); }
    public static String concurrentModification(int a) { List<Integer> xs = new ArrayList<>(); for (int i = 0; i < 5; i++) xs.add(i); try { for (Integer x : xs) if (x == Math.floorMod(a, 5)) xs.remove(x); return "ok" + xs; } catch (ConcurrentModificationException e) { return "CME"; } }
    public static String listOf(int a) { List<Integer> xs = List.of(1, 2, a); return xs + ":" + xs.size() + xs.contains(a) + xs.get(2); }
    public static String listOfImmutable(int a) { try { List.of(a).add(1); return "added"; } catch (UnsupportedOperationException e) { return "UOE"; } }
    public static String mapOf(int a) { Map<String, Integer> m = Map.of("a", 1, "b", a); return m.get("b") + ":" + m.size() + m.containsKey("c"); }
    public static String mapOfOrder(int a) { return Map.of("a", 1, "b", a, "c", 3).toString(); }
    public static String setOf(int a) { Set<Integer> s = Set.of(1, 2, 3); return s.contains(Math.floorMod(a, 5)) + ":" + s.size(); }
    public static String copyOf(int a) { List<Integer> src = new ArrayList<>(); src.add(a); src.add(2); List<Integer> c = List.copyOf(src); src.add(3); return c + "" + src; }
    public static String removeIf(int a) { List<Integer> xs = new ArrayList<>(); for (int i = 0; i < 10; i++) xs.add(i * a % 7); xs.removeIf(x -> x % 2 == 1); xs.replaceAll(x -> x + 1); return xs.toString(); }
    public static String bitSet(int a) { BitSet b = new BitSet(); for (int i = 0; i < 70; i += Math.floorMod(a, 5) + 1) b.set(i); b.flip(3); return b.cardinality() + ":" + b.nextSetBit(10) + b.get(3) + b.length(); }
    public static String equalsHash(int a) { List<Integer> x = new ArrayList<>(), y = new LinkedList<>(); x.add(a); y.add(a); Map<String, Integer> m1 = new HashMap<>(), m2 = new TreeMap<>(); m1.put("k", a); m2.put("k", a); return "" + x.equals(y) + (x.hashCode() == y.hashCode()) + m1.equals(m2) + (m1.hashCode() == m2.hashCode()); }
    public static String objectKeys(int a) { Map<Object, Integer> m = new HashMap<>(); Object k = new Object(); m.put(k, a); m.put(new Object(), 2); return "" + m.get(k) + m.size(); }
    public static String shuffle(int a) { List<Integer> xs = new ArrayList<>(); for (int i = 0; i < 8; i++) xs.add(i); Collections.shuffle(xs, new java.util.Random(a)); return xs.toString(); }
    public static String reflectFields(int a) throws Exception { java.lang.reflect.Field f = java.util.Random.class.getDeclaredField("seed"); java.lang.reflect.Field[] fs = feat.Records.class.getDeclaredFields(); return f.getName() + "|" + f.getType().getName() + "|" + java.lang.reflect.Modifier.toString(f.getModifiers()) + "|" + fs.length + "|" + Enums.Planet.class.getDeclaredFields().length + "|" + Enums.Planet.class.getDeclaredField("mass").getType(); }
    public static String gaussian(int a) { java.util.Random r = new java.util.Random(a); int[] xs = r.ints(5, 0, 100).toArray(); return xs[0] + "," + xs[4] + "," + r.nextInt(5, 10) + "," + Double.doubleToLongBits(r.nextGaussian()); }
    public static int random(int a) { java.util.Random r = new java.util.Random(a); return r.nextInt(100) + r.nextInt() % 7 + (r.nextBoolean() ? 1 : 0) + (int) (r.nextDouble() * 10) + (int) r.nextLong(); }
}
