package feat;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.stream.Collectors;
import java.util.stream.IntStream;
import java.util.stream.Stream;

/** java.util.stream and Optional. */
public final class Streams {
    private Streams() {}

    static List<Integer> nums(int a) { List<Integer> xs = new ArrayList<>(); for (int i = 0; i < Math.floorMod(a, 9) + 2; i++) xs.add((i * a) % 11); return xs; }
    public static int rangeSum(int a) { return IntStream.range(0, Math.floorMod(a, 50)).sum(); }
    public static int rangeMapFilter(int a) { return IntStream.rangeClosed(1, Math.floorMod(a, 30)).map(x -> x * x).filter(x -> x % 3 != 0).sum(); }
    public static String mapFilterCollect(int a) { return nums(a).stream().map(x -> x * 2).filter(x -> x > 4).collect(Collectors.toList()).toString(); }
    public static String toList(int a) { return nums(a).stream().map(x -> x + 1).toList().toString(); }
    public static String joining(int a) { return nums(a).stream().map(String::valueOf).collect(Collectors.joining(",", "[", "]")); }
    public static String sortedDistinct(int a) { return nums(a).stream().sorted().distinct().limit(4).skip(1).map(Object::toString).collect(Collectors.joining("-")); }
    public static int reduce(int a) { return nums(a).stream().reduce(0, Integer::sum) + nums(a).stream().reduce(Integer::max).orElse(-1); }
    public static String matching(int a) { List<Integer> xs = nums(a); return "" + xs.stream().anyMatch(x -> x > 5) + xs.stream().allMatch(x -> x >= 0) + xs.stream().noneMatch(x -> x == 3) + xs.stream().count() + xs.stream().findFirst().get(); }
    public static String grouping(int a) { Map<Integer, List<Integer>> g = nums(a).stream().collect(Collectors.groupingBy(x -> x % 3)); return g.toString(); }
    public static String counting(int a) { Map<Boolean, Long> g = nums(a).stream().collect(Collectors.partitioningBy(x -> x % 2 == 0, Collectors.counting())); return g.toString(); }
    public static String flatMap(int a) { return Stream.of(nums(a), nums(a + 1)).flatMap(List::stream).map(x -> x % 4).collect(Collectors.toList()).toString(); }
    public static String iterate(int a) { return Stream.iterate(a, x -> x / 2).limit(6).map(String::valueOf).collect(Collectors.joining(" ")) + IntStream.iterate(1, x -> x < 50, x -> x * 3).boxed().collect(Collectors.toList()); }
    public static double stats(int a) { return nums(a).stream().mapToInt(Integer::intValue).average().orElse(0) + IntStream.of(a, 3, 5).max().getAsInt() + nums(a).stream().mapToInt(x -> x).summaryStatistics().getMin(); }
    public static String arrays(int[] xs) { return Arrays.stream(xs).map(x -> x % 10).boxed().sorted().map(String::valueOf).collect(Collectors.joining(",")) + IntStream.of(xs).mapToObj(Integer::toString).collect(Collectors.toList()).size(); }
    public static String optional(int a, String s) { Optional<String> o = a % 2 == 0 ? Optional.of(s) : Optional.empty(); return o.map(String::length).orElse(-1) + "|" + o.isPresent() + "|" + o.filter(x -> x.length() > 2).orElseGet(() -> "short") + "|" + o + "|" + Optional.ofNullable(a % 3 == 0 ? null : a).or(() -> Optional.of(0)).get(); }
    public static String peekForEach(int a) { StringBuilder sb = new StringBuilder(); nums(a).stream().peek(x -> sb.append('p')).forEach(x -> sb.append(x)); nums(a).forEach(sb::append); return sb.toString(); }
    public static String toMap(int a) { Map<Integer, String> m = nums(a).stream().distinct().collect(Collectors.toMap(x -> x, x -> "v" + x)); return m.toString(); }
    public static String strings(String s) { return s.chars().filter(Character::isLetter).mapToObj(c -> String.valueOf((char) c)).collect(Collectors.joining()) + Stream.of(s.split("")).filter(x -> !x.isEmpty()).count(); }
    public static int toArray(int a) { Integer[] arr = nums(a).stream().toArray(Integer[]::new); int[] prim = nums(a).stream().mapToInt(x -> x).toArray(); return arr.length + prim.length + (prim.length > 0 ? prim[0] : 0); }
    public static String takeWhile(int a) { return nums(a).stream().takeWhile(x -> x < 6).collect(Collectors.toList()) + "" + nums(a).stream().dropWhile(x -> x < 6).collect(Collectors.toList()); }
    public static int parallel(int a) { return IntStream.range(0, Math.floorMod(a, 100)).parallel().map(x -> x * 2).sum(); }
}
