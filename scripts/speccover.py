#!/usr/bin/env python3
"""How strong are the subject's specifications? (issue #15; tools/src/jvm2lean/SpecCover.java)

The mutation operators applied to the subject's bytecode, in the classes of the methods the
claims of Specs/TheAlgorithms/registry.json specify (but those in NOT_OF_OUTCOMES, which state no
outcome a check could compare).  A mutant that HotSpot tells from the
original on generated inputs but that passes every check of the specifications is behaviour
they do not pin: it is "admitted".  The checks, each a call whose outcome the original gives
and the specifications fix:
  * inputs of the domain of each claim that is proved (DOMAINS below: bounded samples of the
    domain its statement is about — on them the proved statement determines the outcome);
  * the counterexamples of refuted claims (theorems about those calls);
  * the calls of the established theorems derived from the subject's tests (out/specs).

scripts/spec_gaps.json lists the admitted mutants; the list may only get shorter: the gate fails
if a mutant is admitted that is not listed, or if a listed one is no longer admitted (take it
out: the specifications pin it now).

Usage: scripts/speccover.py [--write] [--classes DIR] [--specs DIR]
"""
import json
import os
import subprocess
import sys
# (JVM2LEAN_NICE: the niceness of the processes started here; 0 unless set)
NICE = os.environ.get("JVM2LEAN_NICE", "0")

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GAPS = os.path.join(ROOT, "scripts", "spec_gaps.json")

INT = ["int %d" % v for v in (-3, -2, -1, 0, 1, 2, 3, 7, 100, -100, 2147483647, -2147483648, 2147483646, -2147483647)]


def s(text):
    return "str " + (text.encode("utf-8").hex() or "-")


# bounded samples of the domains of the proved claims, by method
DOMAINS = {
    # MaxValue.max.returns_larger: for all a, b
    "com/thealgorithms/maths/MaxValue.max:(II)I": [[a, b] for a in INT for b in INT],
    # MinValue.min.returns_smaller: for all a, b
    "com/thealgorithms/maths/MinValue.min:(II)I": [[a, b] for a in INT for b in INT],
    # IsPowerTwo.is_power_of_two: for all n
    "com/thealgorithms/bitmanipulation/IsPowerTwo.isPowerTwo:(I)Z":
        [["int %d" % n] for n in list(range(-5, 70)) + [1023, 1024, 1 << 30, (1 << 30) + 1, 2147483647, -2147483648]],
    # GCD.gcd.returns_gcd: non-negative arguments
    "com/thealgorithms/maths/GCD.gcd:(II)I":
        [["int %d" % a, "int %d" % b] for a in (0, 1, 2, 3, 4, 6, 9, 12, 35, 100, 1 << 30, 2147483647)
         for b in (0, 1, 2, 5, 8, 12, 21, 100, 2147483647)],
    # HexToOct.hexToDecimal.value: strings whose upper-case form is of hexadecimal digits
    "com/thealgorithms/conversions/HexToOct.hexToDecimal:(Ljava/lang/String;)I":
        [[s(t)] for t in ("0", "7", "9", "A", "f", "10", "1a", "FF", "abc", "7FFF", "8000", "FFFF", "12345678", "7fffffff", "80000000", "FFFFFFFF", "123456789")],
    # NumberOfDigits.numberOfDigits.returns_digits, .numberOfDigitsRecursion.returns_digits: for all n
    "com/thealgorithms/maths/NumberOfDigits.numberOfDigits:(I)I":
        [["int %d" % n] for n in (0, 1, -1, 9, -9, 10, -10, 99, 100, -100, 12345, -12345, 999999999, 1000000000, -1000000000, 2147483647, -2147483648)],
    "com/thealgorithms/maths/NumberOfDigits.numberOfDigitsRecursion:(I)I":
        [["int %d" % n] for n in (0, 1, -1, 9, -9, 10, -10, 99, 100, -100, 12345, -12345, 999999999, 1000000000, -1000000000, 2147483647, -2147483648)],
    # NumberOfDigits.numberOfDigitsFaster.tests: the test's numbers and their negations
    "com/thealgorithms/maths/NumberOfDigits.numberOfDigitsFaster:(I)I": [["int %d" % n] for n in (100, -100, 0, 12, -12, 123, -123, 1234, -1234, 12345, -12345, 123456, -123456, 1234567, -1234567, 12345678, -12345678, 123456789, -123456789, 987654321, -987654321)],
    # NumberOfDigits.numberOfDigitsFast.zero
    "com/thealgorithms/maths/NumberOfDigits.numberOfDigitsFast:(I)I": [["int 0"]],
    # AbsoluteMax.empty_or_null_rejected: null and the empty array (and, of the refuted claim's
    # domain where it holds, arrays without Integer.MIN_VALUE: AbsoluteMax.holds_without_min_value)
    "com/thealgorithms/maths/AbsoluteMax.getMaxValue:([I)I":
        [["null"]] + [["iarr int %d%s" % (len(a), "".join(" %d" % x for x in a))] for a in
         ([], [1], [-5], [3, -7, 2], [-3, 3], [3, -3], [2147483647, -2147483647], [-2147483647, 2147483647], [0, 0, -1], [4, -4, 9, -9, 1])],
    # PalindromeNumber.isPalindrome: n >= 0 (returns_palindrome) and n < 0 (negative_rejected)
    "com/thealgorithms/maths/PalindromeNumber.isPalindrome:(I)Z":
        [["int %d" % n] for n in (0, 1, 7, 10, 11, 12, 22, 121, 123, 990, 1001, 2332, 12321, 12345, 123454321,
                                  1000000001, 1234554321, 2147447412, 2147483647, -1, -121, -2147483648)],
    # PowerOfFour.isPowerOfFour.correct: for all n
    "com/thealgorithms/maths/PowerOfFour.isPowerOfFour:(I)Z":
        [["int %d" % n] for n in [0, -1, -4, -2147483648, 2147483647, 3, 5, 6, 12, 15, 17, 63, 65] + [1 << k for k in range(31)] + [(1 << k) + 1 for k in range(2, 31, 2)]],
    # DigitalRoot.single.digit_sum, DigitalRoot.digitalRoot.root: n >= 0
    "com/thealgorithms/maths/DigitalRoot.single:(I)I": [["int %d" % n] for n in (0, 1, 5, 9, 10, 11, 18, 19, 45, 99, 100, 123, 999, 99999, 12345678, 999999999, 1000000000, 2147483647)],
    "com/thealgorithms/maths/DigitalRoot.digitalRoot:(I)I": [["int %d" % n] for n in (0, 1, 5, 9, 10, 11, 18, 19, 45, 99, 100, 123, 999, 99999, 12345678, 999999999, 1000000000, 2147483647)],
    # GCDRecursion.gcd.returns_gcd (non-negative arguments) and .negative_rejected
    "com/thealgorithms/maths/GCDRecursion.gcd:(II)I":
        [["int %d" % a, "int %d" % b] for a in (0, 1, 2, 3, 4, 6, 9, 12, 35, 100, 1 << 30, 2147483647, -1, -2147483648)
         for b in (0, 1, 2, 5, 8, 12, 21, 100, 2147483647, -7)],
    # LeonardoNumber: n >= 0 (the recursion only for small n: it takes about 2 * L(n) calls)
    "com/thealgorithms/maths/LeonardoNumber.leonardoNumber:(I)I": [["int %d" % n] for n in range(0, 25)],
    "com/thealgorithms/maths/LeonardoNumber.leonardoNumberIterative:(I)I":
        [["int %d" % n] for n in list(range(0, 25)) + [45, 46, 47, 60, 100, 1000]],
    # LucasSeries: n >= 1 (the recursion only for small n)
    "com/thealgorithms/maths/LucasSeries.lucasSeries:(I)I": [["int %d" % n] for n in range(1, 25)],
    "com/thealgorithms/maths/LucasSeries.lucasSeriesIteration:(I)I": [["int %d" % n] for n in list(range(1, 25)) + [46, 47, 48, 100, 1000]],
    # PronicNumber.isPronic.computes (n from 0 to Integer.MAX_VALUE - 1) and .isPronicNumber.tests
    "com/thealgorithms/maths/PronicNumber.isPronic:(I)Z":
        [["int %d" % n] for n in [0, 2, 6, 12, 20, 30, 42, 110, 272, 380, 420, 1260, 2550, 1, 4, 21, 36, 150, 2500] + [3, 5, 7, 56, 57, 9900, 9901, 196610, 327686, 196692, 2147441940]],
    "com/thealgorithms/maths/PronicNumber.isPronicNumber:(I)Z": [["int %d" % n] for n in [0, 2, 6, 12, 20, 30, 42, 110, 272, 380, 420, 1260, 2550, 1, 4, 21, 36, 150, 2500]],
    # FindMax.findMax.returns_max (non-empty int arrays) and .empty_rejected (the empty one)
    "com/thealgorithms/maths/FindMax.findMax:([I)I":
        [["iarr int %d%s" % (len(a), "".join(" %d" % x for x in a))] for a in
         ([], [1], [-5], [3, 1, 2], [1, 2, 3], [2, 3, 1], [5, 5, 5], [-1, 0], [0, -1], [2147483647, -2147483648],
          [-2147483648], [-2147483648, -2147483647], [-3, -7, -1], [9, 8, 7, 6], [1, 9, 2, 8, 3, 7], [4, 4, 9, 9, 1])],
    # AlternativeStringArrange.arrange.equal: LATIN1 strings of the same length, 1 to 7
    "com/thealgorithms/strings/AlternativeStringArrange.arrange:(Ljava/lang/String;Ljava/lang/String;)Ljava/lang/String;":
        [[s(a), s(b)] for a, b in (("a", "b"), ("ab", "cd"), ("abc", "xyz"), ("aaaa", "bbbb"), ("hello!!", "WORLD??"), ("été", "ßßß"), ("1234567", "7654321"))],
}


# claims that state no outcome of a call, so that no mutant of their class can fail a check of
# theirs (they bring no class in), and why
NOT_OF_OUTCOMES = {
    "CoordinateConverter.polarToCartesian.questions":
        "states which questions a call asks its environment (runT, GitHub #4), not what it returns: "
        "the result depends on the answers (Math.cos and Math.sin, within one ulp), which HotSpot's run cannot show",
}


def checks(registry, specs):
    reg = json.load(open(registry))
    out, classes = [], set()
    for c in reg["claims"]:
        m = c["method"]
        if not m.startswith("com/thealgorithms/") or c["id"] in NOT_OF_OUTCOMES:
            continue
        classes.add(m.split(".")[0])
        if c["verdict"] != "refuted":
            for args in DOMAINS.get(m, []):
                out.append((m, args))
        for cx in c.get("counterexamples", []):
            out.append((m, cx["args"]))
    # the theorems derived from the tests: the calls of the established ones (single-line arguments)
    tests = json.load(open(os.path.join(specs, "tests.json")))["assertions"]
    cases, cur = [], None
    for line in open(os.path.join(specs, "tests.full.cases"), encoding="utf-8"):
        line = line.strip()
        if line.startswith("case "):
            cur = []
            cases.append(cur)
        elif line and cur is not None:
            cur.append(line)
    for t, args in zip(tests, cases):
        simple = all(a.split()[0] in ("int", "long", "float", "double", "null", "str", "iarr", "larr") for a in args)
        if t["status"] == "established" and simple and t["method"].startswith("com/thealgorithms/"):
            out.append((t["method"], args))
    return out, sorted(classes)


def main():
    argv = sys.argv[1:]
    write = "--write" in argv
    classes_dir = os.path.join(ROOT, "out", "subject-classes")
    specs = os.path.join(ROOT, "out", "specs")
    if "--classes" in argv:
        classes_dir = argv[argv.index("--classes") + 1]
    if "--specs" in argv:
        specs = argv[argv.index("--specs") + 1]
    cs, classes = checks(os.path.join(ROOT, "Specs", "TheAlgorithms", "registry.json"), specs)
    out = os.path.join(ROOT, "out", "speccover")
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "checks.tsv"), "w", encoding="utf-8") as f:
        for c in classes:
            f.write("mutate " + c + "\n")
        for m, args in cs:
            f.write(m + "\t" + ";".join(args) + "\n")
    lock = dict(l.strip().split("=", 1) for l in open(os.path.join(ROOT, "scripts", "subject.lock")) if "=" in l and not l.startswith("#"))
    deps = [os.path.join(ROOT, "subjects", "deps", os.path.basename(lock[k])) for k in ("DEP_1", "DEP_2")]
    report = os.path.join(out, "report.json")
    r = subprocess.run(["nice", "-n", NICE, "java", "-Xmx4g", "-XX:ActiveProcessorCount=3", "--add-opens", "java.base/java.lang=ALL-UNNAMED",
                        "--add-opens", "java.base/jdk.internal.util=ALL-UNNAMED",
                        "-cp", os.path.join(ROOT, "out", "tools"), "jvm2lean.Main", "speccover", classes_dir,
                        os.path.join(out, "checks.tsv"), report] + deps, stdin=subprocess.DEVNULL)
    if r.returncode != 0:
        sys.exit("speccover: the run failed")
    rep = json.load(open(report))
    admitted = sorted(m["id"] for m in rep["mutants"] if m["status"] == "admitted")
    print(f"speccover: {len(cs)} checks; {rep['total']} mutants, "
          f"{sum(1 for m in rep['mutants'] if m['status'] == 'killed')} fail a check, "
          f"{sum(1 for m in rep['mutants'] if m['status'] == 'indistinguishable')} not told apart on the generated inputs, "
          f"{len(admitted)} admitted")
    if write:
        json.dump({"note": "Mutants of the subject's bytecode that HotSpot tells from the original but that satisfy every "
                           "check of the specifications (scripts/speccover.py): behaviour the specifications do not pin. "
                           "The list may only get shorter.", "admitted": admitted}, open(GAPS, "w"), indent=1)
        open(GAPS, "a").write("\n")
        return 0
    listed = set(json.load(open(GAPS))["admitted"]) if os.path.exists(GAPS) else set()
    new = [m for m in admitted if m not in listed]
    gone = sorted(listed - set(admitted))
    for m in new:
        print("speccover: admitted and not listed: " + m, file=sys.stderr)
    for m in gone:
        print("speccover: listed and no longer admitted (take it out of scripts/spec_gaps.json): " + m, file=sys.stderr)
    return 1 if new or gone else 0


if __name__ == "__main__":
    sys.exit(main())
