#!/usr/bin/env python3
"""Compare outcomes of the real JVM (expected) with those of the Lean model (actual).

Both files contain one line per case: `<case id> <outcome>` in the format of Run/Text.lean.
Exit status 1 on any disagreement.  Counts are printed as JSON on stdout.

Rules:
  * model `stuck`        -> FAIL  (ill-typed state: transcriber or model bug)
  * model `unsupported`  -> FAIL if --no-unsupported (methods that are fully modelled), else "unverified";
                            a reason listed in DATA_DEPENDENT is always "unverified": the method is
                            modelled, but this particular input makes it ask for something unspecified
  * model `outoffuel`    -> inconclusive
  * model `envdep ...`   -> "envdep": the outcome depends on something the JVM specification leaves
                            open (the clock, an identity hash code, the last bit of Math.sin, ...):
                            the model's two test environments gave different outcomes, so there is
                            no single outcome to compare with this JVM's
  * model reached the test interpreter's resource limit -> inconclusive
  * `threw C m`: classes must agree; messages must agree unless the model says `?`
    (exceptions raised by the JVM itself: the JVMS does not specify their message)
  * anything else must be identical, including the final contents of array arguments.
"""
import json
import sys


# Reasons for `unsupported` that depend on the input, not on the instruction set (substring match).
DATA_DEPENDENT = ["of a NaN (its bit pattern is not specified)",
                  "Math.pow of these arguments (the JDK specifies the result only to within 1 ulp)"]


def data_dependent(act):
    try:
        reason = bytes.fromhex(act.split(" ", 1)[1]).decode("utf-8")
    except (IndexError, ValueError):
        return False
    return any(d in reason for d in DATA_DEPENDENT)


def load(path):
    out = {}
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if not line:
                continue
            cid, _, rest = line.partition(" ")
            out[cid] = rest
    return out


def agree(exp, act):
    if exp == act:
        return True
    if exp.startswith("threw ") and act.startswith("threw "):
        e_head, _, e_arr = exp.partition(" | ")
        a_head, _, a_arr = act.partition(" | ")
        e = e_head.split(" ")
        a = a_head.split(" ")
        if len(e) != 3 or len(a) != 3 or e[1] != a[1] or e_arr != a_arr:
            return False
        return a[2] == "?" or a[2] == e[2]
    return False


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    strict = "--no-unsupported" in sys.argv
    exp = load(args[0])
    act = load(args[1])
    # envdepTypical: of the environment-dependent cases, those in which this JVM's outcome is the
    # one the model gives in its first (typical) test environment
    counts = {"cases": len(exp), "agree": 0, "inconclusive": 0, "unverified": 0, "envdep": 0, "envdepTypical": 0,
              "mismatch": 0, "missing": 0}
    resource = "unsupported " + "resource limit of the test interpreter".encode().hex()
    bad = []
    for cid, e in exp.items():
        a = act.get(cid)
        if a is None:
            counts["missing"] += 1
            bad.append((cid, e, "<no output>"))
        elif a == "outoffuel" or a == resource:
            counts["inconclusive"] += 1
        elif a.startswith("envdep "):
            counts["envdep"] += 1
            if agree(e, a[len("envdep "):]):
                counts["envdepTypical"] += 1
        elif a.startswith("unsupported") and (not strict or data_dependent(a)):
            counts["unverified"] += 1
        elif a.startswith("ret opaque") and not strict:
            # the model returned an object of which it knows only the identity: nothing to compare
            counts["unverified"] += 1
        elif agree(e, a):
            counts["agree"] += 1
        else:
            counts["mismatch"] += 1
            bad.append((cid, e, a))
    for cid, e, a in bad[:40]:
        print(f"MISMATCH {cid}\n  jvm : {e[:300]}\n  lean: {a[:300]}", file=sys.stderr)
    print(json.dumps(counts))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
