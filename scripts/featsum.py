#!/usr/bin/env python3
"""Per-method result of a differential run: which methods agree with the JVM on every case,
which are unsupported (and why), which disagree.
   scripts/featsum.py <dir with subject.{summary.tsv,expected,actual}> [--all]"""
import collections, re, sys
d = sys.argv[1]
names = {}
for l in open(f"{d}/subject.summary.tsv"):
    f = l.rstrip("\n").split("\t")
    names[f[0]] = f[1]
exp = {l.split(' ', 1)[0]: l.rstrip('\n').split(' ', 1)[1] for l in open(f"{d}/subject.expected")}
act = {l.split(' ', 1)[0]: l.rstrip('\n').split(' ', 1)[1] for l in open(f"{d}/subject.actual") if ' ' in l}
per = collections.defaultdict(lambda: {"agree": 0, "uns": collections.Counter(), "bad": []})
for k, e in exp.items():
    mid = re.match(r"m(\d+)_", k).group(1)
    a = act.get(k, "<none>")
    p = per[mid]
    if a == e or (e.startswith("threw ") and a.startswith("threw ") and a.split(" ")[1] == e.split(" ")[1] and a.split(" ")[2] == "?"):
        p["agree"] += 1
    elif a.startswith("envdep "):
        p["uns"]["(environment-dependent: the two test environments give different outcomes)"] += 1
    elif a.startswith("unsupported "):
        try: r = bytes.fromhex(a.split(' ')[1]).decode()
        except Exception: r = a
        p["uns"][r] += 1
    else:
        p["bad"].append((k, e[:160], a[:160]))
ok = uns = bad = 0
reasons = collections.Counter()
rows = []
for mid, p in sorted(per.items(), key=lambda kv: names.get(kv[0], kv[0])):
    n = names.get(mid, mid)
    if "lambda$" in n or "$values" in n: continue
    if p["bad"]:
        bad += 1; rows.append(f"MISMATCH     {n}\n      {p['bad'][0]}")
    elif p["uns"]:
        uns += 1; r = p["uns"].most_common(1)[0][0]; reasons[r[:110]] += 1
        rows.append(f"unsupported  {n}  [{p['agree']} agree]  {r[:150]}")
    else:
        ok += 1
        if "--all" in sys.argv: rows.append(f"agree        {n}  [{p['agree']}]")
print("\n".join(rows))
print(f"\nmethods: {ok} agree on every case, {uns} unsupported on some case, {bad} MISMATCH")
print("reasons (methods):")
for r, c in reasons.most_common(40): print(f"  {c:3d}  {r}")
