#!/usr/bin/env python3
"""Deterministic gate for the specification layer.

Every expected behaviour that a theorem formalises must be derived from cited evidence.
This script checks, without any judgement:

  1. each evidence entry quotes text that really is at the cited place
     (subject sources/tests at the pinned commit, or the JDK's own sources in lib/src.zip);
  2. each claim cites at least one existing evidence entry and names theorems that exist
     in the compiled Lean environment (list produced by `lake exe audit`);
  3. each theorem in the `Specs` namespace is accounted for by a claim or by a unit-test
     assertion (no specification without a citation);
  4. each counterexample of a refuted claim reproduces on the real JVM.

Usage: scripts/check_evidence.py <registry.json> <tests.json> <audit-theorems.txt> [<tests.json of another subject>...]
Exit status 1 if anything fails.
"""
import json
import os
import re
import subprocess
import sys
import zipfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def norm(text):
    """Whitespace- and comment-marker-insensitive form of source text."""
    lines = []
    for line in text.split("\n"):
        line = line.strip()
        line = re.sub(r"^(/\*\*?|\*/|\*|//)\s?", "", line)
        lines.append(line.strip())
    return re.sub(r"\s+", " ", " ".join(lines)).strip()


def lock():
    d = {}
    for line in open(os.path.join(ROOT, "scripts", "subject.lock")):
        if "=" in line and not line.startswith("#"):
            k, v = line.strip().split("=", 1)
            d[k] = v
    return d


def java_home():
    out = subprocess.run(["java", "-XshowSettings:properties", "-version"], capture_output=True, text=True).stderr
    m = re.search(r"java\.home = (.+)", out)
    return m.group(1).strip()


def read_source(ev, subject_dir, src_zip):
    if ev.get("source", "subject") == "jdk":
        with zipfile.ZipFile(src_zip) as z:
            return z.read(ev["file"]).decode("utf-8")
    return open(os.path.join(subject_dir, ev["file"]), encoding="utf-8").read()


def main():
    registry_path, tests_path, theorems_path = sys.argv[1:4]
    # (the test assertions of other subjects: what they cite is cited, as by another registry's claims)
    others_tests = sys.argv[4:]
    reg = json.load(open(registry_path))
    # claims added by the spec-deriving agent live next to the main registry and face the same checks
    extra = os.path.join(os.path.dirname(registry_path), "registry.agent.json")
    if os.path.exists(extra):
        more = json.load(open(extra))
        reg["evidence"] += more.get("evidence", [])
        reg["claims"] += more.get("claims", [])
    tests = json.load(open(tests_path))["assertions"] if os.path.exists(tests_path) else []
    theorems = set(l.strip() for l in open(theorems_path) if l.strip())
    lk = lock()
    errors = []
    if "sources" in reg:
        # another subject: its sources as fetched with their SHA-256 (scripts/convert_lang3.sh)
        subject_dir = os.path.join(ROOT, reg["sources"])
    else:
        subject_dir = os.path.join(ROOT, "subjects", lk["SUBJECT_NAME"])
        head = subprocess.run(["git", "-C", subject_dir, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
        if head != lk["SUBJECT_COMMIT"]:
            errors.append(f"subject checkout is at {head}, lock file says {lk['SUBJECT_COMMIT']}")
    src_zip = os.path.join(java_home(), "lib", "src.zip")

    # 1. evidence quotes
    evidence = {}
    for ev in reg["evidence"]:
        if ev["id"] in evidence:
            errors.append(f"duplicate evidence id {ev['id']}")
        evidence[ev["id"]] = ev
        try:
            text = read_source(ev, subject_dir, src_zip)
        except (OSError, KeyError) as e:
            errors.append(f"evidence {ev['id']}: cannot read {ev['file']}: {e}")
            continue
        lines = text.split("\n")
        a, b = ev["lines"]
        if ev.get("source", "subject") == "jdk":
            window = text          # JDK line numbers differ between builds: match anywhere in the file
        else:
            window = "\n".join(lines[a - 1:b])
        if norm(ev["quote"]) not in norm(window):
            errors.append(f"evidence {ev['id']}: quote not found at {ev['file']}:{a}-{b}")
    for t in tests:
        if t["status"] != "established":
            continue
        try:
            lines = open(os.path.join(subject_dir, t["file"]), encoding="utf-8").read().split("\n")
            if lines[t["line"] - 1].strip() != t["quote"]:
                errors.append(f"test assertion {t['file']}:{t['line']}: source line differs from the recorded quote")
        except OSError as e:
            errors.append(f"test assertion {t['file']}: {e}")
        if t["theorem"] not in theorems:
            errors.append(f"test assertion {t['file']}:{t['line']}: theorem {t['theorem']} is not in the Lean environment")

    # 2. claims
    cited = set(t["theorem"] for t in tests if t["theorem"])
    requests = []
    for c in reg["claims"]:
        if not c.get("evidence"):
            errors.append(f"claim {c['id']}: cites no evidence")
        for e in c.get("evidence", []):
            if e not in evidence:
                errors.append(f"claim {c['id']}: unknown evidence id {e}")
        if not c.get("theorems"):
            errors.append(f"claim {c['id']}: names no theorem")
        for th in c.get("theorems", []) + c.get("lemmas", []):
            cited.add(th)
            if th not in theorems:
                errors.append(f"claim {c['id']}: theorem {th} is not in the Lean environment")
        if c["verdict"] not in ("verified", "verified-on-domain", "refuted", "characterised"):
            errors.append(f"claim {c['id']}: unknown verdict {c['verdict']}")
        if c["verdict"] == "refuted" and not c.get("counterexamples"):
            errors.append(f"claim {c['id']}: refuted without a counterexample")
        for cx in c.get("counterexamples", []):
            requests.append((c["id"], c["method"], cx))

    # 3. no uncited specification (a theorem may be cited by the registry of another subject)
    specs = os.path.dirname(os.path.dirname(os.path.abspath(registry_path)))
    for d in sorted(os.listdir(specs)):
        other = os.path.join(specs, d, "registry.json")
        if os.path.exists(other) and os.path.abspath(other) != os.path.abspath(registry_path):
            for c in json.load(open(other))["claims"]:
                cited.update(c.get("theorems", []) + c.get("lemmas", []))
    for other in others_tests:
        cited.update(t["theorem"] for t in json.load(open(other))["assertions"] if t["theorem"])
    for th in sorted(theorems):
        if th.startswith("Specs.") and th not in cited:
            errors.append(f"theorem {th} is not cited by any claim or test assertion")

    # 4. counterexamples on the real JVM
    if requests:
        req = os.path.join(ROOT, "out", "specs", "requests.tsv")
        os.makedirs(os.path.dirname(req), exist_ok=True)
        with open(req, "w") as f:
            for _, method, cx in requests:
                f.write(method + "\t" + ";".join(cx["args"]) + "\n")
        deps = [os.path.join(ROOT, "subjects", "deps", os.path.basename(lk[k])) for k in ("DEP_1", "DEP_2")]
        r = subprocess.run(["java", "-XX:-OmitStackTraceInFastThrow", "-XX:+UnlockExperimentalVMOptions", "-XX:-VMContinuations", "--sun-misc-unsafe-memory-access=allow", "-cp", os.path.join(ROOT, "out", "tools"),
                            "jvm2lean.Main", "invoke", os.path.join(ROOT, "out", "subject-classes"), req] + deps,
                           capture_output=True, text=True)
        got = r.stdout.strip().split("\n") if r.stdout.strip() else []
        if len(got) != len(requests):
            errors.append(f"JVM reproduction produced {len(got)} lines for {len(requests)} requests: {r.stderr[:300]}")
        else:
            for (cid, _, cx), g in zip(requests, got):
                if g != cx["jvm"]:
                    errors.append(f"claim {cid}: counterexample {cx['args']} gives `{g}` on the JVM, registry says `{cx['jvm']}`")

    verdicts = {}
    for c in reg["claims"]:
        verdicts[c["verdict"]] = verdicts.get(c["verdict"], 0) + 1
    report = {"evidence": len(evidence), "claims": len(reg["claims"]), "verdicts": verdicts,
              "testAssertionsEstablished": sum(1 for t in tests if t["status"] == "established"),
              "testAssertionsNotEvaluated": sum(1 for t in tests if t["status"] == "not-evaluated"),
              "counterexamplesReproduced": len(requests), "specTheorems": sum(1 for t in theorems if t.startswith("Specs.")),
              "errors": errors}
    os.makedirs(os.path.join(ROOT, "out", "specs"), exist_ok=True)
    name = "evidence_report.json" if "sources" not in reg else "evidence_report_" + os.path.basename(os.path.dirname(os.path.abspath(registry_path))) + ".json"
    json.dump(report, open(os.path.join(ROOT, "out", "specs", name), "w"), indent=1)
    print(json.dumps({k: v for k, v in report.items() if k != "errors"}))
    for e in errors:
        print("ERROR " + e, file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
