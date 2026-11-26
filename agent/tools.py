"""Local tools the spec-deriving agent may call.  Every tool validates its input and is confined
to this repository: the agent can read the pinned subject and the generated Lean, write Lean
only under Specs/<subject>/Agent/, and run the fixed gates.  It cannot run arbitrary commands."""
import json
import os
import re
import subprocess
import zipfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MAX = 20000   # characters returned to the model per call


def _lock():
    d = {}
    for line in open(os.path.join(ROOT, "scripts", "subject.lock")):
        if "=" in line and not line.startswith("#"):
            k, v = line.strip().split("=", 1)
            d[k] = v
    return d


LOCK = _lock()
SUBJECT = os.path.join(ROOT, "subjects", LOCK["SUBJECT_NAME"])
AGENT_DIR = os.path.join(ROOT, "Specs", "TheAlgorithms", "Agent")
AGENT_REGISTRY = os.path.join(ROOT, "Specs", "TheAlgorithms", "registry.agent.json")
ENV = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ.get("PATH", ""),
           LEAN_NUM_THREADS="2")


def _manifest():
    with open(os.path.join(ROOT, "out", "gen", "manifest.json"), encoding="utf-8") as f:
        return {m["key"]: m for m in json.load(f)["methods"]}


def _clip(s):
    return s if len(s) <= MAX else s[:MAX] + f"\n... [{len(s) - MAX} more characters not shown]"


def _run(cmd, timeout=900, stdin=None):
    r = subprocess.run(cmd, cwd=ROOT, env=ENV, capture_output=True, text=True, timeout=timeout, input=stdin)
    return r.returncode, (r.stdout + r.stderr)


def list_methods(pattern=""):
    """Converted methods whose key matches the regular expression."""
    rx = re.compile(pattern or ".")
    rows = []
    for k, m in sorted(_manifest().items()):
        if "id" not in m or m["origin"] != "subject" or not rx.search(k):
            continue
        rows.append(f"{k}\tstatus={m['status']}\tlift={m.get('lift')}\tclosed_form={m.get('closed')}\t"
                    f"lean={m['lean']}\tunsupported={m.get('unsupported', [])[:3]}")
    return _clip("\n".join(rows) or "no converted method matches")


def read_source(path, start=1, end=200):
    """Numbered lines of a subject file (src/...), or of a JDK source file (jdk:java.base/...)."""
    if path.startswith("jdk:"):
        home = re.search(r"java\.home = (.+)", subprocess.run(
            ["java", "-XshowSettings:properties", "-version"], capture_output=True, text=True).stderr).group(1).strip()
        with zipfile.ZipFile(os.path.join(home, "lib", "src.zip")) as z:
            text = z.read(path[4:]).decode("utf-8")
    else:
        full = os.path.realpath(os.path.join(SUBJECT, path))
        if not full.startswith(os.path.realpath(SUBJECT) + os.sep):
            return "error: path is outside the subject"
        text = open(full, encoding="utf-8").read()
    lines = text.split("\n")
    start, end = max(1, int(start)), min(len(lines), int(end))
    return _clip("\n".join(f"{i}: {lines[i - 1]}" for i in range(start, end + 1)))


def search_source(pattern, under="src"):
    """Lines of subject files under `under` that match the regular expression."""
    rx = re.compile(pattern)
    base = os.path.realpath(os.path.join(SUBJECT, under))
    if not base.startswith(os.path.realpath(SUBJECT)):
        return "error: path is outside the subject"
    hits = []
    for dp, _, fs in sorted(os.walk(base)):
        for fn in sorted(fs):
            if not fn.endswith(".java"):
                continue
            p = os.path.join(dp, fn)
            for i, line in enumerate(open(p, encoding="utf-8", errors="replace"), 1):
                if rx.search(line):
                    hits.append(f"{os.path.relpath(p, SUBJECT)}:{i}: {line.rstrip()}")
                    if len(hits) >= 200:
                        return _clip("\n".join(hits) + "\n... [more hits not shown]")
    return _clip("\n".join(hits) or "no match")


def show_lean(method="", what="lifted"):
    """Generated Lean for a method: `lifted`, `closed` or `facts`; or `speclib` / `example`."""
    if what == "speclib":
        return _clip(open(os.path.join(ROOT, "Specs", "Lib.lean"), encoding="utf-8").read())
    if what == "example":
        return _clip(open(os.path.join(ROOT, "Specs", "TheAlgorithms", "SumOfOddNumbers.lean"), encoding="utf-8").read()
                     + "\n\n" + open(os.path.join(ROOT, "Specs", "TheAlgorithms", "GCD.lean"), encoding="utf-8").read())
    m = _manifest().get(method)
    if not m or "lean" not in m:
        return "error: unknown or unconverted method"
    cls, ns = m["module"], m["lean"].split(".")[-1]
    if what == "facts":
        files = [os.path.join(ROOT, "Gen", "Facts.lean")]
        begin, stop = f"namespace {cls}.{ns}\n", f"end {cls}.{ns}\n"
    else:
        d = "Lift" if what == "lifted" else "Closed"
        files = sorted(os.path.join(ROOT, "Gen", d, f) for f in os.listdir(os.path.join(ROOT, "Gen", d))
                       if f == cls + ".lean" or re.fullmatch(re.escape(cls) + r"_L\d+\.lean", f))
        begin, stop = f"namespace {ns}\n", f"end {ns}\n"
    for f in files:
        text = open(f, encoding="utf-8").read()
        i = text.find("\n" + begin)
        if i >= 0:
            j = text.find("\n" + stop, i)
            body = text[i + 1:j + len(stop) + 1]
            if what == "lifted":      # the block lemmas and code table are noise for a spec author
                body = "\n".join(l for l in body.split("\n") if not l.startswith("theorem code_"))
                body = re.sub(r"theorem sim_b\d+.*?\n\n", "", body, flags=re.S)
            return _clip(f"-- {os.path.relpath(f, ROOT)}\n" + body)
    return f"error: no {what} form for this method ({m.get('closedWhy') or m.get('lift')})"


_ARG = re.compile(r"(int|long) -?\d+|null|iarr (bool|byte|char|short|int) \d+( -?\d+)*|larr \d+( -?\d+)*")


def _check_call(method, args):
    m = _manifest().get(method)
    if not m or "id" not in m:
        return None, "error: unknown or unconverted method"
    for a in args:
        if not _ARG.fullmatch(a):
            return None, f"error: malformed argument {a!r} (use e.g. 'int 5', 'long -1', 'null', 'iarr int 2 9 6')"
    return m, None


def run_jvm(method, args):
    """Outcome of the real JVM (fully modelled methods only)."""
    m, err = _check_call(method, args)
    if err:
        return err
    if m["status"] != "MODELED":
        return "error: only fully modelled methods are executed on the JVM (this one is " + m["status"] + ")"
    req = os.path.join(ROOT, "out", "specs", "agent_request.tsv")
    os.makedirs(os.path.dirname(req), exist_ok=True)
    open(req, "w").write(method + "\t" + ";".join(args) + "\n")
    deps = [os.path.join(ROOT, "subjects", "deps", os.path.basename(LOCK[k])) for k in ("DEP_1", "DEP_2")]
    _, out = _run(["java", "-XX:-OmitStackTraceInFastThrow", "-cp", os.path.join(ROOT, "out", "tools"),
                   "jvm2lean.Main", "invoke", os.path.join(ROOT, "out", "subject-classes"), req] + deps, timeout=120)
    return _clip(out.strip())


def run_model(method, args):
    """Outcome of the Lean model (compiled interpreter) and the number of instructions executed."""
    m, err = _check_call(method, args)
    if err:
        return err
    cases = os.path.join(ROOT, "out", "specs", "agent.cases")
    os.makedirs(os.path.dirname(cases), exist_ok=True)
    open(cases, "w").write(f"case q {m['id']} 2000000\n" + "".join(a + "\n" for a in args))
    ir = os.path.join(ROOT, "out", "gen", "program.ir")
    exe = os.path.join(ROOT, ".lake", "build", "bin", "jvmrun")
    _, out = _run([exe, ir, cases], timeout=120)
    _, steps = _run([exe, "--steps", ir, cases], timeout=120)
    return _clip(out.strip() + "\nsteps: " + steps.strip().split(" ")[-1])


def write_spec(name, source):
    """Write Specs/TheAlgorithms/Agent/<name>.lean and elaborate it; returns Lean's messages."""
    if not re.fullmatch(r"[A-Z][A-Za-z0-9]*", name):
        return "error: name must be an identifier such as MyClass"
    os.makedirs(AGENT_DIR, exist_ok=True)
    path = os.path.join(AGENT_DIR, name + ".lean")
    open(path, "w", encoding="utf-8").write(source)
    rc, out = _run(["python3", os.path.join(ROOT, "scripts", "forbid.py"), path])
    if rc != 0:
        return _clip("rejected by the forbidden-construct scan:\n" + out)
    rc, out = _run(["lake", "env", "lean", path], timeout=1800)
    return _clip(out.strip() or "no errors")


def propose_claim(evidence, claim):
    """Add evidence entries and one claim to the agent's registry (validated by `submit`)."""
    reg = {"evidence": [], "claims": []}
    if os.path.exists(AGENT_REGISTRY):
        reg = json.load(open(AGENT_REGISTRY, encoding="utf-8"))
    for e in evidence:
        if not {"id", "kind", "file", "lines", "quote"} <= set(e):
            return "error: an evidence entry needs id, kind, file, lines, quote"
        reg["evidence"] = [x for x in reg["evidence"] if x["id"] != e["id"]] + [e]
    if not {"id", "method", "evidence", "statement", "verdict", "theorems"} <= set(claim):
        return "error: a claim needs id, method, evidence, statement, verdict, theorems"
    reg["claims"] = [x for x in reg["claims"] if x["id"] != claim["id"]] + [claim]
    json.dump(reg, open(AGENT_REGISTRY, "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    return "recorded"


def submit():
    """Run the gates: forbidden constructs, all proofs, axiom audit, citations, counterexamples."""
    steps = [
        ("forbidden constructs", ["python3", "scripts/forbid.py"]),
        ("proofs", ["bash", "scripts/lake.sh", "build", "Specs", "audit"]),
        ("axiom audit", ["bash", "scripts/audit.sh"]),
        ("evidence", ["python3", "scripts/check_evidence.py", "Specs/TheAlgorithms/registry.json",
                      "out/specs/tests.json", "out/audit/theorems.txt"]),
    ]
    for name, cmd in steps:
        rc, out = _run(cmd, timeout=3600)
        if rc != 0:
            return _clip(f"GATE FAILED at '{name}':\n" + "\n".join(l for l in out.split("\n") if not l.startswith("✔"))[-6000:])
    return "ALL GATES PASSED"


TOOLS = {f.__name__: f for f in (list_methods, read_source, search_source, show_lean, run_jvm, run_model,
                                 write_spec, propose_claim, submit)}

_STR = {"type": "string"}
SCHEMAS = [
    {"name": "list_methods", "description": "List converted methods (key, status, whether lifted, Lean name, unsupported features). `pattern` is a regular expression on the method key.",
     "input_schema": {"type": "object", "properties": {"pattern": _STR}, "required": []}},
    {"name": "read_source", "description": "Read numbered lines of a subject source or test file (path relative to the subject, e.g. src/main/java/...), or of a JDK source file with the prefix jdk: (e.g. jdk:java.base/java/lang/Math.java). Use this to find and quote evidence.",
     "input_schema": {"type": "object", "properties": {"path": _STR, "start": {"type": "integer"}, "end": {"type": "integer"}}, "required": ["path"]}},
    {"name": "search_source", "description": "Search the subject's Java files for a regular expression. `under` is a directory relative to the subject (default src).",
     "input_schema": {"type": "object", "properties": {"pattern": _STR, "under": _STR}, "required": ["pattern"]}},
    {"name": "show_lean", "description": "Show generated Lean for a method key. what = lifted (block states and step functions), closed (closed form fn), facts (theorems for Gen.Prog), speclib (helper lemmas), example (two existing specs).",
     "input_schema": {"type": "object", "properties": {"method": _STR, "what": {"type": "string", "enum": ["lifted", "closed", "facts", "speclib", "example"]}}, "required": ["what"]}},
    {"name": "run_jvm", "description": "Run a fully modelled method on the real JVM. Arguments are written like 'int 5', 'long -1', 'null', 'iarr int 2 9 6', 'larr 1 7'.",
     "input_schema": {"type": "object", "properties": {"method": _STR, "args": {"type": "array", "items": _STR}}, "required": ["method", "args"]}},
    {"name": "run_model", "description": "Run a converted method in the Lean model (compiled interpreter); also reports the number of instructions, which bounds what `decide +kernel` can replay (about 1500).",
     "input_schema": {"type": "object", "properties": {"method": _STR, "args": {"type": "array", "items": _STR}}, "required": ["method", "args"]}},
    {"name": "write_spec", "description": "Write a Lean file Specs/TheAlgorithms/Agent/<name>.lean and elaborate it. Returns Lean's errors, or 'no errors'.",
     "input_schema": {"type": "object", "properties": {"name": _STR, "source": _STR}, "required": ["name", "source"]}},
    {"name": "propose_claim", "description": "Register evidence entries {id, kind, file, lines:[a,b], quote, source?} and one claim {id, method, evidence:[ids], statement, verdict: verified|refuted, theorems:[names], lemmas?, finding?, counterexamples?:[{args, jvm}]}.",
     "input_schema": {"type": "object", "properties": {"evidence": {"type": "array", "items": {"type": "object"}}, "claim": {"type": "object"}}, "required": ["evidence", "claim"]}},
    {"name": "submit", "description": "Run all gates (forbidden constructs, proofs, axiom audit, citation check, JVM reproduction of counterexamples). Returns 'ALL GATES PASSED' or the first failure.",
     "input_schema": {"type": "object", "properties": {}, "required": []}},
]


def call(name, args):
    f = TOOLS.get(name)
    if f is None:
        return f"error: unknown tool {name}"
    try:
        return str(f(**(args or {})))
    except Exception as e:   # a tool error is information for the agent, not a crash of the run
        return f"error: {type(e).__name__}: {e}"
