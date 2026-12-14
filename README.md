# jvm2lean

Turns the bytecode of a Java codebase into Lean 4, proves each converted method equivalent to
a model of the JVM, and then checks what the code's own documentation and tests claim about
it: a claim is either **proved**, or **refuted with a counterexample** that is checked by the
Lean kernel and reproduced on a real JVM.

The current run is on [TheAlgorithms/Java](https://github.com/TheAlgorithms/Java) at a pinned
commit. Numbers and findings are in [`REPORT.md`](REPORT.md); what has to be trusted is in
[`TRUST.md`](TRUST.md).

## How it works

```
 .class files ──Transcriber──▶ a JVM.Program (Gen/Code, Gen/Classes)   trusted, differential-tested
 + the JDK's       │            the subject, and every JDK method it can reach, as bytecode
   own classes     │
                   └─Lifter──▶ typed transition system + proof          untrusted, kernel-checked:
                               (Gen/Lift)   theorem `correct`             bytecode ⇔ lifted form

 Javadoc / tests ──agent──▶ Claim + proof or counterexample             gated by quotes + kernel + JVM
                            (Specs/, registry.json)
```

1. **Model** (`JVM/`): an executable semantics `JVM.run` of the JVM's instruction set —
   objects, fields, arrays, all invocation kinds with the JVMS rules for resolution and
   selection, static state and class initialisation (also when it fails), exceptions as
   objects with handlers, monitors, IEEE 754 arithmetic, the end of the JVM
   (`System.exit`) — over a heap. Integers are `BitVec 32/64`; floats are bit
   patterns with arithmetic written from scratch. What is outside the model is an explicit
   `unsupported`, never an approximation.
2. **The JDK is not modelled, it is executed.** `HashMap.put`, `StringBuilder.append`,
   `System.out.println`, `BigInteger.multiply`: the model runs the bytecode of `java.base`
   from the pinned JDK. Only native methods are written by hand, each from its specification.
   Before a program runs, the model replays the JVM's own start-up (`tools/.../Boot.java`):
   thread groups, the main thread, system properties and standard streams, the module
   system, the class loaders.
3. **The environment is a parameter.** The clock, identity hash codes, the last bits of
   `Math.sin`, the system properties, standard input, the file system: a program's run
   depends on them, the specifications do not fix them. The model takes them from
   `JVM.Env`, about which nothing is assumed, and theorems are stated for every `env`.
4. **Transcribe** (`tools/`): each JVM opcode maps to one constructor, or to `unsupported`
   with a reason. Linking (JVMS §5.4) is done here. `invokedynamic` call sites of javac's
   four bootstrap methods (string concatenation, lambdas, records, pattern `switch`) become
   calls to generated classes that do what the bootstrap method's specification says; a
   `VarHandle` access is linked the way the JVM links it, by the JDK's own linkage code.
5. **Lift**: per method, one constructor per basic block carrying the live locals as typed
   Lean variables (with the source's variable names), and a `step` function. Lean proves
   every block by symbolic execution of the real semantics (`jvm_sim`), and the generic
   theorem `JVM.lift_entry` turns that into: *the bytecode terminates with outcome `o` iff
   the lifted system does*. Both are about the method's bytecode in any program: the
   generated `calls_iff_of Q` needs only `JVM.HasGlue Q …` (the program has the bytecode as
   that method, and entering its class initialises nothing), so a proof that takes what the
   callees do as hypotheses (`Specs.GCD.gcd_correct_in`) holds in every program with the
   same bytecode — the next version of the subject, if the method did not change.
6. **Validate the model**: random verifiable bytecode, random Java programs compiled by
   javac, a suite of hand-written programs (one per language or library feature), and the
   subject's own methods run on HotSpot and in the compiled Lean model. Return values,
   exceptions and their messages, the contents of array arguments and the bytes written to
   standard output must be identical. Mutants of the model must be caught — or be on the
   published list of those the tests do not catch yet (`scripts/mutation_gaps.json`,
   numbers in `REPORT.md`), which may only get shorter.
7. **Specify**: every formal claim cites a quote (file, line) from Javadoc, tests or the JDK
   documentation. The subject's unit-test assertions become theorems mechanically
   (`scripts/tests2lean.py`: `assertEquals`, `assertTrue`/`assertFalse`, `assertThrows`,
   `assertNull`/`assertNotNull` and `assertSame` on a static call whose arguments are literals —
   numbers, arrays of numbers, string literals (interned, as the JVM makes them) or `null`).

## Example

`SumOfOddNumbers.sumOfFirstNOddNumbers` is documented as "@return sum of the first n odd
numbers" and implemented as `n * n`. From `Specs/TheAlgorithms/SumOfOddNumbers.lean`:

```lean
theorem holds_without_overflow (env : Env) (n : I32) (h : Heap) (hn : 0 ≤ n.toInt) (hb : n.toInt ≤ 46340) :
    ∃ r : I32, Calls (Prog env) cls sumOfFirstNOddNumbers.id [.int n] h (.returned (some (.int r)) h) ∧
      r.toInt = sumFirstOdd n.toInt.toNat

theorem counterexample (env : Env) :
    Calls (Prog env) cls sumOfFirstNOddNumbers.id [.int 46341#32] {}
      (.returned (some (.int (-2147479015#32))) {})

theorem claim_refuted : ¬ Claim
```

A negative argument throws, for every input and not only for the test's `-1`: the exception's
constructors (`IllegalArgumentException(String)` down to `Throwable(String)`, its
`fillInStackTrace()` and the model's native) are proved once, in `Specs/TheAlgorithms/Throws.lean`,
for every heap in which the classes are ready:

```lean
theorem negative_throws_all (env : Env) (n : I32) (h : Heap) (hn : n.toInt < 0)
    (hI : h.started java_lang_IllegalArgumentException.cls = true) (hT : Throws.ThrowableReady h) :
    ∃ e Y, Calls (Prog env) cls sumOfFirstNOddNumbers.id [.int n] h (.threw e Y) ∧
      Throws.ThrewNew h Y java_lang_IllegalArgumentException.cls e
        (.addr ((h.alloc (.obj 2232 ((Prog env).fieldsOf 2232))).intern "n must be non-negative.").1)
```

The lifted form the proofs are about reads like the source (`Gen/Lift/..._GCD.lean`; the
call is `Math.abs`, the `sys` leaf is the JVM raising `ArithmeticException`):

```lean
def step_b12 (P : Program) (num1 num2 : I32) (h : Heap) : AStep St :=
  AStep.call (Target.static 2251 9186) [(Value.int (num1 - num2))] h RetTy.int 1
    (fun r1' h2' => AStep.halt (Outcome.returned (some (Value.int r1')) h2'))
    (fun e3' h4' => AStep.halt (Outcome.threw e3' h4'))

def step_b17 (P : Program) (num1 num2 : I32) (l2 : Value) (h : Heap) : AStep St :=
  bif decide (num2 = 0#32) then
    AStep.sys SysExn.arithmetic divZeroMsg h 1 (fun e1' h2' => AStep.halt (Outcome.threw e1' h2'))
  else
    bif decide ((BitVec.srem num1 num2) = 0#32) then AStep.jump (St.b30 num1 num2 l2) h
    else AStep.jump (St.b21 num1 num2 l2) h
```

### What is not supported stays visible

A run that reaches something outside the model ends as `Outcome.unsupported "<what>"` and
claims nothing; a result that depends on the environment is reported as such. Today that is
mainly: Linux's own selector, epoll (stream and datagram sockets, with what is sent over
the loopback delivered inside the model — at a moment the environment chooses —, groups,
kqueue, the JDK's portable selector, asynchronous channels, and the JDK's HTTP and TLS
on top of them are there);
class files the model has not seen before a run (a class a program makes at run time —
with the class-file library, a compiler, an XSLT stylesheet — and defines through a
`Lookup` or a class loader of its own, or loads from a jar it wrote, is part of the
program once a run has reported it: `scripts/learn.py`); class files a JVM refuses for
another reason than that they are cut short, have bytes after their end or another name
(`VerifyError`, the other `ClassFormatError`s); calls of native code (`Linker`) other than
of the functions of the C library that the model has; what the
JDK's desktop library draws or shows; a collection the program did not ask for
(`System.gc()` collects, and finalizers then run: what it finds, is the environment's); the frames of the
program's caller beyond their names; the JVM's own threads in a list of all threads; a
directory that is open (`SecureDirectoryStream`) once the program has removed or renamed
it. Files, standard streams and
processes the program starts and connections to other machines are the environment's
(`JVM.Env`): a statement holds for whatever they contain or do. Programs with several threads, and programs that look at a stack trace, run on a
second machine (`JVM/Threads.lean`: one stack per thread, the environment schedules) that
is tested against the JVM like the first and proved to agree with it on one thread; the
theorems about the subject are about one thread.
`REPORT.md` lists what the test suites ran into.

## Running it

Requirements: Oracle JDK 25.0.2 for macOS on arm64 (the model is of that JDK: the generated
program has its classes, the model's native methods are those behind them, and the suites
compare the model with its runs — `scripts/subject.lock`), Python 3,
[elan](https://github.com/leanprover/elan) (Lean is installed from `lean-toolchain`), git.

```sh
scripts/ci.sh                  # the whole pipeline: a sample of the lifting proofs and of the mutants
LIFT=full scripts/ci.sh        # ... checking every lifting proof (hours)
MUTATION=full scripts/ci.sh    # ... with all mutants (many hours)
scripts/ci_portable.sh         # on any machine: what does not need that JDK
```

**What runs where.** The whole pipeline runs on a Mac before anything lands on `main`;
`REPORT.md` names the commit it ran on and what it found, and the workflow can run it on a
hosted Mac when asked (`workflow_dispatch`).  On every push and pull request, CI runs the
gates that do not depend on the JDK (`scripts/ci_portable.sh`, on Linux): the converter and
the harness compile; no `sorry`, `axiom` or `native_decide` in a written Lean source; the
model, the statements about it and the interpreter build, every proof checked by the
kernel; the kernel-level axiom audit of the model, with its self-test; and the list of
mutants that are not caught names mutants of the model as it is and has not grown.  The
generated code, the proofs about it and the differential suites are not checked there: a
JDK for Linux has other classes, so the program generated on such a machine is another.

`Gen/` (about 100 MB of Lean) is not in the repository: `scripts/convert.sh` regenerates it,
byte for byte, and `Gen.digest` records what it must be.

| step | command |
|---|---|
| fetch and compile the pinned subject (plain `javac`, no build plugins) | `scripts/fetch_subject.sh` |
| convert to Lean (`Gen/`) | `scripts/convert.sh` |
| check proofs | `scripts/lake.sh build Gen Specs` |
| model vs. JVM on random bytecode | `scripts/conformance.sh <seed> <classes> <inputs>` |
| model vs. JVM on random Java programs | `scripts/conformance_java.sh <seed> <packages> <cases>` |
| model vs. JVM on the feature suite | `scripts/features.sh` |
| model vs. JVM on the subject | `scripts/subjecttest.sh` |
| unit-test assertions → theorems | `scripts/tests2lean.py ...` (see `scripts/ci.sh`) |
| two versions of a class, through observer methods | `java -cp out/tools jvm2lean.Main compare <description>` (`tools/src/jvm2lean/Compare.java`; example: `tests/compare/*.cmp`, `scripts/compare_selftest.sh`) |
| citation and counterexample gate | `scripts/check_evidence.py ...` |
| how strong the specifications are: mutants of the subject's bytecode that HotSpot tells apart but every check of the specifications admits | `scripts/speccover.py` (`scripts/spec_gaps.json`, may only get shorter; `tools/src/jvm2lean/SpecCover.java`) |
| mutation testing: a sample, each mutant built | `scripts/mutate.py [--limit N]` |
| ... all mutants as switches in one interpreter (what no test catches) | `scripts/schemata.py build`, `cover`, `judge`, `gaps` |
| the harness's aliased arguments and sequences of calls find bugs seeded for them | `scripts/harness_selftest.sh` (`scripts/seeded_bugs.json`, `scripts/mutate.py --seeded`) |
| a client of a remote service, replayed from a recording in the model and on HotSpot | `scripts/replay_test.sh` (`--record` to record again; `tools/src/jvm2lean/Recording.java`) |

`scripts/lake.sh` runs Lean at low priority with `JVM2LEAN_THREADS` (default 2) threads.

The harness's cases: for each method, cases of single calls on arguments it generates
(primitives, strings, arrays, objects made by constructors); then cases whose arguments share
an object (`m<id>_a<k>`: the same object in two places, or one reachable from another,
`same <i>` in the case file) and cases of two calls on the same objects (`m<id>_s<k>`: the
method and another of its class, or the method again, `then` lines), whose outcome is the last
call's and the arguments as all the calls left them (`-Djvm2lean.extra=N` cases of each kind;
0: none). With `-Djvm2lean.recording=<file>` a run replays recorded exchanges with other
machines: the model's environments answer the host lookups and connections with them, and on
HotSpot the recorded hosts are the loopback address, where the harness serves the replies
(one exchange per endpoint; plain bytes, not TLS).

Other codebases, without proofs: `scripts/others.sh` runs the libraries pinned in
`scripts/other.lock` (Apache Commons Lang, Collections, Math, Codec and Text, Gson, Guava,
Joda-Time: jars of Maven Central) method by method on HotSpot and in the model, as the
subject's methods are; `REPORT.md` has the numbers. `scripts/othersubject.sh <jar> <name>`
does it for any jar.

A client and a stand-in for its service in one program, inside the model: start the
stand-in as an `HttpServer` (`jdk.httpserver`) on `InetAddress.getLoopbackAddress()`, port 0,
and point the client at `http://127.0.0.1:<its port>`; the connection is then made inside the
model, and both ends run as the JDK's own code. `tests/features/feat/Http_.java`
(`java.net.http.HttpClient`) and `HttpServer_.java` (raw sockets, `HttpURLConnection`) are such
pairs, run on HotSpot and in the model by the feature suite; the model gives HotSpot's
outcome in the typical environment. What to expect:
- *The machine with threads.* The server's dispatcher and the client's executor are threads,
  and a socket `read`, `accept` or `poll` waits only there: the pair runs on
  `JVM/Threads.lean`, the scheduler chosen by the environment, never on `JVM.run`.
- *Timing is the environment's.* How much of what one end sent has arrived when the other
  looks, and which thread runs when, are the environment's choices; an outcome that
  depends on them (a time-out, a partial read, the order of log lines of two threads) is
  reported as depending on the environment (`envdep`), not as the program's.
- *The selector.* The system's own provider on macOS and the BSDs (kqueue) and the JDK's
  portable one (`-Djava.nio.channels.spi.SelectorProvider=sun.nio.ch.PollSelectorProvider`)
  are modelled; Linux's epoll is not: there, run with the portable provider.
- *Length.* A request and its response are some 10^7 to 10^8 instructions, TLS 10^8 and more
  (`tests/features/long.txt` lists such classes; mutation samples leave them out).
- *Proofs.* About the machine with threads (kernel-checked, for every environment):
  what a run sends (`JVM/Trace.lean`: the native calls, with the bytes each write is to
  send; `JVM/TraceSend.lean`), reasoning over interleavings (`JVM/RelyGuarantee.lean`,
  `JVM/Counter.lean`), and two programs linked by a transport (`JVM/Link.lean`, #17): a client
  and a server, each with a connection to another machine, are proved for every input
  through the model's own `read0` and `write0` — with the environment's arrivals and counts —
  and the pair, under a transport that delivers, makes the client return the server's
  answer to its request (`pair_delivers`; `pair_mayCut` for connections that may end early).
  The two are small hand-written programs whose connections are already made. Generated
  programs too (`Specs/PipeIO.lean`): `tools/httpclient/demo/PipeClient.java` and
  `PipeServer.java`, compiled and lifted with GenHttp, run through the JDK's own
  `FileOutputStream`/`FileInputStream` on the standard descriptors (constructors,
  `FileDescriptor.attach`, `write(int)`, `read()`) to the model's natives; joined by two
  pipes, each in its own JVM, the client returns the server's answer (`pipe_pair`;
  `pipe_pair_cut` for pipes that close early). A statement such as "the JDK client's `get()`
  returns the server's greeting" goes through the JDK's socket and HTTP stacks, which no
  proof covers yet.

A second subject with proofs: a slice of Apache Commons Lang (`scripts/lang3.lock`; the
classes `StringUtils`, `Strings`, `CharSequenceUtils`) is converted by
`scripts/convert_lang3.sh` into its own Lean package, `GenLang3/` (`convert ... --package
GenLang3`), and `Specs/CommonsLang/` proves `StringUtils.startsWith` through it, with its own
registry of evidence (quotes from the release's sources). Its ids were seeded from
`Gen/ids.tsv`, so the JDK's classes and methods have the same ids in both programs and the heap
predicates of `Specs/JDKString.lean` apply to both. CI regenerates it (`GenLang3.digest`),
builds and audits it, and checks its evidence, as for the subject.

A third subject, for the JDK's HTTP client (#16): a small client of `java.net.http`
(`tools/httpclient`, `scripts/httpclient.lock`) converted by `scripts/convert_http.sh` into
`GenHttp/`, so that the client's HTTP/1.1 parser (`jdk.internal.net.http.Http1HeaderParser`),
which the first subject never reaches, is in a program and can be lifted. Its ids were seeded
from Gen's too, so the JDK specifications apply to it (`Specs/JDK*.lean`, through their
bundles). `Specs/HttpStatusLine.lean`, `HttpHeaderLine.lean`, `HttpHeaderField.lean`,
`HttpHeaderMap.lean`, `HttpHeaderAdd.lean` and `HttpHeadEnd.lean` prove, through the lifted
bytecode, how the parser reads a status line (`statusLine`, `responseCode`), a header line
up to its CR LF, files a header field `name: value` into its map (`indexOf`, `substring`,
`trim`, the `tchar` and value checks, `toLowerCase`, `String.hashCode`,
`HashMap.computeIfAbsent`, `ArrayList.add`), and ends a head without fields
(`HttpHeaders.of` of an empty map; `Specs/HttpHead.lean` chains the three steps from the
status line's LF). `Specs/HttpHeadersOf.lean` proves `HttpHeaders.of` of a map with one
field (`HashMap.forEach`, both lambdas, `List.copyOf`, `TreeMap.put` under
`CASE_INSENSITIVE_ORDER`, `Collections.unmodifiableMap`), and `Specs/HttpHeadOne.lean`
chains the parser's six steps over a head with one field (`head_oneField`) and proves `parse(input)` itself on a whole head with one field, from a new parser through its loop (`parse_oneField`).
`Specs/HttpTwo.lean` does the same for a head with two fields (`head_twoFields`,
`parse_twoFields`): the second field goes into the first's table, `HttpHeaders.of` walks the
two buckets in order (`forEach_two`), and the `TreeMap` gets a second entry under its root
(`TreeMap.put` through `addEntry` and `fixAfterInsertion`, with `compareToIgnoreCase` on names
that differ). `Specs/HttpRepeat.lean` covers a name given twice (`parse_sameName`): the second
line's value goes into the first's list (`computeIfAbsent` finds the name by `String.equals`),
and `HttpHeaders.of` makes one entry with a `List12` of both values. `Specs/HttpCaps.lean`
covers a name with capitals (`parse_oneFieldC`): `toLowerCase` makes a new string
(`toLowerCase_caps`, through `Locale.getLanguage` and the interned `"tr"`, `"az"`, `"lt"`), and the
field is filed under it; `parse_twoFieldsC` covers two such fields (as `Content-Type` and
`Content-Length`). `Specs/HttpSplit.lean` covers a head that comes in two buffers (`parse_split`):
the first `parse` returns false in state `HEADER`, the second finishes the head. `Specs/HttpColl.lean`
covers two names in the same bucket of the `HashMap`'s table (`parse_collFields`): `computeIfAbsent`
walks the bucket's node and puts the new one before it, and `forEach` visits the chain.
`Specs/HttpFold.lean` covers a field continued on a second line (obs-fold, `parse_fold`).
`Specs/HttpNull.lean` proves the first error path: `parse(null)` throws a `NullPointerException("null input")`
(`parse_null`), through the exception's constructors and both `fillInStackTrace()`s.
`Specs/HttpFormat.lean` works toward the other error paths, whose messages come from `String.format`:
`formatter.format(l, "P%sQ", args)` with a string argument (`format_oneSpec`) parses the format into
three pieces, walks them, and leaves `P`, the argument and `Q` in the formatter's builder, growing it as
needed; `String.format` and the parser's `protocolException` build on it (`Specs/HttpProto.lean`, which also
has `new ProtocolException(message)`). `Specs/HttpBadStatus.lean` proves the first `ProtocolException` path:
`parse` on a status line that does not start with `HTTP/1.` throws one whose message is
`Invalid status line: "…"` with the line in it (`parse_badStatus`; also a line too short,
`parse_shortStatus`, and a code below 100, `parse_lowCode`). `Specs/HttpBadName.lean` proves the same for a
field whose name is not a token: `Invalid header name "…"` (`parse_badName`), and `Specs/HttpBadValue.lean` for a
value with a forbidden character: `Invalid header value "…: …"` (`parse_badValue`, through `String.format` with
two arguments, `Specs/HttpTwoArg.lean`), and `Specs/HttpBadTrail.lean` for a status line's CR followed by something
other than an LF: `Bad trailing char, "…", when parsing status line, "…"` (`parse_badTrailing`), and `Specs/HttpNFE.lean` for a
status code that is no number: `Integer.parseInt` throws `NumberFormatException.forInputString`'s exception, which
the parser catches, to throw `Invalid status line: "…"` (`parse_nfe`), and `Specs/HttpTooLong.lean` for a status
line longer than the limit: `Header size too big: s > max` (`parse_tooLong`, through `Long.toString` and
`Integer.toString` of numbers below 10^9, `Specs/HttpNumGen.lean` (`Specs/HttpNum.lean` for three digits), and a format ending with `%s`,
`Specs/HttpSizeFmt.lean`), and `Specs/HttpTooBig.lean` for a header line longer than the limit
(`parse_headerTooLong`) and a field's first character after a status line near the limit (`parse_statusNearLimit`), and
`Specs/HttpTooBig2.lean` for the next field's first character after a field that takes the head near the limit
(`parse_secondFieldTooBig`) and a continuation line after a field's line at the limit (`parse_foldTooBig`), or a space right after its CR
(`parse_crSpTooBig`). `Specs/HttpChar.lean` formats a
`Character` (`%s` of any object whose `toString()` is known) and proves `parse` on a head whose empty line is a
CR and then not an LF: `Unexpected "…", after status line CR` (`parse_badEndCR`), and on a head with a field
whose last CR is not followed by an LF: `Unexpected "…", after CR LF CR` (`parse_oneFieldBadEnd`). `Specs/HttpLong.lean` lifts the
limit of 16 characters on the status line: the parser's builder grows as the line is read, and `parse` of a
head without fields takes a status line of any length (`parse_longNoFields`), a head with one field a status
line and a field line of any length (`parse_oneFieldLong`), and `Specs/HttpTwoLong.lean` a head with two fields
of any length (`parse_twoFieldsLong`), `Specs/HttpRepeatLong.lean` one with a name given twice (`parse_sameNameLong`),
`Specs/HttpCapsLong.lean` names with capitals (`parse_oneFieldCLong`, `parse_twoFieldsCLong`),
`Specs/HttpCollLong.lean` two names in one bucket (`parse_collFieldsLong`), `Specs/HttpFoldLong.lean` a
continuation line (`parse_foldLong`), `Specs/HttpSplitLong.lean` a head split across two buffers
(`parse_splitLong`). The evidence is in
`Specs/HttpClient/registry.json`.
CI regenerates it (`GenHttp.digest`), builds and audits it, and checks its evidence.

To point the tool at another codebase: compile it to a directory of class files, run
`java <flags> -cp out/tools jvm2lean.Main convert <classes> <dir> <label> [--lib dep.jar]...`
(the flags: those of `scripts/convert.sh`) and look
at `out/gen/manifest.json`; `Main harness` and `jvmrun` then compare its methods — static
and instance methods, on objects the harness makes with the classes' constructors — with the
real JVM, down to the fields of every object involved.

## Layout

| path | contents |
|---|---|
| `JVM/Float.lean`, `Basic.lean`, `Instr.lean`, `Semantics.lean`, `Exec.lean`, `Native.lean` | the trusted model |
| `JVM/Entry.lean` | methods named by signature in statements (`Resolves`, `RunsEntry`); `Gen/Entries.lean` (`scripts/entries.py`) places the methods the specifications name |
| `JVM/Steps.lean`, `Threads.lean`, `ThreadsOne.lean` | the semantics one step at a time (proved equal to `JVM.run`), the machine with several threads built from those steps (trusted), and the proof that on one thread it is `JVM.run` |
| `JVM/Lift.lean`, `Facts.lean`, `Tactics.lean`, `Props.lean` | lifting theory, proof automation, properties of the model (kernel-checked) |
| `JVM/RelyGuarantee.lean` | statements about the machine with threads: its runs (`RunsT`), moves and reachability, invariants, rely and guarantee (kernel-checked) |
| `JVM/Trace.lean`, `TraceSend.lean`, `Counter.lean`, `Link.lean` | what a run asks and sends (`runT`, `runThreadsT`); examples: a write's bytes, a counter under a lock, two programs linked by a transport (kernel-checked) |
| `Gen/` | generated from the subject: the program, lifted forms, proofs (not committed) |
| `GenLang3/` | the same for the second subject (`scripts/lang3.lock`); only `ids.tsv` is committed |
| `GenHttp/` | the same for the third subject (`scripts/httpclient.lock`); only `ids.tsv` is committed |
| `Specs/` | claims with citations, proofs, counterexamples; `Tests.lean` is generated |
| `Run/`, `Audit/` | interpreter executable for the differential tests (`Run/Fast.lean`: its in-place stores are proved to be the model's); axiom audit |
| `tools/` | the converter and the test harnesses (Java) |
| `tests/features/` | the feature suite |
| `scripts/` | pipeline, gates, pinned inputs (`subject.lock`) |
| `agent/` | the spec-deriving agent and its protocol |
