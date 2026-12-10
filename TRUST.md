# What you have to trust

A result of this project has the form *"calling method `m` on arguments `args` in heap `h`
terminates with outcome `o`"* — `JVM.Calls (Gen.Prog env) c m args h o` — proved in Lean 4
for **every** environment `env`. This file lists everything that statement rests on, and
how each item is checked. Anything not listed here is checked by the Lean kernel and does
not need to be trusted.

## Trusted

| # | What | Where | How it is checked |
|---|---|---|---|
| 1 | The Lean kernel and the three axioms of Lean's own library (`propext`, `Quot.sound`, `Classical.choice`) | toolchain pinned in `lean-toolchain` | `lake exe audit` walks every constant of the project and fails on any other axiom. `sorry` shows up as `sorryAx`, `native_decide` as an auxiliary axiom, a declared `axiom` as itself: all rejected. CI also runs the audit on a module that contains all three, and requires it to fail. |
| 2 | The model of the JVM: `JVM/Float.lean` (IEEE 754 arithmetic), `JVM/Basic.lean` (values, heap), `JVM/Instr.lean` (instructions, class table), `JVM/Semantics.lean` (one instruction), `JVM/Exec.lean` (calls, class initialisation, exceptions, handlers), `JVM/Native.lean` (native methods, the environment) | `JVM/` | **Differential testing**: the same definitions, compiled, are run against HotSpot on random verifiable bytecode, on random Java programs compiled by javac, on a suite of hand-written programs (one per language or library feature, `tests/features`), and on the subject's own methods. **Mutation testing**: single-change mutants of the semantics must be caught by those tests, or by the properties of `JVM/Props.lean`, or be documented as indistinguishable (see "The environment" below for what counts as caught where an outcome depends on the environment). The log of the questions asked of the environment (`Heap.log`; `runT`/`Asks` in `JVM/Trace.lean` state which questions a run asks, in order) is written only by the helpers that ask (every `env.answer`/`env.text` is in them) and read by no part of the model: `scripts/check_log.py`, a gate of CI. The record of the classes whose initialisation has completed (`Heap.done`) is kept across every native call by construction (`nativeCall` is `nativeBody` with `NativeResult.keepDone`); `JVM/Done.lean` proves that no request takes a class off it. |
| 3 | The translation of class files into a program of the model: `Transcriber.java` (instructions), `Classes.java` (the link-time rules of JVMS §5.4: resolution, overriding, selection, layout), `Desugar.java` (`invokedynamic`), `Boot.java` (start-up, replaced method bodies), `Ir.java`/`Emit.java` (writing it down) | `tools/` | The differential tests run the translated program, so a wrong translation shows up as a disagreement with the JVM. |
| 4 | That each formal claim says what the quoted text says | `Specs/**/*.lean`, `registry.json` | Not mechanisable. What *is* checked: the quote exists at the cited file and line of the pinned sources, the theorem exists, and every counterexample reproduces on the real JVM. |
| 5 | The Lean compiler and runtime, and the assembly of the test interpreter from the model's steps (`Run/Text.lean`), for the differential tests only | `Run/` | Theorems never depend on compiled code (no `native_decide`). The interpreter's one shortcut — array and field stores that change the object in place — is proved to be the model's instruction semantics (`Run/Fast.lean`, `JVM.stepFast_eq`, audited). |
| 6 | javac and the JVM used (`JDK_VERSION` in `scripts/subject.lock`) | — | They define the behaviour being modelled. The JDK's library is not modelled: its bytecode is executed. |

## Not trusted (checked by the kernel instead)

- **The lifter** (`tools/.../Lifter.java`). It prints a typed transition system for each method
  and a proof script; Lean re-executes the bytecode symbolically with the real semantics and
  checks block by block that the two agree (`BlockSim`), then `JVM.lift_entry` gives the
  equivalence. A wrong lifting makes a proof fail; it cannot make a wrong statement pass.
- The **generic lifting theory** (`JVM/Lift.lean`, `JVM/Facts.lean`), the **proof tactic**
  (`JVM/Tactics.lean`), and all **spec proofs**.
- **The spec-deriving agent** (`agent/`). Whatever it writes has to pass the same gates.

## What the model covers

Every instruction of the JVM except `jsr`/`ret` (not valid in class files since Java 7);
objects, fields, arrays of every kind, all five kinds of invocation with the JVMS rules for
resolution and selection (default methods, bridge methods, private interface methods);
static state and class initialisation in the order of JVMS §5.5; exceptions as objects, with
handlers and `finally`; strings and `Class` objects as real objects; monitors; threads
(`JVM/Threads.lean`: `start`/`join`, contention, `wait`/`notify`, `park`, `sleep`, `interrupt`,
and with them the JDK's locks, queues and executors);
`invokedynamic` for the four bootstrap methods javac uses (string concatenation, lambdas and
method references, the object methods of records, pattern `switch`); reflection on fields,
methods and constructors, including reflective calls; `Class.forName`; `VarHandle`s;
the module system, service loading and the JDK's locale data (`String.format`, `printf`,
`java.text`); reading standard input and files.

The JDK itself is **not** modelled: when a program calls `HashMap.put` or
`System.out.println`, the model runs the bytecode of `java.base` from the pinned JDK. Only
native methods are written by hand (`JVM/Native.lean`, about 130 of them), each from its
specification or, where that is silent, from what HotSpot does.

## Modelling decisions you should know about

- **Unsupported is explicit.** What is outside the model becomes
  `Instr.unsupported "<what>"`, or `Outcome.unsupported "<what>"` when a run reaches it.
  A run that ends that way claims nothing. `REPORT.md` counts the reasons.

- **The environment.** Some things neither the program nor the specifications of the JVM
  and the JDK determine: the clock, identity hash codes, the bit pattern of a NaN, the
  number of processors, and the result of the `java.lang.Math` functions that are specified
  "within 1 ulp" (`sin`, `log`, `pow`, ...) — except where their Javadoc fixes the result
  (at NaN, zeros, infinities, 1; `JVM/Native.lean`: `libmExact`, `libmExact2`, `pow?`),
  which the model gives itself. The model takes them from a parameter
  (`JVM.Env`) about which **nothing is assumed**, so a statement proved for every `env`
  holds on every machine. Each question gets its own answer, so nothing follows from asking
  twice. The differential tester runs every case in three environments (two with the
  answers a JVM typically gives, one with arbitrary answers) and reports a case as
  *environment-dependent* instead of comparing it when the outcomes differ. The
  model itself assumes nothing about the answers; the *test* environments are samples of
  it, and in each of them the wall clock is one clock (`System.currentTimeMillis` and the
  JVM's high-resolution time read the same, advancing): with two unrelated clocks the
  JDK's `Clock.currentInstant` ends in `InternalError`, which every run that creates a
  timestamp would then have as one of its outcomes. In each of them, too, the program may
  read, write and execute every file that exists (the tests run as the owner of their
  files); in the model whether it may is the environment's answer (`access`).
  How the model reads an answer is three definitions — the environment's choice among `n`
  possibilities (`choice`: the answer modulo `n`), yes or no (`agrees`: an even answer), a
  number that is not negative and has a bound (`lowBits`) — with their properties in
  `JVM/Props.lean`: a run in which the outcome depends on the environment says nothing
  about the reading, the kernel does. For mutation testing a mutant counts as caught by a
  case if the JVM's outcome, which the model gave, is no longer what the mutant gives: in
  all three environments or, for a case whose outcome depends on the environment, in the
  first one, which answers what the machine of the tests answers (the model in a given
  environment is a function, and the JVM's outcomes are recorded once per campaign, so this
  is repeatable). What is counted as *agreement* of the model with the JVM does not change:
  only cases whose outcome is the same in every test environment.
  A mutant can only be caught where a test goes: `scripts/nativecov.py` (a step of
  `scripts/ci.sh`) fails if the model has a native method that is the native method of no
  program of the suites — code no test could reach. (A mutant of `dup` that survived showed
  such code: the model had told the JDK that the system has no `openat`, so the JDK never
  called `dup` — and a directory stream was not the `SecureDirectoryStream` it is on a real
  system.) The model therefore has the natives of the JDK it is tested with, macOS's, and
  not those of the JDK for another system.
  How far the tests go is measured, not assumed: `scripts/schemata.py` puts every mutant
  of the model into one interpreter as a switch and judges each on the test cases that come
  by it. A large part of the mutants is not caught — some in code that no test case
  executes, more in code the cases reach without showing the difference; nearly all of
  them in the native methods. `scripts/mutation_gaps.json` lists them and `REPORT.md` gives
  the numbers. **For the listed parts of the model, agreement with the JVM in the tests is
  weaker evidence than for the rest: a fault there could go unnoticed.** The pipeline's
  mutation step takes a sample and builds each mutant; it fails if one survives that is
  neither documented as indistinguishable nor on the list, and `scripts/check_gaps.py`
  fails if the list is longer than on the branch the work lands on — the list is made
  shorter by tests, never longer by entries.
  The `Math` cases their Javadoc fixes exactly (NaN, zeros, infinities, and the results of
  `sqrt`, `floor`, `ceil`, `rint`, `round`, `fma`, `abs`, exact powers) are exact in the
  model. `StrictMath` is bytecode and exact.

- **Start-up.** A Java program never starts in an empty JVM. `tools/.../Boot.java`
  generates a method that replays HotSpot's start-up by running the JDK's own code: the
  system and main thread groups, the main thread, `System.initPhase1` (system properties,
  `System.in/out/err`), phase 2 (the module system: `ModuleBootstrap.boot` creates the
  built-in class loaders and defines the modules of the boot layer from the module
  descriptors in the run-time image) and phase 3 (the system class loader, the context class
  loader of the main thread). The JVM's own part of this is three native methods of the
  model: `Module.defineModule0` and the record of the two class loaders, after which the
  `Class` objects refer to the real `Module` and `ClassLoader` objects. The system
  properties come from the environment, as the JVM gets them from its launcher. The
  differential tester starts every case in the state this leaves, plus the initialisation
  of two JDK classes with long static initialisers (`BigInteger`, `BigDecimal`: the JVM
  under test has initialised them once, too).
  One step is the model's own: it initialises `java.lang.Math` just before `java.lang.Module`
  (HotSpot does so a little later, inside `Module`'s initialiser; `Math`'s initialiser and
  those of `Float` and `Double` it initialises only compute constants, which no program can
  tell apart).  That puts it before the first part of the start-up that depends on the
  environment, so that the kernel can follow the start-up to it in every environment
  (`Specs/Client.lean`: `Math` is initialised in every heap a caller can reach).
  A real JVM does not start exactly like this (with a class-data archive it restores much
  of the result instead of computing it). Therefore a static field of a JDK class *that a
  JVM has initialised when it calls a program* and that is written outside its class's
  static initialiser — a private static method that only the initialiser calls counts as
  part of it — is *unsupported to read*, unless it is on one of two short lists in
  `Transcriber.java`, each entry with its reason: fields the replayed start-up sets
  (`REPRODUCED`), and fields whose value cannot change what a program observes
  (`transparent`: caches, lazily initialised singletons, the fields of the class-data
  archive). Which classes a JVM has initialised by then, the translator finds out by
  starting one — with the options of the model's JVM and without a class-data archive — on
  a program that does nothing, and reading its log of class initialisation
  (`Classes.initialisedAtStartup`). A class that is not initialised when the program starts
  has no state yet (JVMS §5.5: assigning a static field initialises the class).

- **String constants** are `String` objects with the constant's UTF-16 code units, interned
  (JLS §3.10.5). A constant that is not well-formed UTF-16 (an unpaired surrogate) is no
  Lean `String`; it is carried by its code units (`Instr.ldc_units`, `Class.staticUnits`).

- **Every class keeps its static initialiser.** The translator includes a static
  initialiser when it sees what can trigger it; where it sees nothing (a class initialised
  only through reflection or `Unsafe` with a computed class), the class table still names
  the initialiser, and initialising the class is unsupported — not without effect.

- **Classes are there from the start.** All classes of the program exist when it starts
  (JVMS §5.4 allows a JVM to load eagerly), each loaded by its defining loader: bootstrap,
  platform or application, as the JDK maps its modules to loaders; the subject and its
  libraries belong to the application loader. So `ClassLoader.findLoadedClass` finds a
  class of the program before a lazy JVM would have loaded it. A class is part of the
  program if code refers to it; if a string constant names it in a place where classes are
  looked up by name; if a module of the run-time image provides it for a service the
  program loads (`provides ... with ...`); or if it belongs to the JDK's locale data: that
  of `java.base` (root and English), and that of `jdk.localedata` for each language the
  subject names — by a constant of `java.util.Locale` or by a string constant given to
  `Locale.of`, `Locale.forLanguageTag`, a constructor of `Locale` or a `Locale.Builder`.
  The implementations of security algorithms are found by name too
  (`Provider.Service.newInstance`): a string constant given to a `getInstance` makes the
  classes that implement an algorithm of that name for that kind of service part of the
  program, with the provider that has them; `SecureRandom`, `KeyStore`,
  `KeyManagerFactory` and `TrustManagerFactory` bring the algorithms the installation's
  `java.security` names as their defaults. Some names are in data, not in the program: a
  PKCS #12 key store names the algorithms that protect it in its own bytes (with the key
  store's class come the password-based algorithms, the key factories and the certificate
  factories the JDK has); the classes of the extensions of an X.509 certificate are in a
  table of the JDK (`OIDMap`); the TLS implementation makes the name of a key derivation
  function from the name of a hash (`"HKDF-" + ...`: the HKDF services). (The security providers are *not* included
  wholesale as services: they implement hundreds of algorithms a program never asks for.)
  These rules decide only how much of the JDK is translated; they are not trusted.
  Looking up a name that is not part of the program gives `ClassNotFoundException` — or,
  where the JDK's loaders read the class file from the image, "no such resource" — if no
  class of that name exists in the run-time image, the libraries or the subject (the
  translator records all names), and is unsupported if one exists. So a language whose
  name the program computes, or an algorithm whose name it reads from a file, is reported
  as unsupported, never answered as if the class did not exist. Class loaders of the
  program's own are unsupported.

- **Classes defined at run time are part of the program that was translated.** The model
  cannot turn bytes into a class while it runs. `ClassLoader.defineClass1` and
  `defineClass0` (a class defined for a `Lookup`: `Lookup.defineClass`,
  `defineHiddenClass`, and through them `LambdaMetafactory`, `StringConcatFactory` and
  `MethodHandleProxies` called as methods) therefore accept a class file only if it is,
  byte for byte, the class file of a class that was translated with the program and
  marked as defined at run time (`JVM.Class.runtime`, `JVM.Meta.definable`) — and is
  defined in the way it was translated for: by the same of the JVM's loaders, hidden or
  not, in the nest of the same class. The class then exists, with the name (a hidden
  class's ends in what the environment adds), the loader, the module, the protection
  domain and the class data it was defined with. Every other class file is unsupported,
  and the outcome says the bytes.
  *Learning.* That is how a program's own classes get there: a run that ends on such a
  class file reports it; `scripts/learn.py` puts it into a directory
  (`tests/features/defined` for the feature suite), the converter translates the program
  again with it (`-Djvm2lean.defined`), under a name of the converter's own — two files
  with one name, or one file defined twice (then the directory says how often), are
  different classes —, and the run is repeated. The class file is translated by the same
  converter as every class; what the model then checks is only that the bytes the program
  made at run time are those bytes. A class that depends on the run (its input, the
  environment) is learned for the runs that were made; another run is unsupported until
  it is learned too. In such a class an `ldc` of a method type, a method handle or a
  dynamic constant — how a hidden class reads its class data — is written out as the
  calls by which a JVM resolves it (`MethodHandleNatives.linkMethodHandleConstant`,
  `linkDynamicConstant`), kept per class (`tools/rt`: `ModelConstants`).
  *A class loader of the program's own.* A JVM asks the loader that defined a class for
  every class the new class names (`loadClass`): for the superclass and the
  superinterfaces while it defines the class, for any other when an instruction that
  names it is first executed, once for a loader and a name — code of the program, where
  the converter has linked ahead of time. So in the classes of such loaders the converter
  writes that question out before every instruction that names a class
  (`ModelLoading.resolve`, `tools/rt`; the JVM's record of what a loader has answered is
  the model's), and the model checks the answer: it must be the class the converter linked
  (`JVM.Meta.refs`), or the run is unsupported; a loader that has no such class gives
  `NoClassDefFoundError`, as on a JVM. The classes one loader defines in a run are learned
  as a group and translated together, so that they name one another; a loader's first
  class decides the group (the largest that has it). `Class.forName` with such a loader
  asks the loader. What the model does not follow: a JVM may ask a loader for classes
  *before* the program needs them (HotSpot's verifier does, to compare types). With the
  JDK's own code in the loader (`URLClassLoader`, the XSLT compiler's loader) nothing of
  that is visible; where the loader's class has a `loadClass` or `findClass` of the
  program's, whether the JVM asks early is the environment's, and a run in which it does
  is unsupported. Also unsupported: a second definition of a name (`LinkageError`), a
  file under another name, a broken file (the model does not read class files); and a
  class that is the first of two groups is the first of one of them only.
  The classes generated beforehand by the converter itself are the *dynamic proxies*
  (`tools/.../Proxies.java`): for each list of interfaces the program is seen to ask
  `java.lang.reflect.Proxy` for — written out at the call
  (`new Class<?>[] {A.class, B.class}`), or, if the subject has a call with computed
  interfaces, each interface of the subject on its own and the interfaces of each of its
  classes — the JDK's own generator (`java.lang.reflect.ProxyGenerator`, called by the
  translator) writes the class file. That file depends on the order in which the JVM lists
  the interfaces' methods, which is not specified. So the model does not run the generator
  (`Boot.PATCHES`): `generateProxyClass` returns the file made by the translator — the one
  for the order by name and descriptor, which the translator obtains by sorting the lists
  the interfaces cache before the generator reads them — with the name the JDK's code chose
  at run time in place of the one used at translation (the name occurs once in the file, as
  a constant-pool entry; the translator checks that). What you trust here: that a proxy
  class does the same whatever the order of its methods in its class file. The differential
  tests compare the behaviour of the proxies with the JVM's, whose proxy classes are made at
  run time by the generator in the JVM's order.

- **The file system is the environment's until the program changes it.** Whether a path
  exists and what it is, the canonical form of a path, the bytes of a file when the program
  first looks at it, the entries of a directory and their order, permissions, owners,
  inode numbers and times, the bytes on standard input and how many of them one `read`
  delivers: `JVM.Env` answers, and nothing is assumed. What the program itself creates,
  writes, renames or removes is state of the model (records in the heap, by absolute path):
  later reads, listings and `stat`s see it, and what a run leaves behind is part of its
  outcome. `java.io` (`FileInputStream`, `FileOutputStream`, `RandomAccessFile`, `File`) and
  `java.nio.file` with file channels work on the same records, through the JDK's own code
  down to its native methods, which the model implements (`JVM/Native.lean`: the file
  system; `nioCall`). Simplifications:
  - renaming a directory with contents and Unicode normalisation of path names (macOS)
    are unsupported; where a file is kept (its file store: mount point, type, size and free
    space) and the names of its owner and group are the environment's. So is the owner
    itself, a user and a group by number: `chown` to the owner a file has is no change, and
    whether the system lets the program give it another is the environment's answer (in the
    typical test environments one user owns everything the program sees — an ordinary one
    who cannot give files away, or the administrator, who can);
  - a file is its contents, whatever its names: a hard link (`link`) is a second name for
    the same contents, permissions and times, and a file has as many links as the program
    has given it names. The times of a file — of its last access, its last modification,
    the last change of its attributes, its creation — are the environment's, each its own,
    to the nanosecond and at every `stat` anew. Those of the last access and modification
    that the program sets (`futimens`, `utimensat`, `File.setLastModified`) are the file's
    until it is read or written again (a directory: until it is listed, or something in it
    is made, removed or renamed; a file that is mapped into memory: never again); a time of creation that the program sets (macOS:
    `fsetattrlist`) is the file's from then on, and is moved back to a time of modification
    the program sets that is earlier (macOS: no file was modified before it was made). Of the time of creation the JDK on macOS reports the seconds. Attributes of
    the user's own (`fsetxattr`) are kept with the contents of a file or with the path of
    a directory: the model has those the program has set, not what a system adds of its own;
  - what the operating system can do is what the JDK whose classes the program has finds
    on its system (macOS): the calls by an open directory (`openat`, `fstatat`, `unlinkat`,
    `renameat`, `fchmodat`, `fdopendir`), with which a directory stream is a
    `SecureDirectoryStream`; attributes of the user's own; the time of creation. A
    directory that is open is known by the path it was opened by: when the program
    removes or renames the directory, or has closed the descriptor, a use of the
    descriptor is unsupported. A directory can be opened as a file is: reading it fails (`Is a directory`), and its
    size — like that of anything that is no file with contents — is the file system's
    business, the environment's number;
  - a socket with the name of a file (`UnixDomainSocketAddress`) is a stream socket of this
    machine: the name is in the file system from `bind` on and stays when the socket is
    closed; a connection is to a socket of the program's that listens at the name;
  - symbolic links: those the program makes (`symlink`) are followed by the model — in
    every directory of a path, and at its end where the system call follows (`stat`,
    `open` unless the file must be new or the program says `O_NOFOLLOW`; not `lstat`,
    `unlink`, `rename`) —, `..` after a link goes to the directory the
    link's target is in; links that were there before the program are the environment's,
    which answers for a path as the program wrote it, with `.` and `..` resolved in the name;
  - a lock on a region of a file (`FileChannel.lock`) is kept apart from the program's
    other locks by the JDK itself; whether another process holds one in the way is the
    environment's answer, and waiting for such a process is unsupported;
  - a read from a regular file delivers what is asked for (or what is left); only standard
    input delivers "at least one byte";
  - the file system changes only through the program: a file the environment described
    stays as it was described;
  - memory outside the Java heap (`Unsafe.allocateMemory`) holds nothing the model knows
    until the program writes it: reading it before is unsupported, as is an access outside
    an allocated block (a direct buffer sets its memory to zero itself);
  - which names are names of one file is the volume's. The environment says whether names
    that differ in the case of their letters are one (`Env.volumeFolds`: so they are on the
    volumes of macOS unless made otherwise, and on the machine of the tests); the model
    decides this for names of *plain* characters — ASCII, the letters of Latin-1 with their
    marks, the ideographs of the first blocks of Unicode, the syllables of Hangul — and a
    run that looks for a name with other characters (a letter and its mark as two
    characters, a ligature, a character with a twin) next to what the program made is
    unsupported: a volume compares such names by tables of its own. `java.io` gives names
    back in composed form; for a name that is not of plain characters that is unsupported
    too. `java.io.File` follows the symbolic links the program made, as the system does.
  A statement about a run that reads a file it did not write holds for every content, and
  in the differential tests such a run is *environment-dependent* unless its outcome does
  not depend on the answers. The tests run in a directory the harness empties before every
  run (so every test environment knows it is empty) and compare what is in it afterwards.
  A file or a directory is made with the permissions the program asks for (`open`,
  `mkdir`; `java.io` asks for `rw-rw-rw-` and `rwxrwxrwx`) without those that the mask of
  the process takes away (`Env.umask`: 022 on the machine of the tests). The times of a
  file are the environment's; those of its last modification and of its making, once
  given, are the file's until the program changes the file (a write, a new length, an
  open that empties it — then they are the environment's again), and so is a time the
  program sets. A directory of the program's moves with what it holds (`rename`); links
  that lead to each other are the system's error (ELOOP).
  What the program sets with `chmod` is what `stat` reports afterwards; whether the program
  may read, write or execute something (`access`) stays the environment's answer (the
  model has no users), which is told the permission bits the program has set — in the test
  environments the owner's bits decide. A file can be mapped into memory (`FileChannel.map`): a shared
  mapping *is* the contents of the file — one block of bytes in the model, so writes
  through the mapping are in the file and the other way round — and a private mapping is a
  copy.
  The resources of the run-time image are not environment: the translator records their
  names, and for `java.base` (and `java.xml`, for a program that has classes of it) their
  bytes; a `jrt:` URL reads them from the same tables. Nor is which files the installation has: the
  harness records the files in the JDK's `conf` and `lib` directories (and the contents of
  its configuration), and every test environment has exactly those — so the optional
  files the JDK looks for (`lib/currency.properties`, ...) are absent in the model as they
  are in the installation the tests ran on.

- **A process the program starts is the environment's.** Whether it starts (a program
  named by an absolute path that is not there does not: `Exec failed, error: 2 (No such
  file or directory)`; nor does a directory), its process id, what it writes to its standard output
  and standard error, and the status it ends with are `JVM.Env`'s answers; what the program
  writes to it goes nowhere the program can see. The JDK's own code does the rest: the
  pipes' streams, the thread that waits for the process to end, `waitFor`, `exitValue`,
  `isAlive`. So a statement about a run that starts a process holds for whatever the
  process does, and the differential tests can only compare such a run where the outcome
  does not depend on it. Listing processes and their details (`ProcessHandle.children`,
  `info()`) is unsupported.

- **Sockets: the loopback inside the model, everything else the environment's.** A socket
  is a descriptor with a record in the heap: its state, the addresses and ports of its
  ends, and what has been sent to it — the bytes of a connection, the connections that
  wait to be accepted, the datagrams that wait to be received. A connection to the
  loopback address on a port on which a socket of the program listens is made inside the
  model: what one end writes is what the other reads, in order; how many bytes one `read`
  delivers is the environment's choice. A datagram to the loopback address goes to the
  datagram socket of the program that is bound to its port (a connected one takes those of
  its peer only), unless the environment loses it or lets it overtake others on the way;
  the assumption made is that no datagram arrives twice. A connected datagram socket that
  sends to a port nobody has may be told so (`PortUnreachableException`): the
  environment's choice.

  *Nothing arrives at once.* How much of what was sent has arrived when the other end
  looks is the environment's choice (the real JVM, asked right after a write on the same
  machine, finds nothing about half the time). A reader that does not wait — `read`,
  `accept` or `receive` on a socket that does not block, `poll` or `select` with a
  time-out, `available` — gets what has arrived by then, which may be nothing; a reader
  that waits gets something. `accept`, `read`, `receive` and `poll` wait on the machine
  with threads. What is written to a pipe is there at once.

  Selectors: the model has the native side of two providers. The system's own on macOS
  and the BSDs, kqueue (`KQueue.create`, `register`, `poll`: a descriptor with a list of
  registrations, and the events that have come written as the records the JDK reads),
  which also carries the asynchronous channels; and the JDK's portable one, `poll(2)` over
  the registered sockets (`-Djava.nio.channels.spi.SelectorProvider=
  sun.nio.ch.PollSelectorProvider`). The differential tests run with the first and, in
  the suite of direct calls, with the second. Linux's epoll is native code the model does
  not have: a program for Linux must be run with the portable provider. On these the
  JDK's own HTTP code runs as it is: `HttpURLConnection`, the `HttpServer` of
  `jdk.httpserver`, and `java.net.http.HttpClient` (whose filters are made by reflection
  from classes the converter finds by a rule of its own). So does its TLS: the handshakes
  of TLS 1.3 and 1.2 over `SSLSocket` and `SSLEngine` (HTTPS), with the JDK's own
  arithmetic for X25519, Ed25519, HKDF and AES-GCM — nothing of it is modelled, and the
  random numbers it draws are the environment's. A handshake is some 10^8 instructions;
  one that uses the curve secp256r1 is 10^9, because the JDK's code first computes a table
  of multiples of the generator that a real JVM's compiler replaces by an intrinsic. The
  tests therefore use an Ed25519 key and X25519.

  Any other connection goes to the environment: whether it is made (`Connection refused`)
  and what comes back through it are `JVM.Env`'s answers, as are the port the system
  picks, the local address of a datagram socket connected to another machine, what a host
  name resolves to (the message of an `UnknownHostException` is the resolver's own text:
  an object of which the model knows only the identity) and the name of the machine. A
  datagram to another machine is not heard of again. The natives that hand Java objects to
  the JDK (`Net.accept`, `Net.localInetAddress`, `lookupAllHostAddr`) are Java code of the
  model (`java.net.ModelNet`, `tools/rt`) that makes the objects libnet makes; the layout
  of a socket address in memory, which only `sun.nio.ch.NativeSocketAddress` reads, is the
  model's own.

  *The world outside connects, too.* A socket of the program that listens may get a
  connection, and a datagram socket a datagram, from outside the program: whether somebody
  comes, who, and with what bytes are the environment's words, asked whenever the program
  looks or waits at such a socket. (A server's
  behaviour towards clients it does not contain is a statement about every such
  environment; in the typical test environments nobody comes, and the differential tests,
  which cannot play the stranger, compare those.)

  *Binding a port that a socket of the program has* is decided where Linux, macOS and
  Windows agree — a socket without `SO_REUSEADDR` and `SO_REUSEPORT` cannot; nor can one
  bind the address of a listening socket unless both have `SO_REUSEPORT` — and is
  `unsupported` where they differ or where two sockets would share a port
  (`JVM.sockBind` has the table). Which option numbers mean `SO_REUSEADDR` and
  `SO_REUSEPORT` is the system's numbering: the environment's answer. Whether a port
  nobody of the program has is free is the environment's.

  *Options.* A value the program sets may be refused by the system (then the run is
  `unsupported`: the model does not know the system's message) and reads back as the
  system keeps it: 0 as 0, any other value possibly adjusted (the environment's choice;
  the size of a buffer is rounded or capped on real systems). After a datagram socket is
  disconnected, what local address it has is the system's way (the environment chooses
  among the three ways known); the JDK looks and repairs the socket, as on a real system.

  *Buffers have an end.* How many bytes the buffers between the two ends of a connection
  (or of a pipe) hold is the environment's word when the connection is made, and so is
  how many bytes the other end of a connection to another machine takes in all. On a
  socket that does not block, a write takes as many bytes as there is room for, or fewer
  (the environment's choice, one at least), and none if there is no room (the channel's
  `write` returns 0). On a socket that blocks, a write takes them all: it waits, on the
  machine with threads, for the other end to read — for ever, if nobody does. A datagram is not kept back by a full buffer: the environment may lose
  any datagram.

  After an end is closed with unread data, or while the other end still writes, whether a
  later read or write at the other end fails (`Connection reset`, `Broken pipe`) is the
  environment's choice; so it is for what is written to an end that has shut its input
  down. (Not for a pipe: bytes written to a pipe that nobody reads from are refused at
  once, `Broken pipe`.) A socket of the Unix domain takes a name of 102 bytes and no more
  ("Unix domain path too long", from libnio, which leaves two of the 104 bytes of the
  address of macOS unused): a number of the platform the model is of. An end that shuts its input down while the connection to it is full — its writer
  waits for room — is unsupported: when a system lets that writer go on is its own (on the
  machine of the tests: at once, or not within seconds). An end closed with `SO_LINGER` and no time breaks the connection
  off: the other end reads what had arrived and then gets the error, not the end of the
  stream. When as many connections wait to be accepted as the listening socket asked room
  for, what happens to one more — it is made, refused, or waits (`unsupported`) — is the
  environment's choice.

  *Groups (multicast).* A datagram to a group leaves by the interface the program has set
  for such (without one, which the system would take is its own: `unsupported`) and comes
  back to the sockets of the program that are members of the group on that interface and
  have the port — unless the sender has turned that off; which option does, and whether
  the system lets a socket join, are the environment's words. What other machines do with
  the datagram is not the program's to see.

  Unsupported: binding to an address other than the wildcard and the loopback address,
  and failures of `connect` other than a refusal.

- **A few method bodies are replaced** (`Boot.PATCHES`, each with its justification):
  `System.setIn0/setOut0/setErr0` (native because the fields are final),
  `Terminator.setup` (signal handlers), `Reference$1.startThreads` (the reference-handler
  and finalizer threads), `Class.getEnumConstantsShared` (calls `values()` directly
  instead of by reflection), `Class.forName0` (the JVM's class lookup, as a lookup among
  the program's classes), the module reader of the run-time image (which resources it has,
  and for `java.base` their bytes, instead of reading the image file), and the natives
  behind reflective calls
  (`DirectMethodHandleAccessor$NativeAccessor.invoke0`, `...newInstance0`): reflection takes
  the JVM's own implementation, as `-Djdk.reflect.useNativeAccessorOnly=true` does, and the
  bodies follow HotSpot's `Reflection::invoke` step by step.

- **Calls the JVM links at run time.** A method that asks who called it
  (`Reflection.getCallerClass()`) is copied per calling class when it is called directly,
  with the question answered by that class. Called any other way — through an interface
  (`Linker.downcallHandle`), by reflection — the question is answered from the stack, on
  the machine with threads: the class of the frame below the asking method, passing over
  the frames HotSpot passes over (`Method.invoke`, the classes that carry out reflective
  calls, the JVM's frames for method handles — in the model the frames of the JDK's
  interpreter of lambda forms); below the program's frames are its caller's, which is
  unsupported. A call of a signature-polymorphic method of
  `VarHandle` becomes a generated call site that runs the JDK's own linkage
  (`MethodHandleNatives.linkMethod`) and then calls the method it returned. The JVM's side
  of that — resolving a `MemberName`, with the access check of JVMS §5.4.4 — is a native
  method of the model (methods of every kind, constructors, fields; with the modules'
  exports and the module graph as their descriptors have them); where it would need what
  its own record lacks (an export or a read edge added at run time), the run is unsupported.
  An error of resolution is the JVM's `LinkageError` with a detail message of which only
  the identity is known.

- **Method handles are interpreted.** HotSpot calls a method handle through bytecode the
  JDK generates at run time from the handle's *lambda form* (`java.lang.invoke.LambdaForm`:
  a list of calls); the JDK also has an interpreter for lambda forms
  (`LambdaForm.interpretWithArguments`) and may use either. The model cannot define
  generated classes, so it always uses the interpreter — the JDK's own code, run like any
  other:
  - a call site `mh.invokeExact(...)` / `mh.invoke(...)` becomes a generated method that
    does what the JDK's invoker for the site's type does: the null check,
    `Invokers.checkExactType` (the `WrongMethodTypeException`) or `checkGenericType`
    (`asType`), then `MethodHandle.invokeBasic`;
  - `invokeBasic` (a native of the JVM) boxes the arguments and runs the interpreter on the
    handle's lambda form (`tools/rt/.../ModelHandles.java`, a class of the model compiled
    into `java.lang.invoke`);
  - the interpreter calls each function of a lambda form through
    `LambdaForm.NamedFunction.invokeWithArguments`, whose JDK body needs generated code
    again; its body in the model (`Boot.PATCHES`) calls the method the function names
    directly, with the arguments unboxed — the method itself, or the one the receiver's
    class selects (JVMS §5.4.6, computed from the class files' tables) — reads or writes
    the field it names, or, for the JVM's own linkers (`linkToStatic`, ..., `invokeBasic`),
    does what the JVM specification says they do;
  - `LambdaForm.prepare` and `compileToBytecode`, which would generate the bytecode, do
    nothing;
  - a call of a `VarHandle` method that the JDK links to its generic linker form (when no
    method of `VarHandleGuards` has the call's shape) gets a null entry point from
    `MethodHandleNatives.linkMethod`, since no bytecode was generated; the generated call site
    then runs that form with the interpreter, the arguments boxed and the result unboxed by
    their basic types (`Desugar.polymorphic`; `tools/rt/.../ModelLinkers.java`).
  What you trust here: that the JDK's interpreter computes what the bytecode generated from
  the same lambda form computes. The classes of handles that carry values
  (`BoundMethodHandle$Species_*`) are defined at run time like proxy classes: generated
  when the program is translated by the JDK's own generator, for the usual kinds of values
  (`tools/.../Species.java` lists them); another species is unsupported. Not modelled:
  hidden classes (`Lookup.defineHiddenClass`, `LambdaMetafactory` called directly,
  `MethodHandleProxies`), handles on caller-sensitive methods.
  The **foreign memory API** (`java.lang.foreign`: arenas, segments on the heap and off it,
  layouts and their `VarHandle`s, bounds, alignment, read-only and lifetime checks) is the
  JDK's own code over the memory the model has for `Unsafe`; the differential tests compare
  it (`tests/features/feat/Foreign_.java`, `Probe16_.java`). Closing a shared arena makes the
  JVM stop every other thread that is inside an access of it (`ScopedMemoryAccess.closeScope0`):
  with no other thread alive the model does nothing; with others it says `unsupported` (which
  of them is inside such an access is not kept track of).
  **Calls of native code** (`java.lang.foreign.Linker`): the model has no native code. It
  has some functions of the C library — `strlen`, `strcmp`, `memcpy`, `abs`, `toupper`,
  `strtol`, `malloc`, `sqrt`, `getpid` and their like, about forty — each written in Java
  from its definition in the C standard, on the model's memory outside the heap
  (`tools/rt/java.base/jdk/internal/foreign/abi/ModelNative.java`, a class of the model's:
  you trust that it says what the standard says). The JDK's own linker does everything up
  to the call (the lookup of the name, the calling sequence for the function's descriptor,
  the class it generates for it, the checks of its arguments); the JVM's step into native
  code, `MethodHandle.linkToNative`, is the call of the model's function at that address.
  Outside the model, and reported: any other function, when it is looked up; a call the C
  standard gives no meaning (memory that is not there, overlapping copies, `abs` of the
  smallest `int`, another number or type of arguments than the function has); what the
  standard leaves to the locale (characters outside ASCII); a call that returns a
  structure, keeps `errno`, or is given memory of the heap; native code that calls back
  (`upcallStub`); a library opened by name. Where the standard leaves a result open, the
  environment says it: the value of "nonzero", whether a comparison gives the difference
  of the bytes, where the library is in memory.
  A method reached only through a handle or reflection is part of the program if the class
  and the name are written at the lookup (`lookup.findVirtual(X.class, "name", ...)`,
  `X.class.getMethod("name")`), if it belongs to the subject, or if the JDK's lambda forms
  name it; calling any other is unsupported.

- **Serialization** runs the JDK's own code (`java.io.ObjectOutputStream`,
  `ObjectStreamClass`); the methods it looks up by name (`writeObject`, `readObject`,
  `readResolve`, ..., the constructors without parameters) are part of the program for
  every serializable class the program can instantiate.

- **Compression.** `java.util.zip.Inflater` is a function of the compressed data (RFC 1950,
  RFC 1951: `JVM/Zip.lean`, with zlib's checks and messages); how far zlib reads ahead when
  its output buffer is full is the environment's. What a `Deflater` produces is the
  environment's altogether — any valid compression is a correct answer of zlib, and which
  one it gives depends on its version — checked by the model wherever the stream must be
  whole (a flush, the end): it must decompress to the input, else the run is unsupported.
  The test environments compress with stored blocks and with the fixed Huffman code.

- **Reflection** shows what the class files say (`JVM.Meta`, written by the translator).
  The order in which `getDeclaredMethods` lists methods is unspecified and chosen by the
  environment. Annotations are parsed by the JDK's own code (`sun.reflect.annotation`),
  running in the model, from what the JVM hands it: the bytes of the run-time visible
  annotation attributes as the class file has them, and the constant-pool entries those
  bytes refer to (`JVM.Meta.rawAttr`, `cpEntry`); an annotation is an instance of the
  proxy class of its interface. The classes annotations name (annotation interfaces, enum
  classes, class literals) are part of the program if the program can read annotations.
  `java.lang.reflect.Array` is modelled after HotSpot's `Reflection::array_get/array_set`,
  with its checks in their order and its messages.

- **The model's JVM** — HotSpot started as `java -XX:-ShowCodeDetailsInExceptionMessages
  -XX:-OmitStackTraceInFastThrow -XX:+UnlockExperimentalVMOptions -XX:-VMContinuations
  -Djdk.reflect.useNativeAccessorOnly=true`
  (the differential tests start it that way): a reflective call (`Method.invoke`,
  `Constructor.newInstance`) is carried out by the JVM itself, as it is while the JDK
  starts, and not through method handles — a program can tell the two apart by the
  `IllegalArgumentException` of a call whose arguments do not fit (the JVM's own says
  "wrong number of arguments" and has no cause; the other names the numbers and has the
  `ClassCastException` as its cause) and by the frames of a stack trace through the call —;
  a `NullPointerException` the JVM raises has
  no detail message (by default HotSpot computes a "helpful" one from the bytecode), an
  exception the JVM raises is always a new object, and the JVM has no continuations: the
  JDK then runs every virtual thread on a platform thread of its own
  (`ThreadBuilders.BoundVirtualThread`, the JDK's implementation for JVMs without
  continuations), so a virtual thread is a thread like any other to the scheduler, which
  the environment is.
  Beyond that the model assumes:
  - a collection only when the program asks for one: the model's JVM has all the memory a
    run asks for, so it never collects on its own (a JVM need not). At `System.gc()`
    (`JVM/Threads.lean`, `Config.collect`: the machine with threads, which has the frames)
    what nothing holds — no static field, no frame of a thread, no monitor, no object that
    something holds — may be reclaimed: whether the collector reclaims an object that only
    soft, only weak or only phantom references refer to is the environment's, in that order,
    and what it keeps holds what it refers to. The references to what is reclaimed are
    cleared together and put in their queues by the thread that asked, before it goes on
    (HotSpot's own thread for that may be as quick, or slower); cleaners then run on their
    threads. Only a reference that is held itself is cleared and put in a queue. A frame
    holds its local variables and operand stack while it is there, as HotSpot's interpreter
    has it; compiled code may let go of a variable that is not read again, and then a JVM
    reclaims what the model does not. A result that depends on a collection the program did
    not ask for is the model's "not collected". In the typical test environments the
    collector takes what weak and phantom references refer to and keeps what soft
    references do;
  - finalizers (JLS §12.6) run as HotSpot runs them. An object of a class with a finalizer
    — the class or its nearest superclass with a method `finalize()` declares one whose code
    is not just `return` (HotSpot's `has_finalizer`; the converter computes it) — is made
    known to `java.lang.ref.Finalizer` when `Object`'s constructor returns for it, or when
    it is made by `Object.clone()` (`JVM/Native.lean`, `created`): not an object whose
    constructor throws before the superclass's is called, nor one made without a
    constructor (`Unsafe.allocateInstance`). A collection holds on to such an object that
    nothing else holds, with all it holds or refers to, after the weak references to it
    are cleared and before the phantom ones are looked at; whether it has found the object
    this time is the environment's (typically yes), and then the JDK's own finalizer thread
    — `Finalizer.FinalizerThread`, which the model starts when a collection first finds an
    object for it, a JVM before the program — calls `finalize()`, once. All of this only in
    a program that can ask for a collection and makes such an object: in any other no
    finalizer could ever run, and `Object`'s constructor is the `return` of its class file;
  - no signals are delivered;
  - assertions are disabled (`Class.desiredAssertionStatus` is false);
  - no class-data archive (the JDK computes at start-up what an archive would hold; by the
    design of CDS that is not observable);
  - a 64-bit little-endian platform with compact strings; `Unsafe` addresses memory with
    a layout in the style of 64-bit HotSpot (each field in a slot of eight bytes), an access
    with another width than the field's reads and writes the bytes of its slot, and access
    outside an object is unsupported;
  - writing to standard output and standard error succeeds. What is written is part of the
    outcome and is compared byte for byte.

- **Threads.** `JVM.run`, which the theorems of this project are about, is the semantics of
  one thread: `Thread.start`, `Object.wait`, `LockSupport.park` end a run of it as
  unsupported. `JVM/Threads.lean` is a second machine for programs with several threads,
  built from the same steps (`JVM/Steps.lean` proves that the steps it takes are the steps
  of `JVM.run`). On one thread the two agree: `JVM.runThreads_one` (`JVM/ThreadsOne.lean`)
  proves that a run of `JVM.run` in which none of the native methods the machine carries
  out itself is called (`isThreadNative`: `start0`, `wait0`, `notify`, `park`, `sleepNanos0`,
  …) and no stack trace is turned into `StackTraceElement`s is a run of the machine with
  the same outcome, whatever the environment answers; for
  runs that do call them (`Thread.sleep` on the only thread, say) the agreement is tested —
  the bytecode suite gives the same output on both. Each thread has its own stack; one step of the machine is one
  step of one thread, and **the environment chooses the thread** — so the machine has every
  interleaving of the threads' steps, and nothing else:
  - a program with a data race can behave on a real JVM in ways no interleaving explains
    (JLS §17.4); the model does not have those behaviours;
  - the clock is the environment's: `sleep`, and `wait` or `park` with a time-out, end
    whenever the thread is scheduled, and a thread in `wait` or `park` may also wake up
    without a reason, as JLS §17.2.1 and `LockSupport.park` allow. What the model keeps is
    how long threads have waited for time to pass (`Heap.waited`: when a wait ends because
    its time is up, at least that time has passed), and it tells the environment with
    every question about the time; the threads that wait for a time-out are offered to the
    scheduler in the order in which their time is up. In the test environments the clock
    goes on by that much, and the first one's schedule lets the earliest time-out pass when
    no thread can run — so a program that sleeps, or runs a task every two seconds, sees
    the time it expects without the tests taking it;
  - the outcome is that of the first thread's work; what other threads do afterwards is not
    part of it (a JVM would wait for them before it exits);
  - thread identifiers start where the environment says (the JVM has threads of its own);
    a list of all threads (`Thread.getAllStackTraces`, `ThreadGroup.enumerate`) has the
    program's threads, with their frames as they are — and is unsupported if the
    environment says that the JVM's own threads (the handler of references, the finalizer,
    the dispatcher of signals) are listed with them, which the model does not have.
  The differential tests run a program with threads under three schedules (the running
  thread as long as it can run, for a slice of 2^20 steps; a switch after every step;
  arbitrary) and report it as environment-dependent when the outcomes differ.

- **The system's libraries beyond the JVM's own.** Some of the JDK's modules reach the
  system through native libraries of their own. Loading one is nothing a program sees, and
  the model has these of their native methods — each the environment's answer, about which
  nothing is assumed; any other is reported by its name:
  - `java.lang.management`: the JVM's account of itself. Counts, times and sizes
    (`VMManagementImpl`, the operating system's bean, a collector's counts) are numbers of
    the environment's; the use of memory is four of them that fit a `MemoryUsage`. Which
    memory pools, memory managers and collectors the JVM has is the environment's
    description (`sun.management.ModelManagement`, a class of the model's in that package,
    makes the objects of it the way HotSpot's `MemoryService` does; in the typical test
    environments the JVM runs G1, as on the machine of the tests, or the serial collector);
    a threshold on a pool's usage — the JVM's count of crossings and its notifications — is
    unsupported. A thread's `ThreadInfo` is the machine's account of it
    (`JVM/Threads.lean`: its state, the monitor it wants or waits on or the object it is
    parked for and who has that, how often it was blocked and has waited, its frames); the
    times it was blocked and has waited are not measured (-1, as in a JVM that is not told
    to). With the locks of `java.util.concurrent` a thread has (`getThreadInfo(ids, …,
    true)`): every `AbstractOwnableSynchronizer` whose owner it is, in an order that is the
    environment's (a JVM lists them as it finds them among all objects). The monitors a
    thread has come with the frames that locked them, which the model does not record:
    asked for a thread that has a monitor, that is unsupported. The search for deadlocks is
    HotSpot's (`find_deadlocks_at_safepoint`; `Config.deadlocked`): from each live platform
    thread, oldest first, to the thread that has the monitor it wants to enter — or the lock
    it is parked for —, and so on; when that comes back to a thread of the same walk, all
    threads of the walk are reported, also those that only wait for one in the circle; a
    thread that has waited on an object and wants its monitor back counts as waiting for
    nothing (checked against HotSpot, which does not report such a deadlock). A thread's
    processor time and the memory it has asked for are numbers of the environment's, -1 for
    a thread that is not alive. The platform's MBean server registers the beans of all this with the
    JDK's own code; the JVM's diagnostic commands are the environment's list of names
    (typical: none), and to describe or run one is unsupported.
  - `java.util.prefs` (macOS: the system's preferences): a file of preferences is the
    environment's until the program changes it — a node the program has not looked at is
    asked for once, then the model has it (Java code of the model:
    `jdk.internal.misc.ModelEnv`, `tools/rt`).
  - `java.desktop` without a display: geometry, colours, images in memory and beans are
    the JDK's own code; whether the process is in a session with the window system (and so
    not headless by default) is the environment's; everything that draws, measures text or
    talks to the window system is native code the model does not have.

- **Stack traces.** `Throwable.fillInStackTrace` makes a JVM record its stack. `JVM.run`
  keeps no stack: the record it stores is an object of which only the identity is known,
  and a run that turns one into `StackTraceElement`s (`getStackTrace`, `printStackTrace`)
  is unsupported there. The machine with threads knows the frames of each thread (the
  method and instruction of every pending call) and keeps the records, by throwable:
  - what is recorded is what HotSpot records (`fill_in_stack_trace`): not the frames of
    `fillInStackTrace` and of the throwable's constructors on top, not the frames of
    classes generated at run time (lambdas) or of methods marked `@Hidden`, at most 1024
    frames; an element gets the class, the method, the `SourceFile`, the line by the
    `LineNumberTable` (translated to the model's instruction indices), the module with its
    version, and the loader's name;
  - a native method has a frame ("Native Method") while what it calls runs and where the
    JVM raises an exception in it (`System.arraycopy`, `Object.wait0`, `Array.get`), as on
    the JVM. Not so for a class that is not found: there a JVM's trace has the frames of
    the class loader that looked for it above `Class.forName0`, and the model's has none;
  - the JVM's fields `backtrace` and `depth` of the throwable are not the JVM's: the
    machine keeps the record outside the heap (so that the heap is the one `JVM.run`
    has) and tells `StackTraceElement.of` how many frames there are;
  - **the frames below the program's entry point are the environment's** (`Env.callers`):
    a trace taken on the first thread ends with them. The test harness records the frames
    below the methods it calls and gives them to the model's test environments;
  - where the model has its own implementation of a JDK method, the frames are those of
    that implementation. For reflection it is the JVM's own (`NativeAccessor.invoke0`),
    which HotSpot uses when started with `-Djdk.reflect.useNativeAccessorOnly=true`: the
    differential tests start it so;
  - the harness loads the classes under test with a loader of its own, so the loader's
    name in an element of such a class is `null` there and `app` in the model (as for a
    class on the class path);
  - `StackWalker` walks the same frames (`JVM/Threads.lean`: the JVM's side of
    `StackStreamFactory`, after HotSpot's stackwalk.cpp): the program's, then — on the first
    thread — those of its caller, of which the model knows the method names and, for
    classes the program has, the classes; the class of any other frame of the caller is an
    object of which only the identity is known. A frame's line number is exact; its
    bytecode index is unsupported (the model numbers instructions, not bytes), as are the
    local variables of frames (`LiveStackFrame`);
  - the stack trace of another thread (`Thread.getStackTrace`) is the thread's frames at
    that moment of the run, innermost first: the native method it waits in or the method it
    runs, then the methods that wait for it (below those of the first thread, the frames of
    the program's caller); where the other thread is at that moment is the schedule's, so
    the environment's. `Thread.getAllStackTraces` — the JVM's own threads are among "all" —
    is unsupported.

- **Exceptions the JVM raises itself** are objects of the real classes, created by running
  their constructors. Their detail messages are not specified; the model has HotSpot's
  texts, and the differential tests compare them: `/ by zero`, array index, negative array
  size; for a failed cast, `class A cannot be cast to class B (A and B are in module M of
  loader L)` with the modules and built-in loaders of the two classes
  (`ClassTable.castMsg`); for a failed array store and for `clone()` of an object that is
  not cloneable, the name of the object's class; for `System.arraycopy`, the texts of
  `arraycopyKindMsg`, `arraycopyRangeMsg` and `arraycopyElemMsg` (`JVM/Native.lean`).
  Where a class of the message has a name or module only known at run time (a hidden
  class, a class the program defines), the message is an object of which the model only
  knows the identity: using it is unsupported. The harness loads its subject through
  class loaders of its own, whose identity HotSpot puts in these messages; so the texts
  for classes of the application class loader (`unnamed module of loader 'app'`) are
  compared in plain runs with the classes on the class path (`scripts/direct.sh`,
  `tests/direct/calls.txt`). **Stack traces** exist on the
  machine with threads (above); in `JVM.run` the JVM's record of a stack is an object of
  which only the identity is known, and turning it into `StackTraceElement`s is
  unsupported.

- **The end of the JVM** is an outcome of its own: `Outcome.exited status h`.
  `Runtime.halt` ends the JVM at once (the native `Shutdown.halt0`); `System.exit` and
  `Runtime.exit` come to it through the JDK's own code, which first runs the shutdown hooks
  (threads: on the machine with threads). After it nothing runs — no handler, no `finally`,
  no other thread — and what the program wrote before is part of the outcome. The harness
  cannot let the JVM that runs it end, so it does not run code that can reach these
  methods; such runs are compared in JVMs of their own, by exit status and by what reached
  standard output and standard error (`scripts/direct.sh`, the calls marked `exit` in
  `tests/direct/calls.txt`).

- **A class initialisation that fails** (JVMS §5.5 steps 5, 7, 10 and 11) throws at the
  instruction that triggered it, where the handlers of the method see the exception; the
  class is erroneous from then on. `JVM.initStep` decides *when*: the static initialiser
  threw, the initialisation of a superclass or superinterface threw, or the class is
  already erroneous. *What* the JVM then does is Java code of the model, which the step
  calls (`java.lang.ModelInit`, `tools/rt`; part of every program, its frames are not in
  stack traces): record the failure, wrap an exception that is not an `Error` in an
  `ExceptionInInitializerError`, and at later attempts throw `NoClassDefFoundError: Could
  not initialize class C` — with, as HotSpot does (it is not specified), the cause
  `ExceptionInInitializerError: Exception E: message [in thread "name"]` that HotSpot keeps
  for the class, carrying the stack trace of the original exception. The code follows
  HotSpot's `InstanceKlass::initialize_impl` and
  `java_lang_Throwable::create_initialization_error` step by step, and the differential
  tests compare all of it (`tests/features/feat/InitFail_.java`). Two things to know: the
  record needs the original exception's stack trace, so in `JVM.run` (which has no stack)
  a failing initialisation ends as unsupported and only the machine with threads carries
  it through; and a class whose initialisation cannot fail — neither it nor anything
  initialised before it has a static initialiser or static fields (`ClassTable.canFail`)
  — is never looked up as erroneous, which is what lets "initialising this class does
  nothing" be a theorem about every heap.

- **`invokedynamic`** call sites are replaced by calls to methods of generated classes
  (`Desugar.java`) that do what the bootstrap method's specification says; for records and
  pattern `switch` they mirror the code the JDK itself generates. The name of a class the
  JVM generates at run time (a lambda's class) is unspecified, and unsupported to ask for.

- **Preview features** of the JDK the tools run on are part of the model like any other:
  class files compiled with `--enable-preview` are translated, and the differential tests
  of `tests/preview` are compiled and run on the real JVM with that option
  (`scripts/preview.sh`). For Java 25 that is primitive types in patterns, `instanceof`
  and `switch` (the converter mirrors `SwitchBootstraps` for primitive selectors and
  labels), structured concurrency and stable values (Java code of the JDK, run as it is).

- **Floating point** is IEEE 754 binary32/binary64 with round-to-nearest-even, written from
  scratch on bit patterns (`JVM/Float.lean`; Lean's own `Float` is opaque to the kernel).
  The model has exactly one NaN.

- **Linking** is done when the program is translated. A reference that the JVM could not
  resolve (`NoSuchMethodError`, `IncompatibleClassChangeError`, ...) becomes an unsupported
  instruction. Access control is not checked: code compiled by javac never violates it.

- **Verified bytecode is assumed.** On states the JVM verifier excludes the model yields
  `Outcome.stuck`. The differential tests treat `stuck` as a failure. One thing the
  verifier does not exclude: the JVM's linkers of method handles may return a value to a
  call that expects none (`VarHandleGuards.guard_*_V`); the value is dropped, as HotSpot
  leaves it unused (`RetTy.proj`).

- **Not modelled at all:** resource exhaustion (`StackOverflowError`, `OutOfMemoryError`):
  the model's JVM has all the memory a run asks for.

- **Fuel.** `JVM.run` takes a budget; `Calls` says "there is a budget for which the run ends
  with `o`". The model is deterministic for a fixed environment (`Runs.unique`), so this
  pins the behaviour down.

- **Methods named by signature** (`JVM/Entry.lean`). A statement may name a method as
  `owner.name:descriptor` instead of by the ids the converter gave the class and the method:
  `JVM.RunsEntry Gen.refl (Gen.Prog env) "com/thealgorithms/maths/GCD.gcd:(II)I" args h o`.
  Such a statement reads the same for every program that has the method. What it means is
  read off the program: the class is the one the program has under the owner's name
  (`Meta.classNamed`, the table the program's reflection uses), the method the one of its
  declared methods (`Meta.execs`) whose name in the program is the entry — a function, so
  one method or none —, and the call is the one the method's access flags give: a static
  method by `invokestatic`, a constructor or private method by `invokespecial`, any other
  by `invokevirtual`/`invokeinterface` on the receiver (the first argument), where the
  model's dispatch decides what runs. `Gen/Entries.lean` (`scripts/entries.py`, for the
  methods `Specs/*/registry.json` and `Specs/*/entries.txt` name) proves where the program
  has each; the kernel checks those lemmas by evaluation, so a wrong id there is a build
  failure, not a wrong statement.

## What the differential tests compare

The harness (`tools/.../Harness.java`) runs methods of the subject on the real JVM, the
interpreter (`Run/`) runs the same cases on the model, and the outcomes must be the same
text.  A case is a method with arguments; static methods and instance methods are both
run.  The scripts start the JVM with nothing on its standard input (`/dev/null`), in a
directory of its own: what descriptor 0 is — a terminal, a pipe, a socket of whoever
started the script — is something a program can see (`System.inheritedChannel`,
`System.console`), and the test environments say what such a start gives.

- **Arguments.** Numbers, strings and arrays of primitives are generated (boundary values,
  then random ones). An object — the receiver of an instance method, or an argument of a
  class of the subject — is made by one of the class's constructors on arguments made in
  the same way (two levels deep; an enum constant for an enum; for an interface or abstract
  class, an object of a subclass in the subject), and now and then is `null`. For types of
  the JDK the harness has: boxed numbers (`Integer.valueOf`), a string or boxed integer for
  `Object`/`Comparable`/`Number`/`CharSequence`, arrays of these, matrices of primitives,
  `BigInteger`/`BigDecimal.valueOf`, and collections (`new ArrayList<>(Arrays.asList(...))`
  and its like). The model makes the same objects by running the same constructors and
  factory methods; a case is one script on either side, and an exception a constructor
  throws is the outcome of the case.
- **Outcomes.** The returned value or the thrown exception (class and detail message); what
  was written to standard output and standard error; every array argument after the call;
  and **every object involved, by its fields**: the returned object, the receiver and the
  object arguments, as they are after the call (also after an exception). An object is
  shown by the fields that classes of the subject (and its libraries) declare, recursively,
  with objects numbered in the order met, so that sharing and cycles are part of the text.
  Objects of JDK classes are shown by class only, except the collections and numbers whose
  structure is listed in `Harness.STRUCTURE` (`ArrayList`, `LinkedList`, `HashMap`,
  `TreeMap`, `ArrayDeque`, `PriorityQueue`, `BigInteger`, ...), which are shown by the
  fields that make up that structure — the model runs the JDK's own bytecode, so even the
  layout of a hash table must be the same. All NaNs are one value.
- **What is not run on the real JVM.** A method that can reach files, the network,
  processes or threads through the subject's own code (the harness executes the subject on
  this machine); a method with a parameter type the harness has no arguments for; an
  instance method of a class it cannot make an object of. `REPORT.md` has the numbers.
- A run on the real JVM is compared only if it is repeatable there: it is done twice, in
  fresh class loaders (so that static state does not leak between cases), once with a
  budget of steps.

## Limits of the evidence

- Differential and mutation testing give confidence in the model; they are not a proof that
  it matches the JVM specification.
- A case reported as environment-dependent or unsupported is **unverified**: nothing is
  claimed about it.
- A refuted claim means the *literal reading* of the cited sentence is false for the stated
  counterexample. Whether that is a bug or loose documentation is a judgement for the
  maintainers; the report states the counterexample and the domain on which the claim holds.
