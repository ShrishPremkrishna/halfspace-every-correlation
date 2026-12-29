#!/usr/bin/env python3
"""build.py [File ...] : builds the given files (Below/Main, ...; without arguments SolutionAudit and Audit, which import all) and all they import.
Before the build it scans all these sources, without their comments, for the words in WORDS and stops at a hit; --scan does only this.
Two modules come from other packages, fixed by commit in lakefile.toml: Half.Final from halfspace-two-over-pi and ListConclusion from the package
on degree three, which compiles both. Only Final and Audit need them. DIGEST fixes the list of all their sources and the program that checks it.
This program calls it. Missing files are not compiled here (see README.md).
A file is skipped when its .olean in .out was made from the same source, the same imports, the same options and the same Lean. A file fails at any
message of Lean. SolutionAudit and Audit print the axioms: they fail at an error, at sorry, at any axiom besides the three standard ones, and if they
differ from solution-audit.txt and audit.txt.
--ledger writes these two files instead, and ledger.txt, with a line for each file: SHA-256 of the source, seconds, peak memory footprint and
peak resident size in GB when it was compiled (macOS).
LEAN_PACKAGE_DIR=folder with the packages of lake-manifest.json (default .lake/packages). DEGREE_THREE=folder lean of the package on degree three
(default LEAN_PACKAGE_DIR/HalfspaceDegreeThree/lean). JOBS=n files at a time (1). LEAN_MEMORY_MB=limit for one process (7000)."""
import concurrent.futures as cf, glob, hashlib, json, os, re, shlex, subprocess, sys, time
os.chdir(os.path.dirname(os.path.abspath(__file__)))
DIGEST = "217ec457e3451a422d72cce3c8ed5d5d1db76f60eaf40daa79c404bdc5276d8d"  # of build.py and replay/build.tsv in the package on degree three, commit 344ff4b18bee
OUTSIDE = {"Half/Final", "ListConclusion"}
OPTIONS = ["-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"]
OWN = r"(?:Band|Below|Common|Cube|Erasure|Gauss|Vote|Wide)\.[\w.]+|Challenge|Solution|Final|Half\.Final|ListConclusion"
AUDITS = {"SolutionAudit": "solution-audit.txt", "Audit": "audit.txt"}
tool = open("lean-toolchain").read().strip()
LEAN = os.path.expanduser("~/.elan/toolchains/" + tool.replace("/", "--").replace(":", "---") + "/bin/lean")
packs = os.path.abspath(os.environ.get("LEAN_PACKAGE_DIR", ".lake/packages"))
three = os.path.abspath(os.environ.get("DEGREE_THREE", packs + "/HalfspaceDegreeThree/lean"))
memory = "-M" + os.environ.get("LEAN_MEMORY_MB", "7000")
WORDS = """sorry admit axiom native_decide opaque unsafe implemented_by extern csimp reduceBool ofReduceBool macro macro_rules elab elab_rules
syntax notation simproc run_cmd run_tac initialize""".split()
# Local abbreviations of the certificates: a notation for interval arithmetic and a tactic that applies the lemmas on intervals.
ALLOW = {"Below/Tilt/Cert/Fn: notation", "Band/Dual/Cert/Fns: notation", "Band/Dual/Cert/SoundA: syntax", "Band/Dual/Cert/SoundA: macro_rules"}
def read(p): return open(p).read() if os.path.exists(p) else ""
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()
def scan(f):
    out, depth, line = [], 0, False
    for t in re.split(r"(/-|-/|--(?!/)|\n)", open(f + ".lean").read()):
        if t == "\n": line = False; out.append(t)
        elif line: continue
        elif t == "/-": depth += 1
        elif t == "-/" and depth: depth -= 1
        elif depth: continue
        elif t == "--": line = True
        else: out.append(t)
    if depth: return [f"{f}: comment not closed"]
    return [f"{f}: {m[0]}" for m in re.finditer(r"(?<![\w.])(?:" + "|".join(WORDS) + r")(?!\w)|set_option\s+debug|import\s+Lean\b", "".join(out))]
deps, stamp, order, outside = {}, {}, [], []
revs = {p["name"]: p["rev"] for p in json.load(open("lake-manifest.json"))["packages"]}
base = tool + str(sorted((n, r) for n, r in revs.items() if n not in ("HalfspaceDegreeThree", "HalfspaceTwoLemmas"))) + " ".join(OPTIONS)
def visit(f):
    if f in stamp: return
    if f in OUTSIDE: deps[f] = []; stamp[f] = sha(DIGEST + f); outside.append(f); return
    if not os.path.exists(f + ".lean"): sys.exit(f"FAIL: {f}.lean is missing")
    s = open(f + ".lean").read()
    deps[f] = [d.replace(".", "/") for d in re.findall(rf"^import ({OWN})\s*$", s, re.M)]
    other = {m for m in re.findall(r"^import (\S+)", s, re.M) if not re.match(r"Mathlib(\.|$)", m)} - {d.replace("/", ".") for d in deps[f]}
    if other: sys.exit(f"FAIL: {f} imports {other}")
    for d in deps[f]: visit(d)
    stamp[f] = sha(base + s + "".join(stamp[d] for d in deps[f])); order.append(f)
def unsound(log):
    axioms = re.findall(r"depends on axioms: \[(.*?)\]", log, re.S)
    return re.search(r"(?m)^(?:\S+:\d+:\d+: )?error\b|sorry", log) or any(set(re.split(r",\s*", a)) - {"propext", "Classical.choice", "Quot.sound"} for a in axioms)
def run(f):
    out = ".out/" + f; os.makedirs(os.path.dirname(out), exist_ok=True)
    for e in (".olean", ".stamp"):
        if os.path.exists(out + e): os.remove(out + e)
    clock = f"/usr/bin/time -l -o {out}.time " if sys.platform == "darwin" else ""
    t = time.time()
    p = subprocess.run(["bash", "-c", f"{clock}{shlex.quote(LEAN)} -j1 {memory} {' '.join(OPTIONS)} -DElab.async=false -o {out}.olean {f}.lean > {out}.log 2>&1"],
                       env=dict(os.environ, LEAN_PATH=path, LEAN_NUM_THREADS="1"), stdin=subprocess.DEVNULL)
    log = read(out + ".log"); sec = re.search(r"([\d.]+) real", read(out + ".time")); sec = float(sec[1]) if sec else time.time() - t
    bad = unsound(log) or "--ledger" not in sys.argv and log != read(AUDITS[f]) if f in AUDITS else log.strip()
    if p.returncode or not os.path.exists(out + ".olean") or bad: return f, log or "no output", sec
    open(out + ".stamp", "w").write(stamp[f]); return f, "", sec
targets = [a.removesuffix(".lean") for a in sys.argv[1:] if not a.startswith("--")] or list(AUDITS)
sys.setrecursionlimit(10000)
for f in targets: visit(f)
hits = [h for f in order for h in scan(f) if h not in ALLOW]
if hits: sys.exit("FAIL: " + "; ".join(hits))
print(f"{len(order)} sources scanned, no hit", flush=True)
if "--scan" in sys.argv: sys.exit()
if not glob.glob(packs + "/mathlib/.lake/build/lib/lean/Mathlib.olean"): sys.exit(f"FAIL: no compiled mathlib in {packs}")
if outside:
    digest = sha("".join(f"{p} {sha(read(three + '/' + p))}\n" for p in ("build.py", "replay/build.tsv")))
    if digest != DIGEST: sys.exit(f"FAIL: {three} is not the fixed commit of the package on degree three (digest {digest})")
    for c in ("verify", "audit"):
        if subprocess.run([sys.executable, three + "/build.py", c], env=dict(os.environ, LEAN_PACKAGE_DIR=packs)).returncode: sys.exit(f"FAIL: {three}/build.py {c}")
path = ":".join([os.path.abspath(".out")] + ([three + "/.out"] if outside else []) + sorted(d + ".lake/build/lib/lean" for d in glob.glob(packs + "/*/")))
done = {f for f in order if read(f".out/{f}.stamp") == stamp[f] and os.path.exists(f".out/{f}.olean")}
print(f"{len(order)} files, {len(done)} already built", flush=True)
started, times, fails, last = set(done), [], [], time.time()
t0 = last
with cf.ThreadPoolExecutor(int(os.environ.get("JOBS", 1))) as ex:
    run_ = {}
    while len(done) < len(order):
        if not fails or "--keep-going" in sys.argv:
            for f in order:
                if f not in started and all(d in done for d in deps[f] if d not in OUTSIDE): started.add(f); run_[ex.submit(run, f)] = f
        if not run_: break
        for r in cf.wait(run_, return_when=cf.FIRST_COMPLETED)[0]:
            del run_[r]; f, err, sec = r.result(); times.append((sec, f))
            if err: fails.append(f); print(f"== {f}\n{err[:3000]}", flush=True)
            else: done.add(f)
        if time.time() - last > 60: last = time.time(); print(f"{len(done)} of {len(order)} files, {last - t0:.0f} s", flush=True)
if times:
    print(f"built {len(times) - len(fails)} files in {time.time() - t0:.0f} s; their times add up to {sum(t for t, _ in times):.0f} s; slowest: " + ", ".join(f"{f} {t:.0f}" for t, f in sorted(times)[-5:][::-1]))
if fails: sys.exit("FAIL: " + " ".join(fails))
if "--ledger" in sys.argv:
    rows = []
    for f in order:
        c = read(f".out/{f}.time"); m = [re.search(r"([\d.]+)\s+" + w, c) for w in ("real", "peak memory footprint", "maximum resident set size")]
        if not all(m): sys.exit(f"FAIL: no measurement of {f}")
        rows.append(f"{hashlib.sha256(open(f + '.lean', 'rb').read()).hexdigest()}  {float(m[0][1]):6.1f}  {int(m[1][1]) / 1e9:5.2f}  {int(m[2][1]) / 1e9:5.2f}  {f}.lean")
    open("ledger.txt", "w").write("sha256 of the source, seconds, peak footprint GB, peak resident GB, file\n" + "\n".join(sorted(rows, key=lambda r: r.split()[-1])) + "\n")
    for a, p in AUDITS.items():
        if a in order: open(p, "w").write(read(f".out/{a}.log"))
for a in AUDITS:
    if a in order: print(read(f".out/{a}.log"))
