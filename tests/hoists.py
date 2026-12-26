"""Check the loads that the compiler moves, then break its alias rules."""
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from trusted import hoists


# The program's answer, the current optimized answer and the observer's reason.
REGRESSIONS = (
    ("results", ["924"], ["1224"], "across pop at"),
    ("bindings", ["924"], ["1224"], "across pop at"),
    ("defer", ["2", "3"], ["1", "3"], "used outside its loop"),
    ("defer_loop", ["4", "3"], ["2", "3"], "used outside its loop"),
    ("defer_pointer", ["7", "8", "6"], ["1", "2", "6"], "copied outside its loop"),
)


def name(ir, function):
    symbol = ir["symbols"][ir["nodes"][function]["symbol"]]
    return ir["tokens"][symbol["name_token"]]["text"]


def execute(compiler, binary, runner=None):
    if runner is None:
        runner = compiler.parents[2] / "scripts/run_wasm.mjs"
    return subprocess.run(["node", runner, binary], stdin=subprocess.DEVNULL, check=True,
                          capture_output=True, text=True, timeout=60).stdout.split()


def ordinary(work, compiler, source, level, runner=None):
    """Run the compiler without inserting the load observer."""
    binary = Path(tempfile.mkdtemp(dir=work)) / "plain.wasm"
    subprocess.run([compiler, "--no-daemon", "--stdlib", compiler.parent / "stdlib", level, source, "-o", binary],
                   check=True, stdout=subprocess.DEVNULL)
    return execute(compiler, binary, runner)


def reference(work, compiler, source):
    """The compiler moves no loads at -O0."""
    return ordinary(work, compiler, source, "-O0")


def check_fixes(work, compiler):
    """Exercise a candidate release without relying on the pinned observer or accepting its stale answers."""
    compiler = Path(compiler).resolve()
    # Release archives ship the runner alongside the compiler.
    bundled = compiler.with_name("run_wasm.mjs")
    runner = bundled if bundled.is_file() else None
    failures = []
    for case, expected, _, _ in REGRESSIONS:
        source = HERE / f"hoist_{case}.goose"
        for level in ("-O0", "-O2"):
            answer = ordinary(work, compiler, source, level, runner)
            print(source.name, level, *answer)
            if answer != expected:
                failures.append(f"{source.name} {level} gave {answer}, expected {expected}")
    if failures:
        raise SystemExit("\n".join(failures))


def compile_program(work, compiler, observer, source, mutant=0, flags=()):
    folder = Path(tempfile.mkdtemp(dir=work))
    ir, events, _ = hoists.observe(folder, compiler, observer, source, flags, mutant)
    return ir, events, folder / "observed.wasm"


def verdicts(ir, events):
    """Check every site separately and name the enclosing function."""
    checker = hoists.Check(ir)
    accepted, refused = {}, {}
    for site in sorted({tuple(e[1:5]) for e in events if e[0] != hoists.USE}):
        function = name(ir, site[0])
        try:
            accepted.setdefault(function, set()).update(checker.loop(*site))
        except ValueError as error:
            refused[function] = str(error)
    return accepted, refused


def refuses(ir, events, message):
    try:
        hoists.check(ir, events)
    except ValueError as error:
        assert message in str(error), error
    else:
        raise AssertionError(f"accepted a changed program, expected {message!r}")


def separate(work, compiler, observer):
    source = HERE / "hoists.goose"
    expected = reference(work, compiler, source)
    for flags in ((), ("--wasm-memory64",)):
        ir, events, binary = compile_program(work, compiler, observer, source, flags=flags)
        assert execute(compiler, binary) == expected, "optimization changed a result"
        assert hoists.check(ir, events)["loads"] >= 9
        accepted, refused = verdicts(ir, events)
        assert not refused
        for function, rule in (("locals", "slots"), ("older", "older"), ("kinds", "kinds"),
                               ("spare", "spare"), ("private", "private")):
            assert rule in accepted[function], (function, accepted)

    # Change one fact at a time in the checked tree. The moved loads are
    # the same, so each change removes the reason for one of them.
    def push(ir, function):
        inside = hoists.Check(ir)
        loop = next(e[2] for e in events if e[0] != hoists.USE and name(ir, e[1]) == function)
        return next(n for n in ir["nodes"] if n["kind"] == hoists.CALL and inside.enclosed(n["id"], loop)
                    and n["symbol"] >= 0 and inside.text(ir["symbols"][n["symbol"]]["name_token"]) == "push")

    def moved(ir, function):
        return next(e for e in events if e[0] != hoists.USE and name(ir, e[1]) == function)

    ir, events, _ = compile_program(work, compiler, observer, source)
    changed = deepcopy(ir)
    changed["nodes"][push(changed, "locals")["first"]]["symbol"] = moved(ir, "locals")[3]
    refuses(changed, events, "across push at")
    changed = deepcopy(ir)
    changed["symbols"][moved(ir, "older")[3]]["flags"] &= ~hoists.PARAMETER
    refuses(changed, events, "across push at")
    changed = deepcopy(ir)
    changed["tokens"][changed["symbols"][push(changed, "spare")["symbol"]]["name_token"]]["text"] = "clear"
    refuses(changed, events, "clear of its container")
    outside = next(n["id"] for n in ir["nodes"] if n["kind"] == hoists.NAME and n["symbol"] == moved(ir, "locals")[3]
                   and not hoists.Check(ir).enclosed(n["id"], moved(ir, "locals")[2]))
    event = next(e for e in events if e[0] == hoists.USE and e[3] == moved(ir, "locals")[3])
    refuses(ir, [*events, [hoists.USE, event[1], outside, *event[3:]]], "used outside its loop")
    print("Accepted loads moved across separate writes and refused four changes to them.")


def aliases(work, compiler, observer):
    source = HERE / "hoist_aliases.goose"
    expected = reference(work, compiler, source)
    ir, events, binary = compile_program(work, compiler, observer, source)
    hoists.check(ir, events)
    assert execute(compiler, binary) == expected, "optimization changed a result"
    # Treat every receiver as disjoint, ignore new bindings, and call any
    # function. The program must go wrong and the checker must say where.
    for mutant, functions in ((1, {"same", "element"}), (2, {"fresh"}), (3, {"call"})):
        ir, events, binary = compile_program(work, compiler, observer, source, mutant)
        _, refused = verdicts(ir, events)
        assert functions <= set(refused), (mutant, refused)
        try:
            result = execute(compiler, binary)
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
            result = None
        assert result != expected, f"broken rule {mutant} had no effect"
        refuses(ir, events, "load moved across")
    print("Refused loads moved across aliasing writes by three broken compilers.")

    # The pinned compiler itself gets these wrong.
    for case, expected, wrong, message in REGRESSIONS:
        source = HERE / f"hoist_{case}.goose"
        ir, events, binary = compile_program(work, compiler, observer, source)
        refuses(ir, events, message)
        assert reference(work, compiler, source) == expected and execute(compiler, binary) == wrong
    print("Refused five programs that the pinned compiler itself miscompiles.")


def laws(work):
    folder = work / "laws"
    folder.mkdir()
    code = {unit: (HERE.parent / "src" / unit).read_text() for unit in hoists.LIBRARIES}
    code["Verify.bend"] = hoists.proofs()
    # Drop the frame condition, let a store hit the first cell, forget
    # the bound on a slot, and compare a cell's kind with itself.
    for unit, old, new, where in (
            ("Hoists.bend", "Frame(ws,width,at) & more(", "Unit & more(", "advance"),
            ("Hoists.bend", "case 1n+n: Apart(i,at) & Miss(n,i,1n+at)", "case 1n+n: Unit & Miss(n,i,1n+at)", "kept"),
            ("Separate.bend", "within: Le(1n+i,size(xs,j))) ->\n  H.Miss(size(xs,k)",
             "within: Le(i,size(xs,j))) ->\n  H.Miss(size(xs,k)", "slots"),
            ("Separate.bend", "no: H.Apart(H.read(i,map),t), typed", "no: H.Apart(H.read(i,map),1n+t), typed", "kinds")):
        assert code[unit].count(old) == 1, old
        for path, text in code.items():
            (folder / path).write_text(text.replace(old, new) if path == unit else text)
        result = subprocess.run(["bend", unit, "--verdict"], cwd=folder, capture_output=True, text=True)
        output = result.stdout + result.stderr
        assert result.returncode and f"Location: {where}" in output, output
    print("Rejected four weakened storage laws.")


def programs(work, compiler, selfhost, cc):
    observer = hoists.build(selfhost, work, compiler, cc)
    for case in (separate, aliases):
        case(work, compiler, observer)


def check(work, compiler, selfhost, cc=None):
    compiler, selfhost = Path(compiler).resolve(), Path(selfhost).resolve()
    cc = cc or os.environ.get("CC", "clang")
    laws(work)
    # The command checks the real laws and both builds of the compiler.
    command = [sys.executable, HERE.parent / "gooxedo", "hoists", selfhost, "--cc", cc]
    with ThreadPoolExecutor(2) as pool:
        build = pool.submit(subprocess.run, command, env=dict(os.environ, GOOSEW=str(compiler)),
                            stdout=subprocess.PIPE, text=True, check=True)
        pool.submit(programs, work, compiler, selfhost, cc).result()
        output = build.result().stdout.splitlines()
    report = json.loads(Path(output[-1]).read_bytes())
    assert set(report["runs"]) == set(hoists.PROFILES) and report["proof_sha256"]
    for run in report["runs"].values():
        assert run["cached"] and run["views"] and run["uses"]
    print(*output[:2], sep="\n")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        if len(sys.argv) != 3:
            raise SystemExit("usage: hoists.py GOOSEW SELFHOST | hoists.py --check-fixes GOOSEW")
        if sys.argv[1] == "--check-fixes":
            check_fixes(Path(directory), sys.argv[2])
        else:
            check(Path(directory), sys.argv[1], sys.argv[2])
