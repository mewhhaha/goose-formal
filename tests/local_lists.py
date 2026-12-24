"""Run a compiled function with a growing local array, and break its code in ways that must not give an answer."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from loop_limits import compiled, trips
from trusted import kernel, loops

TYPES = "W.Column{8n, 0n, W.Word{}, W.Column{16n, 1n, W.Word{}, W.Unknown{}}}"
YES, NO, FAULT = "S.bit(True{})", "S.bit(False{})", "S.Fault{}"


def swapped(code, old, new, count=0):
    assert old in code, old
    return code.replace(old, new, count or -1)


def broken(code):
    """The code with one mistake each."""
    setup = re.search(r"W\.OpenList\{(\d+)n, (\d+)n, (\d+)n, (\d+)n, (\d+)n, (\d+)n, 1n, ", code)
    copy, header, block, low, size, none = setup.groups()
    fields = lambda *xs, count=1: "W.OpenList{" + ", ".join(f"{x}n" for x in (*xs, count)) + ", "
    push = code.rindex("W.Store64{}")
    after = lambda old, new: code[:push] + swapped(code[push:], old, new, 1)
    return {
        "channel is not given back": swapped(code, "W.WriteChannels{}", "W.Drop{}"),
        "stack pointer given back as the channel": swapped(code, "W.ReadChannels{}", "W.ReadSP{}"),
        "frame is not given back": swapped(code, "W.WriteFrame{}", "W.Drop{}").replace("W.Drop{}", "W.WriteFrame{}", 1),
        "no literal element": swapped(code, setup[0], fields(copy, header, block, low, size, none, count=0)),
        "address of the header in another local": swapped(code, setup[0], fields(copy, block, header, low, size, none)),
        "copy is not the header": swapped(code, setup[0], fields(none, header, block, low, size, copy)),
        "tag of the header": after("W.Load32{20n}", "W.Load32{16n}"),
        "length is not stored": after("W.Store32{4n}", "W.Store32{0n}"),
        "cursor is stored as the length": after("W.Store32{0n}", "W.Store32{4n}"),
        "length grows by nothing": code[:push].rpartition("W.True32{}")[0] + "W.False32{}" + code[:push].rpartition("W.True32{}")[2] + code[push:],
        "room for four bytes": code[:push].rpartition("W.Const64{8n}")[0] + "W.Const64{4n}" + code[:push].rpartition("W.Const64{8n}")[2] + code[push:],
        "elements of four bytes": swapped(code, "W.Small32{3n}", "W.Small32{2n}"),
        "half of an element": code[:push] + "W.Store32{0n}" + code[push + len("W.Store64{}"):],
    }


def steps(*parts):
    """Code from instructions, and pairs of a kind of block and its content."""
    out = "W.End{}"
    for part in reversed(parts):
        out = f"W.Step{{W.{part}, {out}}}" if type(part) is str else f"W.{part[0]}{{{steps(*part[1])}, {out}}}"
    return out


def cursors():
    """Push 5 in a loop and 7 behind it, with a fresh cursor and with one from before the loop.

    The old cursor waits on the operand stack, below a block or a guard
    that contains the loop. It would put the 7 in the place of the 5.
    """
    get, put, last = lambda i: f"Get{{{i}n}}", lambda i: f"Set{{{i}n}}", "Store32{4n}"
    cursor = [get(1), "Load32{8n}", "Load32{0n}"]
    ends = [*cursor, "Const64{8n}", "Wrap64{}", "Add32{}", put(7), get(1), "Load32{4n}", "True32{}", "Add32{}", put(8)]
    finish = [get(1), "Load32{8n}", get(7), "Store32{0n}", get(1), get(8), last]
    push = lambda x: [*ends, *cursor, f"Const64{{{x}n}}", "Store64{}", *finish]
    groups = ", ".join(f"W.Groups{{{i}n, 0n}}" for i in (1, 2, 3))
    start = ["ReadFrame{}", "Tee{1n}", "Small32{24n}", "Add32{}", "WriteFrame{}", "ReadChannels{}", put(2),
             f"OpenList{{1n, 1n, 3n, 4n, 5n, 6n, 0n, [1n], {groups}}}", "ListReady{1n, 5n, 3n}"]
    rounds = ("Block", [("Loop", [get(9), "BrIf{1n}", *push(5), "True32{}", put(9), "Br{0n}"])])
    index = [get(1), "Load64{}", "Wrap64{}", "Const64{0n}", "Wrap64{}", "Small32{3n}", "Shl32{}", "Add32{}", "Load64{}", put(10)]
    finally_ = [*index, get(2), "WriteChannels{}", get(1), "WriteFrame{}", get(10)]
    late = ["Const64{7n}", "Store64{}"]
    # The new ends of the array are computed after the loop, so that only the cursor is old.
    return {
        "fresh": steps(*start, rounds, *push(7), *finally_),
        "below a block": steps(*start, *cursor, rounds, *ends, *late, *finish, *finally_),
        "below a guard": steps(*start, *cursor, "True32{}", ("IfVoid", [rounds]), *ends, *late, *finish, *finally_),
        "opened twice": steps(*start, rounds, *push(7), get(2), "WriteChannels{}", get(1), "WriteFrame{}", *start[1:], rounds, *push(7), *finally_),
        "in a guard": steps(*start, "True32{}", ("IfVoid", [rounds]), *push(7), *finally_),
    }


def fixture(goosew):
    index, codes = compiled(goosew, Path(__file__).with_suffix(".goose"), ["reaches"])
    main = index["reaches"]
    code, width = codes[main], loops.local_width(codes[main])

    def run(name, types, start, limits):
        rows = ", ".join(f"[{element}n, {kind}n]" for element, kind in types)
        record = (f"W.Record{{4096n, 0n, W.Cell{{0n, W.Inline{{W.Rows{{8192n, 32n, {TYPES}, [{rows}]}}}}, W.Unknown{{}}}}}}")
        return (f"W.listing({name}(), W.SetAt{{1n, W.Long{{{start}n}}, W.SetAt{{0n, {record}, W.BaseLocals{{}}}}}}, "
                f"4096n, {width}n, {limits}, W.NoCallee{{}})")

    one = lambda outer, inner: trips((outer, [(inner, [])]))
    chain, cycle = [(1, 1), (2, 1), (0, 6)], [(1, 1), (0, 1)]
    cases = [(run("code", *case), value) for case, value in [
        ((chain, 0, one(4, 4)), YES), ((cycle, 0, one(3, 3)), NO), ((cycle, 1, one(3, 3)), NO),
        (([(1, 6)], 0, one(2, 2)), YES), (([(0, 1)], 0, one(2, 2)), NO),
        # A read outside the types, and limits with one round too few.
        (([(1, 1)], 0, one(2, 2)), FAULT), ((cycle, 2, one(3, 3)), FAULT),
        ((cycle, 0, one(2, 3)), FAULT), ((cycle, 0, one(3, 2)), FAULT), ((cycle, 0, trips((3, []))), FAULT),
    ]]
    changes = broken(code)
    texts = {f"broken{i}": text for i, text in enumerate(changes.values())}
    assert len({code, *texts.values()}) == 1 + len(changes)
    cases += [(run(name, cycle, 0, one(3, 3)), FAULT) for name in texts]
    fresh, *old = cursors().values()
    texts |= {"fresh": fresh, **{f"old{i}": text for i, text in enumerate(old)}}
    lone = lambda name: (f"W.listing({name}(), W.SetAt{{9n, W.Flag{{False{{}}}}, W.SetAt{{0n, W.Long{{1n}}, W.BaseLocals{{}}}}}}, "
                         f"4096n, 11n, {trips((2, []))}, W.NoCallee{{}})")
    cases += [(lone("fresh"), "S.word(5n)"), *((lone(f"old{i}"), FAULT) for i in range(len(old)))]
    parts = ["import Base\nimport ./Semantics.bend as S\nimport ./Wasm.bend as W\n"]
    parts += [f"def callee{i}() -> W.Code:\n  {text}\n" for i, text in codes.items() if i != main]
    parts += [f"def {name}() -> W.Code:\n  {text}\n" for name, text in {"code": code, **texts}.items()]
    parts += [f"law case{i}: {{{left} == {right} : S.Value}}\ndef case{i}(): {{==}}\n" for i, (left, right) in enumerate(cases)]
    with tempfile.TemporaryDirectory() as tmp:
        for path in (ROOT / "src").glob("*.bend"):
            (Path(tmp) / path.name).write_bytes(path.read_bytes())
        (Path(tmp) / "Cases.bend").write_text("\n".join(parts))
        result = subprocess.run(["bend", "Cases.bend"], cwd=tmp, capture_output=True, text=True)
        assert result.returncode == 0 and "ALL PROOFS CHECK" in result.stdout, (result.stdout + result.stderr)[:3000]
    print(f"Ran {len(cases) - len(changes) - len(old)} cases with a local array and refused {len(changes) + len(old)} broken programs")
    copied()
    operands()


def copied():
    """Run a function that asks a table first, with the compiled copy of the loops of its callee."""
    done = subprocess.run([sys.executable, ROOT / "gooxedo", "goals", Path(__file__).with_suffix(".goose"), "guarded", "--library",
                           "--wasm", "-O2"], check=True, capture_output=True, text=True)
    folder = Path(done.stdout.split()[-1])
    try:
        # Keep the definitions of the target, without its open goals.
        text = (folder / "Target.bend").read_text()
        (folder / "Code.bend").write_text(text[:text.index("\nlaw linkage")])
        limits, = set(re.findall(r"inputs\([^)]*\), m, (.*?)\) == G\.eval", text))
        chain, cycle = "[[0n, 1n, 1n], [0n, 2n, 1n], [0n, 0n, 6n]]", "[[0n, 1n, 1n], [0n, 0n, 1n]]"
        cases = [(chain, "[]", 0, YES), (cycle, "[]", 1, NO), (cycle, "[[0n, 0n]]", 0, NO), (cycle, "[[0n, 2n]]", 0, YES),
                 (chain, "[[0n, 1n]]", 0, NO), (chain, "[[0n, 1n]]", 1, YES), (chain, "[]", 3, FAULT)]
        parts = ["import Base", *(f"import ./{name}.bend as {short}" for name, short in
                                  [("Semantics", "S"), ("Wasm", "W"), ("Goose", "G"), ("Capture", "C"), ("Code", "T")])]
        for i, (types, nodes, start, value) in enumerate(cases):
            given = f"{types}, {nodes}, {start}n"
            bound = limits.replace("S.rows(p0)", f"S.rows({types})")
            parts.append(f"law machine{i}: {{W.listing(T.code(), T.inputs({given}, 4096n, 8192n, 12288n), 4096n, {bound}) == {value} : S.Value}}\n"
                         f"def machine{i}(): {{==}}\n"
                         f"law source{i}: {{G.eval(C.tree(), C.inputs({given}), S.Exact{{}}) == {value} : S.Value}}\ndef source{i}(): {{==}}")
        (folder / "Cases.bend").write_text("\n".join(parts) + "\n")
        result = subprocess.run(["bend", "Cases.bend"], cwd=folder, capture_output=True, text=True)
        assert result.returncode == 0 and "ALL PROOFS CHECK" in result.stdout, (result.stdout + result.stderr)[:3000]
    finally:
        shutil.rmtree(folder)
    print(f"Ran {len(cases)} cases of a function that contains a copy of its callee's loops")


def operands():
    """The audit wants a local of its own for every value that the rules follow."""
    good = [9, 8, 10, 11, 9, 14, 1, 62, 12, *[5, 24] * 3]
    assert kernel.list_setup(*good)
    for at, wrong in [(0, 10), (0, 11), (0, 14), (1, 10), (2, 11), (3, 14), (4, 8), (4, 14), (5, 10), (0, 128), (3, 200),
                      (6, 2), (7, 128), (10, 130)]:
        assert not kernel.list_setup(*good[:at], wrong, *good[at + 1:]), (at, wrong)
    assert not kernel.list_setup(*good[:7], *good[9:]) and not kernel.list_setup(*good[:7], *[1] * 5, *good[9:])
    assert kernel.list_locals(8, 9, 10) and not any(kernel.list_locals(*xs) for xs in [(8, 8, 9), (8, 9, 9), (8, 9, 8), (128, 1, 2)])


if __name__ == "__main__":
    fixture(os.environ["GOOSEW"])
