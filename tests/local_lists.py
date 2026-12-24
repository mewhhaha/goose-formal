"""Run a compiled function with a growing local array, and break its code in ways that must not give an answer."""
import os
from pathlib import Path
import re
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
    print(f"Ran {len(cases) - len(changes)} cases with a local array and refused {len(changes)} broken programs")
    operands()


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
