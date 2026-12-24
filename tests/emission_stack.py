"""State the stack that every callee of an instruction writer can use."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from forged_operands import code

WORD = "W.Column{0n, 0n, W.Word{}, W.Unknown{}}"
EVENT = "W.Column{0n, 0n, W.Dword{}, W.Column{4n, 1n, W.Dword{}, W.Column{8n, 2n, W.Byte{}, W.Unknown{}}}}"
FIELDS = ((0, f"W.Header{{0n, W.Rows{{0n, 9n, W.Reserved{{{EVENT}}}, Nil{{}}}}}}"), (4, "W.Flag{False{}}"),
          (5, "W.Header{0n, W.Packed{0n, 0n, Nil{}}}"), (9, f"W.Header{{0n, W.Rows{{0n, 8n, W.Reserved{{{WORD}}}, [[5n]]}}}}"),
          (40, f"W.Header{{0n, W.Rows{{0n, 8n, W.Reserved{{{WORD}}}, [[6n], [7n]]}}}}"), (115, "W.Long{1n}"))
KEYS = "[0n, 1n, 2n, 3n, 4n, 25n]"
BASE, END = 2, 3
OPEN = [("ReadFrame",), ("Tee", BASE), ("Small32", 16), ("Add32",), ("Tee", END), ("Drop",), ("Get", END), ("WriteFrame",)]
CLOSE = [("Get", BASE), ("WriteFrame",)]
SET = [("ReadFrame",), ("Set", BASE), ("Get", BASE), ("Small32", 48), ("Add32",), ("WriteFrame",)]
RAISE = [("Get", BASE), ("Small32", 48), ("Add32",), ("WriteFrame",)]


def record():
    cells = "W.Unknown{}"
    for at, value in reversed(FIELDS):
        cells = f"W.Cell{{{at}n, {value}, {cells}}}"
    return f"W.Record{{0n, 0n, {cells}}}"


def result():
    """The same record as a value. No byte was written."""
    parts = ("S.table(Nil{})", "S.bit(False{})", "S.Good{S.Buffer{Nil{}, Nil{}}}", "S.table([[5n]])",
             "S.table([[6n], [7n]])", "S.word(1n)")
    term = "S.blank()"
    for key, part in reversed(list(zip((0, 1, 2, 3, 4, 25), parts, strict=True))):
        term = f"S.put({key}n, {part}, {term})"
    return term


def around(before, body, after, arity=0):
    """Call a body between two runs of instructions."""
    middle = f"W.Call{{W.Groups{{0n, 0n}}, {arity}n, {body}, {code(*after)}}}"
    text = code(*before)
    head, end = text.rsplit("W.End{}", 1)
    assert not end.strip("}")
    return head + middle + end


def bodies():
    """A body and the bytes of stack that its receipt has to state."""
    small, wild = code(*OPEN, *CLOSE), code(*SET, *CLOSE)
    yield small, 48
    yield wild, 48
    yield around(OPEN, small, CLOSE), 48
    # Two live frames of 48 bytes, or 16 and 48.
    yield around(SET, wild, CLOSE), 96
    yield around(OPEN, wild, CLOSE), 64
    yield around(SET, small, CLOSE), 64
    # The known prologue, and then more than it reserves.
    for more in (RAISE, [*RAISE, *CLOSE]):
        yield around(OPEN, code(*OPEN, *more, *CLOSE), CLOSE), 64
    # The local that ends the frame changes before the pointer is raised.
    early = [*OPEN[:-2], ("Get", BASE), ("Small32", 40), ("Add32",), ("Set", END), *OPEN[-2:]]
    yield around(OPEN, code(*early, *CLOSE), CLOSE), 64
    unused = [*OPEN[:-2], *RAISE]
    yield around(OPEN, code(*unused, *CLOSE), CLOSE), 64
    # A pointer write inside a loop can run more than once.
    loop = code(*OPEN).replace("W.End{}", f"W.Loop{{{code(*CLOSE)}, W.End{{}}}}")
    yield around(OPEN, loop, CLOSE), 64


def prove(work, laws, library=ROOT / "src"):
    for path in library.glob("*.bend"):
        (work / path.name).write_bytes(path.read_bytes())
    (work / "Stack.bend").write_text("\n".join(["import Base", "import ./Semantics.bend as S", "import ./Wasm.bend as W",
                                                 "import ./Encode.bend as E", *laws]) + "\n")
    out = subprocess.run(["bend", "Stack.bend"], cwd=work, capture_output=True, text=True)
    return out.returncode == 0 and "ALL PROOFS CHECK" in out.stdout, out.stdout + out.stderr


def verify(library=ROOT / "src"):
    cases = list(bodies())
    laws = [f"def stated{at}() -> {{E.scratch({body}) == {size}n : Nat}}:\n  {{==}}" for at, (body, size) in enumerate(cases)]
    # The runner gives a caller and its callee a frame region each, so it
    # accepts two frames of 48 bytes. The receipt has to state both.
    sites = "[W.Bytes{W.Groups{0n, 0n}, 0n}]"
    state = f"W.SetAt{{1n, W.Long{{9n}}, W.SetAt{{0n, {record()}, W.BaseLocals{{}}}}}}"
    # A pointer write takes two visits of the runner. A block without a
    # call takes one, so the compiled bodies have some to spare.
    spare = ("Block", [("Get", 0), ("Drop",)] * 6)
    buffer = [spare, ("Get", 0), ("Small32", 5), ("Add32",), ("Load32", 0)]
    for at, (frame, size) in enumerate(((OPEN, 48), (SET, 96))):
        whole = around([*frame, *buffer], code(*frame, *CLOSE), CLOSE, 1)
        laws.append(f"def runs{at}() -> {{W.run_emission({whole}, {state}, 0n, {sites}, {KEYS}, 11n) == {result()} : S.Value}}:\n  {{==}}")
        laws.append(f"def needs{at}() -> {{E.scratch({whole}) == {size}n : Nat}}:\n  {{==}}")
    with tempfile.TemporaryDirectory() as work:
        good, out = prove(Path(work), laws, library)
    assert good, out[:3000]
    print("The receipt states the stack of", len(cases) + 2, "bodies with callees")


if __name__ == "__main__":
    verify()
