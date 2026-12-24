"""Nested calls of a query with a stack frame, on small compiled bodies that break one rule each."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SELF = "W.Groups{5n,0n}"


def code(*items):
    """A body from instructions, and from blocks that still need the code after them."""
    text = "W.End{}"
    for item in reversed(items):
        text = item(text) if callable(item) else f"W.Step{{W.{item},{text}}}"
    return text


def call(tail):
    return f"W.Call{{{SELF},2n,W.End{{}},{tail}}}"


def either(yes, no):
    return lambda tail: f"W.IfElse{{{code(*yes)},{code(*no)},{tail}}}"


def query(size=64, before=(), arguments=("Get{1n}", "Get{1n}"), after=("Set{4n}",), last=("True32{}", "Set{4n}"),
          close=("Get{2n}", "WriteFrame{}")):
    """Unless both numbers are the same, ask again with the second one twice."""
    return code(*before, "ReadFrame{}", "Tee{2n}", f"Small32{{{size}n}}", "Add32{}", "WriteFrame{}",
                "Get{0n}", "Get{1n}", "Ne64{}", either((*arguments, call, *after), last), *close, "Get{4n}")


def again(*nested):
    """Leave a step to the entry, and run another one in the nested call."""
    return "Get{0n}", "Get{1n}", "Ne64{}", either(("Get{2n}", "WriteFrame{}"), nested)


def helper(*items):
    """A call of another function, whose body starts with these."""
    return lambda tail: f"W.Call{{W.Groups{{6n,0n}},0n,{code(*items, 'True32{}')},{tail}}}"


def marker(tail):
    return f"W.Loop{{W.Block{{W.End{{}},W.End{{}}}},{tail}}}"


GOOD = query()
CASES = [
    ("one nested call", GOOD, 2, "S.bit(True{})"),
    ("no nested call", GOOD, 1, "S.bit(True{})", 1),
    ("a call too few", GOOD, 1, None),
    ("another answer", query(last=("False32{}", "Set{4n}")), 2, "S.bit(False{})"),
    ("a number as the answer", query(last=("Const64{5n}", "Set{4n}")), 2, "S.word(5n)"),
    ("the constant -1 as the answer", query(last=("Boundary64{True{},0n}", "Set{4n}")), 2, "S.Good{S.Limit{True{},0n}}"),
    ("an answer of 32 bits", query(last=("Small32{5n}", "Set{4n}")), 2, None),
    ("a frame that stays below a number", query(last=("Const64{5n}", "Set{4n}"), close=again()), 2, None),
    ("a frame that stays below a constant", query(last=("Boundary64{True{},0n}", "Set{4n}"), close=again()), 2, None),
    ("another stack pointer below a number",
     query(last=("Const64{5n}", "Set{4n}"), close=("True32{}", "WriteSP{}", "Get{2n}", "WriteFrame{}")), 2, None),
    ("the frame of the callee as a number", query(last=("Get{2n}", "Extend32{}", "Set{4n}")), 2, None),
    ("a smaller frame", query(size=56), 2, "S.bit(True{})"),
    ("a nested call that keeps its frame", query(close=again()), 2, None),
    ("the same in the entry", query(close=()), 1, None, 1),
    ("a nested call that only moves its frame", query(close=again("Get{2n}", "Small32{8n}", "Add32{}", "WriteFrame{}")), 2, None),
    ("the frame of the caller as an argument", query(arguments=("Get{1n}", "Get{2n}")), 2, None),
    ("the frame of the callee as an ignored answer",
     query(after=("Drop{}", "True32{}", "Set{4n}"), last=("Get{2n}", "Set{4n}")), 2, None),
    ("a flag as an ignored answer", query(after=("Drop{}", "True32{}", "Set{4n}")), 2, "S.bit(True{})"),
    ("another stack pointer after the call", query(close=("True32{}", "WriteSP{}", "Get{2n}", "WriteFrame{}")), 2, None),
    # A helper runs in the frame of its caller. It cannot close that frame
    # with the loop around an empty block that marks a nested body.
    ("a helper", query(last=(helper("True32{}", "Drop{}"), "Set{4n}")), 2, "S.bit(True{})"),
    ("a helper with a marker", query(last=(helper("True32{}", "Drop{}", marker), "Set{4n}"), close=()), 1, None, 1),
    ("the same with its frame closed", query(last=(helper("True32{}", "Drop{}", marker), "Set{4n}")), 2, None),
    ("a helper that starts with a marker", query(last=(helper(marker), "Set{4n}")), 2, None),
    ("a marker in the query", query(last=(marker, "True32{}", "Set{4n}")), 2, None),
    ("a call after the frame is closed", query(arguments=("Get{2n}", "WriteFrame{}", "Get{1n}", "Get{1n}")), 2, None),
    ("the other stack pointer as an argument", query(arguments=("Get{1n}", "ReadSP{}")), 2, None),
    # The caller has to have its own frame when it calls.
    ("a call without a frame", code("Get{0n}", "Get{1n}", "Ne64{}", either(
        ("Get{1n}", "Get{1n}", call, "Set{4n}"), ("True32{}", "Set{4n}")), "Get{4n}"), 2, None),
]


def check():
    parts = ["import Base\nimport ./Semantics.bend as S\nimport ./Wasm.bend as W\n"]
    for i, (_, body, calls, answer, *start) in enumerate(CASES):
        first = start[0] if start else 7
        locals_ = f"W.SetAt{{1n,W.Long{{1n}},W.SetAt{{0n,W.Long{{{first}n}},W.BaseLocals{{}}}}}}"
        run = f"W.limited_frames({body},{locals_},4096n,{SELF},2n,{calls}n,1n)"
        parts.append(f"law case{i}: {{{run} == {answer or 'S.Fault{}'} : S.Value}}\ndef case{i}(): {{==}}\n")
    with tempfile.TemporaryDirectory() as tmp:
        for path in (ROOT / "src").glob("*.bend"):
            (Path(tmp) / path.name).write_bytes(path.read_bytes())
        (Path(tmp) / "Cases.bend").write_text("\n".join(parts))
        result = subprocess.run(["bend", "Cases.bend"], cwd=tmp, capture_output=True, text=True)
        assert result.returncode == 0 and "ALL PROOFS CHECK" in result.stdout, (result.stdout + result.stderr)[:3000]
    print(f"Ran {len(CASES)} compiled queries with stack frames")


if __name__ == "__main__":
    check()
