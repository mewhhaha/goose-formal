"""Fault when a plan or a body hides an effect from the procedure runner."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import kernel, reference
from forged_operands import code

WORD = "W.Column{0n, 0n, W.Word{}, W.Unknown{}}"
EVENT = "W.Column{0n, 0n, W.Dword{}, W.Column{4n, 1n, W.Dword{}, W.Column{8n, 2n, W.Byte{}, W.Unknown{}}}}"
FIELDS = ((0, f"W.Header{{0n, W.Rows{{0n, 9n, W.Reserved{{{EVENT}}}, Nil{{}}}}}}"), (4, "W.Flag{False{}}"),
          (5, "W.Header{0n, W.Packed{0n, 0n, Nil{}}}"), (9, f"W.Header{{0n, W.Rows{{0n, 8n, W.Reserved{{{WORD}}}, [[5n]]}}}}"),
          (40, f"W.Header{{0n, W.Rows{{0n, 8n, W.Reserved{{{WORD}}}, [[6n], [7n]]}}}}"), (115, "W.Long{1n}"))
KEYS = "[0n, 1n, 2n, 3n, 4n, 25n]"
BUFFER, SCALARS = "W.Buffer{}", "W.Scalars{}"


def record():
    cells = "W.Unknown{}"
    for at, value in reversed(FIELDS):
        cells = f"W.Cell{{{at}n, {value}, {cells}}}"
    return f"W.Record{{0n, 0n, {cells}}}"


def run(body, plan, depth=0, limit=48):
    return (f"W.run_procedure({depth}n, {body}, W.SetAt{{1n, W.Long{{9n}}, W.SetAt{{0n, {record()}, W.BaseLocals{{}}}}}}, 0n, "
            f"{plan}, {KEYS}, 11n, {limit}n)")


def result(value=1, saved="[[5n]]", other="[[6n], [7n]]", data="[]"):
    parts = ("S.table(Nil{})", "S.bit(False{})", f"S.Good{{S.Buffer{{{data}, Nil{{}}}}}}", f"S.table({saved})",
             f"S.table({other})", f"S.word({value}n)")
    term = "S.blank()"
    for key, part in reversed(list(zip((0, 1, 2, 3, 4, 25), parts, strict=True))):
        term = f"S.put({key}n, {part}, {term})"
    return term


def hidden():
    """Straight-line bodies. The first of each kind shows that the attack itself runs."""
    def one(part, *ops, limit=48):
        return run(code(*ops), f"W.Switch{{{part}, W.Keep{{{len(ops)}n, W.Arrived{{}}}}}}", limit=limit)
    store = [("Get", 0), ("Const64", 7), ("StoreField", True, (115, 0))]
    yield one(SCALARS, *store), result(7)
    # A void call of one number. The record looks the same afterwards.
    yield one(SCALARS, *store, ("Const64", 5), ("WriteBytes", (1, 0))), "S.Fault{}"
    yield one(BUFFER, ("Const64", 5), ("WriteBytes", (1, 0))), "S.Fault{}"
    # The same frame, taken with tee and with set. Both need the stack.
    for take in ([("Tee", 2)], [("Set", 2), ("Get", 2)]):
        frame = [("ReadFrame",), *take, ("Small32", 16), ("Add32",), ("WriteFrame",), ("Get", 2), ("WriteFrame",)]
        yield one(BUFFER, *frame), result()
        yield one(BUFFER, *frame, limit=0), "S.Fault{}"


def saved(target):
    """Compiled cg_save, and a copy whose allocation pushes on another table."""
    found = re.findall(r"(?ms)^def ((?:callee\d+|code)\(\) -> W\.Code:.*?)(?=^law |^def |\Z)", target)
    texts = {x.split("(")[0]: "def " + x for x in found}
    allocate = next(k for k, x in texts.items() if x.count("W.Small32{9n}") == 2)
    # The base of the numbering is at 115, so only the table is exchanged.
    texts["other"] = texts[allocate].replace(allocate, "other").replace("W.Small32{9n}", "W.Small32{40n}")
    texts["swapped"] = texts["code"].replace("def code()", "def swapped()").replace(f"{allocate}()", "other()")
    laws = []
    for body, want, expected in (
            ("code", "[0n, 4n, 5n, 9n, 115n]", f"S.pair(S.word(2n), {result(saved='[[5n], [9n]]', data='[33n, 2n]')})"),
            ("swapped", "[0n, 4n, 5n, 40n, 115n]",
             f"S.pair(S.word(3n), {result(other='[[6n], [7n], [9n]]', data='[33n, 3n]')})"),
            ("swapped", "[0n, 4n, 5n, 9n, 40n, 115n]", "S.Fault{}")):
        main = f"W.Step{{W.Get{{0n}}, W.Step{{W.Get{{1n}}, W.Call{{W.Groups{{0n, 0n}}, 2n, {body}(), W.End{{}}}}}}}}"
        plan = f"W.Switch{{W.Buffer{{}}, W.Keep{{2n, W.LendSaved{{{want}, 11n, W.Arrived{{}}}}}}}}"
        if expected != "S.Fault{}":
            expected = expected.replace("S.pair(", "S.apply(~S.pair, ", 1)
        laws.append((run(main, plan, 1, limit=96), expected))
    return "\n".join(texts.values()), laws


def compiled():
    selfhost = Path(os.environ["SELFHOST"])
    log = subprocess.run([ROOT / "gooxedo", "goals", selfhost / "main.goose", "cg_save", "--module", selfhost / "codegen.goose",
                          "--contracts", ROOT / "examples/events/allocate/cg_save.json", "--wasm", "-O2"],
                         capture_output=True, text=True, check=True).stdout
    folder = Path(log.split()[-1])
    text = (folder / "Target.bend").read_text()
    shutil.rmtree(folder)
    return text


def verify():
    extra, laws = saved(compiled())
    cases = [*hidden(), *laws]
    wrong = []
    with tempfile.TemporaryDirectory() as work:
        for name in {*reference.LIBRARIES["source"], *reference.LIBRARIES["wasm"]}:
            shutil.copyfile(ROOT / "src" / f"{name}.bend", Path(work) / f"{name}.bend")

        def refuted(some):
            """What Bend and the kernel say if one of these cases gives another value, or None."""
            laws_ = extra if any(case in laws for case in some) else ""
            defs = "\n".join(f"def attack{i}() -> {{{term} == {value} : S.Value}}:\n  {{==}}\n" for i, (term, value) in enumerate(some))
            (Path(work) / "Attack.bend").write_text(
                f"import Base\nimport ./Semantics.bend as S\nimport ./Wasm.bend as W\n\n{laws_}\n{defs}")
            out = subprocess.run(["bend", "Attack.bend", "--verdict"], cwd=work, capture_output=True, text=True)
            return None if not out.returncode and out.stdout.strip() == kernel.VERDICT else out.stdout + out.stderr

        # Bend reads the machine for ten seconds, so the cases are only told apart if one is wrong.
        if refuted(cases):
            for i, case in enumerate(cases):
                if said := refuted([case]):
                    wrong.append(f"case {i}, expected {case[1][:60]}\n{said[:600]}")
            wrong = wrong or ["the cases fail together, but not one by one"]
    if wrong:
        raise AssertionError("\n".join(wrong))
    print(f"The procedure runner gave the expected result or fault in {len(cases)} cases")


if __name__ == "__main__":
    verify()
