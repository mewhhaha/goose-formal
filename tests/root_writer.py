"""Exercise both growing head tables of check_root_index and reject changed bodies."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from scan_flags import translated
from trusted import capture, kernel, wasm
from trusted.layout import Reader


ROOT = Path(__file__).resolve().parents[1]
MINUS = (1 << 32) - 1


def heads(nodes, symbols):
    def rows(xs):
        head = "Nil{}"
        for x in reversed(xs):
            head = f"Con{{Con{{{x}n, Nil{{}}}}, {head}}}"
        return head
    return (f"S.Good{{S.Field{{11n, S.Table{{{rows(nodes)}}}, "
            f"S.Field{{12n, S.Table{{{rows(symbols)}}}, S.EmptyRecord{{}}}}}}}}")


def check_enlargements(folder, record):
    """Run small bodies made of the enlargement of root_nodes in Module.wasm.

    The proof of check_root_index can reject a changed body only because
    its lemmas quote the original one. These cases ask the interpreter.
    """
    target = record["wasm"]
    body = (folder / "Module.wasm").read_bytes()[target["instruction_offset"]:target["end_offset"]]
    start = body.index(bytes.fromhex("200e42ffffffff0f56"))
    publish = bytes.fromhex("200320063602" "04")
    grow = body[start:body.index(publish, start) + len(publish)]
    other = "200041bc016a280208"

    def enlarge(length, *changes):
        # Load the length, set the fill and grow to the requested length.
        block = grow
        for old, new, count in changes:
            old, new = bytes.fromhex(old), bytes.fromhex(new)
            assert block.count(old) == count, old.hex()
            block = block.replace(old, new)
        return bytes.fromhex(f"42{length:02x}210e20032802042105427fa72104") + block

    def request(length):
        # Keep the end of a request in local 0, to compare it with the
        # current memory before or after the space check for length 4.
        return bytes.fromhex(f"2003280204210542{length:02x}210e200ea72106200620056b2107"
                             "2007ad42047e210e2003280208280200200ea76a2100")

    abort = "20003f004110744b0440418607108318000b"
    def hide(code):
        return enlarge(4, ("210c2004210d200c410410fd17200d360200200b41016a210b",
                           "210c2004210d200c410410fd17200d360200" + code +
                           "200b210b4100210c4100210d200b41016a210b", 1))

    checked = enlarge(4, ("56720440418607108218000b", "56720440418607108218000b" + abort, 1))
    four = enlarge(4)
    entry = bytes.fromhex("200041a4016a2103")
    old = [5, 6]
    cases = [
        ("one enlargement", four, heads([*old, MINUS, MINUS], [7])),
        ("two enlargements", four + enlarge(6), heads([*old, *[MINUS] * 4], [7])),
        ("cursor of an earlier length", four + enlarge(6, ("2802002209", "1a2009", 1)), None),
        ("loop bound in a temporary", enlarge(4, ("6b2207ad", "6b220cad", 1), ("20074f", "200c4f", 1)), None),
        ("base address in a temporary", enlarge(4, ("2209", "220c", 1), ("2009", "200c", 4)), None),
        ("cursor stride", enlarge(4, ("07ad42047e", "07ad42087e", 1)), None),
        ("space of another array", enlarge(4, ("200820096bad56", f"{other}{other}2802006bad56", 1)), None),
        ("floor of another pool", enlarge(4, ("200828020849", f"{other}28020828020849", 1)), None),
        ("cursor of an earlier length in the loop",
         four + bytes.fromhex("20092100") +
         enlarge(6, ("2009200b4102746a210c2004210d200c410410fd17200d360200",
                     "2009210c2000200b4102746a2004210d200d360200", 1)), None),
        # Hide an assignment below copies of the counter and the bound.
        *((f"hidden change of {name}", hide(code), None) for name, code in [
            ("the fill value", "20072104"), ("the length", "2005210620072107"),
            ("the header", "2000210320072107"), ("the bound", "20052107")]),
        ("early memory check", request(4) + bytes.fromhex(abort) + four, None),
        ("second memory check", request(4) + checked, heads([*old, MINUS, MINUS], [7])),
        ("memory check of another request", request(60) + checked, None),
        ("missing space check", enlarge(4, ("200e200820096bad5672", "", 1)), None),
    ]
    arities = dict(target["calls"])
    terms = ["import Base", "import ./Wasm.bend as W", "import ./Semantics.bend as S",
             "import ./Signed.bend as Z", "import ./Target.bend as Target"]
    for i, (_, code, _) in enumerate(cases):
        quoted = wasm.Body.read(Reader(entry + code + b"\x0b"), arities.get, [], None, False).declaration(None)
        quoted = quoted.split("law encoding")[0].replace("def code()", f"def code{i}()")
        terms += [re.sub(r"\bcallee(\d+)\(\)", r"Target.callee\1()", quoted),
                  f"def answer{i}() -> S.Value:\n"
                  f"  W.run_resizes(code{i}(),Target.inputs([[5n],[6n]],[[7n]],0n,0n,0n,0n,0n),64n)\n"]
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        # Keep the inputs and callees, without the laws about the root.
        source = (case / "Target.bend").read_text()
        (case / "Target.bend").write_text(source.split("law linkage:")[0])
        (case / "Cases.bend").write_text("\n".join(terms) + "\n")
        subprocess.run(["bend", "Cases.bend", "-o", "Cases.bendtt"], check=True, cwd=case)
        book = ClosedBook((case / "Cases.bendtt").read_text())
        for i, (label, _, answer) in enumerate(cases):
            value = book.quote(book.invoke(f"answer{i}", ())).pretty()
            assert value == (answer or "S.Fault{}"), (label, value)
    print("Interpreted", len(cases), "enlargement bodies")


NAMED = """struct Store { items: i32[>..]&, pool: i64 }
fn resize() -> i64 { return 1; }
fn push(x: i64) -> i64 { return x + 1; }
fn read(s: const Store&, i: i64) -> i32 { return s.items[push(i) - resize()]; }
"""


def names(work, compiler):
    """Only a built-in call changes an array, not a user function of the same name."""
    source = work / "names.goose"
    source.write_text(NAMED)
    ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", source]))
    root, = [n["id"] for n in ir["nodes"] if n["kind"] == 3 and ir["tokens"][n["token"]]["text"] == "read"]
    evidence = capture.capture_root(ir, root).evidence
    record = evidence["functions"][0]["projected"]
    table = kernel.projected_fields(evidence, record)[0]["table"]
    assert "append" not in table and "grow" not in table

    # Without its declaration, a call can only be the built-in operation.
    nodes = {n["id"]: n for n in evidence["nodes"]}
    for name in ("resize", "push"):
        call, = [n for n in nodes.values() if n["kind"] == 20
                 and next(t["text"] for t in evidence["tokens"] if t["id"] == n["token"]) == name]
        rest = [n for n in evidence["nodes"] if n["kind"] != 3 or n["symbol"] != call["symbol"]]
        kept, call["first"] = call["first"], -1
        try:
            kernel.projected_fields({**evidence, "nodes": rest}, record)
        except ValueError as exc:
            assert str(exc) == f"invalid {name} of an array", exc
        else:
            raise AssertionError(f"accepted a {name} without an array")
        call["first"] = kept
    print("Told array operations from user functions of the same name")


RESIZED = """root struct Tables { items: i32[>..], other: i32[>..] }
fn local(t: Tables&, i: i64, v: i64) { let n = i + 1; t.items.resize(n, -1); t.items[i] = v as i32; }
fn returns(t: Tables&, i: i64, v: i64) {
    if i < 0 { t.items.resize(1, -1); t.items[0] = v as i32; return; }
    t.items[i] = v as i32;
}
fn branch(t: Tables&, i: i64, v: i64) {
    let n = i + 1;
    if i >= t.items.len { t.items.resize(n, -1); }
    t.items[i] = v as i32;
}
"""


def continued(work):
    """The model and the source must agree on a statement that follows a resize."""
    source = work / "resized.goose"
    source.write_text(RESIZED)
    for name in ("local", "returns", "branch"):
        goals = subprocess.check_output([ROOT / "gooxedo", "goals", source, name, "--library"],
                                        stderr=subprocess.DEVNULL, text=True)
        translated(Path(goals.strip()))
    print("Translated three updates after a resize")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    changes = []
    resizes = [n for n in nodes.values() if n["kind"] == 20 and nodes[n["first"]]["next"] >= 0]
    assert len(resizes) == 2
    for call in resizes:
        header = nodes[call["first"]]
        target = nodes[header["next"]]
        fill = nodes[target["next"]]
        one = nodes[fill["left"]]
        changes += [(call, "third", root), (header, "symbol", call["symbol"]), (target, "type_id", 4),
                    (fill, "integer", 21), (fill, "kind", 12), (one, "integer", 2), (fill, "next", one["id"])]
    for store in (n for n in nodes.values() if n["kind"] == 36):
        changes += [(store, "integer", 38), (nodes[store["left"]], "type_id", 5)]
    reject_ir(ir, root, changes)

    check_enlargements(folder, record)
    old = "[[5n],[6n]],[[7n]],"
    negative = "Nat.sub(Z.mask(64n),{}n)".format
    check_examples(folder, [
        ("[],[],0n,0n", True, heads([0], [])),
        (old + "1n,9n", True, heads([5, 9], [7])),
        (old + "2n,9n", True, heads([5, 6, 9], [7])),
        (old + "4n,9n", True, heads([5, 6, MINUS, MINUS, 9], [7])),
        (old + "Z.mask(64n),9n", True, heads([5, 6], [9])),
        (old + negative(2) + ",9n", True, heads([5, 6], [7, MINUS, 9])),
        # A negative root keeps its low 32 bits. A wider one is refused.
        (old + "0n,Z.mask(64n)", True, heads([MINUS, 6], [7])),
        (old + "0n,Z.weight(31n)", False, "S.Fault{}"),
        # Neither a u32 length nor the signed negation may wrap.
        (old + "Z.mask(32n),9n", False, "S.Fault{}"),
        (old + "Nat.sub(Z.mask(64n),Z.mask(32n)),9n", False, "S.Fault{}"),
    ])
    reject_wasm(folder, record, [
        ("key sign", "20014200530d", "20014200570d"),
        ("symbol bias", "42017d210e0240", "42007d210e0240"),
        ("node length", "42017c220e", "42027c220e"),
        ("symbol length", "42017c220f", "42027c220f"),
        ("node fill", "8607108a18000b427f", "8607108a18000b427e"),
        ("symbol fill", "8a07108a18000b427f", "8a07108a18000b427e"),
        ("node count", "200320063602042003410410fc1702402003280214450d00200320064186",
         "200320053602042003410410fc1702402003280214450d00200320064186"),
        ("symbol count", "200320063602042003410410fc1702402003280214450d0020032006418a",
         "200320053602042003410410fc1702402003280214450d0020032006418a"),
        ("node cursor", "2008200a36020005200520066bad42047e210e", "2008200936020005200520066bad42047e210e"),
        ("symbol cursor", "2008200a36020005200520066bad42047e210f", "2008200936020005200520066bad42047e210f"),
        ("node slot", "200ea72001a7410274", "200ea72001a7410374"),
        ("symbol table", "bc016a411810fd17411810fd172103200e", "a4016a411810fd17411810fd172103200e"),
    ], isolated=True)


if __name__ == "__main__":
    import sys
    check(Path(sys.argv[1]).resolve())
