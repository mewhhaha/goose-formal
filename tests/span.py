"""Direct signed ranges over two slices, with independent ABI and exit checks."""
import json
from pathlib import Path
import subprocess

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, kernel, syntax


NAMES = {"ws_specs_same_order", "cc_match_bytes", "cc_split_match"}
SPECS = {
    "enter": [("length inequality", "422088510d00", "422088520d00"),
              ("start at one", "42002104", "42012104")],
    "stop": [("row stride", "2000a72006a7410274", "2000a72006a7410174"),
             ("last row", "20042005590d01", "20042005550d01"),
             ("match", "460d00", "470d00")],
    "step": [("skip alternate positions", "200442017c", "200442027c")],
}
WINDOW = {
    "enter": [("exclusive end", "2002570d00", "2002530d00"),
              ("wrong length", "20034220887c", "20004220887c"),
              ("start at one", "42002107", "42012107")],
    "stop": [("omit offset", "2001200a7c", "2007200a7c"),
             ("missing byte", "20095a0440", "2009560440"),
             ("other pattern", "2003a7200a", "2000a7200a"),
             ("last byte", "20072008590d01", "20072008550d01")],
    "step": [("skip alternate positions", "200742017c", "200742027c")],
}


def evidence(folder, record, specs):
    ir, root, captured = checked_rows(folder)
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 29)
    span, index = nodes[loop["left"]], nodes[loop["first"]]
    end = nodes[span["right"]]
    reject_ir(ir, root, [
        (span, "integer", 18), (nodes[span["left"]], "integer", 1),
        (end, "first", -1), (nodes[end["first"]], "symbol", -1),
        (index, "type_id", 4), (index, "right", end["id"]),
    ])
    rows = json.loads((folder / "CheckedRows.json").read_bytes())
    sources = {int(k): v.encode() for k, v in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(captured.evidence, rows, sources, record["wasm"])
    token = ir["tokens"][span["token"]]
    file = token["source"]
    lines = sources[file].splitlines(keepends=True)
    pos = token["line"] - 1
    old, new = (b"a.len", b"b.len") if specs else (b"pat.len", b"buf.len")
    assert lines[pos].count(old) == 1
    lines[pos] = lines[pos].replace(old, new)
    sources[file] = b"".join(lines)
    try:
        syntax.check_syntax(captured.evidence, rows, sources, record["wasm"])
    except ValueError:
        pass
    else:
        raise AssertionError("accepted a different slice endpoint")

    source = captured.evidence
    rules = None if specs else kernel.read_contracts(folder / "contracts.json", source)
    proof = (folder / "Proof.bendtt").read_text()
    slot = capture.walk_parameter(source["functions"][0])
    assert slot == (0 if specs else 3)
    other = 1 if specs else 0

    def audit(book):
        return kernel.exact_checks(book, record["signature"], record["wasm"], rules, None, slot)

    checks = audit(proof)
    for name in ("execution", "compiled", "certified"):
        label = "certified" if name == "certified" else f"Target_3a_{name}"
        statement = checks[name]
        marker = f"x{4 if specs else 6} {kernel.nat(slot)})"
        assert statement.count(marker) == 1
        before = f"{label} : {statement} ="
        after = before.replace(marker, f"x{4 if specs else 6} {kernel.nat(other)})")
        try:
            audit(proof.replace(before, after))
        except ValueError as exc:
            assert f"unexpected {label} statement" in str(exc), exc
        else:
            raise AssertionError(f"accepted a different fuel input for {name}")
    print(record["function"], "rejected a different source endpoint and three altered proof statements")


def examples(folder, specs):
    check_examples(folder, [
        ("[],[]", True, True),
        ("[],[[1n]]", True, False),
        ("[[1n],[2n]],[[1n],[2n]]", True, True),
        ("[[1n],[2n]],[[1n],[3n]]", True, False),
    ] if specs else [
        ("[],0n,0n,[]", True, True),
        ("[],0n,0n,[7n]", True, False),
        ("[4n,5n,6n],1n,3n,[5n,6n]", True, True),
        ("[4n,5n,6n],1n,3n,[5n,7n]", True, False),
        ("[4n,5n,6n],1n,2n,[5n,6n]", True, False),
        ("[4n,5n],1n,3n,[5n,6n]", False, "S.Fault{}"),
        ("[4n,5n],1n,3n,[4n,6n]", False, False),
        ("[],Z.mask(63n),0n,[7n]", False, "S.Fault{}"),
    ])


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    specs = record["function"] == "ws_specs_same_order"
    evidence(folder, record, specs)
    examples(folder, specs)
    for goal, cases in (SPECS if specs else WINDOW).items():
        reject_wasm(folder, record, cases, goal=goal)
