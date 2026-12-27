"""The local list in validation_c_nested_ref records visited syntax nodes."""
import json
from pathlib import Path
import runpy
import sys
import tempfile
from unittest.mock import patch

from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm
from root_append import interpret, table, word
from trusted import capture

ROOT = Path(__file__).resolve().parents[1]


def sources(folder):
    ir, root, body = checked_rows(folder)
    assert body.reading == "+" and body.evidence["general"]
    fn = body.evidence["functions"][0]
    fuel = ["rows", 0, 4]
    assert fn["loops"] == [{"limit": fuel, "loops": [{"limit": fuel, "loops": []}]}]
    nodes = ir["nodes"]
    local = nodes[fn["work_list"]["node"]]
    array = ir["types"][local["type_id"]]
    outer = nodes[local["next"]]
    scan = nodes[nodes[outer["right"]]["first"]]
    push = nodes[scan["next"]]
    test = nodes[nodes[scan["right"]]["first"]]
    compare = nodes[test["left"]]
    dest = nodes[push["first"]]
    item = nodes[dest["next"]]
    old = nodes[scan["first"]]
    assert (scan["kind"], push["kind"], test["kind"]) == (29, 20, 27)
    reject_ir(ir, root, [
        (array, "element", 6), (array, "storage", 1), (array, "size", 16),
        (local, "flags", local["flags"] & ~1), (nodes[local["right"]], "left", item["id"]),
        (old, "type_id", 4), (nodes[scan["left"]], "symbol", item["symbol"]),
        (compare, "integer", 38), (nodes[compare["left"]], "symbol", -1),
        (dest, "symbol", old["symbol"]), (item, "symbol", old["symbol"]),
        (push, "right", item["id"]), (outer, "first", old["id"]),
    ], general=True)
    reject_stale_source(folder, ir, root, body, [
        (nodes[local["right"]], "first", item["id"]),
        (scan, "next", push["next"]),
        (nodes[outer["right"]], "first", push["id"]),
    ], reading="+")


def replay(folder):
    """The array and both visit budgets must come from the checked rows."""
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        for name in ("CheckedRows.json", "Capture.bend", "capture.json"):
            (root / name).write_bytes((folder / name).read_bytes())
        cap = capture.replay_rows(root)
        data = cap.evidence["functions"][0]
        outer = data["loops"][0]
        changes = [(outer, "limit", ["rows", 0, 5]), (outer["loops"][0], "limit", ["rows", 0, 11]),
                   (data["work_list"], "element", 4), (data["work_list"], "slot", 2)]
        for node, key, wrong in changes:
            original = node[key]
            assert original != wrong
            node[key] = wrong
            (root / "capture.json").write_text(json.dumps(cap.evidence, indent=2) + "\n")
            node[key] = original
            try:
                capture.replay_rows(root)
            except ValueError as exc:
                assert "capture.json differs from checked rows" in str(exc), exc
            else:
                raise AssertionError(f"replayed changed {key}")


def examples(folder):
    """Check concrete models, including a cycle and insufficient visits."""
    terms = ["import Base", "import ./Semantics.bend as S", "import ./Goose.bend as G",
             "import ./Signed.bend as Z", "import ./Capture.bend as C", "import ./Requires.bend as Requires",
             "import ./Model.bend as M", "import ./Wasm.bend as W", "import ./Target.bend as Target",
             "def result(v: Maybe<&2,Bool>) -> S.Value:\n  match v:\n"
             "    case None{}: S.Fault{}\n    case Some{b}: S.bit(b)\n"]
    cases = []

    def node(kind, left=-1, typ=-1, symbol=-1):
        mask = (1 << 32) - 1
        return [0, 0, kind, 0, 0, 0, 0, left & mask, 0, 0, typ & mask, symbol & mask]

    def case(label, expr, answer):
        terms.append(f"def answer{len(cases)}() -> S.Value:\n  {expr}\n")
        cases.append((label, None if answer is None else "S.Good{S.Bit{" + str(answer) + "{}}}"))

    def run(label, nodes, symbols, answer, start=0, short=False):
        decls = ",".join(f"[0n,0n,{word(j)}]" for j in symbols)
        args = f"{table(nodes)},[[7n],[4n]],[{decls}],{word(start)}"
        case(label + " entry", f"G.eval(Requires.entry(),C.inputs({args}),S.Exact{{}})", answer is not None)
        case(label + " model", f"result(M.run({args}))", answer)

        def machine(outer, inner):
            trips = f"W.Trip{{{outer}n,W.Trip{{{inner}n,W.NoTrips{{}},W.NoTrips{{}}}},W.NoTrips{{}}}}"
            inputs = f"Target.inputs({args},0n,0n,0n,0n,0n,0n,0n)"
            return f"W.listing(Target.code(),{inputs},64n,17n,{trips},W.NoCallee{{}})"

        budget = len(nodes) + 1
        case(label + " compiled", machine(budget, budget), answer)
        if short:
            case("too few syntax visits", machine(2, budget), None)
            case("too few list visits", machine(budget, 1), None)

    name, other = node(38, symbol=0), node(38, symbol=1)
    lead, ref, leaf = node(9, 2), node(40, 3), node(17, typ=0, symbol=999)
    run("alias chain", [name, lead, ref, leaf], [1], True)
    run("non-reference", [name, lead, ref, node(17, typ=1)], [1], False)
    run("cycle", [name, lead, other, node(9, 0)], [1, 3], False, short=True)
    run("absent syntax", [], [], False, start=-1)
    run("absent type", [name, lead, ref, node(17)], [1], False)
    run("absent declaration", [name], [-1], False)
    run("absent symbol", [node(38)], [], False)
    run("invalid start", [], [], None)
    run("invalid left", [node(40, 1)], [], None)
    run("invalid type", [node(40, 1), node(17, typ=2)], [], None)
    run("invalid symbol", [name], [], None)
    run("invalid declaration", [name], [1], None)
    interpret(folder, terms, cases)
    print("Checked", len(cases), "entry, source and machine results")


def boundary(folder, receipt):
    """Only an explicit import in the proof opts in. Keep manual machine proofs."""
    from types import SimpleNamespace
    import proof_loops
    cli = runpy.run_path(str(ROOT / "gooxedo"))
    body = capture.replay_rows(folder)
    source = (folder / "PROOF.bend").read_text()
    laws = (folder / "LAWS.bend").read_text()
    marker = "import ./LoopAgreement.bend as Agreement"
    assert marker in source and proof_loops.requests_agreement(body, source)
    for fn in ({"loops": [{}]}, {"work_list": {}}):
        absent = SimpleNamespace(evidence={"functions": [fn]})
        assert not proof_loops.requests_agreement(absent, source)

    def prepare(imported, explicit, target=True):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            proofs = root / "manual"
            proofs.mkdir()
            (proofs / "PROOF.bend").write_text(source if imported else source.replace(marker, "# " + marker))
            (proofs / "LAWS.bend").write_text(laws)
            if explicit:
                (proofs / "BACKEND.bend").write_text("manual")
            metadata = receipt["wasm"]

            def modules(captured, external, conditional):
                assert captured is body and external == (imported or explicit) and not conditional
                return "target", ""

            machine = (SimpleNamespace(metadata=metadata, modules=modules), b"") if target else None
            with patch.object(proof_loops, "propose", return_value=("generated", "derived")) as generate:
                cli["prepare"](root, b"", body, machine, {"function": receipt["function"]},
                               proofs, folder / "contracts.json", 6)
            backend = root / "BACKEND.bend"
            helper = root / "LoopAgreement.bend"
            if imported:
                assert generate.call_count == 1 and generate.call_args.kwargs == {
                    "target": metadata if target and not explicit else None, "agreement_only": True}
                assert helper.read_text() == "generated"
            else:
                generate.assert_not_called()
                assert not helper.exists()
            if explicit or imported and target:
                assert backend.read_text() == ("manual" if explicit else "derived")
            else:
                assert not backend.exists()
            assert "law total:" in (root / "Safety.bend").read_text()
            assert "law certified:" in (root / "Verify.bend").read_text()

    prepare(True, False)
    prepare(True, True)
    prepare(True, False, target=False)
    prepare(False, True)
    prepare(False, False)


def changes(folder, record):
    reject_wasm(folder, record, [
        ("scan compares unequal", "200e200d520d00410021020c06", "200e200d510d00410021020c06"),
        ("different pushed word", "200b410810fd17200e370300", "200b410810fd17200f370300"),
        ("changed length", "370300200a200c36020020082009360204", "370300200a200c3602002008200a360204"),
        ("follow type instead of left", "41246a410410fd17410410fd17280200ac210d0c00",
         "41306a410410fd17410410fd17280200ac210d0c00"),
        ("different type kind", "2903004207510541000b", "2903004206510541000b"),
    ], goal="runs*")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    assert set(record["claims"]) == {"defined"} and "partial" not in record and "assumes" not in record
    assert {"translation", "satisfiable", "total", "execution", "certified"} <= record["checks"].keys()
    assert {"LoopAgreement.bend", "BACKEND.bend"} <= record["artifacts_sha256"].keys()
    assert record["wasm"]["empty_channels"] and record["wasm"]["scratch_bytes"] == 48
    helper = (folder / "LoopAgreement.bend").read_text()
    assert "def translation(" in helper and "L.defined" not in helper and "Safety." not in helper
    sources(folder)
    replay(folder)
    boundary(folder, record)
    examples(folder)
    changes(folder, record)
