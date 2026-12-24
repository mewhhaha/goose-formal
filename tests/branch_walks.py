"""Cross-check control flow, checked tree and emitted instructions."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from trusted import contracts, kernel

from closed_terms import ClosedBook
from changes import checked_rows, reject_ir, reject_wasm


NAMES = {"life_storage_path", "check_function_cutoff", "opt_unwrap_wide_cast", "life_reached", "life_for_path", "validation_zero_layout", "cg_scalar_only_import", "life_frame_for"}


def check_examples(folder, cases, model=False, fuel=None, evaluate=False, predicate=False):
    """Check both entry and actual capture, including rejected inputs. Optionally add the extracted model.

    fuel replaces the usual limit on reductions, for results with many rows.
    An answer is a normal form, or with evaluate a closed Bend term. A model
    that is a predicate gives a Maybe<&2,Bool>.
    """
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        terms = ["import Base", "import ./Semantics.bend as S", "import ./Signed.bend as Z",
                 "import ./Goose.bend as G", "import ./Capture.bend as C"]
        checks = [("answer", "G.eval(C.tree(),C.inputs({args}),S.Exact{{}})")]
        if model:
            terms.append("import ./Model.bend as M")
            checks.append(("model", "truth(M.run({args}))" if predicate else "M.run({args})"))
        if (case / "Requires.bend").exists():
            terms.append("import ./Requires.bend as R")
            checks.append(("allow", "G.eval(R.entry(),C.inputs({args}),S.Exact{{}})"))
        else:
            assert all(allowed is True for _, allowed, _ in cases)
        if predicate:
            terms.append("\ndef truth(r: Maybe<&2,Bool>) -> S.Value:\n  match r:\n"
                         "    case None{}: S.Fault{}\n    case Some{b}: S.bit(b)")
        for i, (args, _, answer) in enumerate(cases):
            if evaluate:
                terms.append(f"\ndef expected{i}() -> S.Value:\n  {answer}")
            for name, expr in checks:
                terms.append(f"\ndef {name}{i}() -> S.Value:\n  {expr.format(args=args)}")
        (case / "Cases.bend").write_text("\n".join(terms) + "\n")
        subprocess.run(["bend", "Cases.bend", "-o", "Cases.bendtt"], check=True, cwd=case)
        # The nested calls of a checked term go one level deeper per depth.
        sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
        book = ClosedBook((case / "Cases.bendtt").read_text())
        limit, nodes = fuel or book.fuel, book.nodes
        for i, (args, allowed, answer) in enumerate(cases):
            if evaluate:
                book.fuel, book.nodes = limit, nodes
                answer = book.quote(book.invoke(f"expected{i}", ())).pretty()
            for name, _ in checks:
                # The limits hold for one evaluation, not for all cases.
                book.fuel, book.nodes = limit, nodes
                expected = allowed if name == "allow" else answer
                if isinstance(expected, bool):
                    expected = f"S.Good{{S.Bit{{{expected}{{}}}}}}"
                value = book.quote(book.invoke(f"{name}{i}", ())).pretty()
                assert value == expected, (args, name, value, expected)
    print("Checked", len(cases), "entry and source evaluation pairs")


def search_contract(folder):
    _, _, captured = checked_rows(folder)
    rules = json.loads((folder / "contracts.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()
    path = rules[0]["requires"]
    assert path[0] == "search-via"
    for index, wrong in [(2, "token"), (3, "token"), (6, ["param", "token"])]:
        previous, path[index] = path[index], wrong
        request = contracts.parse_contracts(json.dumps(rules).encode(), captured.evidence)
        path[index] = previous
        try:
            request.audit(proof, kernel.contract_nat, kernel.constructor)
        except ValueError as exc:
            assert "in BendTT" in str(exc), exc
        else:
            raise AssertionError(f"accepted a changed path {wrong}")
    for index, wrong in [(2, "owner"), (3, True), (4, "token"), (5, "symbol"), (6, ["param", "c"])]:
        previous, path[index] = path[index], wrong
        try:
            contracts.parse_contracts(json.dumps(rules).encode(), captured.evidence)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted an invalid path {wrong}")
        path[index] = previous
    print("Rejected three changed and five ill-typed two-table paths")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 28)
    item = nodes[nodes[loop["right"]]["first"]]
    guard = nodes[item["next"]]
    index = nodes[item["right"]]
    if index["kind"] in (18, 21):
        index = nodes[index["left"]]
    changes = [(item, "flags", item["flags"] | 1), (nodes[index["right"]], "symbol", -1)]
    for action in nodes.values():
        if action["kind"] in (34, 35):
            changes.append((action, "symbol", root))
        if action["kind"] == 36:
            changes.append((nodes[action["left"]], "symbol", item["symbol"]))
    if record["function"] == "life_storage_path":
        check_examples(folder, [
            ("[],Z.mask(64n)", True, False),
            ("[],0n", False, "S.Fault{}"),
            ("[[0n,0n,21n]],0n", False, "S.Fault{}"),  # cycle
            ("[[0n,0n,22n,0n,0n,0n,0n,2n]],0n", False, "S.Fault{}"),
            ("[[0n,0n,22n,0n,0n,0n,0n,1n],[23n,0n,18n]],0n", True, True),
            ("[[0n,0n,17n,0n,0n,0n,0n,2n]],0n", True, True),
        ])
        body = nodes[guard["right"]]
        changes.extend([(guard, "third", guard["right"]), (guard, "type_id", 1),
                        (nodes[body["first"]], "symbol", loop["id"])])
        reject_wasm(folder, record, [
            ("wrong name exit", "4211520d0041012102", "4211520d0041002102"),
            ("different unary operation", "4217520d00", "4216520d00"),
            ("missing index case", "4216510d00", "4215510d00"),
        ], "stop")
        reject_wasm(folder, record, [
            ("unsigned link", "280200ac21050c00", "280200ad21050c00"),
            ("wrong successor", "41246a410410fd17", "41286a410410fd17"),
        ], "next")
    elif record["function"] == "life_frame_for":
        check_examples(folder, [
            ("[],[],0n,0n,0n", False, "S.Fault{}"),
            ("[[]],[],1n,0n,0n", False, "S.Fault{}"),
            ("[[]],[[],[7n,1n]],1n,0n,0n", False, "S.Fault{}"),
            ("[[]],[[],[0n,0n],[2n,1n]],2n,1n,0n", True, "S.Good{S.Word{1n}}"),
            ("[[]],[[],[1n,0n],[2n,1n]],2n,1n,0n", True, "S.Good{S.Word{2n}}"),
        ])
        reject_wasm(folder, record, [
            ("global flag", "420283420052", "420183420052"),
            ("wrong owner", "41386a410810fd17", "41306a410810fd17"),
        ], "load")
        reject_wasm(folder, record, [
            ("island match", "0051450d002008240b", "0052450d002008240b"),
            ("return initial symbol", "200521030c03", "200221030c03"),
        ], "stop")
        reject_wasm(folder, record, [
            ("wrong parent", "41c00510fd1741086a", "41c00510fd1741006a"),
        ], "next")
    elif record["function"] == "cg_scalar_only_import":
        check_examples(folder, [
            ("[],[],0n", False, "S.Fault{}"),
            ("[[0n,0n,0n,0n,Z.mask(32n)]],[],0n", True, True),
            ("[[0n,0n,0n,0n,0n,0n,Z.mask(32n)]],[],0n", True, False),
            ("[[0n,0n,0n,0n,0n,0n,Z.mask(32n)]],[[4n]],0n", True, True),
            ("[[0n,0n,0n,0n,0n,0n,Z.mask(32n)]],[[7n,1n,0n,0n,0n,0n,0n,0n,0n,0n,0n,Z.mask(64n)],[2n]],0n",
             True, True),
            ("[[0n,0n,0n,0n,0n,0n,1n]],[],0n", False, False),
        ])
        guard = nodes[guard["next"]]
        inner = nodes[nodes[guard["right"]]["first"]]
        bound = nodes[nodes[inner["right"]]["first"]]
        # No fallthrough may replace the explicit alternate return.
        changes.extend([(inner, "third", inner["right"]), (bound, "flags", bound["flags"] | 1)])
        reject_wasm(folder, record, [
            ("wrong scalar", "2009210b0240200b420351", "2009210b0240200b420551"),
            ("eager reference read", "200b420751047f", "200b420052047f"),
            ("nonnegative length", "2903004200530541000b", "2903004200590541000b"),
            ("wrong element column", "41b40110fd1741086a4108", "41b40110fd1741006a4108"),
        ], "stop")
        reject_wasm(folder, record, [
            ("wrong parameter link", "41206a410410fd17", "41246a410410fd17"),
        ], "next")
    elif record["function"] == "validation_zero_layout":
        check_examples(folder, [
            ("[],[],Z.mask(64n)", True, False),
            ("[],[],0n", False, "S.Fault{}"),
            ("[],[[5n,0n,0n,0n,0n,0n,0n,0n,0n,2n]],0n", True, True),
            ("[],[[8n]],0n", False, "S.Fault{}"),
            ("[[0n,Z.weight(19n),8n,0n,0n,0n,Z.mask(32n)]],[[8n]],0n", True, True),
            ("[[0n,Z.weight(19n),8n]],[[8n]],0n", False, "S.Fault{}"),
            ("[[0n,0n,8n,0n,0n,0n,1n]],[[8n]],0n", False, False),
        ])
        changes.append((nodes[guard["left"]], "integer", 52))
        reject_wasm(folder, record, [
            ("array kind", "4202520d010b", "4201520d010b"),
            ("negative declaration", "4200530b047f410105200441", "4200550b047f410105200441"),
            ("variant tag", "ac4208520b45", "ac4209520b45"),
        ], "load")
        reject_wasm(folder, record, [
            ("padding mask", "4280802083420051", "4280801083420051"),
            ("zero aux", "41004c0d01", "4100480d01"),
        ], "stop")
        reject_wasm(folder, record, [
            ("field link", "41206a410410fd17", "41246a410410fd17"),
        ], "next")
    elif record["function"] == "life_for_path":
        zero = "S.Good{S.Word{0n}}"
        one = "S.Good{S.Word{1n}}"
        check_examples(folder, [
            ("[],[],0n", False, "S.Fault{}"),
            ("[[23n,Z.weight(34n),18n,0n,0n,0n,0n,1n],[0n,0n,0n,0n,0n,0n,0n,Z.mask(32n)]],[[7n]],0n",
             True, one),
            ("[[49n,0n,18n,0n,0n,0n,0n,1n],[0n,0n,21n,0n,0n,0n,0n,Z.mask(32n)]],[[7n]],0n", True, zero),
            ("[[49n,0n,18n,0n,0n,0n,0n,1n],[0n,0n,22n,0n,0n,0n,0n,Z.mask(32n)]],[[6n]],0n", True, one),
            ("[[23n,Z.weight(34n),18n]],[[7n]],0n", False, "S.Fault{}"),
            ("[[49n,0n,18n,0n,0n,0n,0n,1n],[0n,0n,21n]],[],0n", False, "S.Fault{}"),
            ("[[49n,0n,18n,0n,0n,0n,0n,1n],[0n,0n,17n]],[],0n", False, zero),
        ])
        reject_wasm(folder, record, [
            ("unary kind", "ac4212520d00", "ac4213520d00"),
            ("synthetic flag", "4280808080c00083", "4280808080800183"),
            ("child kind", "ac421552047f", "ac421452047f"),
            ("continue target", "21032007240b0c01", "21032007240b0c02"),
            ("reference kind", "4207510b450d00", "4206510b450d00"),
        ], "stop")
    elif record["function"] == "life_reached":
        miss = "S.Good{S.Limit{True{}, 0n}}"
        dest = "[[0n,0n,17n,0n,0n,0n,0n,Z.mask(32n)]],[[7n,4n]],0n,"
        member = "[[0n,0n,21n,0n,0n,0n,0n,1n],[0n,0n,0n,0n,0n,0n,0n,Z.mask(32n)]],"
        check_examples(folder, [
            ("[],[],Z.mask(64n),True{}", True, miss),
            ("[],[],0n,False{}", False, "S.Fault{}"),
            (dest + "False{}", True, "S.Good{S.Word{4n}}"),
            (dest + "True{}", True, miss),
            (member + "[[6n,5n]],0n,True{}", True, "S.Good{S.Word{5n}}"),
            (member + "[],0n,True{}", False, "S.Fault{}"),
            ("[[0n,0n,22n]],[[5n]],0n,False{}", False, "S.Fault{}"),
        ])
        changes.append((nodes[guard["left"]], "integer", 53))
        reject_wasm(folder, record, [
            ("deref operator", "4217520d00", "4216520d00"),
            ("destination test", "20042001510541000b", "20042001520541000b"),
            ("slice kind", "4206510b054100", "4205510b054100"),
            ("empty child result", "427f21030c03", "420021030c03"),
        ], "stop")
        reject_wasm(folder, record, [
            ("wrong child cursor", "41246a410410fd17410410fd17280200ac2104",
             "41206a410410fd17410410fd17280200ac2104"),
        ], "next")
    elif record["function"] == "opt_unwrap_wide_cast":
        zero = "S.Good{S.Word{0n}}"
        one = "S.Good{S.Word{1n}}"
        edge = "[[0n,0n,45n,0n,0n,0n,0n,1n],[0n,0n,17n,0n,0n,0n,0n,Z.mask(32n),0n,0n,1n]],"
        check_examples(folder, [
            ("[],[],0n", False, "S.Fault{}"),
            (edge + "[[3n,0n,8n],[3n,0n,8n]],0n", True, one),
            (edge + "[[3n,0n,8n],[3n,0n,8n,0n,0n,1n]],0n", True, zero),
            (edge + "[[3n,0n,9n],[3n,0n,8n,0n,0n,1n]],0n", True, one),
            (edge + "[[3n,0n,9n,0n,0n,1n],[3n,0n,8n]],0n", True, zero),
            (edge + "[[3n]],0n", False, "S.Fault{}"),
            ("[[0n,0n,45n]],[[3n]],0n", False, "S.Fault{}"),
        ])
        changes.append((nodes[guard["right"]], "symbol", -1))
        reject_wasm(folder, record, [
            ("cast kind", "ac422d51054100", "ac422c51054100"),
            ("source kind", "4203520b450d00", "4204520b450d00"),
            ("signedness", "200b200c470d00", "200b200c460d00"),
            ("same width", "20052004590d01", "20052004550d01"),
            ("strict width", "20052004570d01", "20052004530d01"),
        ], "stop")
        reject_wasm(folder, record, [
            ("cast operand", "41246a410410fd17410410fd17280200ac2103",
             "41206a410410fd17410410fd17280200ac2103"),
        ], "next")
    elif record["function"] == "check_function_cutoff":
        fallback = "S.Good{S.Word{7n}}"
        node = "[[0n,0n,0n,5n,0n,0n,0n,0n,0n,0n,0n,"
        parent = "[[0n,0n,0n,0n,0n,0n,0n,3n]]"
        check_examples(folder, [
            ("[],[],Z.mask(64n),0n,7n", True, fallback),
            ("[],[],0n,0n,7n", False, "S.Fault{}"),
            (node + "Z.mask(32n)]],[],0n,0n,7n", True, fallback),
            (node + "0n]],[],0n,0n,7n", False, "S.Fault{}"),
            (node + "0n]]," + parent + ",0n,3n,7n", True, "S.Good{S.Word{5n}}"),
            (node + "0n]]," + parent + ",0n,2n,7n", False, "S.Fault{}"),
            (node + "0n]],[[0n]],0n,2n,7n", False, "S.Fault{}"),
        ])
        search_contract(folder)
        parent_decl = nodes[guard["next"]]
        changes.append((nodes[parent_decl["right"]], "symbol", -1))
        reject_wasm(folder, record, [
            ("function node field", "41900b6a4108", "41980b6a4108"),
        ], "load")
        reject_wasm(folder, record, [
            ("unconditional symbol read", "200b41004e0d00", "200b200b4e0d00"),
            ("parent mismatch", "20062002520d00", "20062002510d00"),
            ("wrong token", "41146a410410fd17", "41106a410410fd17"),
            ("unsigned token", "280200ac21040c03", "280200ad21040c03"),
        ], "stop")
    reject_ir(ir, root, changes)
