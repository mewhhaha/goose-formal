"""Source and optimized-code mutations of first and last row searches."""
import json
from pathlib import Path
import subprocess

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from trusted import kernel, syntax


CHANGES = {
    "cc_channels_address": {
        "enter": [("negative key", "20014200590d00", "20014200550d00")],
        "stop": [("row stride", "a741186c6a", "a741106c6a"),
                 ("copy size", "4118fc0a", "4110fc0a"),
                 ("header reload", "200941ea006a", "200941e9006a")],
        "step": [("advance", "200442017c21", "200442017d21")],
    },
    "cc_channels_place": {
        "stop": [("capability sign", "4200590d00", "4200530d00")],
    },
    "cc_run_capability": {
        "stop": [("row match", "2001520d00", "2001510d00")],
    },
    "check_need_active": {
        "enter": [("active count", "41d80d6a", "41d00d6a")],
        "stop": [("signed range", "20052006590d01", "200520065a0d01"),
                 ("checking row", "41386c6a", "41306c6a")],
    },
    "opt_sym_has_guard": {
        "stop": [("borrowed stride", "41236c6a", "41246c6a"),
                 ("field sign", "290300420059", "290300420053")],
    },
    "life_defer_target_mark": {
        "enter": [("start at length", "42208842017d2103", "42208842007d2103")],
        "stop": [("signed range", "20034200530d01", "20034200570d01"),
                 ("node stride", "2003a7410c6c6a", "2003a741086c6a"),
                 ("node sign", "280200ac200151", "280200ad200151"),
                 ("return hold mark", "41046a4104", "41086a4104")],
        "step": [("skip an item", "200342017d2103", "200342027d2103")],
    },
    "life_defer_target_hold_mark": {
        "stop": [("return defer mark", "41086a4104", "41046a4104"),
                 ("mark sign", "280200ac2102", "280200ad2102"),
                 ("mark stride", "2005a7410c6c6a", "2005a741086c6a")],
        "enter": [("miss", "427f2102", "42002102")],
    },
    "opt_has_nonneg": {
        "enter": [("length offset", "413c6a4108", "41346a4108"),
                  ("initial subtraction", "29030042017d2105", "29030042027d2105")],
        "stop": [("skip cell zero", "20054200530d01", "20054200570d01"),
                 ("wrong match", "200151450d00", "200152450d00"),
                 ("word stride", "a74103746a", "a74102746a")],
        "step": [("double decrement", "200542017d21", "200542027d21")],
    },
    "opt_mapped_symbol": {
        "enter": [("start at symbol", "20022104", "20012104"),
                  ("wrong identity", "200121030c00", "200221030c00")],
        "stop": [("row read", "200620074220885a", "2006200742208859")],
    },
    "cg_named_prefix": {
        "exhausted": [("decrement at zero", "4200570d01", "4200530d01"),
                      ("backward guard", "4200570d01", "4200590d01"),
                      ("direction", "42017d2103", "42017c2103"),
                      ("prefix sign", "4200530d00", "4200590d00")],
    },
    "cg_receiving": {
        "exhausted": [("ordinal", "2002520d00", "2001520d00"),
                      ("partial copy", "4128fc0a", "4120fc0a"),
                      ("decrement size", "42017d2104", "42027d2104")],
    },
}


def mutations(folder, record):
    for goal, cases in CHANGES[record["function"]].items():
        reject_wasm(folder, record, cases, goal=goal)

def evidence_checks(folder, record):
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] in (28, 29))
    source = nodes[loop["left"]]
    if loop["kind"] == 28:
        first = nodes[nodes[loop["right"]]["first"]]
        if record["function"].startswith("life_defer_target_"):
            change = nodes[first["next"]]
            cast = nodes[nodes[first["left"]]["left"]]
            index = nodes[nodes[cast["left"]]["left"]]
            reject_ir(ir, root, [
                (change, "integer", 26), (nodes[change["right"]], "integer", 2),
                (nodes[change["left"]], "symbol", -1), (source, "integer", 40),
                (nodes[index["right"]], "symbol", -1), (nodes[index["left"]], "symbol", -1),
                (cast, "type_id", 8), (change, "aux", 0),
            ])
            proof = (folder / "Proof.bendtt").read_text()
            data = json.loads((folder / "capture.json").read_bytes())
            args = record["signature"], data, record["function"], record["wasm"]
            kernel.audit_inputs(proof, *args)
            # A different valid base-4096 expression must fail the ABI check.
            stale = proof.replace(kernel.contract_nat(4168), kernel.contract_nat(4164))
            try:
                kernel.audit_inputs(stale, *args)
            except ValueError as exc:
                assert "unexpected Target.inputs" in str(exc), exc
            else:
                raise AssertionError("accepted wrong offset of defer_targets")
            return
        if record["function"] == "opt_has_nonneg":
            change = nodes[first["next"]]
            index = nodes[nodes[first["left"]]["left"]]
            reject_ir(ir, root, [
                (change, "integer", 34), (change, "right", source["right"]),
                (nodes[change["left"]], "symbol", -1), (source, "integer", 40),
                (nodes[index["right"]], "symbol", -1), (change, "aux", 0),
            ])
            return
        decrement = first
        local = nodes[decrement["next"]]
        index = nodes[local["right"]]
        reject_ir(ir, root, [
            (decrement, "integer", 26), (nodes[decrement["right"]], "integer", 2),
            (nodes[decrement["left"]], "symbol", -1), (source, "integer", 39),
            (nodes[index["right"]], "symbol", -1), (local, "flags", local["flags"] | 1),
        ])
        return

    item = nodes[loop["first"]]
    data = json.loads((folder / "capture.json").read_bytes())
    if source["kind"] == 46:
        index = next(n for n in nodes.values() if n["kind"] == 22)
        reject_ir(ir, root, [
            (source, "integer", 18), (source, "left", source["right"]), (source, "right", source["left"]),
            (nodes[index["right"]], "symbol", -1), (item, "type_id", 4), (item, "right", index["id"]),
        ])
        rows = json.loads((folder / "CheckedRows.json").read_bytes())
        sources = {int(k): v.encode() for k, v in json.loads((folder / "Sources.json").read_bytes()).items()}
        syntax.check_syntax(data, rows, sources, record["wasm"])
        token = ir["tokens"][source["token"]]
        file = token["source"]
        lines = sources[file].splitlines(keepends=True)
        pos = token["line"] - 1
        assert lines[pos].count(b"..") == 1
        lines[pos] = lines[pos].replace(b"..", b" +")
        sources[file] = b"".join(lines)
        try:
            syntax.check_syntax(data, rows, sources, record["wasm"])
        except ValueError:
            pass
        else:
            raise AssertionError("accepted a different source range")
        return

    reject_ir(ir, root, [
        (source, "symbol", -1), (item, "type_id", 5), (item, "left", source["id"]),
        (item, "symbol", -1), (loop, "first", -1),
    ])
    record_type = data["functions"][0]["projected"]
    kernel.projected_fields(data, record_type)
    table = record_type["observed"][0]["table"]
    binder = next(n for n in data["nodes"] if n["id"] == item["id"])
    access = next(n for n in data["nodes"] if n["kind"] == 17 and n["symbol"] == item["symbol"])
    for node, key, wrong in [
        (binder, "symbol", -1), (binder, "type_id", 5), (access, "type_id", 5),
        (table, "columns", []), (table["columns"][0], "offset", 1), (table, "stride", 16),
    ]:
        old, node[key] = node[key], wrong
        try:
            kernel.projected_fields(data, record_type)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted a changed iteration {key}")
        node[key] = old


def examples(folder, name):
    def word(n):
        return f"S.Good{{S.Word{{{n}n}}}}"

    miss = "S.Good{S.Limit{True{}, 0n}}"
    rows = "[[1n,9n,Z.mask(64n),1n,7n],[1n,9n,8n,1n,5n],[1n,6n,3n,1n,Z.mask(64n)]]"
    cases = {
        "cc_channels_address": [("[],1n", True, miss), (rows + ",1n", True, word(9)),
                                (rows + ",Z.mask(64n)", True, miss)],
        "cc_channels_place": [("[],9n", True, False), (rows + ",9n", True, True),
                              (rows + ",6n", True, False)],
        "cc_run_capability": [("[],9n", True, miss), (rows + ",9n", True, word(8)),
                              (rows + ",6n", True, word(3))],
        "check_need_active": [("[],0n,9n", True, False), (rows + ",0n,1n", True, False),
                              (rows + ",1n,1n", True, True), (rows + ",4n,1n", False, True),
                              (rows + ",4n,2n", False, "S.Fault{}")],
        "opt_sym_has_guard": [("[[1n,Z.mask(64n)]],1n,1n", True, True),
                              (rows + ",3n,1n", True, False), ("[],1n,Z.mask(64n)", False, False)],
        "life_defer_target_mark": [("[],1n", True, miss), (rows + ",1n", True, word(6)),
                                   (rows + ",2n", True, miss)],
        "life_defer_target_hold_mark": [("[],1n", True, miss), (rows + ",1n", True, word(3)),
                                        (rows + ",2n", True, miss)],
        "opt_has_nonneg": [("[],0n,0n", True, False),
                           ("[],Z.mask(64n),0n", True, False),
                           ("[],Z.weight(63n),0n", False, "S.Fault{}"),
                           ("[[9n],[7n]],1n,7n", True, False),
                           ("[[9n],[7n]],2n,9n", True, True),
                           ("[[9n],[7n]],2n,7n", True, True),
                           ("[[9n],[7n]],3n,9n", False, "S.Fault{}")],
        "opt_mapped_symbol": [(rows + ",3n,1n,2n", True, word(6)),
                              (rows + ",2n,1n,2n", True, word(1)),
                              (rows + ",2n,1n,3n", True, word(1)),
                              (rows + ",4n,8n,0n", False, "S.Fault{}"),
                              (rows + ",1n,8n,Z.mask(64n)", False, "S.Fault{}")],
        "cg_named_prefix": [("[],1n", True, miss), (rows + ",1n", True, word(5)),
                            (rows + ",0n", True, miss)],
        "cg_receiving": [("[],1n,9n", True, miss), (rows + ",1n,9n", True, word(8)),
                         (rows + ",1n,6n", True, word(3)), (rows + ",1n,0n", True, miss)],
    }
    check_examples(folder, cases[name])


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    evidence_checks(folder, record)
    examples(folder, record["function"])
    mutations(folder, record)
