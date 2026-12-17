"""Exercise the compiler's flag packer and its inlined generic minimum."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, syntax, wasm
from trusted.layout import layout


def rejects(thunk, reason):
    try:
        thunk()
    except ValueError as exc:
        assert reason in str(exc), exc
    else:
        raise AssertionError(f"expected rejection of {reason}")


def specialization(ir, root, source, paths, binary, target, data):
    entry, helper = source.evidence["functions"]
    assert entry["function"] == "cg_ws_pack_hflags" and helper["function"] == "min"
    assert helper["type_args"] == [["T", 5]]
    nodes = ir["nodes"]
    instance = nodes[helper["root"]]
    template = nodes[instance["origin"]]
    variable = nodes[template["third"]]
    first = nodes[instance["first"]]
    second = nodes[first["next"]]
    reject_ir(ir, root, [
        (template, "token", nodes[root]["token"]),
        (template, "third", template["first"]),
        (variable, "symbol", first["symbol"]),
        (nodes[template["left"]], "symbol", second["symbol"]),
        (nodes[first["left"]], "token", nodes[second["left"]]["token"]),
    ])
    # Change both the parameter and its annotation, preserving agreement
    # within the parameter but violating the repeated variable in min<T>.
    symbol = ir["symbols"][second["symbol"]]
    symbol["type_id"] = second["type_id"] = nodes[second["left"]]["type_id"] = 8
    rejects(lambda: capture.capture_root(ir, root), "inconsistent scalar type argument")
    symbol["type_id"] = second["type_id"] = nodes[second["left"]]["type_id"] = 5

    def check(files):
        syntax.check_syntax(source.evidence, source.checked_rows, files, target)

    check(data)
    std = helper["source"]
    changed = data[std].replace(b"if b < a { return b;", b"if b > a { return b;", 1)
    assert changed != data[std]
    rejects(lambda: check({**data, std: changed}), "differs from")
    # Bind min to a real call in the emitted body. The helper there has
    # i32 parameters and must fail the check even if min was inlined.
    wrong = {root: target["function_index"], helper["root"]: target["calls"][0][0]}
    linked = {**ir, "sources": paths, **{k: capture.ReadTable(ir[k]) for k in capture.TABLES}}
    rejects(lambda: wasm.decode(linked, source, Path(paths[entry["source"]]), wrong, binary),
            "Wasm signature differs from Goose ABI")
    print("Rejected inconsistent type substitution, altered generic body and wrong live call ABI")


def check(folder, record):
    paths = list(record["sources_sha256"])
    ir, root, source = checked_rows(folder)
    data = {int(i): text.encode() for i, text in json.loads((folder / "Sources.json").read_bytes()).items()}
    specialization(ir, root, source, paths, layout((folder / "Module.wasm").read_bytes()), record["wasm"], data)
    subprocess.run(["node", Path(__file__).with_suffix(".mjs"), folder], check=True)
    if record["wasm"]["optimization"] == 2:
        reject_wasm(folder, record, [
            ("wrong format bit", "420183420051", "420283420051"),
            ("signed minimum reversed", "20164202590d00", "20164202530d00"),
            ("raw counter shifted", "20104204a774", "20104205a774"),
            ("headers guard uses region", "200a450d00200f", "2009450d00200f"),
            ("last write clobbers saved stack", "4180800272210f", "41808002722108"),
        ], goal="same")
