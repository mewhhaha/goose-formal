"""Cross-check streams, imported services, static data and void return."""
import copy
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm
from trusted.layout import audit_layout


def changed_layout(folder, record, captured):
    binary = (folder / "Module.wasm").read_bytes()
    target = record["wasm"]
    functions = captured.evidence["functions"]
    audit_layout(binary, target, functions)
    for change in ("channel", "namespace", "extent", "contents"):
        other = copy.deepcopy(target)
        data = binary
        if change == "channel":
            other["streams"].reverse()
        elif change == "namespace":
            data = binary.replace(b"gs_os_write_stderr", b"xx_os_write_stderr")
            assert data != binary
        elif change == "extent":
            other["static_views"][0]["address"] += 1
        else:
            other["static_views"][0]["bytes"][0] ^= 1
        try:
            audit_layout(data, other, functions)
        except ValueError:
            continue
        raise AssertionError("accepted wrong stream " + change)
    print("Rejected 4 changed import and static image bindings")


def check(folder):
    subprocess.run(["node", Path(__file__).with_name("output.mjs"), folder], check=True)
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    if name == "guide_usage":
        # The nested stream must reach the callee before diagnosing the
        # changed write. Use its saved IR rows with their original IDs.
        from tools.manifest import diagnose

        ir, root, captured = checked_rows(folder)
        callee = captured.evidence["functions"][1]["root"]
        nodes = ir["nodes"]
        write = nodes[nodes[nodes[callee]["right"]]["first"]]
        write["type_id"] = 5
        failure, blocker = diagnose(ir, root, {})
        assert failure == "expected an output call" and blocker == callee, (failure, blocker)
        print("Manifest traced the rejected output to its nested writer")
    if name == "driver_error":
        ir, root, captured = checked_rows(folder)
        changed_layout(folder, record, captured)
        nodes = ir["nodes"]
        write = nodes[nodes[nodes[root]["right"]]["first"]]
        external = nodes[ir["symbols"][write["symbol"]]["node"]]
        link = ir["tokens"][external["integer"]]
        arg = nodes[nodes[write["next"]]["first"]]
        reject_ir(ir, root, [
            (write, "type_id", 5), (nodes[write["left"]], "symbol", arg["symbol"]),
            (arg, "symbol", write["symbol"]), (external, "flags", external["flags"] & ~8),
            (nodes[external["first"]], "type_id", 5), (link, "text", '"gs_os_read_stderr"'),
            (nodes[write["first"]], "coerced_type", 12),
        ])
        reject_wasm(folder, record, [
            ("stream substitution", "10202000", "101f2000"),
            ("literal length", "818080011020", "818090011020"),
            ("literal address", "42f4ca81", "42f5ca81"),
            ("swapped writes", "2000102042fcca8180101020", "42fcca818010102020001020"),
        ], goal="execution")
    elif name == "driver_help":
        ir, root, captured = checked_rows(folder)
        global_, = captured.evidence["functions"][0]["output_globals"]
        decl = ir["nodes"][global_["declaration"]]
        value = ir["nodes"][global_["literal"]]
        symbol = ir["symbols"][global_["symbol"]]
        reject_ir(ir, root, [
            (symbol, "flags", 10), (decl, "flags", 257), (value, "coerced_type", 12),
            (value, "kind", 17), (symbol, "name_token", value["token"]),
        ])
        target = record["wasm"]
        binary = (folder / "Module.wasm").read_bytes()
        functions = captured.evidence["functions"]
        audit_layout(binary, target, functions)
        for change in ("address", "pointer", "version", "initializer", "alias"):
            other = copy.deepcopy(target)
            data = binary
            if change == "version":
                version = bytes(target["output_globals"][0]["bytes"])
                assert binary.count(version) == 1
                data = binary.replace(version, b"w" + version[1:])
            elif change == "initializer":
                address = bytes.fromhex("42d7839f809001210620014108")
                assert binary.count(address) == 1
                data = binary.replace(address, bytes.fromhex("42d8") + address[2:])
            elif change == "alias":
                other["empty_channels"] = False
            else:
                other["output_globals"][0][change] += 1
            try:
                audit_layout(data, other, functions)
            except ValueError:
                continue
            raise AssertionError("accepted wrong global " + change)
        print("Rejected 5 changes to output globals and startup")
        reject_wasm(folder, record, [
            ("global slot", "41e8c801", "41e0c801"),
            ("loaded extent", "410810fd17", "410410fd17"),
            ("packed long length", "80f0ab02101f", "80e0ab02101f"),
        ], goal="execution")
        reject_wasm(folder, record, [
            ("forwarding branch", "2002450d02", "2002450d01"),
        ], goal="execution", callee="$resolve")
    elif name == "guide_usage":
        reject_wasm(folder, record, [
            ("swapped topic lines", "4290fd87808001101f4298fd8780d006101f",
                                    "4298fd8780d006101f4290fd87808001101f"),
        ], goal="execution")
    elif name == "gp_editor_tool":
        reject_wasm(folder, record, [
            ("callee argument", "42f48282808005", "42f58282808005"),
            ("status", "42022100", "42032100"),
            ("return temporary", "20000b", "20010b"),
        ], goal="execution")
    elif name == "gp_barrier":
        reject_wasm(folder, record, [
            ("unrestored stack pointer", "20002401", "41002401"),
            ("new output", "2301210002400b200024010b", "02404200101f420010200b0b"),
        ], goal="execution")
    elif name == "gp_daemon_serve_finish":
        reject_wasm(folder, record, [("wrong stack global", "20012401", "20012400")], goal="scratch")
