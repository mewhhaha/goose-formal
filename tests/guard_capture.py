"""Replay the guarded source projection and check the quoted loop and continuation."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows, reject_ir
from trusted import capture, kernel, syntax


def check(path):
    folder = path if path.is_dir() else path.parent
    capture.replay_rows(folder)
    ir, root, body = checked_rows(folder)
    functions = body.evidence["functions"]
    entry = functions[0]
    assert entry["function"] == "cc_self_relative_image"
    scan = entry["guarded_scan"]
    assert entry["walk"] == [0, 4] and scan["slots"] == [30, 31, 32, 33]
    nodes = ir["nodes"]

    def statements(block):
        return list(capture.chain(capture.ReadTable(nodes), nodes[block]["first"]))

    _, _, _, _, guard, store, ret = statements(nodes[root]["right"])
    cursor, link, text, ok, loop, final = statements(guard["right"])
    borrow, advance, pad, typ, classify = statements(loop["right"])
    skip, = statements(pad["right"])
    string = nodes[classify["third"]]
    invalid = nodes[string["third"]]
    clear, stop = statements(invalid["right"])
    assert skip["kind"] == 35 and stop["kind"] == 34
    assert set(scan["jumps"]) == {skip["id"], stop["id"]} and scan["loop"] == loop["id"]
    assert nodes[advance["left"]]["symbol"] == cursor["symbol"]
    assert nodes[clear["left"]]["symbol"] == ok["symbol"]
    assert nodes[final["left"]]["symbol"] == nodes[store["left"]]["symbol"]
    reject_ir(ir, root, [
        (guard, "next", ret["id"]), (guard, "coerced_type", 1), (nodes[loop["right"]], "type_id", 5),
        (borrow, "captures", root), (nodes[pad["right"]], "coerced_type", 1),
        (skip, "symbol", root), (stop, "symbol", guard["id"]),
        (skip, "kind", 34), (stop, "kind", 33),
        (stop, "next", ret["id"]), (advance, "next", advance["id"]),
        (borrow, "next", pad["id"]), (pad, "next", classify["id"]),
        (link, "flags", link["flags"] & ~1), (text, "type_id", 4),
        (nodes[clear["left"]], "symbol", cursor["symbol"]),
        (nodes[final["left"]], "symbol", ok["symbol"]),
        (nodes[advance["left"]], "symbol", typ["symbol"]),
    ])

    # A valid source edit can still parse. It must fail to match the
    # unchanged checked rows, including the continuation after the loop.
    data = {int(k): v.encode() for k, v in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(body.evidence, body.checked_rows, data)
    module = entry["source"]
    source = data[module]
    lines = syntax.Source(source).lines
    for node, replacement in [(skip, b"break"), (stop, b"return false"),
                              (nodes[clear["right"]], b"true"), (nodes[store["left"]], b"false")]:
        token = ir["tokens"][node["token"]]
        start = lines[token["line"] - 1] + token["column"] - 1
        end = start + len(token["text"])
        assert source[start:end] == token["text"].encode()
        changed = source[:start] + replacement + source[end:]
        try:
            syntax.check_syntax(body.evidence, body.checked_rows, {**data, module: changed})
        except ValueError:
            continue
        raise AssertionError(f"source replay accepted a changed token at {node['id']}")

    # These variants retain a supported statement shape. Reproject them
    # and compare the resulting syntax with the original kernel term.
    quoted = (folder / "Capture.bend").read_text()
    proof = (folder / "Proof.bendtt").read_text()
    kernel.audit_tree(proof, quoted, functions)
    def literal(node):
        """A literal of its own, because a node has one place in a tree."""
        assert all(node[k] == -1 for k in ("left", "right", "third", "first", "next"))
        extra = max(nodes) + 1
        nodes[extra] = {**node, "id": extra}
        return extra

    variants = {
        "unconditional padding skip": [(pad, "left", literal(nodes[ok["right"]]))],
        "swapped break and continue": [(nodes[pad["right"]], "first", stop["id"]),
                                        (clear, "next", skip["id"])],
        "stale success flag": [(clear, "right", literal(nodes[ok["right"]]))],
        "stale final result": [(final, "right", literal(nodes[clear["right"]]))],
        "dropped false setter": [(store, "third", -1)],
    }
    for name, edits in variants.items():
        prior = [(node, key, node[key]) for node, key, _ in edits]
        for node, key, value in edits:
            node[key] = value
        changed = capture.capture_root(ir, root)
        projected = changed.modules()["Capture.bend"]
        for node, key, value in prior:
            node[key] = value
        assert projected != quoted, name
        try:
            kernel.audit_tree(proof, projected, changed.evidence["functions"])
        except ValueError as error:
            assert "captured tree differs from BendTT" in str(error), error
            continue
        raise AssertionError(f"accepted changed quoted scan with {name}")
    print("Rejected 4 source and", len(variants), "reprojected guarded-scan changes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    check(parser.parse_args().path)
