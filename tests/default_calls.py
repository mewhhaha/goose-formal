"""Challenge the interface audit without requiring an execution proof for inspect."""
import json
import subprocess

from trusted import frontend
from trusted.capture import chain


SOURCE = """struct Meta { size: i64 = 2, limit: i64 = -1 }

fn choose(left: i64, right: i64) -> i64 { return left; }

fn inspect(key: i64, index: i64 = -1, enabled: bool = false,
           label: const u8[:] = "key", opt: Meta&? = null, data: Meta = Meta{}) -> i64 {
    if enabled { return index; }
    return key;
}

fn query(key: i64, other: i64) -> i64 {
    return inspect(choose(key, other)) + inspect(other, key);
}
"""


def check(work, compiler):
    source = work / "arguments.goose"
    source.write_text(SOURCE)
    raw = subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", source])
    counts = frontend.check(raw, None)["checks"]
    assert (counts["defaultable_calls"], counts["calls_with_defaults"], counts["inserted_arguments"],
            counts["default_argument_fields"]) == (2, 2, 9, 4)
    ir = json.loads(raw)
    nodes = ir["nodes"]
    first, second = [n for n in nodes if n["kind"] == 20 and ir["tokens"][n["token"]]["text"] == "inspect"]
    nested, index, enabled, label, opt, record = chain(nodes, first["first"])
    _, alternate, *_ = chain(nodes, second["first"])
    size, limit = chain(nodes, record["first"])
    wrong = [
        (first, "symbol", nested["symbol"], "wrong call link"),
        (alternate, "token", nodes[nested["first"]]["token"], "outside supplied slot"),
        (enabled, "integer", 1, "wrong default copy"),
        (enabled, "flags", 0, "wrong default flags"),
        (enabled, "type_id", 5, "wrong default copy"),
        (label, "token", enabled["token"], "wrong default copy"),
        (opt, "left", index["id"], "unexpected default operand"),
        (index, "integer", 21, "wrong default copy"),
        (nodes[index["left"]], "integer", 2, "wrong default copy"),
        (nodes[record["left"]], "type_id", 5, "wrong default record"),
        (record, "first", limit["id"], "missing default field"),
        (limit, "symbol", size["symbol"], "wrong default field"),
        (size, "right", limit["right"], "wrong default copy"),
        (nodes[nodes[limit["right"]]["left"]], "integer", 0, "wrong default copy"),
    ]
    for node, key, value, reason in wrong:
        original = node[key]
        assert original != value
        node[key] = value
        try:
            frontend.check(json.dumps(ir).encode(), None)
        except ValueError as exc:
            assert reason in str(exc), exc
        else:
            raise AssertionError(f"accepted {reason} at {node['id']}.{key}")
        finally:
            node[key] = original

    # Collapse two supplied arguments into one, preserving token offsets.
    source.write_text(SOURCE.replace("inspect(other, key)", "inspect(other+ key)"))
    try:
        frontend.check(raw, None)
    except ValueError as exc:
        assert "wrong default copy" in str(exc), exc
    else:
        raise AssertionError("accepted a different supplied argument count")
    print("Checked default argument expansion and rejected", len(wrong) + 1, "changes")
