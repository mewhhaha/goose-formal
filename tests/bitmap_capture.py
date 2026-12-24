"""Recheck the two loop-carried bindings and the detached source return."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from trusted import capture, contracts, syntax


PAIRS = {
    "life_next_live": ("live_bits", "live_words"),
    "life_next_holder": ("live_holder_bits", "live_holder_words"),
    "life_next_local_holder": ("local_holder_bits", "local_holder_words"),
}


def reject(check, reason):
    try:
        check()
    except ValueError as error:
        if reason not in str(error):
            raise
    else:
        raise AssertionError(f"missing rejection for {reason}")


def copied(nodes, i):
    """Copy an expression, so that a changed row does not share its nodes."""
    if i == -1:
        return -1
    new = max(nodes) + 1
    nodes[new] = {**nodes[i], "id": new}
    for key in ("left", "right", "third", "first", "next"):
        nodes[new][key] = copied(nodes, nodes[i][key])
    return new


def check_member(folder, name):
    capture.replay_rows(folder)
    saved = json.loads((folder / "capture.json").read_text())
    rows = json.loads((folder / "CheckedRows.json").read_text())
    sources = {int(k): v.encode() for k, v in json.loads((folder / "Sources.json").read_text()).items()}
    syntax.check_syntax(saved, rows, sources)
    fn, = saved["functions"]
    fields = fn["projected"]["observed"]
    assert fn["function"] == name and tuple(f["name"] for f in fields) == PAIRS[name]
    assert fn["walk"] == [0, fields[1]["ordinal"]]

    # A bitmap rule names two distinct scalar u64 arrays and the i64
    # parameter. A record row can have a "value" column of the same type.
    raw = (folder / "contracts.json").read_bytes()
    rule, = json.loads(raw)
    _, data, summary, after = rule["requires"]
    assert rule["requires"] == ["bitmap", *(["field", "l", key] for key in PAIRS[name]), "after"]
    contracts.parse_contracts(raw, saved)
    for args in ((data, data, after), (data, summary, 0)):
        bad = json.dumps([{**rule, "requires": ["bitmap", *args]}]).encode()
        reject(lambda: contracts.parse_contracts(bad, saved), "bitmap expects distinct")
    fields[0]["table"]["row"] = fn["projected"]["id"]
    reject(lambda: contracts.parse_contracts(raw, saved), "bitmap expects distinct")
    fields[0]["table"]["row"] = 9

    ir = {key: {row["id"]: row for row in rows[key]} for key in capture.TABLES}
    ir["pointer_bytes"] = rows["pointer_bytes"]
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 30)
    hit, step, bound, reload = capture.chain(capture.ReadTable(nodes), nodes[loop["right"]]["first"])
    word = nodes[reload["right"]]
    other = next(n for n in nodes.values() if n["kind"] == 22 and
                 nodes[n["left"]]["symbol"] != nodes[word["left"]]["symbol"])
    six = next(n for n in nodes.values() if n["kind"] == 12 and n["type_id"] == 5 and n["integer"] == 6)
    detached = nodes[fn["unreachable_return"]]
    magnitude = nodes[nodes[detached["first"]]["left"]]

    # Reproject each fixture from the checked rows before comparing it
    # with any archived model or hash. Both tables have u64 elements.
    for node, key, value, reason in (
        (word, "left", copied(nodes, other["left"]), "bound on the same table"),
        (word, "right", copied(nodes, other["right"]), "reload at that cursor"),
        (step, "right", copied(nodes, six["id"]), "unit cursor step"),
        (bound, "third", copied(nodes, hit["right"]), "early return in a word scan"),
        (magnitude, "integer", 2, "detached return -1"),
    ):
        old = node[key]
        assert old != value
        node[key] = value
        reject(lambda: capture.capture_root(ir, fn["root"]), reason)
        node[key] = old

    # The trailing statement was unreachable during checking. Its
    # original spelling must still match the independent source parser.
    token = ir["tokens"][magnitude["token"]]
    source = sources[token["source"]]
    line = source.splitlines(keepends=True)
    offset = sum(map(len, line[:token["line"] - 1])) + token["column"] - 1
    assert source[offset:offset + 1] == b"1"
    sources[token["source"]] = source[:offset] + b"2" + source[offset + 1:]
    reject(lambda: syntax.check_syntax(saved, rows, sources), "differs from source")
