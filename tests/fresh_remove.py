"""A fill in the final conditional has no source rounds of its own."""
import json

from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, kernel
from trusted.loops import guarded_call


def controls(folder, target):
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    entry = original.evidence["functions"][0]
    statements = kernel.siblings(nodes[nodes[root]["right"]]["first"], nodes)
    loop = statements[-2]
    assert loop["kind"] == 29
    scan = nodes[nodes[loop["right"]]["first"]]
    store = nodes[nodes[scan["right"]]["first"]]
    step = nodes[store["next"]]
    final = nodes[statements[-1]["first"]]
    resize = nodes[guarded_call(statements, nodes)]
    length = nodes[nodes[resize["first"]]["next"]]
    fill = nodes[length["next"]]
    reject_ir(ir, root, [
        (nodes[scan["left"]], "integer", 37), (store, "integer", 38),
        (step, "kind", 35), (nodes[final["left"]], "integer", 39),
        (length, "type_id", 4), (nodes[fill["left"]], "integer", 2),
    ])
    # Check scheduling independently of the yes/no result of the guard.
    # An else, an extra statement or a second call cannot hide a fill.
    for node, key, wrong in ((final, "third", final["right"]), (final, "next", loop["id"]),
                             (resize, "next", step["id"]), (resize, "kind", 29)):
        changed = {**nodes, node["id"]: {**node, key: wrong}}
        assert guarded_call(statements, changed) is None

    groups = [(0, kernel.projected_fields(original.evidence, original.projected))]

    def audit(items):
        changed = {**entry, "loops": items}
        evidence = {**original.evidence, "functions": [changed]}
        capture.query_loops(evidence["functions"])
        kernel.audit_procedure(evidence, changed, changed["emission"], groups, target)

    scan_limit, fit = entry["loops"]
    assert scan_limit == {"limit": ["rows", 0, 116], "loops": []} and fit == {"fill": 116}
    audit(entry["loops"])
    try:
        audit([{**scan_limit, "limit": ["rows", 0, 115]}, fit])
    except ValueError as exc:
        assert "not an input" in str(exc), exc
    else:
        raise AssertionError("accepted the length of a different array as the scan limit")
    for altered in ([scan_limit], [fit, scan_limit], [scan_limit, fit, fit],
                    [scan_limit, {"fill": 115}], [{**scan_limit, "loops": [fit]}]):
        try:
            audit(altered)
        except ValueError as exc:
            assert "fill" in str(exc), exc
        else:
            raise AssertionError(f"accepted a changed fill position or field: {altered}")


MUTATIONS = [
    ("negative key", "2001420053", "2001420055"),
    ("scan exit", "200c200d59", "200c200d55"),
    ("keep comparison", "200152450d00", "200151450d00"),
    ("write index", "42017c210b", "42027c210b"),
    ("scan step", "42017c210c", "42027c210c"),
    ("resize guard", "200b55450d00", "200b53450d00"),
    ("fill word", "427f210c", "427e210c"),
    ("pool advance", "6b21032002", "6a21032002"),
    ("length publication", "36020420024104", "36020020024104"),
]


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    controls(folder, receipt["wasm"])
    reject_wasm(folder, receipt, MUTATIONS, "BACKEND.runs")
