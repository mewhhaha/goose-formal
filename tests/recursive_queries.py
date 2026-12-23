"""Read-only queries that call themselves, with proofs that the tool generates."""
import json
from pathlib import Path
import subprocess
import tempfile

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm

ROOT = Path(__file__).resolve().parents[1]

NONE = "Z.weight(31n)"


def node(kind, left=None, right=None, integer=0, flags=0, first=None, last=None, next=None, third=None, type=None):
    """A row with the columns that these queries read."""
    links = (NONE if i is None else f"{i}n" for i in (first, last, next, left, right, third, type))
    flags = flags if isinstance(flags, str) else f"{flags}n"
    return f"[{integer}n,{flags},{kind}n,0n,{','.join(links)}]"


def rows(*items):
    return "[" + ",".join(items) + "]"


FUNCTION, BLOCK, INTEGER, NULL, NAME, UNARY, CALL, MEMBER, INDEX, ARRAY, FILL, IF = 3, 11, 12, 16, 17, 18, 20, 21, 22, 24, 25, 27
MATCH, ARM, CONTINUE, EMPTY, DEFER, YIELD = 31, 32, 35, 47, 59, 62
REFERENCE, TAIL, DEFAULT = 49, 64, "Z.weight(24n)"
# A reference, an optional one and a slice.
TYPES = "[[7n,0n,0n,0n,0n,0n],[7n,0n,0n,0n,0n,2n],[6n,0n,0n,0n,0n,0n]]"
FAULT = "S.Fault{}"
PATHS = rows(node(NAME), node(MEMBER, 0), node(UNARY, 1, integer=23), node(UNARY, 1), node(MEMBER), node(MEMBER, 9), node(9))
CYCLE = rows(node(MEMBER, 1), node(MEMBER, 0))
CASES = {
    "cc_loop_path": [
        *((f"{PATHS},{i}n", True, answer) for i, answer in enumerate((True, True, True, False, False))),
        (f"{PATHS},5n", False, "S.Fault{}"), (f"{PATHS},6n", True, False), (f"{PATHS},7n", False, "S.Fault{}"),
        (f"{CYCLE},0n", False, "S.Fault{}"),
        # The link of a plain unary operator is not followed.
        (rows(node(UNARY, 0)) + ",0n", True, False),
    ],
    "cg_replayable": [
        *((f"{PATHS},{i}n", True, answer) for i, answer in enumerate((True, True, True, True, True))),
        (f"{PATHS},5n", False, "S.Fault{}"), (f"{PATHS},6n", True, False), (f"{CYCLE},1n", False, "S.Fault{}"),
        (rows(node(NAME), node(9), node(INDEX, 0, 0), node(INDEX, 0, 1)) + ",2n", True, True),
        (rows(node(NAME), node(9), node(INDEX, 0, 0), node(INDEX, 0, 1)) + ",3n", True, False),
        # The condition asks for both links, although the first one decides.
        (rows(node(9), node(INDEX, 0, 5)) + ",1n", False, False),
    ],
}


def loops(nodes, answers, types=False):
    """The answer for each listed row, or a pair with the value of the condition."""
    extra = f",{TYPES}" if types else ""
    return [(f"{rows(*nodes)}{extra},{i}n", *(a if isinstance(a, tuple) else (True, a))) for i, a in answers.items()]


# In each of these a child comes before its next one, and a row 99 does
# not exist. A condition asks for all links that a visit could follow.
CASES |= {
    "check_empty_tree": loops([
        node(ARRAY), node(ARRAY, first=0), node(ARRAY, flags=DEFAULT, type=2), node(ARRAY, flags=DEFAULT, type=0),
        node(MATCH, first=5), node(ARM, right=0, next=6), node(ARM, right=3),
        node(MATCH, first=8), node(ARM, right=0, next=9), node(ARM, right=1),
        node(BLOCK, flags=TAIL, last=0), node(IF, right=0, third=3), node(IF, right=0), node(MATCH),
    ], {0: True, 1: False, 2: False, 3: True, 4: True, 7: False, 10: True, 11: True, 12: False, 13: False}, types=True)
    + loops([
        node(MATCH, first=99), node(ARRAY, first=0), node(MATCH, first=3), node(ARM, right=1, next=99),
        node(ARRAY, flags=DEFAULT, type=9), node(MATCH, first=6), node(ARM, right=5),
    ], {0: (False, FAULT), 2: (False, False), 4: (False, FAULT), 5: (False, FAULT)}, types=True),
    "check_branch_array_literal": loops([
        node(ARRAY), node(FILL), node(ARRAY, flags=DEFAULT, type=2), node(NAME),
        node(MATCH, first=5), node(ARM, right=3, next=6), node(ARM, right=0), node(MATCH, first=8), node(ARM, right=3),
        node(IF, right=3, third=1), node(BLOCK, flags=TAIL, last=1), node(MATCH, first=12), node(ARM, right=0, next=99),
        node(MATCH, first=99),
    ], {0: True, 1: True, 2: False, 3: False, 4: True, 7: False, 9: True, 10: True,
        11: (False, True), 13: (False, FAULT)}, types=True),
    "check_proven_nonnull": loops([
        node(NAME, type=0), node(NAME, type=1), node(NULL, type=0), node(UNARY, 1, integer=REFERENCE),
        node(UNARY, 5, integer=REFERENCE), node(NAME, type=2), node(MATCH, first=7), node(ARM, right=0, next=8),
        node(ARM, right=4), node(MATCH), node(MATCH, first=11), node(ARM, right=1), node(IF, right=0, third=4),
        node(UNARY, 14, integer=REFERENCE), node(NAME, type=9), node(MATCH, first=99),
    ], {0: True, 1: False, 2: False, 3: False, 4: True, 5: False, 6: True, 9: False, 10: False, 12: True,
        13: (False, FAULT), 15: (False, FAULT)}, types=True),
    "cg_index_effects": loops([
        node(NAME), node(CALL), node(ARRAY, first=3), node(NAME, next=4), node(NAME, 1),
        node(INDEX, 0, 0, third=6), node(INTEGER), node(ARRAY, first=8), node(NAME, next=0),
        node(CALL, 99), node(ARRAY, first=99),
    ], {0: False, 1: True, 2: True, 3: False, 5: False, 7: False, 9: (False, True), 10: (False, FAULT)}),
    "cc_has_yield": loops([
        node(NAME), node(YIELD), node(BLOCK, first=3), node(NAME, next=4), node(UNARY, 1), node(CALL, third=1),
        node(ARRAY, third=1), node(FUNCTION, first=1), node(BLOCK, first=99), node(BLOCK, first=10), node(NAME, next=0),
    ], {0: False, 1: True, 2: True, 3: False, 5: False, 6: True, 7: False, 8: (False, FAULT), 9: False}),
    "opt_has_defer": loops([
        node(NAME), node(DEFER), node(BLOCK, first=3), node(EMPTY, next=4), node(IF, third=1), node(CONTINUE, 1),
        node(FUNCTION, right=1), node(IF, 0, 0, third=0), node(BLOCK, first=99), node(BLOCK, 1), node(BLOCK, right=1),
    ], {0: False, 1: True, 2: True, 3: False, 5: False, 6: False, 7: False, 8: (False, FAULT), 9: True, 10: True}),
}
CHANGES = {
    "cc_loop_path": [
        ("followed column", "1741246a", "1741286a"), ("operator", "4217520d01", "4218520d01"),
        ("answer at a name", "410121020c010b0240", "410021020c010b0240"),
    ],
    "cg_replayable": [
        ("second child", "1741286a", "1741246a"), ("integer kind", "420c520d01", "420d520d01"),
        ("answer below zero", "0d00410121020c010b2000", "0d00410021020c010b2000"),
    ],
    "check_empty_tree": [
        ("next child", "1741206a4104", "1741246a4104"),
        ("answer below the loop", "410021020c04", "410121020c04"),
        ("match kind", "421f52", "422052"),
    ],
    "check_branch_array_literal": [
        ("next child", "1741206a4104", "1741246a4104"),
        ("answer below the loop", "410121020c04", "410021020c04"),
        ("fill kind", "421952", "421a52"),
    ],
    "check_proven_nonnull": [
        ("next child", "1741206a4104", "1741246a4104"),
        ("answer below the loop", "410021020c04", "410121020c04"),
        ("reference operator", "423152", "423252"),
    ],
    "cg_index_effects": [
        ("next child", "1741206a4104", "1741246a4104"),
        ("answer below the loop", "410121020c03", "410021020c03"),
        ("last effect kind", "420a52", "420952"),
    ],
    "cc_has_yield": [
        ("next child", "1741206a4104", "1741246a4104"),
        ("answer below the loop", "410121020c03", "410021020c03"),
        ("call kind", "421451", "421551"),
    ],
    "opt_has_defer": [
        ("next child", "1741206a4104", "1741246a4104"),
        ("answer below the loop", "410121020c03", "410021020c03"),
        ("defer kind", "423b52", "423c52"),
    ],
}


def capture_checks(folder):
    """The nested calls keep the receiver, the guard its test and a loop its shape."""
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    fn = nodes[root]
    guard = nodes[nodes[nodes[fn["right"]]["first"]]["left"]]
    calls = [n for n in nodes.values() if n["kind"] == 20 and n["symbol"] == fn["symbol"]
             and nodes[n["first"]]["symbol"] == nodes[fn["first"]]["symbol"]]
    receiver, link = nodes[calls[0]["first"]], nodes[nodes[calls[0]["first"]]["next"]]
    changes = [(guard, "integer", 40), (receiver, "symbol", nodes[guard["left"]]["symbol"]), (link, "type_id", 1)]
    for loop in [n for n in nodes.values() if n["kind"] == 28]:
        step = early = nodes[nodes[loop["right"]]["first"]]
        while step["next"] >= 0:
            step = nodes[step["next"]]
        changes += [(loop, "third", loop["left"]), (early, "third", early["right"]), (step, "integer", 37),
                    (nodes[step["left"]], "symbol", nodes[guard["left"]]["symbol"])]
    reject_ir(ir, root, changes)


def missing_route(record, name):
    """A condition that leaves out a link the query follows gets no proof."""
    conditions = json.loads((ROOT / f"examples/codegen/recursive/{name}.json").read_text())
    conditions[0]["requires"][3].pop()
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "conditions.json"
        path.write_text(json.dumps(conditions))
        result = subprocess.run([ROOT / "gooxedo", "verify", record["source"], record["function"], "--module", record["module"],
                                 "--auto", "--wasm", "-O2", "--contracts", path], capture_output=True, text=True)
    assert result.returncode and "Safety.total: found no proof that the condition excludes a fault" in result.stderr, result.stderr
    print("Refused a condition without one of the links")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    capture_checks(folder)
    if name in ("cg_replayable", "cc_has_yield"):
        missing_route(record, "replayable" if name == "cg_replayable" else "has-yield")
    check_examples(folder, CASES[name])
    reject_wasm(folder, record, CHANGES[name], goal="inner_level")
