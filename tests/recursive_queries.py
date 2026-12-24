"""Read-only queries that call themselves, with proofs that the tool generates."""
import json
from pathlib import Path
import subprocess
import tempfile

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from trusted import kernel

ROOT = Path(__file__).resolve().parents[1]

NONE = "Z.weight(31n)"


def node(kind, left=None, right=None, integer=0, flags=0, first=None, last=None, next=None, third=None, type=None, symbol=None):
    """A row with the columns that these queries read."""
    links = (NONE if i is None else f"{i}n" for i in (first, last, next, left, right, third, type, symbol))
    flags = flags if isinstance(flags, str) else f"{flags}n"
    return f"[{integer}n,{flags},{kind}n,0n,{','.join(links)}]"


def rows(*items):
    return "[" + ",".join(items) + "]"


FUNCTION, BLOCK, INTEGER, NULL, NAME, UNARY, CALL, MEMBER, INDEX, ARRAY, FILL, IF = 3, 11, 12, 16, 17, 18, 20, 21, 22, 24, 25, 27
MATCH, ARM, RETURN, CONTINUE, EMPTY, DEFER, YIELD = 31, 32, 33, 35, 47, 59, 62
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


def symbol(flags, index):
    return f"[0n,0n,0n,0n,0n,{flags}n,0n,0n,0n,{index}n]"


def record(kind, element=None, declaration=None, flags=0, linear=0):
    """A type with the columns that type_holds_linear reads."""
    element, declaration = ("Z.weight(63n)" if i is None else f"{i}n" for i in (element, declaration))
    return f"[{kind}n,{element},0n,{declaration},0n,{flags}n,{','.join(['0n'] * 13)},{linear}n]"


FLOW = rows(
    node(NAME), node(RETURN), node(BLOCK, last=1), node(BLOCK, last=1, flags="Z.weight(25n)"), node(IF, right=1, third=2),
    node(IF, right=1, third=0), node(CALL, symbol=1), node(CALL, symbol=0), node(CALL), node(BLOCK, last=99),
    node(FUNCTION, flags="Z.weight(36n)"), node(NAME, flags="Z.weight(36n)"), node(IF, right=0, third=99))
CALLED = rows(symbol(0, 4), symbol(64, 5))
KINDS = rows(record(7), record(8, linear=1), record(5, element=1), record(7, flags=8), record(8, declaration=1),
             record(8, declaration=0), record(5), record(5, element=99), record(5, element=8), record(8, declaration=99))
DECLARED = rows(node(NAME), node(NAME, type=1))
# These have no loop. The first one reads locals from its row, and the
# second one starts from any number and tests it against the rows itself.
CASES |= {
    "opt_diverges": [(f"{FLOW},{CALLED},{i}n", allowed, answer) for i, allowed, answer in [
        (0, True, False), (1, True, True), (2, True, True), (3, True, False), (4, True, True), (5, True, False),
        (6, True, True), (7, True, False), (8, True, False), (9, False, FAULT), (10, True, False), (11, True, True),
        (12, False, False)]],
    "type_holds_linear": [(f"{DECLARED},{KINDS},{i}n", allowed, answer) for i, allowed, answer in [
        (0, True, False), (1, True, True), (2, True, True), (3, True, True), (4, True, True), (5, True, False),
        (6, True, False), (7, False, False), (8, False, FAULT), (9, True, False), (10, False, False)]],
}


def shape(kind, element=None, count=0, declaration=None, flags=0, array=0, storage=0, length=None, pool=None, index=None):
    """A type with the columns that the comparisons of two types read."""
    element, declaration, length, pool, index = (
        "Z.weight(63n)" if i is None else f"{i}n" for i in (element, declaration, length, pool, index))
    return (f"[{kind}n,{element},{count}n,{declaration},0n,{flags}n,0n,0n,0n,{array}n,{storage}n,{length},0n,{pool},{index}]")


def variable(owner, type=2, flags=0):
    """A symbol with the columns that cg_private_place reads."""
    return f"[0n,{'Z.weight(63n)' if type is None else f'{type}n'},0n,0n,0n,{flags}n,0n,{owner}n]"


EQUAL = rows(
    shape(3, count=32), shape(3, count=32), shape(3, count=64), shape(3, count=32, flags=1), shape(7, 0), shape(7, 1), shape(7, 2),
    shape(5, 0, count=4, array=1), shape(5, 1, count=4, array=1), shape(5, 1, count=5, array=1), shape(8, declaration=1),
    shape(8, declaration=1), shape(8, declaration=2), shape(7, 13), shape(6, 99), shape(6, 0), shape(7, 0, flags=2), shape(2), shape(2))
SAME = rows(
    shape(9, declaration=1), shape(9, declaration=2), shape(9, declaration=1), shape(8, declaration=5, pool=0),
    shape(8, declaration=5), shape(8, declaration=5), shape(8, declaration=6), shape(3, count=32), shape(3, count=32),
    shape(3, count=64), shape(3, count=16, storage=1), shape(5, 7), shape(5, 9), shape(5, 8), shape(5, 7, array=1),
    shape(8, declaration=5, pool=99), shape(8, declaration=5, pool=6), shape(5, 99))
PRIVATE = rows(
    node(NAME, symbol=0), node(NAME, symbol=1), node(NAME, symbol=2), node(NAME, symbol=3), node(NAME, symbol=4), node(NAME),
    node(MEMBER, 0), node(INDEX, 6), node(MEMBER, 0, type=0), node(MEMBER, 1), node(NAME, symbol=9), node(MEMBER, 99),
    node(CALL), node(NAME, symbol=0, type=9), node(NAME, symbol=5))
VARIABLES = rows(variable(3), variable(4), variable(3, flags=2), variable(3, type=0), variable(3, type=None), variable(3, flags=128))
# These pass more than one number. Two of them compare two rows, with a
# depth that ends the comparison after 64 levels.
CASES |= {
    "model_top_const_eq": [(f"{EQUAL},{a},{b}n,{depth}n", allowed, answer) for a, b, depth, allowed, answer in [
        ("0n", 1, 0, True, True), ("0n", 2, 0, True, False), ("0n", 3, 0, True, False), ("4n", 5, 0, True, True),
        ("4n", 6, 0, True, False), ("7n", 8, 0, True, True), ("7n", 9, 0, True, False), ("10n", 11, 0, True, True),
        ("10n", 12, 0, True, False), ("4n", 16, 0, True, False), ("17n", 18, 0, True, True), ("4n", 5, 63, True, True),
        ("4n", 5, 64, True, False), ("0n", 1, 65, True, False), ("Z.weight(63n)", 1, 0, True, False),
        ("13n", 13, 0, False, True), ("13n", 4, 0, False, False), ("14n", 15, 0, False, FAULT), ("0n", 99, 0, False, FAULT)]],
    "model_may_same_type": [(f"{SAME},{a}n,{b}n,{depth}n", allowed, answer) for a, b, depth, allowed, answer in [
        (0, 2, 0, True, True), (0, 1, 0, True, False), (0, 3, 0, True, True), (0, 4, 0, True, False), (3, 4, 0, True, False),
        (4, 5, 0, True, True), (4, 6, 0, True, False), (7, 8, 0, True, True), (7, 9, 0, True, False), (7, 10, 0, True, True),
        (7, 4, 0, True, False), (11, 13, 0, True, True), (11, 12, 0, True, False), (11, 14, 0, True, False),
        (11, 13, 64, True, False), (16, 4, 0, True, True), (15, 4, 0, False, FAULT), (11, 17, 0, False, FAULT)]],
    "cg_private_place": [(f"{PRIVATE},{TYPES},{VARIABLES},3n,{i}n", allowed, answer) for i, allowed, answer in [
        (0, True, True), (1, True, False), (2, True, False), (3, True, False), (4, True, True), (5, True, False),
        (6, True, True), (7, True, True), (8, True, False), (9, True, False), (10, True, False), (11, False, FAULT),
        (12, True, False), (13, True, True), (14, True, False)]] + [(f"{CYCLE},{TYPES},{VARIABLES},3n,0n", False, FAULT)],
}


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
    "model_top_const_eq": [("array kind", "420552", "420c52"), ("reference kind", "420752", "420c52"), ("flag kind", "420251", "420351")],
    "model_may_same_type": [
        ("array kind", "420552", "420c52"), ("record kind", "420852", "420c52"), ("next depth", "42017c", "42027c"),
    ],
    "cg_private_place": [("member kind", "421551", "421451"), ("name kind", "421152", "421052"), ("symbol flags", "42820183", "42800183")],
    "opt_diverges": [
        ("right branch", "1741286a4104", "1741246a4104"), ("builtin", "420451", "420651"), ("break kind", "422251", "422451"),
    ],
    "type_holds_linear": [
        ("record kind", "420852", "420952"), ("array kind", "420552", "420652"),
        ("answer for a linear record", "410121020c03", "410021020c03"),
    ],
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


def arity_checks(folder, record):
    """The kernel audit rejects a call or a signature with another number of arguments."""
    module = (folder / "Module.wasm").read_bytes()
    proof = (folder / "Proof.bendtt").read_text()
    fn = json.loads((folder / "capture.json").read_bytes())["functions"][0]
    target, deep = record["wasm"], fn["deep"]
    kernel.audit_links(proof, module, target, deep=deep)
    count, own = len(target["parameters"]), target["function_index"]
    direct = next(line for line in proof.splitlines() if line.startswith("Target_3a_direct : "))
    calls = [[i, n + (i == own)] for i, n in target["calls"]]
    for name, text, changed in [
            ("one parameter less", proof, {**target, "parameters": target["parameters"][:-1]}),
            ("one parameter more", proof, {**target, "parameters": [*target["parameters"], "i64"]}),
            ("a call with one more argument", proof, {**target, "calls": calls}),
            ("no direct call", proof.replace(direct, direct.replace(f"+{kernel.nat(count)}", f"+{kernel.nat(count + 1)}")
                                             if count > 3 else ""), target)]:
        try:
            kernel.audit_links(text, module, changed, deep=deep)
        except ValueError:
            continue
        raise AssertionError(f"accepted {name}")
    print("Rejected 4 other argument counts")


def missing_route(record, name):
    """A condition that leaves out a link the query follows gets no proof."""
    conditions = json.loads((ROOT / f"examples/{name}.json").read_text())
    requires = conditions[0]["requires"]
    (requires if requires[0] == "ends" else requires[-1])[3].pop()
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
    arity_checks(folder, record)
    conditions = {"cg_replayable": "codegen/recursive/replayable", "cc_has_yield": "codegen/recursive/has-yield",
                  "opt_diverges": "optimizer/recursive/diverges", "model_top_const_eq": "codegen/recursive/top-const-eq"}
    if name in conditions:
        missing_route(record, conditions[name])
    check_examples(folder, CASES[name])
    reject_wasm(folder, record, CHANGES[name], goal="inner_level")
