"""Compare the conditions `each` and `while` with a plain reading of them on small tables."""
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import contracts  # noqa: E402


# One record p with a table of i64 rows, and two i64 parameters.
ARGS = {"p": ("record", 0), ("p", "xs"): ("table", 0, 3), ("p", "xs", None): 5,
        ("p", "xs", "value"): ("i64", 0), ("p", "xs", "value", None): 5, "from": ("i64", 1), "to": ("i64", 2)}
TABLE = ["field", "p", "xs"]
CELL = lambda i: ["cell", TABLE, i, "value"]
EACH = lambda name, start, end, test: ["each", name, TABLE, start, end, test]
WHILE = lambda names, starts, going, steps, test: ["while", names, TABLE, starts, going, steps, test]


class Fault(Exception):
    pass


def meaning(expr, names, rows):
    """True or False, or a fault as soon as one is reached."""
    if type(expr) in (bool, int):
        return expr
    if type(expr) is str:
        return names[expr]
    op, *args = expr
    value = lambda e, more=(): meaning(e, {**names, **dict(more)}, rows)
    if op == "each":
        name, _, start, end, test = args
        at, stop = value(start), value(end)
        # One visit for each row and a final one.
        for _ in range(len(rows) + 1):
            if at >= stop:
                return True
            if not value(test, [(name, at)]):
                return False
            at += 1
        raise Fault
    if op == "while":
        these, _, starts, going, steps, test, *last = args
        if type(these) is str:
            these, starts, steps = [these], [starts], [steps]
        now = {x: value(e) for x, e in zip(these, starts)}
        for _ in range(len(rows) + 1):
            if not value(going, now.items()):
                return value(last[0], now.items()) if last else True
            if not value(test, now.items()):
                return False
            # A step sees the new values of the names before it.
            for x, e in zip(these, steps):
                now[x] = value(e, now.items())
        raise Fault
    if op == "cell":
        at = value(args[1])
        if not 0 <= at < len(rows):
            raise Fault
        return rows[at]
    if op == "len":
        return len(rows)
    if op == "&&":
        return value(args[0]) and value(args[1])
    if op == "||":
        return value(args[0]) or value(args[1])
    if op == "!":
        return not value(args[0])
    return {"signed<": int.__lt__, "signed>=": int.__ge__, "==": int.__eq__,
            "i64.add": int.__add__, "i64.sub": int.__sub__}[op](value(args[0]), value(args[1]))


def conditions():
    small = lambda i: ["signed<", CELL(i), 5]
    yield EACH("i", 0, "to", small("i"))
    yield EACH("i", "from", "to", small("i"))
    yield EACH("i", "from", CELL("to"), small("i"))  # the end can fault
    yield EACH("i", CELL("from"), "to", True)
    yield ["!", EACH("i", "from", "to", small("i"))]
    yield ["||", EACH("i", "from", "to", small("i")), ["==", "from", 1]]
    yield ["&&", ["signed>=", "from", 0], EACH("i", "from", "to", ["signed>=", "i", "from"])]
    # A range inside a range, over the outer index and its cell.
    yield EACH("i", "from", "to", EACH("j", 0, "i", ["signed<", CELL("j"), CELL("i")]))
    yield EACH("i", 0, "to", EACH("j", "i", CELL("i"), ["||", ["==", "i", "j"], small("j")]))
    yield EACH("i", 0, "to", ["&&", EACH("j", 0, 2, small("j")), ["signed>=", CELL("i"), "from"]])
    yield EACH("i", 0, "to", ["!", EACH("j", "from", "i", small("j"))])
    # A chain through the cells, which can go around, and one with a counter.
    inside = ["signed<", "at", ["len", TABLE]]
    yield WHILE("at", "from", inside, CELL("at"), ["!", ["==", "at", "to"]])
    yield WHILE(["n", "at"], [0, "from"], ["signed<", "n", "to"], [["i64.add", "n", 1], CELL("at")], inside)
    yield WHILE(["at", "n"], ["from", 0], ["signed<", "n", "to"], [CELL("at"), ["i64.add", "n", "at"]], ["signed<", "at", 7])
    yield WHILE("i", "to", ["signed>=", "i", 1], ["i64.sub", "i", 1], small(["i64.sub", "i", 1]))
    yield [*WHILE(["n", "at"], [0, "from"], ["signed<", "n", "to"], [["i64.add", "n", 1], CELL("at")], inside), small("at")]
    yield EACH("i", 0, "to", WHILE("at", "i", inside, CELL("at"), ["signed<", "at", 4]))


def refused():
    for wrong in (["each", "i", TABLE, 0, "to"], EACH("to", 0, "to", True), EACH("true", 0, "to", True),
                  EACH("a b", 0, "to", True), EACH("i", 0, "i", True), EACH("i", 0, True, True),
                  EACH("i", 0, "to", "i"), ["each", "i", "to", 0, "to", True], ["each", 1, TABLE, 0, "to", True],
                  ["&&", EACH("i", 0, "to", True), ["==", "i", 1]],
                  WHILE("i", 0, "i", "i", True), WHILE("to", 0, True, "to", True), WHILE("i", "i", True, "i", True),
                  WHILE("i", 0, True, True, True), WHILE(["i", "i"], [0, 0], True, ["i", "i"], True),
                  WHILE(["i", "j"], [0], True, ["i", "j"], True), WHILE(["i", "j"], [0, "i"], True, ["i", "j"], True),
                  WHILE([], [], True, [], True), WHILE(["i"], 0, True, ["i"], True), WHILE("i", 0, True, "i", "i"),
                  [*WHILE("i", 0, True, "i", True), "i"], [*WHILE("i", 0, True, "i", True), True, True]):
        try:
            contracts.condition(wrong, ARGS)
        except (ValueError, KeyError):
            continue
        raise AssertionError(f"accepted {wrong}")


def verify(library=ROOT / "src"):
    refused()
    rng = random.Random(1)
    terms, expected = [], []
    word = lambda n: "G.eval(G.Boundary{True{}, 0n}, G.EmptyEnv{}, S.Exact{})" if n == -1 else f"S.word({n}n)"
    for expr in conditions():
        kind, tree = contracts.condition(expr, ARGS)
        assert kind == "bit"
        text = contracts.render(tree)
        text = re.sub(r"\b(True|False)\b(?!\{)", r"\1{}", text)
        for _ in range(60):
            rows = [rng.randrange(8) for _ in range(rng.randrange(5))]
            # The model has no rule for adding one to the special form of
            # -1, so a nested range from there only gives a fault.
            start = -1 if rng.random() < 0.1 and str(expr).count("'each'") == 1 else rng.randrange(4)
            end = rng.randrange(6)
            try:
                want = 2 if meaning(expr, {"from": start, "to": end}, rows) else 1
            except Fault:
                want = 0
            table = "[" + ", ".join(f"[{x}n]" for x in rows) + "]"
            env = f"G.Bind{{2n, {word(end)}, G.Bind{{1n, {word(start)}, G.Bind{{0n, S.put(3n, S.table({table}), S.blank()), G.EmptyEnv{{}}}}}}}}"
            terms.append(f"verdict(G.eval({text}, {env}, S.Exact{{}}))")
            expected.append(want)
    chunks = [terms[at:at + 60] for at in range(0, len(terms), 60)]
    parts = ["import Base\nimport ./Semantics.bend as S\nimport ./Goose.bend as G\n",
             "def verdict(got: S.Value) -> Nat:\n  match got:\n    case S.Good{S.Bit{b}}: Bool.pick(Nat, b, 2n, 1n)\n"
             "    case S.Fault{}: 0n\n    case _: 3n\n"]
    for at, chunk in enumerate(chunks):
        want = expected[60 * at:60 * at + 60]
        parts.append(f"def case{at}() -> {{[{', '.join(chunk)}] == [{', '.join(f'{x}n' for x in want)}] : List<&2, Nat>}}:\n  {{==}}\n")
    with tempfile.TemporaryDirectory() as tmp:
        for path in library.glob("*.bend"):
            (Path(tmp) / path.name).write_bytes(path.read_bytes())
        (Path(tmp) / "Each.bend").write_text("\n".join(parts))
        out = subprocess.run(["bend", "Each.bend"], cwd=tmp, capture_output=True, text=True)
    assert out.returncode == 0 and "ALL PROOFS CHECK" in out.stdout, (out.stdout + out.stderr)[:3000]
    print(f"Evaluated {len(terms)} ranges: {expected.count(2)} true, {expected.count(1)} false, {expected.count(0)} faults")


if __name__ == "__main__":
    verify()
