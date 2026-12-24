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
        ("p", "xs", "value"): ("i64", 0), ("p", "xs", "value", None): 5, "from": ("i64", 1), "to": ("i64", 2), "ys": ("table", 3)}
TABLE = ["field", "p", "xs"]
CELL = lambda i: ["cell", TABLE, i, "value"]
EACH = lambda name, start, end, test: ["each", name, TABLE, start, end, test]
WHILE = lambda names, starts, going, steps, test: ["while", names, TABLE, starts, going, steps, test]


class Fault(Exception):
    pass


def meaning(expr, names, rows):
    """True or False, or a fault as soon as one is reached. A slice is a name for its rows."""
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
        these, bound, starts, going, steps, test, *last = args
        bound = names[bound] if type(bound) is str else rows
        if type(these) is str:
            these, starts, steps = [these], [starts], [steps]
        now = {x: value(e) for x, e in zip(these, starts)}
        for _ in range(len(bound) + 1):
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
    # The rows of a slice parameter give the number of rounds.
    count = lambda table: ["while", "i", table, 0, ["signed<", "i", "to"], ["i64.add", "i", 1], True]
    yield count("ys")
    yield ["&&", count("ys"), count(TABLE)]


def random_conditions(seed, count):
    """Loops in loops with one to three keys in any order, and conditions on the last values."""
    rng = random.Random(seed)

    def number(names):
        kind = rng.randrange(6)
        if kind == 0:
            return CELL(rng.choice(names))
        if kind == 1:
            return ["i64.add", rng.choice(names), rng.randrange(3)]
        return rng.randrange(5) if kind == 2 else rng.choice(names)

    def test(names, depth, free):
        kind = rng.randrange(8)
        if kind == 0:
            return ["!", test(names, depth, free)]
        if kind == 1:
            return [rng.choice(["&&", "||"]), test(names, depth, free), test(names, depth, free)]
        if kind < 5 and depth:
            return loop(names, depth - 1, free)
        return [rng.choice(["signed<", "signed>=", "=="]), rng.choice([CELL(rng.choice(names)), *names]), number(names)]

    def loop(names, depth, free):
        count = rng.choice([1, 1, 2, 3])
        new, free = free[:count], free[count:]
        inner = [*names, *new]
        going = ["signed<", new[0], number(names)]
        steps = [["i64.add", new[0], rng.choice([1, 1, 2])]]
        for _ in new[1:]:
            steps.append(["i64.add", rng.choice(new), rng.randrange(3)] if rng.random() < 0.6 else number(inner))
        if rng.random() < 0.3:  # follow a table
            steps[0] = CELL(new[0])
        starts = [number(names) for _ in new]
        order = list(range(count))
        rng.shuffle(order)  # the counter need not come first
        keys, starts, steps = ([x[i] for i in order] for x in (new, starts, steps))
        last = [test(new if rng.random() < 0.6 else inner, depth, free)] if rng.random() < 0.8 else []
        if count == 1 and rng.random() < 0.5:
            keys, starts, steps = keys[0], starts[0], steps[0]
        check = test(inner, depth, free) if rng.random() < 0.7 else True
        return ["while", keys, TABLE, starts, going, steps, check, *last]

    # A step sees the new values of the keys before it, and only of those.
    ahead, same = ["i64.add", "a", 1], ["i64.add", "a", 0]
    yield ["while", ["a", "b"], TABLE, ["from", 0], ["signed<", "a", "to"], [ahead, same], True, ["==", "b", "to"]]
    yield ["while", ["b", "a"], TABLE, [0, "from"], ["signed<", "a", "to"], [same, ahead], True, ["==", "b", "to"]]
    for _ in range(count):
        tree = loop(["from", "to"], rng.randrange(3), list("abcdefghi"))
        yield rng.choice([tree, ["!", tree], ["||", tree, ["==", "from", 1]], ["&&", tree, tree]])


def refused():
    for wrong in (["each", "i", TABLE, 0, "to"], EACH("to", 0, "to", True), EACH("true", 0, "to", True),
                  EACH("a b", 0, "to", True), EACH("i", 0, "i", True), EACH("i", 0, True, True),
                  EACH("i", 0, "to", "i"), ["each", "i", "to", 0, "to", True], ["each", 1, TABLE, 0, "to", True],
                  ["&&", EACH("i", 0, "to", True), ["==", "i", 1]],
                  WHILE("i", 0, "i", "i", True), WHILE("to", 0, True, "to", True), WHILE("i", "i", True, "i", True),
                  WHILE("i", 0, True, True, True), WHILE("p", 0, True, "from", True),
                  WHILE("i", True, True, "i", True), ["&&", WHILE("i", 0, True, "i", True), ["==", "i", 1]],
                  WHILE(["i", "i"], [0, 0], True, ["i", "i"], True),
                  WHILE(["i", "j"], [0], True, ["i", "j"], True), WHILE(["i", "j"], [0, "i"], True, ["i", "j"], True),
                  WHILE([], [], True, [], True), WHILE(["i"], 0, True, ["i"], True), WHILE("i", 0, True, "i", "i"),
                  ["while", "i", "to", 0, True, "i", True], ["while", "ys", "ys", 0, True, "ys", True],
                  [*WHILE("i", 0, True, "i", True), "i"], [*WHILE("i", 0, True, "i", True), True, True]):
        try:
            contracts.condition(wrong, ARGS)
        except (ValueError, KeyError):
            continue
        raise AssertionError(f"accepted {wrong}")


def verify(library=ROOT / "src", seed=1, count=60):
    refused()
    rng = random.Random(1)
    terms, expected = [], []
    word = lambda n: "G.eval(G.Boundary{True{}, 0n}, G.EmptyEnv{}, S.Exact{})" if n == -1 else f"S.word({n}n)"
    trials = [*((c, 60) for c in conditions()), *((c, 12) for c in random_conditions(seed, count))]
    for expr, samples in trials:
        kind, tree = contracts.condition(expr, ARGS)
        assert kind == "bit"
        text = contracts.render(tree)
        text = re.sub(r"\b(True|False)\b(?!\{)", r"\1{}", text)
        for _ in range(samples):
            rows = [rng.randrange(8) for _ in range(rng.randrange(5))]
            # The model has no rule for adding one to the special form of
            # -1, so a nested range from there only gives a fault.
            start = -1 if rng.random() < 0.1 and samples == 60 and str(expr).count("'each'") == 1 else rng.randrange(4)
            end = rng.randrange(6)
            slice_rows = [[0]] * (rng.randrange(5) if "'ys'" in str(expr) else 0)
            try:
                want = 2 if meaning(expr, {"from": start, "to": end, "ys": slice_rows}, rows) else 1
            except Fault:
                want = 0
            table = "[" + ", ".join(f"[{x}n]" for x in rows) + "]"
            ys = f"S.table([{', '.join(['[0n]'] * len(slice_rows))}])"
            env = f"G.Bind{{3n, {ys}, G.Bind{{2n, {word(end)}, G.Bind{{1n, {word(start)}, G.Bind{{0n, S.put(3n, S.table({table}), S.blank()), G.EmptyEnv{{}}}}}}}}}}"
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
    print(f"Evaluated {len(terms)} conditions: {expected.count(2)} true, {expected.count(1)} false, {expected.count(0)} faults")


if __name__ == "__main__":
    # A seed and a number of random conditions can follow.
    verify(ROOT / "src", *map(int, sys.argv[1:]))
