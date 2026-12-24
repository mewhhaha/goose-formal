"""Run random programs with loops under right and wrong limits. No limit may change an answer."""
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import loops

LOCALS, STEPS, COUNT = 5, 300, 400
CALLEE = "W.Groups{9n, 0n}"


class Leave(Exception):
    """A branch that still has to cross `depth` labels."""
    def __init__(self, depth):
        self.depth = depth


class Endless(Exception):
    pass


def run(code, params, callee, fuel):
    """The answer of a body as an engine gives it: the value of local 0."""
    state = [*params, *[None] * (LOCALS - len(params))]

    def test(guard):
        kind, i, c = guard
        x = state[i]
        if x is None:
            raise KeyError(i)
        return x < c if kind == "lt" else x == c

    def read(i):
        if state[i] is None:
            raise KeyError(i)
        return state[i]

    def seq(items):
        for item in items:
            fuel[0] -= 1
            if fuel[0] < 0:
                raise Endless
            match item:
                case "set", i, c:
                    state[i] = c
                case "add", i, j, c:
                    state[i] = read(j) + c
                case "sum", i, j, k:
                    state[i] = read(j) + read(k)
                case "br", d:
                    raise Leave(d)
                case "br_if", guard, d:
                    if test(guard):
                        raise Leave(d)
                case "call", i, j, k:
                    state[i] = run(callee, (read(j), read(k)), None, fuel)
                case ("block" | "if") as kind, *guard, body:
                    if kind == "block" or test(*guard):
                        try:
                            seq(body)
                        except Leave as to:
                            if to.depth:
                                raise Leave(to.depth - 1) from None
                case "loop", body:
                    while True:
                        try:
                            seq(body)
                            break
                        except Leave as to:
                            if to.depth:
                                raise Leave(to.depth - 1) from None
    try:
        seq(code)
    except Leave as to:
        assert to.depth == 0
    return read(0)


def program(rng, calls):
    guard = lambda: (rng.choice(("lt", "lt", "eq")), rng.randrange(LOCALS), rng.randrange(6))

    def items(depth, labels, room):
        out = []
        for _ in range(rng.randint(1, 4)):
            kind = rng.choice(("add", "add", "sum", "set", "br_if", "br_if", "block", "if", "loop", "loop", *["call"] * calls))
            if kind in ("block", "if", "loop") and not room:
                kind = "add"
            i, j, k = (rng.randrange(LOCALS) for _ in range(3))
            if kind == "add":
                out.append(("add", i, i if rng.random() < 0.7 else j, rng.randrange(3)))
            elif kind == "sum" or kind == "call":
                out.append((kind, i, j, k))
            elif kind == "set":
                out.append(("set", i, rng.randrange(6)))
            elif kind == "br_if":
                out.append(("br_if", guard(), rng.randrange(labels)))
            elif kind == "block":
                out.append(("block", items(depth + 1, labels + 1, room - 1)))
            elif kind == "if":
                out.append(("if", guard(), items(depth + 1, labels + 1, room - 1)))
            else:
                body = items(depth + 1, labels + 1, room - 1)
                # Usually count one local, so that the loop ends.
                n = rng.randrange(LOCALS)
                if rng.random() < 0.8:
                    body = [("add", n, n, 1), ("br_if", ("lt", rng.randrange(LOCALS), 1), 1) if rng.random() < 0.2 else
                            ("if", ("eq", n, rng.randint(2, 7)), [("br", rng.choice((2, 2, labels + 1)))]), *body]
                # Sometimes the body falls out of the loop instead.
                out.append(("loop", body + ([("br", 0)] if rng.random() < 0.85 else [])))
        return out
    # Give every local a value first. The rest runs inside the body's label.
    return [*(("set", i, rng.randrange(4)) for i in range(2, LOCALS)), *items(0, 1, 3)]


def quoted(code):
    """The body as W.Code. A branch to its last label leaves the block around it."""
    def seq(items):
        out = "W.End{}"
        for item in reversed(items):
            step = lambda *ops: "".join(f"W.Step{{W.{op}, " for op in ops) + out + "}" * len(ops)
            const = lambda c: f"Const64{{{c}n}}"
            test = lambda g: (f"Get{{{g[1]}n}}", const(g[2]), "LtS64{}" if g[0] == "lt" else "Eq64{}")
            match item:
                case "set", i, c:
                    out = step(const(c), f"Set{{{i}n}}")
                case "add", i, j, c:
                    out = step(f"Get{{{j}n}}", const(c), "Add64{}", f"Set{{{i}n}}")
                case "sum", i, j, k:
                    out = step(f"Get{{{j}n}}", f"Get{{{k}n}}", "Add64{}", f"Set{{{i}n}}")
                case "br", d:
                    out = step(f"Br{{{d}n}}")
                case "br_if", guard, d:
                    out = step(*test(guard), f"BrIf{{{d}n}}")
                case "call", i, j, k:
                    out = f"W.Call{{{CALLEE}, 2n, callee(), {step(f'Set{{{i}n}}')}}}"
                    out = f"W.Step{{W.Get{{{j}n}}, W.Step{{W.Get{{{k}n}}, {out}}}}}"
                case "block", body:
                    out = f"W.Block{{{seq(body)}, {out}}}"
                case "loop", body:
                    out = f"W.Loop{{{seq(body)}, {out}}}"
                case "if", guard, body:
                    out = f"W.IfVoid{{{seq(body)}, {out}}}"
                    out = "".join(f"W.Step{{W.{op}, " for op in test(guard)) + out + "}}}"
        return out
    return f"W.Block{{{seq(code)}, W.Step{{W.Get{{0n}}, W.End{{}}}}}}"


def trips(shape, limit, keep=lambda: False):
    out = "W.NoTrips{}"
    for inside in reversed(shape):
        if keep():
            out = f"W.Kept{{{out}}}"
            continue
        out = f"W.Trip{{{limit()}n, {trips(inside, limit, keep)}, {out}}}"
    return out


def cases(seed=1):
    rng = random.Random(seed)
    made = 0
    while made < COUNT:
        callee, code = program(rng, 0), program(rng, made % 2)
        params = rng.randrange(4), rng.randrange(4)
        try:
            answer = run(code, params, callee, [STEPS])
        except Endless:
            # The model may not find an end either.
            answer = None
        text = quoted(code)
        if "W.Loop{" not in text:
            continue
        made += 1
        yield params, quoted(callee), text, answer, rng


def verify(library=ROOT / "src", seed=1):
    parts = ["""import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

# Zero is a fault, one the right answer and two another answer.
def verdict(got: S.Value, want: Nat) -> Nat:
  match got:
    case S.Good{S.Word{n}}: Bool.pick(Nat, Nat.is_eq(n, want), 1n, 2n)
    case S.Fault{}: 0n
    case _: 2n
"""]
    kinds, terms = [], []
    for i, (params, callee, text, answer, rng) in enumerate(cases(seed)):
        parts.append(f"def callee{i}() -> W.Code:\n  {callee}\n")
        parts.append(f"def code{i}() -> W.Code:\n  {text.replace('callee()', f'callee{i}()')}\n")
        shape, inner = loops.compiled_shape(text), loops.compiled_shape(callee)
        locals_ = f"W.SetAt{{1n, W.Long{{{params[1]}n}}, W.SetAt{{0n, W.Long{{{params[0]}n}}, W.BaseLocals{{}}}}}}"

        def looped(width, limits, callees):
            return f"verdict(W.looped(code{i}(), {locals_}, 4096n, {width}n, {limits}, {callees}), {answer or 0}n)"
        listed = lambda w, t: f"W.Callee{{{CALLEE}, {w}n, {t}, W.NoCallee{{}}}}"
        few = lambda: rng.randrange(6)
        some = lambda: rng.random() < 0.5
        wrong = [[]] * rng.randrange(3) + [rng.choice((shape, inner))]
        for kind, term in (
                ("right", looped(LOCALS, trips(shape, lambda: 12), listed(LOCALS, trips(inner, lambda: 12)))),
                ("limit", looped(LOCALS, trips(shape, few), listed(LOCALS, trips(inner, few)))),
                ("shape", looped(LOCALS, trips(wrong, few), listed(LOCALS, trips(shape, few)))),
                ("width", looped(rng.randrange(LOCALS), trips(shape, lambda: 12),
                                 listed(rng.randrange(LOCALS), trips(inner, lambda: 12)))),
                ("kept", looped(LOCALS, trips(shape, lambda: 12, some), listed(LOCALS, trips(inner, lambda: 12, some)))),
                ("all kept", looped(LOCALS, trips(shape, few, lambda: True), listed(LOCALS, trips(inner, few, lambda: True)))),
                ("unlisted", looped(LOCALS, trips(shape, lambda: 12), "W.NoCallee{}"))):
            kinds.append((kind, i, answer))
            terms.append(term)
    chunks = [terms[at:at + 100] for at in range(0, len(terms), 100)]
    for at, chunk in enumerate(chunks):
        parts.append(f"def all{at}() -> List<&2, Nat>:\n  [{', '.join(chunk)}]\n")
    parts.append("def show() -> {[" + ", ".join(f"all{at}()" for at in range(len(chunks))) +
                 "] == Nil{} : List<&2, List<&2, Nat>>}:\n  {==}\n")
    with tempfile.TemporaryDirectory() as tmp:
        for path in library.glob("*.bend"):
            (Path(tmp) / path.name).write_bytes(path.read_bytes())
        (Path(tmp) / "Attacks.bend").write_text("\n".join(parts))
        out = subprocess.run(["bend", "Attacks.bend"], cwd=tmp, capture_output=True, text=True)
    # The failed law prints every verdict.
    found = re.search(r"- expected : (\[\[.*?\]\])\n", out.stdout + out.stderr, re.S)
    assert found, (out.stdout + out.stderr)[:2000]
    verdicts = [int(x) for x in re.findall(r"(\d+)n", found[1])]
    assert len(verdicts) == len(kinds)
    wrong = [(k, v) for k, v in zip(kinds, verdicts) if v == 2 or v == 1 and k[2] is None]
    assert not wrong, f"{len(wrong)} wrong answers, first {wrong[:5]}"
    for kind in ("right", "limit", "shape", "width", "kept", "all kept", "unlisted"):
        got = [v for (k, _, answer), v in zip(kinds, verdicts) if k == kind and answer is not None]
        print(f"{kind}: {got.count(1)} right answers, {got.count(0)} faults, no wrong answer")
    # Every program whose loops cannot fall out must run with enough rounds.
    assert sum(v == 1 for (k, _, _), v in zip(kinds, verdicts) if k == "right") > COUNT // 4


if __name__ == "__main__":
    verify()
