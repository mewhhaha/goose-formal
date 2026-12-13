"""Small trusted projection of goosew v2026.6-2's checked node tables.

This does not use the code generator in src/lower.goose. Keep the tree in
source order, including blocks, conversions, lets and name references. The
Bend interpreter resolves the symbols and executes the captured operations.
"""

from dataclasses import dataclass
import json


# Type IDs in goosew selfhost/model.goose, checked against the type table.
TYPES = {
    1: ("bool", "Bool", 2, 1, 0),
    5: ("i64", "Nat", 3, 64, 0),
    6: ("u8", "Nat", 3, 8, 1),
    9: ("u64", "Nat", 3, 64, 1),
    12: ("const u8[:]", "Nat", 6, -1, 4),
}
# Use the operator spelling from the token, independently of the lowering
# pass's numeric opcode dispatch.
OPS = {"&&": "And", "||": "Or", "==": "Eq", "!=": "Ne", "<": "Lt",
       ">": "Gt", "<=": "Le", ">=": "Ge", "-": "Sub"}


def require(ok, why):
    if not ok:
        raise ValueError(f"IR capture: {why}")


def row(table, i):
    require(type(i) is int and 0 <= i < len(table) and table[i]["id"] == i,
            f"invalid table link {i}")
    return table[i]


def chain(nodes, i):
    seen = set()
    while i != -1:
        require(i not in seen, "cyclic node list")
        seen.add(i)
        n = row(nodes, i)
        yield n
        i = n["next"]


@dataclass
class Capture:
    parameters: list
    tree: str
    evidence: dict

    def modules(self):
        names = [f"p{i}" for i in range(len(self.parameters))]
        params = [f"{name}: {TYPES[ty][1]}" for name, ty in zip(names, self.parameters)]
        args = ", ".join(names)
        env = "G.EmptyEnv{}"
        for i, ty in enumerate(self.parameters):
            tag = "Bit" if ty == 1 else "Word"
            env = f"G.Bind{{{i}n, S.{tag}{{p{i}}}, {env}}}"

        imports = """import Base
import ./Semantics.bend as S
import ./Goose.bend as G
"""
        program = imports + f"""
def tree() -> G.Expr:
  {self.tree}

def inputs({", ".join(params)}) -> G.Env:
  {env}
"""
        context = "".join(f"  for {param}\n" for param in params)
        invocation = f"Model.run({args})"
        evaluate = f"G.eval(C.tree(), C.inputs({args}), "
        proof = imports + f"""import ./Refine.bend as R
import ./Capture.bend as C
import ./Model.bend as Model
import ./PROOF.bend as User

law translation:
{context}  {{{invocation} == S.predicate({evaluate}S.Exact{{}})) : Maybe<&2, Bool>}}

def translation({args}):
  {{==}}

law preservation:
{context}  for modulus: Nat
  for answer: Bool
  for ok: {{{invocation} == Some{{answer}} : Maybe<&2, Bool>}}
  {{S.predicate({evaluate}S.Modulo{{modulus}})) == Some{{answer}} : Maybe<&2, Bool>}}

def preservation({", ".join(names + ["modulus", "answer", "ok"])}):
  R.success(C.tree(), C.inputs({args}), modulus, answer, ok)
"""
        return {"Capture.bend": program, "Verify.bend": proof,
                "capture.json": json.dumps(self.evidence, indent=2) + "\n"}


def capture(ir, name):
    nodes, tokens, types, symbols = (ir[k] for k in ("nodes", "tokens", "types", "symbols"))
    root = row(nodes, 0)
    require(root["kind"] == 0, "missing root module")
    matches = [n for n in chain(nodes, root["first"]) if n["kind"] == 3
               and row(tokens, n["token"])["source"] == 0
               and row(tokens, n["token"])["text"] == name]
    require(len(matches) == 1, "expected one top-level function in the input module")
    fn = matches[0]
    signature = row(types, fn["type_id"])
    require(signature["kind"] == 10 and signature["declaration"] == fn["id"]
            and signature["element"] == 1 and fn["flags"] & 256
            and fn["third"] == -1 and fn["captures"] == -1, "unsupported function signature")
    require(row(nodes, fn["left"])["next"] == -1, "multiple results")
    params = list(chain(nodes, fn["first"]))
    block = row(nodes, fn["right"])
    require(block["kind"] == 11, "expected function body")
    statements = list(chain(nodes, block["first"]))
    require(statements and statements[-1]["kind"] == 33, "missing final return")
    *locals_, ret = statements
    require(ret["symbol"] == fn["symbol"], "nonlocal return")
    bindings, projection = {}, {}

    def record(n):
        projection[n["id"]] = n
        return row(tokens, n["token"])

    def bind(n, kind):
        t = record(n)
        sym = row(symbols, n["symbol"])
        ty = n["type_id"]
        require(n["kind"] == kind and ty in TYPES and not n["flags"] & 1
                and sym["node"] == n["id"] and sym["type_id"] == ty
                and sym["owner"] == fn["id"] and sym["id"] not in bindings,
                f"unsupported binding on line {t['line']}")
        tyrow = row(types, ty)
        require(tuple(tyrow[k] for k in ("kind", "count", "flags")) == TYPES[ty][2:],
                "unexpected type table")
        require(ty != 12 or tyrow["element"] == 6, "expected byte slice")
        bindings[sym["id"]] = {"slot": len(bindings), "name": t["text"],
                               "type": TYPES[ty][0], "node": n["id"]}

    def term(i):
        n = row(nodes, i)
        t = record(n)
        k, ty, sym = n["kind"], n["type_id"], n["symbol"]
        require(n["coerced_type"] == -1 and n["captures"] == -1 and ty in TYPES,
                f"unsupported type or coercion at node {i}")
        if k == 17 and sym in bindings:
            require(bindings[sym]["type"] == TYPES[ty][0], "name type changed")
            return f"G.Name{{{bindings[sym]['slot']}n}}"
        if k == 15 and ty == 1 and t["text"] in ("true", "false"):
            return "G.Boolean{" + t["text"].title() + "{}}"
        if k == 12 and ty in (6, 9) and 0 <= n["integer"] < 1 << TYPES[ty][3]:
            return f"G.Integer{{{n['integer']}n}}"
        if k == 18 and t["text"] == "!" and ty == 1:
            return "G.Not{" + term(n["left"]) + "}"
        if k == 19 and t["text"] in OPS:
            op = t["text"]
            allowed = (1,) if op in ("&&", "||") else (9,) if op == "-" else (6, 9)
            operand = row(nodes, n["left"])["type_id"]
            require(sym == -1 and n["integer"] == t["kind"] and ty == (9 if op == "-" else 1)
                    and operand in allowed and row(nodes, n["right"])["type_id"] == operand,
                    f"unsupported operator types at node {i}")
            return f"G.Binary{{S.{OPS[op]}{{}}, {term(n['left'])}, {term(n['right'])}}}"
        if k == 27 and ty == 1:
            return f"G.If{{{term(n['left'])}, {term(n['right'])}, {term(n['third'])}}}"
        if k == 11 and row(nodes, n["first"])["next"] == -1:
            return "G.Block{" + term(n["first"]) + "}"
        if k == 45 and ty == 9:
            source = row(nodes, n["left"])
            wrapping = n["flags"] & 512
            require(source["type_id"] == 5 and (wrapping or source["kind"] == 20),
                    "unsupported cast")
            return ("G.WrapU64{" if wrapping else "G.CastU64{") + term(n["left"]) + "}"
        if k == 20 and ty == 5:
            callee = row(symbols, sym)
            arg = row(nodes, n["first"])
            require(callee["flags"] & 64 and callee["node"] == -1
                    and row(tokens, callee["name_token"])["text"] == "len"
                    and arg["next"] == -1 and arg["type_id"] == 12, "unsupported call")
            return "G.Length{" + term(arg["id"]) + "}"
        raise ValueError(f"IR capture: unsupported node {i} on line {t['line']}")

    for n in (fn, block, ret):
        record(n)
    for p in params:
        bind(p, 4)
    initializers = []
    for local in locals_:
        init = term(local["right"])
        require(row(nodes, local["right"])["type_id"] == local["type_id"], "implicit let cast")
        bind(local, 10)
        initializers.append((bindings[local["symbol"]]["slot"], init))
    result = row(nodes, ret["first"])
    require(result["next"] == -1 and result["type_id"] == 1, "expected bool return")
    tree = "G.Return{" + term(result["id"]) + "}"
    for slot, init in reversed(initializers):
        tree = f"G.Let{{{slot}n, {init},\n    {tree}}}"
    evidence = {"function": name, "root": fn["id"], "symbols": bindings,
                "nodes": list(projection.values()),
                "tokens": [tokens[i] for i in sorted({n["token"] for n in projection.values()})]}
    return Capture([p["type_id"] for p in params], "G.Block{" + tree + "}", evidence)
