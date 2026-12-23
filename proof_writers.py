"""Build ordinary Bend proof terms for a fixed sequence of writer calls.

These hints are outside the trusted checker. Each equality names the original
capture and final byte law. The kernel checks the individual expansions,
intermediate states, and their composition.
"""
import json
import re


def operand(term, state):
    """Evaluate one setup term to its interpreter atom. The kernel checks it."""
    if hit := re.fullmatch(r"G.Name\{(\d+)n\}", term):
        if hit[1] in state:
            return state[hit[1]]
    elif hit := re.fullmatch(r"G.Integer\{(\d+)n\}", term):
        return f"S.Word{{{hit[1]}n}}"
    elif hit := re.fullmatch(r"G.Boundary\{((?:True|False)\{\}), (\d+)n\}", term):
        return f"S.Limit{{{hit[1]},{hit[2]}n}}"
    elif hit := re.fullmatch(r"G.Power\{(\d+)n\}", term):
        return f"S.Power{{{hit[1]}n}}"
    elif hit := re.fullmatch(r"G.If\{(G.Name\{\d+n\}), ((?:[^{},]|\{[^{}]*(?:\{\})?[^{}]*\})+), (G.Name\{\d+n\})\}", term):
        test = operand(hit[1], state)
        if test in ("S.Bit{True{}}", "S.Bit{False{}}"):
            return operand(hit[2] if "True" in test else hit[3], state)
    raise ValueError("fixed writer setup needs constants chosen by the mode")


def setup(items, mode):
    """The scalar atoms bound before the first call, in one mode."""
    state = dict(mode)
    for slot, term in items:
        state[slot] = operand(term, state)
        yield state[slot]


def calls(source):
    tree = source.split("def tree() -> G.Expr:\n", 1)[-1].split("\n\n", 1)[0].strip()
    lines = tree.removeprefix("G.Block{").splitlines()
    settings, values = [], []
    for line in lines[:-1]:
        hit = re.fullmatch(r"\s*G.Let\{(\d+)n, (.*\}),", line)
        if hit and hit[1] == "0" and hit[2].startswith("G.Call{"):
            values.append((hit[1], re.sub(r"\bbody(\d+)\(\)", r"C.body\1()", hit[2])))
        elif hit and hit[1] != "0" and not values:
            settings.append((hit[1], hit[2]))
        else:
            raise ValueError("fixed writer needs constant setup and then a direct call at each step")
    if not values or lines[-1].strip() != "G.Name{0n}" + "}" * (len(settings) + len(values) + 1):
        raise ValueError("expected a final return of the writer buffer")
    return settings, values


def prefix_bytes(laws, name, count):
    # The user gives the byte groups in the law, one per call. Rechecking
    # flatten against the law also protects against a stale or misread hint.
    hit = re.search(rf"^def {name}\(\) -> List<&2,\s*List<&2,\s*Nat>>:\s*\n((?: +[^\n]*\n?)+)", laws, re.M)
    if not hit:
        raise ValueError(f"expected a byte group per call in {name}()")
    raw = re.sub(r"#.*", "", hit[1]).replace("Nil{}", "[]")
    groups = json.loads(re.sub(r"(\d+)n\b", r"\1", raw))
    if (not isinstance(groups, list) or len(groups) != count or
            any(not isinstance(group, list) or any(type(b) is not int or not 0 <= b < 256 for b in group)
                for group in groups)):
        raise ValueError(f"expected {count} groups of bytes in {name}()")
    prefix = []
    yield "Nil{}"
    for group in groups:
        prefix.extend(f"{b}n" for b in group)
        yield "[" + ",".join(prefix) + "]" if prefix else "Nil{}"


def steps(laws, name, extra, slots, atoms, prefix, tree):
    # The first steps bind setup atoms. Every later one appends its bytes.
    n, first = len(slots), len(atoms)

    def env(i):
        return f"{name}_env{i}(xs)" if i else f"C.inputs(xs{extra})"

    def out(i):
        return atoms[i - 1] if 0 < i <= first else f"S.Buffer{{xs,{name}_bytes{max(i - first, 0)}()}}"

    def run(i):
        return f"{prefix}{name}_run{i}(xs)"

    end = f"S.Good{{{out(n)}}}"
    if not prefix:
        for i, data in enumerate(prefix_bytes(laws, name, n - first)):
            yield f"def {name}_bytes{i}() -> List<&2,Nat>:\n  {data}"
        for i in range(1, n + 1):
            value = f"G.Bind{{{slots[i - 1]}n,S.Good{{{out(i)}}},{env(i - 1)}}}"
            yield f"def {name}_env{i}(+xs: List<&2,Nat>) -> G.Env:\n  {value}"
    for i in range(n):
        yield f"""def {prefix}{name}_step{i}(+xs: List<&2,Nat>) ->
  {{G.execute(G.expand({prefix}call{i}(),{env(0)}),{env(i)},S.Exact{{}}) == S.Good{{{out(i+1)}}} : S.Value}}:
  {{==}}"""
    for i in reversed(range(n + 1)):
        body = "{==}" if i == n else (
            f"F.advance({slots[i]}n,{prefix}part{i}(),{prefix}call{i}(),{prefix}part{i+1}(),{env(0)},{env(i)},{out(i+1)},{env(i+1)},{end},\n"
            f"    {{==}},{{==}},{prefix}fixed{i+1}(),{prefix}{name}_step{i}(xs),{run(i+1)})")
        yield f"""def {prefix}{name}_run{i}(+xs: List<&2,Nat>) ->
  {{G.execute(G.expand({prefix}part{i}(),{env(0)}),{env(i)},S.Exact{{}}) == {end} : S.Value}}:
  {body}"""
    yield f"""def {prefix}{name}(+xs: List<&2,Nat>) ->
  {{G.eval({tree},C.inputs(xs{extra}),S.Exact{{}}) ==
   S.Good{{S.Buffer{{xs,F.flatten(L.{name}())}}}} : S.Value}}:
  F.start({tree},{env(0)},{prefix}part0(),{end},{prefix}shape(),{{==}},{run(0)})"""


def proof(source, laws, capture, check_calls):
    if not capture.writer or len(capture.parameters) != 1 + len(capture.globals) or len(capture.globals) > 1:
        raise ValueError("fixed writer needs one output buffer and an optional boolean global")
    modes = [("narrow", ",False{}"), ("wide", ",True{}")] if capture.globals else [("narrow", "")]
    settings, values = calls(source)
    items = settings + values
    n = len(items)
    slots = [slot for slot, _ in items]
    parts = ["""import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./FixedWriter.bend as F
import ./Capture.bend as C
import ./LAWS.bend as L"""]
    if check_calls:
        parts.append("import ./Contracts.bend as K\nimport ./Requires.bend as R")

    # Run the same proof again with the callee conditions inserted at
    # their original sites. The byte prefixes and environments are shared.
    for prefix in (("", "checked_") if check_calls else ("",)):
        tree = "K.enforce(C.tree(),R.rules())" if prefix else "C.tree()"
        for i, (_, item) in enumerate(items):
            value = f"K.enforce(call{i}(),R.rules())" if prefix else item
            parts.append(f"def {prefix}call{i}() -> G.Expr:\n  {value}")
        parts.append(f"def {prefix}part{n}() -> G.Expr:\n  G.Name{{0n}}")
        parts.append(f"""def {prefix}fixed{n}() ->
  {{G.needs_expansion({prefix}part{n}(),False{{}}) == False{{}} : Bool}}:
  {{==}}""")
        for i in reversed(range(n)):
            parts.append(f"""def {prefix}part{i}() -> G.Expr:
  G.Let{{{slots[i]}n,{prefix}call{i}(),{prefix}part{i+1}()}}""")
            parts.append(f"""def {prefix}fixed{i}() ->
  {{G.needs_expansion({prefix}part{i}(),False{{}}) == False{{}} : Bool}}:
  F.static_part({slots[i]}n,{prefix}part{i}(),{prefix}call{i}(),{prefix}part{i+1}(),{{==}},{{==}},{prefix}fixed{i+1}())""")
        parts.append(f"def {prefix}shape() -> {{{tree} == G.Block{{{prefix}part0()}} : G.Expr}}:\n  {{==}}")
        for name, extra in modes:
            mode = {str(item['slot']): f"S.Bit{{{extra[1:]}}}" for item in capture.globals}
            atoms = list(setup(settings, mode))
            parts.extend(steps(laws, name, extra, slots, atoms, prefix, tree))
    return "\n\n".join(parts) + "\n"
