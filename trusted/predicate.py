"""Read a single Boolean return from the archived source for the Bend frontend proof."""

import json
import shutil

from . import syntax


def require(ok, message):
    if not ok:
        raise ValueError(f"source predicate: {message}")


def expression(node, param, constants):
    tag, (_, text), *children = node
    if tag == "bool":
        return "P.Truth{True{}}" if text == "true" else "P.Truth{False{}}"
    require(tag == "binary", "expected a comparison, && or ||")
    left, right = children
    if text in ("&&", "||"):
        op = "Both" if text == "&&" else "Either"
        return f"P.{op}{{{expression(left, param, constants)}, {expression(right, param, constants)}}}"
    require(param and left[0] == "name" and left[1][1] == param[0][1],
            "comparison must read the sole parameter on the left")
    if right[0] == "integer":
        n = right[2]
        literal = f"P.Plain{{{n}n}}"
    else:
        require(right[0] == "name" and right[1][1] in constants, "expected an integer or constant")
        slot, n, ty = constants[right[1][1]]
        require(ty == param[1] and right[1][1] != param[0][1], "wrong constant type or binding")
        literal = f"P.Named{{{slot}n,{n}n}}"
    require(0 <= n <= (255 if param[1] == "u8" else 8191), "literal outside the supported range")
    relations = {"==": "EqualTo", "!=": "Differs", "<": "Below", "<=": "AtMost",
                 ">": "Above", ">=": "AtLeast"}
    require(text in relations, "unsupported comparison")
    sign = "Signed" if param[1] == "i64" and text not in ("==", "!=") else ""
    return f"P.Compare{{P.{sign}{relations[text]}{{}}, {literal}}}"


def proof(folder, wasm=False, backend=False):
    # The receipt audit has already reproduced Capture.bend. Use the
    # declaration locations to find the source, then build the predicate
    # from parser output without walking the checked expression nodes.
    evidence, rows, raw = (json.loads((folder / f).read_text())
                           for f in ("capture.json", "CheckedRows.json", "Sources.json"))
    checked = syntax.Checked(evidence, rows, {int(i): syntax.source_file(s.encode()) for i, s in raw.items()})
    require(len(evidence["functions"]) == 1, "calls are unsupported")
    function = evidence["functions"][0]
    _, params, result, block = checked.parser(checked.nodes[function["root"]]).function()
    require(result == ("bool",) and (not params or len(params) == 1 and params[0][1] in ("u8", "i64")),
            "expected a Boolean function with zero parameters or one u8 or i64")
    statements = block[2]
    require(len(statements) == 1 and statements[0][0] == "return" and len(statements[0][2]) == 1,
            "expected one return")
    constants = {}
    for c in evidence.get("constants", {}).values():
        _, mutable, names, value = checked.parser(checked.nodes[c["declaration"]]).declaration()
        require(not mutable and len(names) == 1 and value[0] == "integer", "expected a literal constant")
        name, ty = names[0]
        require(name[1] not in constants and name[1] == c["name"], "ambiguous constant")
        constants[name[1]] = c["slot"], value[2], ty
    source = expression(statements[0][2][0], params[0] if params else None, constants)
    arg = "x" if params else ""
    binder = "  for +x: Nat\n" if params else ""
    check = f"""import Base
import ./Predicate.bend as P
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C

def source() -> P.Expr:
  {source}

law quotation:
  {{C.tree() == G.Block{{G.Return{{P.lower(source())}}}} : G.Expr}}

def quotation():
  {{==}}

law agrees:
{binder}  {{G.eval(C.tree(),C.inputs({arg}),S.Exact{{}}) == S.bit(P.meaning(source(),{arg or '0n'})) : S.Value}}

def agrees({arg}):
  P.correct(source(),{arg or '0n'})
"""
    if not wasm:
        return check
    args = "x, " if params else ""
    duplicate = "  +x = x\n" if params else ""
    implementation = "import ./BACKEND.bend as Backend\n" if backend else ""
    return implementation + """import ./Wasm.bend as W
import ./Refine.bend as R
import ./Target.bend as Target
""" + check + f"""
law emitted:
{binder}  for +m: Nat
  {{W.run(Target.code(),Target.inputs({arg}),m) == S.bit(P.meaning(source(),{arg or '0n'})) : S.Value}}

def emitted({args}m):
{duplicate}  +m = m
  Equal.trans(S.Value,W.run(Target.code(),Target.inputs({arg}),m),
    G.eval(C.tree(),C.inputs({arg}),S.Modulo{{m}}),S.bit(P.meaning(source(),{arg or '0n'})),
    Target.execution({args}m),R.returned(C.tree(),C.inputs({arg}),m,
      S.Bit{{P.meaning(source(),{arg or '0n'})}},agrees({arg})))
"""


def assemble(src, archive, destination, artifacts=None):
    """For Wasm, recheck the archived execution proof with the new theorem."""
    check = proof(archive, bool(artifacts), artifacts and "BACKEND.bend" in artifacts)
    for source in src.glob("*.bend"):
        shutil.copyfile(source, destination / source.name)
    if artifacts:
        for name in ("capture.json", "Module.wasm", "contracts.json"):
            if name in artifacts:
                shutil.copyfile(archive / name, destination / name)
        for source in archive.glob("*.bend"):
            if source.name in artifacts:
                shutil.copyfile(source, destination / source.name)
        verify = destination / "Verify.bend"
        verify.write_text("import ./Check.bend as SourceCheck\n" + verify.read_text())
    else:
        shutil.copyfile(archive / "Capture.bend", destination / "Capture.bend")
    (destination / "Check.bend").write_text(check)
