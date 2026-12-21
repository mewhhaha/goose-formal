"""Local #197 experiment. Run with GOOSEW and SELFHOST from the pinned build.

Run python3 tests/decimal_initializer.py from the repository root.
The source check stops after digits.len. BendTT checks the fill and
copy fragments separately and binds the intervening loop shape. The
reference dispatcher selects Trap on this body. Only Node executes
that entire loop. This test does not produce a receipt.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from decimal_loop import ROOT, projection
from changes import execution_probe
from trusted import capture, kernel, layout, reference, syntax, wasm


def require(condition, label):
    if not condition:
        raise ValueError(label)


def reject(label, operation, *args):
    try:
        operation(*args)
    except ValueError as error:
        if str(error) == label:
            return
        raise
    raise AssertionError(f"accepted {label}")


def declaration(source, token):
    """Parse up to the use of the array, starting at the selected function."""
    p = syntax.Parser(source, source.locate(token) - 1)
    name, params, results = p.signature()
    require(name[1] == "cc_u64" and not results and
            [(n[1], t) for n, t in params] == [("out", "u8[>..]&"), ("value", "u64")], "signature")
    p.take("{")
    require(p.expression()[0] == "if", "first statement")
    first = p.i
    require(source.tokens[first + 1][1] == "digits", "declaration order")
    array = p.declaration()
    require(source.tokens[p.i + 1][1] == "start", "declaration order")
    cursor = p.declaration()
    return first, array, cursor


def typed(nodes, types, symbols):
    """Check the repeat separately from matching its source spelling."""
    def node(i, kind, ty, flags, *, left=-1, right=-1, first=-1, following=-1,
             value=0, sym=-1, scope=53364):
        n = nodes[i]
        require((n["id"], n["kind"], n["type_id"], n["flags"], n["scope"]) ==
                (i, kind, ty, flags, scope), f"type {i}")
        require((n["left"], n["right"], n["first"], n["next"]) ==
                (left, right, first, following), f"links {i}")
        require(n["integer"] == value and n["symbol"] == sym, f"operand {i}")
        require(n["captures"] == n["coerced_type"] == n["third"] == n["origin"] ==
                n["aux"] == -1, f"conversion {i}")

    require(nodes[641242]["right"] == 641249 and nodes[641249]["kind"] == 11 and
            nodes[641249]["first"] == 641264 and nodes[641264]["kind"] == 27 and
            nodes[641264]["next"] == 641267, "statement order")
    node(641267, 10, 5079, 257, left=641269, right=641271, following=641276, sym=39756)
    node(641269, 39, 5079, 0, left=641268, right=641270, scope=-1)
    node(641268, 38, 6, 0, scope=-1)
    node(641270, 12, -1, 0, value=20, scope=-1)
    node(641271, 25, 5079, 8448, first=641272, right=641273)
    node(641272, 12, 6, 8448, value=0)
    node(641273, 12, 5, 8448, value=20)
    node(641276, 10, 5, 257, right=641278, following=641281, sym=39757, scope=53365)
    for i in (641267, 641276):
        n = nodes[i]
        s = symbols[n["symbol"]]
        require((s["id"], s["node"], s["owner"], s["name_token"], s["scope"], s["type_id"], s["flags"]) ==
                (n["symbol"], i, 641242, n["token"], n["scope"], n["type_id"], 8), "local binding")
    node(641278, 20, 5, 549755822336, first=641277, left=852101, sym=17978, scope=53365)
    builtin = symbols[17978]
    require(builtin["node"] == builtin["owner"] == -1 and builtin["flags"] == 65, "length builtin")
    recv = nodes[641277]
    require((recv["kind"], recv["symbol"], recv["type_id"], recv["next"]) == (17, 39756, 5079, -1)
            and recv["integer"] == recv["token"] and recv["captures"] == recv["coerced_type"] == -1,
            "length receiver")
    for i, kind, element, count, size, flags in [(6, 3, -1, 8, 1, 1), (5, 3, -1, 64, 8, 0),
                                                 (5079, 5, 6, 20, 20, 0)]:
        ty = types[i]
        require((ty["id"], ty["kind"], ty["element"], ty["count"], ty["size"], ty["flags"]) ==
                (i, kind, element, count, size, flags) and
                ty["padding"] == ty["array_kind"] == ty["storage"] == 0 and
                all(ty[k] == -1 for k in ("declaration", "first", "pool", "prefix", "tail",
                                           "length_storage", "arguments")), f"layout {i}")


def local(ir, module, data):
    """Cross-check the anchored parsed declaration against the actual IR rows."""
    source = syntax.Source(data)
    nodes, tokens = ir["nodes"], ir["tokens"]
    first, array, cursor = declaration(source, tokens[nodes[641242]["token"]])
    typed(nodes, ir["types"], ir["symbols"])
    require(tokens[ir["symbols"][17978]["name_token"]]["text"] == "len", "length name")
    # The type annotation and the repeat bound have distinct tokens.
    fields = [(641267, 1, 1), (641268, 3, 95), (641269, 4, 7), (641270, 5, 2),
              (641271, 8, 7), (641272, 9, 2), (641273, 11, 2), (641276, 15, 1),
              (641277, 17, 1), (641278, 19, 1)]
    used = []
    for i, offset, kind in fields:
        token = tokens[nodes[i]["token"]]
        require(token["source"] == module and token["kind"] == kind and
                source.tokens[first + offset][1] == token["text"] and
                source.locate(token) == first + offset, f"source token {i}")
        used.append(token)
    evidence = dict(nodes=[nodes[i] for i, _, _ in fields], functions=[], symbols={})
    rows = dict(tokens=used, types=[], symbols=[])
    checked = syntax.Checked(evidence, rows, {module: source})
    checked.module = module
    require(checked.shape(641267) == array, "initializer shape")
    member = ("member", checked.at(nodes[641278]), checked.shape(641277))
    require(cursor == ("decl", True, (checked.at(nodes[641276]),), member), "length shape")
    value, count = array[3][2][2], array[3][3][2]
    require((value, count) == (0, 20), "expected zero repeated twenty times")
    return f"""import Base

def data() -> List<&2,Nat>:
  [{", ".join([f"{value}n"] * count)}]

def size() -> Nat:
  {ir["types"][5079]["size"]}n
"""


def source_controls(ir, module, data):
    old = b"var digits: u8[20] = [0; 20]; var start = digits.len;"
    root = ir["nodes"][641242]
    token = ir["tokens"][root["token"]]
    pos = data.index(old, syntax.Source(data).lines[token["line"] - 1])
    edits = [(b"u8[20]", b"u8[19]", "source token 641270"),
             (b"[0; 20]", b"[0; 19]", "source token 641273"),
             (b"[0; 20]", b"[1; 20]", "source token 641272"),
             (b"u8", b"i8", "source token 641268"),
             (old, b"var start = digits.len; var digits: u8[20] = [0; 20];", "declaration order")]
    for before, after, reason in edits:
        changed = data[:pos] + old.replace(before, after) + data[pos + len(old):]
        reject(reason, local, ir, module, changed)

    # Mutate one row on each fresh copy. These checks run before any
    # file digest comparison and include the resolvable operand order.
    nodes, types, symbols = ({i: ir[k][i] for i in keys} for k, keys in [
        ("nodes", [641242, 641249, 641264, *range(641267, 641274), 641276, 641277, 641278]),
        ("types", [5, 6, 5079]), ("symbols", [39756, 39757, 17978])])
    changes = [
        (nodes, 641264, dict(next=641276), "statement order"),
        (nodes, 641267, dict(flags=256), "type 641267"),
        (nodes, 641267, dict(right=641269), "links 641267"),
        (nodes, 641269, dict(type_id=6), "type 641269"),
        (nodes, 641270, dict(integer=19), "operand 641270"),
        (nodes, 641271, dict(kind=24), "type 641271"),
        (nodes, 641271, dict(first=641273, right=641272), "links 641271"),
        (nodes, 641271, dict(coerced_type=6), "conversion 641271"),
        (nodes, 641272, dict(integer=1), "operand 641272"),
        (nodes, 641272, dict(type_id=5), "type 641272"),
        (nodes, 641273, dict(integer=19), "operand 641273"),
        (nodes, 641273, dict(type_id=6), "type 641273"),
        (nodes, 641277, dict(symbol=39757), "length receiver"),
        (symbols, 17978, dict(flags=1), "length builtin"),
        (symbols, 39756, dict(owner=641311), "local binding"),
        (types, 5079, dict(count=19), "layout 5079"),
        (types, 5079, dict(size=21), "layout 5079"),
        (types, 5079, dict(element=5), "layout 5079"),
        (types, 5079, dict(storage=1), "layout 5079"),
        (types, 6, dict(flags=0), "layout 6"),
        (types, 5, dict(size=4), "layout 5"),
    ]
    typed(nodes, types, symbols)
    for table, i, fields, reason in changes:
        changed = {**table, i: {**table[i], **fields}}
        reject(reason, typed, *(changed if part is table else part for part in (nodes, types, symbols)))
    # Matching spellings at other positions must not stand in for the
    # repeat count or the name referring to the local.
    for i, other in [(641273, 641270), (641277, 641267)]:
        wrong = {**nodes[i], "token": nodes[other]["token"]}
        if i == 641277:
            wrong["integer"] = wrong["token"]
        changed = {**ir, "nodes": {**nodes, i: wrong}}
        reject(f"source token {i}", local, changed, module, data)
    print("Matched the declaration and length receiver, rejected",
          len(edits), "source and", len(changes) + 2, "IR changes")


def edits(code):
    # All four alternates are valid modules. The order change advances
    # the counter before storing to the already computed destination.
    store, inc = code[397:409], code[409:416]
    require(store.hex() == "2009410110fd17200a3a0000" and inc.hex() == "200841016a2108", "store and step")
    require((code[316], code[350], code[435]) == (20, 0, 20), "initializer operands")
    return {"fill": (316, b"\x13"), "setup": (350, b"\x01"),
            "order": (397, inc + store), "copy": (435, b"\x10")}


def machine(work, path, repeat):
    raw = path.read_bytes()
    body, entry, target = projection(raw)
    code, start = body.instructions, entry["instruction_offset"]
    changes = edits(code)
    script = ROOT / "tests/decimal_initializer.mjs"
    subprocess.run(["node", script, path, str(start),
                    json.dumps({name: [i, list(blob)] for name, (i, blob) in changes.items()})], check=True)

    folder = work / "proof"
    folder.mkdir()
    for source in (ROOT / "src").glob("*.bend"):
        shutil.copy(source, folder)
    for name in ("DecimalCapacity", "DecimalLoop", "DecimalMachine", "DecimalInitializer"):
        shutil.copy(ROOT / "tests" / (name + ".bend"), folder)
    (folder / "Repeat.bend").write_text(repeat)
    (folder / "Target.bend").write_text(target)
    (folder / "Verify.bend").write_text("import Base\nimport ./DecimalInitializer.bend as I\n")
    subprocess.run(["bend", "Verify.bend", "-o", "Proof.bendtt"], check=True, cwd=folder)
    kernel.kernel_check(folder)
    book = (folder / "Proof.bendtt").read_text()
    reference.audit(folder, book, target=True, contracts=False)
    kernel.audit_encoding(book, raw, entry)
    kernel.audit_links(book, raw, entry)
    terms = reference.declarations(book)
    for goal in ("initial", "indexed", "edges", "unsupported", "turn", "bytes", *changes):
        require("DecimalInitializer_3a_" + goal in terms, f"missing {goal}")
    print("BendTT checked mutable bytes, all in-bounds indices, both edges, fill, setup, loop shape, single store and copy")
    print("BendTT confirmed the reference loop dispatcher selects Trap on the 20-byte initializer")
    case = work / "alternate"
    shutil.copytree(folder, case)
    calls = dict(entry["calls"])
    for name, (i, blob) in changes.items():
        changed = code[:i] + blob + code[i + len(blob):]
        reject("Wasm instructions differ from the BendTT encoding theorem", kernel.audit_encoding,
               book, raw[:start] + changed + raw[start + len(code):], entry)
        other = wasm.Body.read(layout.Reader(changed), lambda j: None if j in (3071, 3072) else calls[j], [])
        (case / "Target.bend").write_text(target)
        probe = execution_probe(folder, case, "DecimalInitializer." + name)
        probe(target.replace(body.declaration(None), other.declaration(None)), name)
        print(f"Rejected changed encoding and re-encoded DecimalInitializer.{name}")


def main():
    compiler = os.environ["GOOSEW"]
    root = Path(os.environ["SELFHOST"]).resolve()
    entry, src = root / "main.goose", root / "codegen_c.goose"
    require(subprocess.check_output([compiler, "--version"], text=True).strip() ==
            "goose-to-wasm v2026.6-2 (Goose v2026.6)", "pinned Goosew")
    flags = [compiler, "--library", "-O2"]
    data = src.read_bytes()
    ir = json.loads(subprocess.check_output([*flags, "--check", "--dump-ir", entry]))
    module = ir["sources"].index(str(src))
    function = capture.Selector(ir).select("cc_u64", None, module)
    require(function["id"] == 641242 and ir["pointer_bytes"] == 4, "selected compiler function")
    repeat = local(ir, module, data)
    source_controls(ir, module, data)
    require(kernel.digest(data) == "f8a7a059e8112ed027c222c59e4ddfdbefc5713d0a6849939a03d9f2b9d14946",
            "stock codegen_c.goose")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        stats, path = work / "Stats.json", work / "Module.wasm"
        subprocess.run([*flags, entry, "--wasm-stats", stats, "-o", path], check=True)
        require(data == src.read_bytes(), "source changed during build")
        indices = layout.checked_indices(ir, layout.layout(path.read_bytes()), json.loads(stats.read_bytes()))
        require(indices[function["id"]] == 2582, "cc_u64 binding")
        del ir
        machine(work, path, repeat)


if __name__ == "__main__":
    main()
