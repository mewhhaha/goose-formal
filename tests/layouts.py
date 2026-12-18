"""Cross-check layout witnesses with both private bodies in a replayed compiler."""
from dataclasses import replace
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from tools import byte_records as B
from tools import layout_witness as L
from tools import layout_equations as E
from tools.coverage_queue import load_build
from trusted import capture, wasm
import recursive_fields
import recursive_wasm
import image_fields


def reject(reason, func, *args):
    try:
        func(*args)
    except ValueError as error:
        if reason not in str(error):
            raise
    else:
        raise AssertionError(f"accepted {reason}")


def packed(work, rows, nodes, observed):
    # Keep original Node ids and offsets, including sparse gaps. Poison any
    # bytes the layout functions must not need. Only materialize used nodes.
    used = set(observed)
    data = bytearray(b"\x5b" * (180 * len(rows)))
    for i, t in enumerate(rows):
        if t.kind in (L.STRUCT, L.ENUM) and t.declaration >= 0:
            used.add(t.declaration)
        used.update(f.node for f in t.fields)
        for offset, value in zip([0, 8, 16, 24, 32, 40, 56, 72, 80, 88, 104, 128], L.TYPE_KEYS):
            struct.pack_into("<q", data, 180 * i + offset, getattr(t, value))
        struct.pack_into("<iIqi", data, 180 * i + 160, -1, 0xffffffff, -1, -1)
    (work / "types.bin").write_bytes(data)
    with (work / "nodes.bin").open("wb") as file:
        file.truncate(64 * len(nodes))
        for i in sorted(used):
            n = nodes[i]
            file.seek(64 * i + 8)
            file.write(struct.pack("<qi4xi4xi12xi", n["flags"], n["kind"], n["first"], n["next"], n["type_id"]))


def execute(binary, bindings, types, nodes, *, isolated=False):
    decisions, used = B.inspect(types, nodes)
    rows = L.graph(types, nodes)
    witness = L.build(rows)
    cold = [(-1, 0xffffffff, -1, -1)] * len(rows)
    answers = L.verify(types, nodes, witness, cold)
    byte = dict(index=bindings["cg_byte_record"], freeze=bindings["frozen"],
                decisions=[int(d.answer) if d.active else None for d in decisions])
    plan = dict(byte=byte, sizeIndex=bindings["cc_size_class"], frameIndex=bindings["cc_frame_size"],
                expected=[[a.size_class, str(a.frame)] for a in answers],
                order=sorted(range(len(rows)), key=lambda i: -witness[i].rank))
    if isolated:
        plan["children"] = [list(t.edges()) for t in rows]
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        packed(work, rows, nodes, used)
        (work / "plan.json").write_text(json.dumps(plan))
        runner = Path(__file__).with_suffix(".mjs")
        output = subprocess.check_output(["node", runner, binary, work], timeout=120)
    observations = json.loads(output)
    caches = observations["byteCache"]
    active = {i for i, d in enumerate(decisions) if d.active}
    assert not B.verify(decisions, list(map(int, caches["frozen"])))
    for mode in ("cold", "warm"):
        assert B.verify(decisions, list(map(int, caches[mode]))) == active
    reject("stale byte record", B.verify, decisions, list(map(int, caches["stale"])))
    print(f"{len(active)} struct types, {sum(decisions[i].fields for i in active)} fields, "
          f"{sum(d.answer for d in decisions)} positive byte records, {len(rows) * 5} matching Wasm calls")
    for result in observations["results"]:
        actual = [(tag, flags, int(frame), region) for tag, flags, frame, region in result]
        L.verify(types, nodes, witness, actual)
    for label, key in (("stale frame", "stale"), ("stale size_class", "staleClass")):
        tag, flags, frame, region = observations[key]
        reject(label, L.cache_ok, 0, answers[0], tag, flags, int(frame), region)
    print(f"{len(rows)} layout rows, {sum(len(t.fields) for t in rows)} fields, "
          f"maximum rank {max(w.rank for w in witness)}, {len(rows) * (8 if isolated else 6)} matching Wasm calls")
    return witness


def examples():
    # The selfhost graph has no enum or padding rows. Add these and the
    # layouts that depend on encoded integers or relative links explicitly.
    types, nodes = [], []

    def node(**values):
        i = len(nodes)
        nodes.append(dict(dict(id=i, kind=4, type_id=-1, next=-1, first=-1, flags=0), **values))
        return i

    def add(kind, size, fields=(), root=False, tail=False, **attrs):
        start = end = -1
        for child in reversed(fields):
            start = node(next=start, type_id=-1 if child is None else child, flags=L.PAD if child is None else 0)
            if end < 0:
                end = start
        decl = -1
        if kind in (L.STRUCT, L.ENUM):
            decl = node(first=start, kind=L.N_STRUCT if kind == L.STRUCT else 6, flags=L.ROOT if root else 0)
        i = len(types)
        types.append(dict(dict(id=i, kind=kind, size=size, first=start, declaration=decl,
                               element=-1, flags=0, storage=0, pool=-1, length_storage=-1,
                               count=0, array_kind=0, tail=end if tail else -1), **attrs))
        return i

    small = add(L.INT, 4)
    code = add(L.INT, 0, storage=1)
    ptr = add(L.REF, 4, element=small)
    fixed = add(L.STRUCT, 12, [small, None, small])
    image = add(L.STRUCT, 12, [fixed, code])
    inline = add(L.ARRAY, 12, element=small, count=3)
    byte = add(L.INT, 1)
    assert byte == L.U8
    grow = add(L.ARRAY, 24, element=byte, array_kind=L.GROW)
    root = add(L.STRUCT, 12, [code, image, grow], root=True)
    pair = add(L.TUPLE, 8, [ptr, code, fixed])
    enum = add(L.ENUM, 15, [small, fixed], length_storage=2)
    variable = add(L.ENUM, 12, [small, code], length_storage=1, flags=L.VARIABLE)
    wide = add(L.ENUM, 26, [fixed, grow], length_storage=2)
    shared = add(L.STRUCT, 24, [fixed, fixed])
    limited = add(L.ARRAY, 24, element=small, count=-1, array_kind=L.LIMITED)
    text = add(L.ARRAY, 24, element=byte, array_kind=L.VAR)
    link = add(L.REF, 4, element=len(types)+1, length_storage=1)
    cell = add(L.STRUCT, 28, [link, text])
    run = add(L.ARRAY, 24, element=cell, array_kind=L.GROW)
    relative = add(L.STRUCT, 28, [link, grow], tail=True)
    nested = add(L.STRUCT, 32, [small, relative], tail=True)
    outer = add(L.STRUCT, 36, [nested, None, small])
    ref = add(L.REF, 4, element=small, length_storage=0)
    add(L.STRUCT, 4, [None, small, code])
    add(L.STRUCT, 4, [ref])
    add(L.STRUCT, 4, [code], root=True)
    add(L.STRUCT, 4, [small, None])
    decisions, _ = B.inspect(types, nodes)
    assert [d.answer for d in decisions[-4:]] == [True, True, False, False]
    known = {small: (0, 4), code: (1, 0), fixed: (0, 12), image: (1, 24), inline: (0, 12),
             grow: (2, 24), root: (2, 58), pair: (0, 28), enum: (0, 14), variable: (1, 24),
             wide: (0, 34), shared: (0, 24), limited: (1, 24), cell: (1, 24), run: (2, 32),
             relative: (2, 32), nested: (2, 40), outer: (2, 44)}
    return types, nodes, known, shared


def challenge(types, nodes, witness, shared):
    cache = [(-1, 0xffffffff, -1, -1)] * len(types)
    change = list(witness)
    change[shared] = replace(witness[shared], rank=0)
    reject("non-decreasing", L.verify, types, nodes, change, cache)
    change[shared] = replace(witness[shared], answer=replace(witness[shared].answer, frame=0))
    reject("wrong layout", L.verify, types, nodes, change, cache)
    cache[shared] = (shared, 2, 0, 0)
    reject("stale size_class", L.verify, types, nodes, witness, cache)
    cache[shared] = (shared, 1 << 20, 0, 9)
    reject("stale region", L.verify, types, nodes, witness, cache)
    cache[shared] = (shared, 3 << 24, 0, 0)
    reject("stale relative_tail", L.verify, types, nodes, witness, cache)
    cache[shared] = (shared, 1, -1, -1)
    first = types[shared]["first"]
    changed = nodes.copy()
    changed[first] = dict(nodes[first], next=first)
    reject("cyclic chain", B.inspect, types, changed)
    changed[first] = dict(nodes[first], next=len(nodes))
    reject("missing node", B.inspect, types, changed)
    # A hit must still describe the live fields after a type edit.
    changed[first] = dict(nodes[first], type_id=1)
    memo = [0] * len(types)
    memo[shared] = ((shared + 1) << 16) | 1
    assert B.verify(B.inspect(types, nodes)[0], memo) == {shared}
    reject("stale byte record", B.verify, B.inspect(types, changed)[0], memo)
    changed = nodes.copy()
    changed[first] = dict(nodes[first], type_id=0)
    reject("changed type or field chain", L.verify, types, changed, witness, cache)
    changed[first] = dict(nodes[first], next=-1)
    reject("changed type or field chain", L.verify, types, changed, witness, cache)
    changed[first] = dict(nodes[first], next=first)
    reject("cycle in fields", L.graph, types, changed)
    changed[first] = dict(nodes[first], next=len(nodes))
    reject("missing node", L.graph, types, changed)
    changed[first] = dict(nodes[first], type_id=shared)
    reject("cycle in type graph", L.build, L.graph(types, changed))
    print("Rejected changed ranks, layouts, cached entries, field chains and cycles")


def prove(compiler, fixture, shared):
    def equations(witness):
        return (E.equation(witness, i, frame) for i in range(len(witness)) for frame in (False, True))

    # Share a theorem only for structurally identical equations, including
    # the dense key numbers, both tables and the answer of every subquery.
    cases = dict.fromkeys(equations(compiler))
    count = len(cases)
    cases.update(dict.fromkeys(equations(fixture)))
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)
        for name in ("LayoutDag", "Sequence", "Bounds", "Refine", "Semantics", "Goose", "Bits", "Signed"):
            (path / f"{name}.bend").symlink_to(ROOT / f"src/{name}.bend")

        def verify(text, failure=None):
            (path / "Verify.bend").write_text(text)
            # Use the same fallback as gooxedo for deep compiler terms.
            env = os.environ.copy()
            env.setdefault("BUN_JSC_maxPerThreadStackUsage", str(7 * 1024 * 1024))
            run = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=path, text=True,
                                 capture_output=True, timeout=180, env=env)
            if failure is None:
                assert run.returncode == 0 and run.stdout.strip() == "ALL PROOFS CHECK", (run.stdout + run.stderr)[-600:]
            else:
                assert run.returncode and f"Location: {failure}\n" in run.stdout + run.stderr, (run.stdout + run.stderr)[-600:]

        verify(E.source(cases))
        shared_frame = E.source([E.equation(fixture, shared, True)])
        # These edits keep the definition order and the actual computation.
        # A non-decreasing recursive edge and a wrong child answer must each
        # fail the certificate, even if an initial cache would hide that call.
        verify(shared_frame.replace("[2n,1n,0n]", "[2n,2n,0n]"), "check0")
        verify(shared_frame.replace("[24n,12n,4n]", "[24n,13n,4n]"), "check0")
        verify(shared_frame + """
def stale() -> {D.sound(D.Saved{1n,13n,D.EmptyCache{}},answers0()) == True{} : Bool}:
  {==}
""", "stale")
    print(f"Bend checked {count} compiler equations and {len(cases)-count} additional equations. "
          "A repeated rank, changed child answer and stale hit were rejected")


def flag_operations(ir, binary, root, index, bit):
    """Require the checked masks and compiled operations exercised by the flag proofs."""
    projection = capture.Projection(ir)
    rows = ir["nodes"]
    statements = list(capture.chain(rows, rows[rows[root]["right"]]["first"]))
    guard = rows[statements[1]["left"]]
    comparison = rows[guard["right"]]
    read = rows[comparison["left"]]
    write = statements[-2]
    assert (guard["integer"], comparison["integer"], rows[comparison["right"]]["integer"]) == (52, 38, 0)
    assert (read["kind"], read["integer"], write["kind"], write["integer"]) == (19, 49, 36, 32)
    for op in (read, write):
        field = rows[op["left"]]
        assert projection.record(field)["text"] == "cc_memo_flags"
        assert field["type_id"] == 8 and rows[field["symbol"]]["integer"] == 164
        assert projection.flag_mask(rows[op["right"]]) == f"G.Power{{{bit}n}}"
    # Inspect decoded operations so a byte pattern inside an immediate cannot match.
    reader = binary.body(index)[0]
    code = wasm.sequence(reader, lambda _: None)
    reader.done()
    mask = ["Load32{0n}", f"Power64{{{bit}n}}", "Wrap64{}"]
    for suffix in (["And32{}", "False32{}", "Ne32{}"], ["Or32{}"]):
        fragment = ",\n    ".join("W.Step{W." + op for op in mask + suffix)
        assert code.count(fragment) == 1


def check(report, module):
    _, ir, wasm_module, indices = load_build(report, module)
    bindings = {}
    for entry in json.loads(module.read_text())["functions"]:
        if entry["function"] == "cc_size_class":
            recursive_wasm.compiled_cache(module.parent / f"function-{entry['root']}")
        if entry["function"] in {"cc_image_type", "cc_variable_enum_image"}:
            image_fields.statements(module.parent / f"function-{entry['root']}")
    searches = set()
    masks = {"cc_region_width": 20, "cc_frame_size": 21}
    for i, index in indices.items():
        name = ir["tokens"][ir["nodes"][i]["token"]]["text"]
        if name in masks:
            flag_operations(ir, wasm_module, i, index, masks.pop(name))
        if name == "cc_image_fields":
            image_fields.check(ir, i, module.parent / "Checked.json", wasm_module, indices)
            searches.add(i)
        if name == "cc_size_class":
            recursive_fields.check(ir, i, module.parent / "Checked.json", wasm_module, indices)
        if name == "cg_byte_record":
            captured = capture.capture_root(ir, i)
            flag, = captured.globals
            assert flag["name"] == "cg_type_memos_frozen"
            source = Path(ir["sources"][ir["tokens"][ir["nodes"][i]["token"]]["source"]])
            wasm.decode(ir, captured, source, indices, wasm_module)
            bindings["frozen"] = flag["address"]
        if name in ("cc_size_class", "cc_frame_size", "cg_byte_record"):
            assert name not in bindings
            bindings[name] = index
    assert not masks and len(searches) == 1
    binary = module.parent / "Module.wasm"
    compiler = execute(binary, bindings, ir["types"], ir["nodes"])
    types, nodes, known, shared = examples()
    witness = execute(binary, bindings, types, nodes, isolated=True)
    for i, answer in known.items():
        a = witness[i].answer
        assert (a.size_class, a.frame) == answer, i
    challenge(types, nodes, witness, shared)
    prove(compiler, witness, shared)


if __name__ == "__main__":
    check(*(Path(arg) for arg in sys.argv[1:]))
