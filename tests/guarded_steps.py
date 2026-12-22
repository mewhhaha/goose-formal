"""Check conditional Wasm steps independently of any whole-function receipt.

Use python3 tests/guarded_steps.py path/to/module.json after current group replay.
Calls outside a selected loop are not executed. The direct callees in the
flat and tail loops are quantified code parameters with explicit execution
premises. The prefix case instead uses the recursive linker's usual backedge.
None of these checks gives the containing predicate a verifier verdict.
"""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from guarded_dependencies import checked, ROOT, FLAT, TAIL, PREFIX, FRAME
from trusted import capture, kernel, layout, wasm
from trusted.modulecheck import same

PRELUDE = """import Base
import ./Target.bend as T
import ./Wasm.bend as W
import ./Encode.bend as E

"""
FIXED, WIDTH = "cc_fixed_storage", "cc_region_width"
IMAGE, SIZE, RECORD = "cc_image_type", "cc_size_class", "root_struct_type"


def columns(ir, table, names, rest="W.Unknown{}"):
    """Use the checked field order, packed offsets and integer widths."""
    names = names.split()
    selected = []
    for ordinal, ident in enumerate(table["fields"]):
        decl = ir["nodes"][ident]
        name = ir["tokens"][decl["token"]]["text"]
        if name in names:
            width = {4: "Dword", 5: "Word", 8: "Dword"}[decl["type_id"]]
            selected.append((name, decl["integer"], ordinal, width))
    same([name for name, *_ in selected], names, "projection names")
    for name, offset, ordinal, width in reversed(selected):
        rest = f"W.Column{{{offset}n,{ordinal}n,W.{width}{{}},{rest}}}"
    return rest


def projections(ir, projected):
    fields = projected.evidence["functions"][0]["projected"]["observed"]
    same([(f["name"], f["offset"], f["table"]["stride"]) for f in fields],
         [("nodes", 16, 64), ("types", 20, 180)], "program tables")
    nodes, types = (f["table"] for f in fields)
    links = columns(ir, nodes, "flags kind first next type_id")
    rows = columns(ir, types, "kind element count declaration first flags size array_kind storage length_storage "
                   "pool cc_memo_id cc_memo_flags cc_frame_size_cache cc_region_width_cache")
    tail = columns(ir, types, "tail", "extra")
    return {FLAT: f"def nodes() -> W.Slot:\n  {links}\n\ndef types() -> W.Slot:\n  {rows}\n\n",
            TAIL: f"def columns(extra: W.Slot) -> W.Slot:\n  {tail}\n\n"}


def inputs(path, work):
    graph, ir, indices, binary, archive = checked(path)
    functions = graph["functions"]
    index = {name: entry["index"] for name, entry in functions.items()}
    for name in (IMAGE, SIZE, RECORD, FIXED, WIDTH, FRAME):
        returns = b"\x7e" if name in (WIDTH, SIZE, FRAME) else b"\x7f"
        same(binary.body(index[name])[1], (b"\x7f\x7e", returns), name)

    # Recreate the linked image, size, root and resolver definitions from
    # this same compiler object, and check them against the group member.
    root = functions[IMAGE]["root"]
    member, = (f for f in archive["functions"] if f["root"] == root)
    folder = (path if path.is_dir() else path.parent) / f"function-{root}"
    data = (folder / "receipt.json").read_bytes()
    same(kernel.digest(data), member["receipt_sha256"], "image receipt")
    receipt = json.loads(data)
    same((receipt["function"], receipt["verdict"]), (IMAGE, kernel.VERDICT), "image proof")

    def artifact(name):
        data = (folder / name).read_bytes()
        same(kernel.digest(data), receipt["artifacts_sha256"][name], name)
        return data.decode()

    projected = capture.capture_root(ir, root)
    source = Path(ir["sources"][ir["tokens"][ir["nodes"][root]["token"]]["source"]])
    target = wasm.decode(ir, projected, source, indices, binary)
    code, _ = target.modules(projected, manual=True)
    same(code, artifact("Target.bend"), "image bindings")
    same(projected.modules()["Capture.bend"], artifact("Capture.bend"), "image projection")
    for name in ("Capture.bend", "Model.bend", "BINDINGS.bend"):
        (work / name).write_text(artifact(name))
    # Keep all byte, linkage and backedge obligations. The execution law
    # belongs to the original group member, checked during group replay.
    (work / "Target.bend").write_text(code[:code.index("law execution:")])
    resolver, = (c["function_index"] for c in target.metadata["callees"] if c["name"] == "$resolve")
    return index, binary, resolver, projections(ir, projected)


def instructions(binary, i):
    body, _, _ = binary.body(i)
    return body.data[body.i:]


def decode(data, bodies):
    calls, skipped = [], set()

    def arity(i):
        if i in bodies:
            calls.append(i)
            return 2
        # The indirect array representation is outside the projection.
        # A successful execution must bypass this faulting branch.
        skipped.add(i)
        return None

    body = wasm.Body.read(layout.Reader(data), arity, [])
    same(set(calls), set(bodies), "linked callees")
    same(skipped, {3071}, "unreachable runtime helper")
    return body, calls


def links(calls, bodies, params, code):
    # E.links also traverses a linked callee. Preserve its contribution
    # even when the corresponding code parameter is universally quantified.
    tail = "[]"
    for i in reversed(calls):
        value = bodies[i]
        tail = f"E.Link{{{wasm.groups(i)},2n,{value}}} <> E.links({value},{tail})"
    return f"""
def linkage({params}) ->
  {{E.calls({code}) == {tail} : List<&2,E.Binding>}}:
  {{==}}
"""


def loop(binary, index, resolver, name, children, projection):
    data = instructions(binary, index[name])
    same(data.count(b"\x03\x40"), 1, f"loop marker in {name}")
    offset = data.index(b"\x03\x40") + 2
    bodies = {index[child]: label for child, label in children.items()}
    bodies[resolver] = f"T.callee{resolver}()"
    arity = dict.fromkeys(bodies, 2).get
    reader = layout.Reader(data[offset:])
    tree = wasm.sequence(reader, arity)
    whole = wasm.Body.read(layout.Reader(data), arity, [])
    same(whole.code.count("W.Loop{"), 1, "unique decoded loop")
    same(whole.code.count("W.Loop{" + tree + ","), 1, "loop at decoded instruction boundary")
    body, calls = decode(data[offset:offset + reader.i], bodies)
    same(tree, body.code, "complete loop through end instruction")
    for i, value in bodies.items():
        tree = tree.replace(f"callee{i}()", value)
    params = ",".join(f"+{value}: W.Code" for value in children.values())
    code = f"ops({','.join(children.values())})"
    print(f"{name} loop at +{offset}, {reader.i} bytes, conditional on {', '.join(children)}", flush=True)
    return PRELUDE + projection + f"""def ops({params}) -> W.Code:
  {tree}

def encoding({params}) ->
  {{E.bytes({code}) == {wasm.byte_list(body.instructions)} : List<&2,Nat>}}:
  {{==}}
""" + links(calls, bodies, params, code)


def prefix(binary, index, resolver):
    rec, root = index[PREFIX], index[RECORD]
    bodies = {index[IMAGE]: "T.code()", index[SIZE]: "T.fold_body()", rec: "W.End{}",
              root: f"T.callee{root}()", resolver: f"T.callee{resolver}()"}
    body, calls = decode(instructions(binary, rec), bodies)
    same(calls.count(rec), 1, "prefix recursion")
    src = PRELUDE
    # The finite self leaf is substituted by W.descend before execution.
    for i, value in bodies.items():
        src += f"def callee{i}() -> W.Code:\n  {value}\n\n"
    for name, i in (("image", index[IMAGE]), ("self", rec)):
        src += f"def {name}_index() -> W.Immediate:\n  {wasm.groups(i)}\n\n"
    print(f"{PREFIX} body of {len(body.instructions)} bytes, conditional field loop", flush=True)
    return src + body.declaration(None) + """
def backedge() ->
  {E.self_call(code(),self_index(),False{}) == True{} : Bool}:
  {==}
""" + links(calls, bodies, "", "code()")


def generate(path, work):
    for file in (ROOT / "src").glob("*.bend"):
        shutil.copy(file, work)
    for file in Path(__file__).with_suffix("").glob("*.bend"):
        shutil.copy(file, work)
    index, binary, resolver, views = inputs(path, work)
    for name, label, children in (
        (TAIL, "TailScan", {FIXED: "fixed", WIDTH: "width"}),
        (FLAT, "FlatScan", {IMAGE: "image", FIXED: "fixed", WIDTH: "width", FRAME: "frame"}),
    ):
        (work / f"{label}Target.bend").write_text(loop(binary, index, resolver, name, children, views[name]))
    (work / "PrefixTarget.bend").write_text(prefix(binary, index, resolver))


def check(path):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        generate(path, work)
        for name in ("TailScanTarget", "FlatScanTarget", "PrefixTarget",
                     "TailScanStep", "FlatScanStep", "PrefixStep", "PrefixTrace", "PrefixBoundary"):
            print(f"Checking {name}", flush=True)
            subprocess.run(["bend", f"{name}.bend", "--verdict"], cwd=work, check=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
