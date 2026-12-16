"""Recognize the direct contiguous-pool append in cc_text."""
from . import resize, updates
from .capture import chain, row
from .kernel import nat
from .layout import expect, layout

FORMAT = "gooxedo-append-1"
LIBRARIES = updates.LIBRARIES + ("Loan.bend", "Buffer.bend")
WASM = True


def source(a, root):
    idx, start, end = a.bodies[root]
    expect([t for _, t in a.sources[idx].tokens[start:end+1]] ==
           "{ out . append ( text ) ; }".split(), "wrong append statement")
    fn = a.nodes[root]
    dest, src = chain(a.nodes, fn["first"])
    ref = row(a.types, dest["type_id"])
    view = row(a.types, src["type_id"])
    arr = row(a.types, ref["element"])
    expect(fn["left"] == -1 and ref["kind"] == 7 and ref["flags"] == 0 and
           arr["kind"] == 5 and arr["array_kind"] == 3 and arr["size"] == 24 and
           view["kind"] == 6 and view["flags"] == 4 and view["size"] == 8 and
           arr["element"] == view["element"] == 6 and arr["storage"] == view["storage"] == 0,
           "wrong append parameters")
    call, = chain(a.nodes, a.nodes[fn["right"]]["first"])
    callee = row(a.nodes, call["left"])
    sym = row(a.symbols, call["symbol"])
    expect(call["kind"] == 20 and callee["kind"] == 17 and a.position(call, idx) == start+3
           and callee["token"] == call["token"] and callee["symbol"] == sym["id"] and
           sym["flags"] == 65 and sym["node"] == -1 and row(a.tokens, sym["name_token"])["text"] == "append",
           "wrong append call")
    for arg, param, offset in zip(chain(a.nodes, call["first"]), (dest, src), (1, 5), strict=True):
        expect(arg["kind"] == 17 and arg["symbol"] == param["symbol"] and arg["type_id"] == param["type_id"]
               and arg["coerced_type"] == -1 and a.position(arg, idx) == start+offset,
               "wrong append argument")
    return row(a.types, arr["element"])["size"]


def machine(binary, index):
    m = resize.Machine(binary, index)
    expect(m.info["local_groups"] == [[6, "i32"], [2, "i64"]], "wrong append locals")
    m.match("""Block:64 Get:0 I32:24 Resolve Set:2 Get:1 Tee:8 I64:32 Shr64 Wrap64 Set:3
        Get:2 Load32:20 Eqz32 If:127 Get:2 Load32:4 Else Get:2 I32:* Call:* I64:32 Shr64 Wrap64
        End Extend32 Get:3 Extend32 Add64 Tee:9 I64:4294967295 Gt64 If:64""")
    m.exhaustion()
    overflow = m.info.pop("exhaustion")
    m.match("Unreachable End Get:9 Wrap64 Set:4 Get:3 Extend32")
    stride = m.next("I64")
    m.match("""Mul64 Set:9 Get:2 Load32:8 Tee:5 Load32:0 Tee:6 Get:5 Load32:8 Lt32
        Get:6 Get:5 Gt32 Or32 Get:9 Get:5 Get:6 Sub32 Extend32 Gt64 Or32 If:64""")
    m.exhaustion()
    expect(m.info["exhaustion"] == overflow, "append failures disagree")
    m.match("Unreachable End Get:6 Get:9 Wrap64 Add32 Tee:7")
    m.pages(7)
    m.match("""Get:6 Get:8 Wrap64 Get:3 Copy Get:5 Get:7 Store32:0 Get:2 Get:4 Store32:4
        Get:2 I32:4 Mirror Block:64 Get:2 Load32:20 Eqz32 BrIf:0
        Get:2 Get:4 I32:* Call:* End End End""")
    expect(m.i == len(m.code), "trailing append instructions")
    return m.info, stride


def collect(a, wasm, report):
    roots = [r for r, f in a.functions.items() if f[0] == "cc_text"]
    expect(len(roots) == 1, "expected one cc_text")
    root, = roots
    width = source(a, root)
    info, stride = machine(layout(wasm), report["wasm"]["functions"][root]["index"])
    expect(width == stride == 1, "append byte stride differs")
    sym = a.nodes[root]["symbol"]
    calls = [n["id"] for n in a.nodes if n["kind"] == 20 and n["symbol"] == sym and
             row(a.tokens, n["token"])["source"] in a.scope]
    a.counts["append_calls"] = len(calls)
    return dict(root=root, calls=calls, body=info, wasm_sha256=report["wasm_sha256"], shapes=[stride])


def proofs(shapes):
    stride, = shapes
    return f"""import Base
import ./Buffer.bend as B

def agreement() -> B.Agreement({stride}n):
  B.direct()
"""


def audit(shapes, proof):
    stride, = shapes
    lines = proof.read_text().splitlines()
    expect(stride == 1 and f"agreement : (Buffer_3a_Agreement +{nat(stride)}) =" in lines,
           "unexpected append stride theorem")
    names = {line.split(" ", 1)[0] for line in lines if line.startswith("Buffer_3a_")}
    for name in ("append", "moved", "abort", "publish", "exclusive", "shared", "invalidated", "pinned",
                 "preserved", "retired", "suspended"):
        expect("Buffer_3a_" + name in names, f"missing buffer theorem {name}")
