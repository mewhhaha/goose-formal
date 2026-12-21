"""Check the signed decoder and optionally replay its generated projection and execution laws."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture, kernel, reference, syntax, wasm
from trusted.layout import Reader, layout
from changes import checked_rows, execution_probe, reject_ir


def reject(reason, operation, *args):
    try:
        operation(*args)
    except ValueError as error:
        if str(error) == reason:
            return
        raise
    raise AssertionError(f"expected {reason}")


def projection(goals, folder):
    capture.replay_rows(goals)
    ir, root, cap = checked_rows(goals)
    assert root == 380533
    sources = {int(i): text.encode() for i, text in json.loads((goals / "Sources.json").read_text()).items()}
    syntax.check_syntax(cap.evidence, cap.checked_rows, sources)
    nodes = ir["nodes"]
    reject_ir(ir, root, [
        (nodes[380544], "first", 380597), (nodes[380597], "captures", 0),
        (nodes[380548], "type_id", 0), (nodes[380550], "coerced_type", 5),
        (nodes[380556], "captures", 0), (nodes[380556], "next", 380604),
        (nodes[380559], "flags", 257), (ir["types"][411], "flags", 0),
        (nodes[380577], "left", 380599), (nodes[380576], "symbol", 8814),
        (nodes[380577], "integer", 18), (nodes[380577], "symbol", 26181),
        (nodes[380574], "token", nodes[380559]["token"]), (nodes[380574], "type_id", 4),
        (nodes[380569], "symbol", 26181), (nodes[380579], "symbol", 26181),
        (nodes[380587], "next", 380596), (nodes[380582], "symbol", 8813),
        (nodes[380591], "symbol", 8813), (nodes[380586], "flags", 8960),
        (nodes[380585], "type_id", 4), (nodes[380595], "coerced_type", 4),
        (nodes[380596], "symbol", -1), (nodes[380584], "symbol", 16645),
        (nodes[380596], "captures", 0), (nodes[380596], "type_id", 5),
        (nodes[380596], "coerced_type", 4), (nodes[380604], "captures", 0),
    ])
    # Consistently change the load to .first. The original source must disagree.
    alternate = dict(nodes[380584], symbol=16645, token=nodes[380571]["token"])
    changed = capture.capture_root({**ir, "nodes": {**nodes, 380584: alternate}}, root)
    assert changed.modules()["Capture.bend"] != cap.modules()["Capture.bend"]
    reject("source check: life_watch_decode_lsym differs from checked syntax", syntax.check_syntax,
           changed.evidence, changed.checked_rows, sources)
    source = ir["tokens"][nodes[root]["token"]]["source"]
    loop = b"for _ in 0..want { formal = p.nodes[formal].next as i64; }"
    assert sources[source].count(loop) == 1
    for old, new in [(b"0..want", b"1..want"), (b"next", b"left"), (b"formal].next", b"fn_node].next")]:
        other = {**sources, source: sources[source].replace(loop, loop.replace(old, new))}
        try:
            syntax.check_syntax(cap.evidence, cap.checked_rows, other)
        except ValueError as error:
            assert "differs from source" in str(error)
        else:
            raise AssertionError(f"accepted changed source {new!r}")
    print("Rejected one changed projection and three changed source expressions")
    for name in ("FormalCount.bend", "FormalSource.bend", "FormalAgreement.bend",
                 "FormalLimit.bend", "FormalSubtract.bend", "FormalPath.bend",
                 "FormalEntry.bend", "FormalCases.bend", "FormalLocal.bend", "FormalRepeat.bend"):
        shutil.copy(ROOT / "tests" / name, folder)
    for name in ("Model.bend", "Capture.bend"):
        shutil.copy(goals / name, folder)
    # Exercise the CLI's actual translation, preservation and conditional
    # compilation statements. The entry theorem below uses a private
    # predicate. It cannot supply the JSON premise of Safety.total.
    verify = (goals / "Verify.bend").read_text()
    checked = verify[verify.index("law translation:"):verify.index("law certified:")]
    return cap, """import Base
import ./Wasm.bend as W
import ./Target.bend as Target
import ./FormalAgreement.bend as Backend
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Refine.bend as R
import ./Capture.bend as C
import ./Model.bend as Model
import ./FormalSource.bend as User
import ./Bits.bend as B
import ./SymbolThreshold.bend as H
import ./FormalEntry.bend as Entry
import ./FormalRepeat.bend as Repeat

""" + checked + """
def machine(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+record: Nat,+data: Nat,+header: Nat,+m: Nat,
            ok: Entry.allowed(xs,s,f,e,B.value(B.expand(H.groups(),64n)))) ->
  {W.walk(Target.code(),Target.inputs(xs,s,f,e,record,data,header),m,xs) ==
    S.word(Entry.expected(xs,s,f,e,B.value(B.expand(H.groups(),64n)))) : S.Value}:
  Entry.carry(Model.run(xs,s,f,e),W.walk(Target.code(),Target.inputs(xs,s,f,e,record,data,header),m,xs),
    Entry.expected(xs,s,f,e,B.value(B.expand(H.groups(),64n))),Entry.exact(xs,s,f,e,ok),
    answer => passed => Target.compiled(xs,s,f,e,record,data,header,m,answer,passed))
"""


def check(path, goals=None):
    raw = path.read_bytes()
    module = layout(raw)
    # Pinned checker_lifetimes.goose, life_watch_decode_lsym, root 380533.
    reader, sig, entry = module.body(1558)
    assert sig == (b"\x7f\x7e\x7e\x7e", b"\x7e")
    assert entry["local_groups"] == [[5, "i64"], [2, "i32"]]
    resolve, abi, child = module.body(3069)
    assert abi == (b"\x7f\x7f", b"\x7f")
    resolver = wasm.Body.read(resolve, None, [])
    calls = []
    segmented = []

    def link(index):
        if index == 3071:
            # The ordinary contiguous layout uses no segmented lookup.
            # Retain these calls as trapping DeadCall instructions.
            segmented.append(index)
            return None
        assert index == 3069
        calls.append([index, len(abi[0])])
        return len(abi[0])

    body = wasm.Body.read(reader, link, calls)
    data = body.instructions
    assert len(calls) == 21 and len(segmented) == 3 and len(data) == 424
    assert kernel.digest(data) == "a5ac9ba42dfd2ed9fd6783a1b90c4f57666227a7006ee9abaf3daaaab4d78e0f"
    assert data[24:40] == bytes.fromhex("20 03 42 c0 fb 42 55 0d 00 42 c0 fb 42 20 03 7d")
    binding = dict(entry, calls=calls, index_encoding="uleb2",
                   callees=[dict(child, parameters=["i32", "i32"])])
    links = ", ".join(f"E.Link{{{wasm.groups(i)},{a}n,callee{i}()}}" for i, a in calls)
    target = f"""import Base
import ./Goose.bend as G
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Encode.bend as E

{resolver.declaration(3069)}

{body.declaration(None)}

law linkage:
  {{E.calls(code()) == [{links}] : List<&2,E.Binding>}}

def linkage():
  {{==}}
"""
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work) / "proof"
        folder.mkdir()
        for source in (ROOT / "src").glob("*.bend"):
            shutil.copy(source, folder)
        for name in ("FormalSymbol.bend", "SymbolThreshold.bend"):
            shutil.copy(ROOT / "tests" / name, folder)
        imports = "import Base\nimport ./FormalSymbol.bend as F\n"
        if goals:
            assert raw == (goals / "Module.wasm").read_bytes()
            cap, imports = projection(goals, folder)
            target = (goals / "Target.bend").read_text()
            assert target.count(body.declaration(None)) == target.count(resolver.declaration(3069)) == 1
        (folder / "Target.bend").write_text(target)
        (folder / "Verify.bend").write_text(imports)
        subprocess.run(["bend", "Verify.bend", "-o", "Proof.bendtt"], check=True, cwd=folder)
        kernel.kernel_check(folder)
        book = (folder / "Proof.bendtt").read_text()
        reference.audit(folder, book, target=True, contracts=False)
        if goals:
            terms = reference.declarations(book)
            assert {"FormalSource_3a_translation", "translation", "preservation",
                    "Target_3a_execution", "Target_3a_compiled", "FormalEntry_3a_exact",
                    "FormalEntry_3a_source", "machine", "FormalRepeat_3a_repeated",
                    "FormalRepeat_3a_zero", "FormalLocal_3a_here", "FormalCases_3a_direct",
                    "FormalCases_3a_several", "FormalCases_3a_reached", "FormalCases_3a_exhausted",
                    "FormalCases_3a_overflow"} <= terms.keys()
            fn = cap.evidence["functions"][0]
            signature = {**fn, "parameters": cap.parameters, "memory": cap.memory}
            kernel.audit_tree(book, cap.modules()["Capture.bend"], cap.evidence["functions"])
            kernel.audit_inputs(book, signature, cap.evidence, fn["function"], binding)
            print("BendTT checked source translation, preservation, Target.execution and conditional Target.compiled")
            print("Checked model, source and optimized results under the counted prefix predicate")
        kernel.audit_encoding(book, raw, entry)
        kernel.audit_links(book, raw, binding)
        reject("Wasm call graph differs from the BendTT linkage theorem", kernel.audit_links,
               book, raw, dict(binding, calls=calls[:-1]))
        reject("missing Wasm callee or wrong arity", kernel.audit_links,
               book, raw, dict(binding, calls=[[3069, 1], *calls[1:]]))

        # First require the saved encoding to reject each altered byte.
        # Then re-encode valid alternate bodies and replay the unchanged instruction-shape lemma.
        start, end = entry["instruction_offset"], entry["end_offset"]
        probes = {}
        cases = [(27, 0xc1, "FormalSymbol.greater"), (30, 0x59, "FormalSymbol.greater"),
                 (34, 0xc1, "FormalSymbol.distance"), (39, 0x7c, "FormalSymbol.distance")]
        if goals:
            cases.extend([(41, 6, "FormalCount.prefix"), (133, 32, "FormalCount.first"),
                          (163, 0x53, "FormalCount.step"), (262, 24, "FormalCount.step"),
                          (284, 2, "FormalCount.step"), (383, 32, "FormalCount.symbol"),
                          (398, 0xad, "FormalCount.symbol"), (402, 0, "FormalCount.symbol")])
        for offset, value, goal in cases:
            changed = data[:offset] + bytes([value]) + data[offset + 1:]
            module_bytes = raw[:start] + changed + raw[end:]
            subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                           input=module_bytes, check=True)
            reject("Wasm instructions differ from the BendTT encoding theorem",
                   kernel.audit_encoding, book, module_bytes, entry)
            altered = wasm.Body.read(Reader(changed), dict(calls).get, [])
            if goal not in probes:
                case = Path(work) / goal
                shutil.copytree(folder, case)
                probes[goal] = execution_probe(folder, case, goal)
            probes[goal](target.replace(body.declaration(None), altered.declaration(None)), str(offset))
    print("life_watch_decode_lsym checked,", len(cases), "changed encodings and two link errors rejected")
    subprocess.run(["node", ROOT / "tests/formal_symbol.mjs", path, "1558"], check=True)


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3):
        raise SystemExit("usage: formal_symbol.py Module.wasm [goal-directory]")
    check(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) == 3 else None)
