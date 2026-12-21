"""Check the two signed threshold steps in the optimized symbol decoder."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import kernel, reference, wasm
from trusted.layout import Reader, layout
from changes import execution_probe


def reject(reason, operation, *args):
    try:
        operation(*args)
    except ValueError as error:
        if str(error) == reason:
            return
        raise
    raise AssertionError(f"expected {reason}")


def check(path):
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
        (folder / "Target.bend").write_text(target)
        (folder / "Verify.bend").write_text("import Base\nimport ./FormalSymbol.bend as F\n")
        subprocess.run(["bend", "Verify.bend", "-o", "Proof.bendtt"], check=True, cwd=folder)
        kernel.kernel_check(folder)
        book = (folder / "Proof.bendtt").read_text()
        reference.audit(folder, book, target=True, contracts=False)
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
        for offset, value, goal in ((27, 0xc1, "greater"), (30, 0x59, "greater"),
                                    (34, 0xc1, "distance"), (39, 0x7c, "distance")):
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
                probes[goal] = execution_probe(folder, case, "FormalSymbol." + goal)
            probes[goal](target.replace(body.declaration(None), altered.declaration(None)), str(offset))
    print("life_watch_decode_lsym signed steps checked, four changed encodings and two link errors rejected")
    subprocess.run(["node", ROOT / "tests/formal_symbol.mjs", path, "1558"], check=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
