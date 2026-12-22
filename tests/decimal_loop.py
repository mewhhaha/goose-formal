"""Check the unsigned decimal invariant and instruction fragments, not a writer receipt.

Use the cc_word_byte member of an existing default -O2 coverage archive:
python3 tests/decimal_loop.py path/to/function-700916/Module.wasm --selfhost "$SELFHOST" --counted
"""
import argparse
import json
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
import decimal_initializer


def projection(module):
    # Pinned codegen_c.goose, cc_u64, root 641242.
    index = 2582
    reader, sig, entry = module.body(index)
    assert sig == (b"\x7f\x7e", b"")
    assert entry["local_groups"] == [[9, "i32"], [3, "i64"]]
    bodies, children = {}, []
    for i, result in [(3068, b""), (3069, b"\x7f")]:
        helper, abi, child = module.body(i)
        assert abi == (b"\x7f\x7f", result)
        bodies[i] = wasm.Body.read(helper, None, [])
        children.append(dict(child, parameters=["i32", "i32"]))
    assert module.body(3071)[1] == (b"\x7f\x7f", b"\x7e")
    assert module.body(3072)[1] == (b"\x7f\x7f\x7f", b"")
    calls, segmented = [], []

    def link(i):
        if i in (3071, 3072):
            # The contiguous writer skips the segmented lookup and update.
            # Keep both as trapping DeadCalls in the quote.
            segmented.append(i)
            return None
        assert i in bodies
        calls.append([i, 2])
        return 2

    body = wasm.Body.read(reader, link, calls)
    assert segmented == [3071, 3072] * 2 and len(calls) == 11
    assert len(body.instructions) == 825
    assert kernel.digest(body.instructions) == "4ad07db50aba19d8e40a98b7406a5303f64b9c908b09474f9136ba840733a44f"
    assert wasm.frame_reservation({**bodies, index: body}, index) == 48
    binding = dict(entry, calls=calls, callees=children, index_encoding="uleb2")
    links = ", ".join(f"E.Link{{{wasm.groups(i)},{a}n,callee{i}()}}" for i, a in calls)
    target = f"""import Base
import ./Goose.bend as G
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Encode.bend as E

{bodies[3068].declaration(3068)}

{bodies[3069].declaration(3069)}

{body.declaration(None)}

law linkage:
  {{E.calls(code()) == [{links}] : List<&2,E.Binding>}}

def linkage():
  {{==}}
"""
    return body, binding, target


# Offsets relative to the first instruction, original byte and replacement.
MUTATIONS = {
    "entry": (87, 10, 11),        # unsigned fast-path boundary
    "exit": (300, 1, 0),          # leave only the inner block after the push
    "start": (441, 20, 19),       # wrong scratch origin
    "test": (455, 0, 1),          # stop with a significant digit left
    "position": (462, 1, 2),      # decrement by two
    "remainder": (503, 10, 9),
    "quotient": (528, 10, 11),
}


def check(path, *, selfhost, diagnose=False, counted=False):
    if (counted or diagnose) and selfhost is None:
        raise ValueError("initializer checks require --selfhost")
    raw = path.read_bytes()
    binary = layout(raw)
    body, binding, target = projection(binary)
    start = binding["instruction_offset"]
    repeat = None
    if selfhost is not None:
        repeat = decimal_initializer.binding(path, selfhost, raw, binary, binding["function_index"])
    else:
        print("Standalone Wasm fragments only. The initializer requires --selfhost and a coverage member.")
    changes = {}
    for name, (offset, old, new) in MUTATIONS.items():
        assert body.instructions[offset] == old
        changes[name] = (offset, new)
    subprocess.run(["node", ROOT / "tests/decimal_loop.mjs", path, str(binding["function_index"]),
                    str(start), json.dumps(changes)], check=True)
    probes = [("DecimalMachine", name, offset, bytes([new])) for name, (offset, new) in changes.items()]
    if repeat is not None:
        edits = decimal_initializer.edits(body.instructions)
        probes.extend(("DecimalInitializer", name, i, blob) for name, (i, blob) in edits.items())
        images = edits.copy()
        if counted:
            # Change the actual loop count, then the store operand.
            # Both modules still execute inside the original frame.
            assert body.instructions[320:322] == b"\x42\x14"
            assert body.instructions[404:407] == b"\x20\x0a\x3a"
            images.update(count=(321, b"\x13"), operand=(404, b"\x41\x01"))
            probes.append(("DecimalInitializer", "setup", *images["count"]))
            probes.append(("DecimalStores", "store", *images["operand"]))
        subprocess.run(["node", ROOT / "tests/decimal_initializer.mjs", path, str(start),
                        json.dumps({name: [i, list(blob)] for name, (i, blob) in images.items()})], check=True)
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work) / "proof"
        folder.mkdir()
        for source in (ROOT / "src").glob("*.bend"):
            shutil.copy(source, folder)
        modules = ["DecimalCapacity", "DecimalLoop", "DecimalMachine"]
        if repeat is not None:
            (folder / "Repeat.bend").write_text(repeat)
            modules.append("DecimalInitializer")
        if diagnose:
            modules.append("DecimalDispatch")
        imports = f"import Base\nimport ./{modules[-1]}.bend as D\n"
        if counted:
            modules.extend(("DecimalCounted", "DecimalStores"))
            imports += "import ./DecimalCounted.bend as C\nimport ./DecimalStores.bend as S\n"
        for name in modules:
            shutil.copy(ROOT / "tests" / (name + ".bend"), folder)
        (folder / "Target.bend").write_text(target)
        (folder / "Verify.bend").write_text(imports)
        subprocess.run(["bend", "Verify.bend", "-o", "Proof.bendtt"], check=True, cwd=folder)
        kernel.kernel_check(folder)
        book = (folder / "Proof.bendtt").read_text()
        reference.audit(folder, book, target=True, contracts=False)
        kernel.audit_encoding(book, raw, binding)
        kernel.audit_links(book, raw, binding)
        terms = reference.declarations(book)
        assert {"DecimalCapacity_3a_capacity", "DecimalLoop_3a_unsigned", "DecimalLoop_3a_single",
                "DecimalLoop_3a_source", "DecimalLoop_3a_zero", "DecimalLoop_3a_two",
                "DecimalLoop_3a_exhausted", "DecimalLoop_3a_short", "DecimalMachine_3a_frame",
                "DecimalMachine_3a_single", "DecimalMachine_3a_bounds"} <= terms.keys()
        print("cc_u64 checked capacity, positive loop invariant, typed steps and optimized fragments")
        if repeat is not None:
            for goal in ("initial", "indexed", "edges", "turn", "bytes", *edits):
                assert "DecimalInitializer_3a_" + goal in terms, goal
            print("cc_u64 checked the mutable initializer, index bounds, fill, setup, loop shape, byte store and copy")
        if counted:
            assert {"DecimalCounted_3a_visits", "DecimalCounted_3a_initialize", "DecimalCounted_3a_controls",
                    "DecimalStores_3a_all", "DecimalStores_3a_outside"} <= terms.keys()
            print("Checked an isolated writable-buffer expression and 20 linked stores with supplied locals.")
            print("The optimized loop transition and compiler capture remain unproved.")
        if diagnose:
            assert {"DecimalDispatch_3a_unsupported", "DecimalDispatch_3a_compare",
                    "DecimalDispatch_3a_rounds"} <= terms.keys()
            print("Diagnostic only. The dispatcher and the first Flag/Offset comparison select Trap.")

        case = Path(work) / "changed"
        shutil.copytree(folder, case)
        for module, name, offset, replacement in probes:
            data = body.instructions
            changed = data[:offset] + replacement + data[offset + len(replacement):]
            try:
                kernel.audit_encoding(book, raw[:start] + changed + raw[start + len(data):], binding)
            except ValueError as error:
                assert str(error) == "Wasm instructions differ from the BendTT encoding theorem"
            else:
                raise AssertionError(f"accepted {name} encoding")
            # Each original lemma passes first. Then change both the code
            # and its encoding, requiring failure at that exact lemma.
            calls = dict(binding["calls"])
            altered = wasm.Body.read(Reader(changed), lambda i: None if i in (3071, 3072) else calls[i], [])
            (case / "Target.bend").write_text(target)
            probe = execution_probe(folder, case, module + "." + name)
            probe(target.replace(body.declaration(None), altered.declaration(None)), name)
        print("cc_u64 rejected", len(probes), "changed encodings and re-encoded machine fragments")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasm", type=Path)
    parser.add_argument("--selfhost", type=Path, help="check the initializer using the cc_word_byte coverage member")
    parser.add_argument("--counted", action="store_true", help="also check the isolated expression and linked stores")
    parser.add_argument("--diagnose-dispatch", action="store_true", help="also check the current interpreter limit")
    args = parser.parse_args()
    if (args.diagnose_dispatch or args.counted) and args.selfhost is None:
        parser.error("--counted and --diagnose-dispatch require --selfhost")
    check(args.wasm, selfhost=args.selfhost, diagnose=args.diagnose_dispatch, counted=args.counted)
