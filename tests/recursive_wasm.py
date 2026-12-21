"""Test the recursive execution profile against the compiler's original bytes."""
from pathlib import Path
import shutil
import subprocess
import tempfile

from trusted import kernel, wasm
from trusted.layout import aggregate_loops, audit_layout, layout

ROOT = Path(__file__).resolve().parents[1]


def compiled_cache(folder):
    """Compose the fresh law with both uses of this receipt's Target.compiled."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)
        for file in folder.glob("*.bend"):
            shutil.copyfile(file, path / file.name)
        shutil.copyfile(ROOT / "tests/fresh_compiled.bend", path / "FreshCompiled.bend")
        run = subprocess.run(["bend", "FreshCompiled.bend", "--verdict"], cwd=path, text=True,
                             capture_output=True, timeout=360)
        assert not run.returncode and run.stdout.strip() == kernel.VERDICT, (run.stdout + run.stderr)[-700:]
    print("BendTT verified the fresh result and an unchanged second call on the optimized size body")


def reject(expected, f, *args):
    try:
        f(*args)
    except ValueError as exc:
        assert expected in str(exc), exc
        return
    raise AssertionError(f"expected rejection of {expected}")


def aggregate_calls(target, code, proof, *, depth):
    """Only clone's own calls carry depth. Both embedded queries take two arguments."""
    root = target["function_index"]
    fold, image = target["nested"]
    expected = {root: 4 if depth else 3, fold: 2, image: 3}
    seen = dict.fromkeys(expected, 0)
    for j, (index, arity) in enumerate(target["calls"]):
        if index not in expected:
            continue
        seen[index] += 1
        assert arity == (3 if depth and index == root else 2)
        calls = target["calls"].copy()
        calls[j] = [index, 2 if arity == 3 else 3]
        reason = "recursive function binding" if index == root else "recursive aggregate query binding"
        reject(reason, kernel.audit_links, proof, code, {**target, "calls": calls})
    assert seen == expected

    # Cross-check the array site on the actual body, independently of the call list.
    body = code[target["instruction_offset"]:target["end_offset"]]
    aggregate_loops(body, root, require_array=depth)
    reason = "unexpected recursive array call" if depth else "missing recursive array call"
    reject(reason, lambda: aggregate_loops(body, root, require_array=not depth))
    print("Rejected", sum(seen.values()), "changed call arities and the wrong array traversal")


def check(path, body, ir, binary, indices, module):
    entry = body.evidence["functions"][0]
    source = Path(ir["sources"][entry["source"]])
    target = wasm.decode(ir, body, source, indices, binary)
    meta = target.metadata
    idx = meta["function_index"]
    assert meta["recursive"] and meta["calls"].count([idx, 2]) == 1
    # Check the real generated Target.execution here. The successful-input
    # domain and Target.compiled belong to the full batch proof.
    quoted, _ = target.modules(body, manual=True)
    through_execution, end_law, _ = quoted.partition("law compiled:")
    declarations, label, _ = through_execution.partition("law execution:")
    assert end_law and label and "law backedge:" in declarations
    (path / "Target.bend").write_text(declarations)
    shutil.copyfile(ROOT / "tests/reentry.bend", path / "Reentry.bend")
    (path / "Checked.bend").write_text("import Base\nimport ./Target.bend as T\nimport ./Reentry.bend as R\n"
                                      "import ./BACKEND.bend as P\n")
    # Concrete interpreter regressions. Evaluating a whole nested call
    # by reduction exceeds kernel fuel. These are execution tests only.
    # The schedule and relinking theorems below do go to the kernel.
    shutil.copyfile(ROOT / "tests/size_paths.bend", path / "SizePaths.bend")
    trial = subprocess.run(["bend", "SizePaths.bend", "--check-only"], cwd=path, text=True,
                           capture_output=True, timeout=180)
    assert trial.returncode == 0, (trial.stdout + trial.stderr)[-700:]
    print("Exercised seven optimized paths including a nested cache hit and a child write")
    (path / "Target.bend").write_text(through_execution)
    shutil.copyfile(ROOT / "examples/memo/size_class/BACKEND.bend", path / "BACKEND.bend")
    for args in (["--verdict"], ["-o", "Machine.bendtt"]):
        run = subprocess.run(["bend", "Checked.bend", *args], cwd=path, text=True, capture_output=True, timeout=180)
        assert run.returncode == 0, (run.stdout + run.stderr)[-700:]
        if "--verdict" in args:
            assert run.stdout.strip() == "ALL PROOFS CHECK", run.stdout[-700:]
    book = (path / "Machine.bendtt").read_text()
    raw = module.read_bytes()
    audit_layout(raw, meta, body.evidence["functions"])
    signature = {**entry, "parameters": body.parameters, "memory": body.memory}
    kernel.audit_inputs(book, signature, body.evidence, entry["function"], meta)
    kernel.audit_encoding(book, raw, meta)
    kernel.audit_links(book, raw, meta)
    # Retarget to the frame-size function with the same machine signature.
    other, = [index for root, index in indices.items()
              if ir["tokens"][ir["nodes"][root]["token"]]["text"] == "cc_frame_size"]
    assert 128 <= idx < 16384 and 128 <= other < 16384

    def call(i):
        return bytes([16, (i & 127) | 128, i >> 7])

    # The child type is at +48, the next field at +32. Redirect the
    # backedge to the exit in a separately validated edit.
    changes = [(call(idx), call(other)), (b"\x41\x30\x6a", b"\x41\x20\x6a"),
               (b"\x21\x04\x0c\x00\x0b\x0b", b"\x21\x04\x0c\x01\x0b\x0b")]
    start, end = meta["instruction_offset"], meta["end_offset"]
    for before, after in changes:
        assert raw[start:end].count(before) == 1
        changed = raw[:start] + raw[start:end].replace(before, after) + raw[end:]
        subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                       input=changed, check=True)
        reject("instructions differ", kernel.audit_encoding, book, changed, meta)
        if before == call(idx):
            reject("one direct recursive call", wasm.decode, ir, body, source, indices, layout(changed))
    # Re-quote the changed module, including its encoding and call links.
    # A stale receipt is not enough to distinguish a semantic failure.
    mistakes = [
        ("41306a", "41206a", "invoke"),  # read next as the child type
        ("41c00010fd1741206a", "41c00010fd1741306a", "guard"),  # read the type as next
        ("20052003570d0020052103", "20052003590d0020052103", "execute"),  # reverse the maximum
        ("4280802083420052", "4280801083420052", "guard"),  # wrong padding flag
        ("2000200841c00010fd1741306a", "2008200841c00010fd1741306a", "guard"),  # pass a row as Program
        ("20044200530d01", "20044200570d01", "dropped"),  # skip index zero
        ("4100764103712108", "4100764101712108", "execute"),  # read just one memo bit
        ("2903004203520d00", "2903004204520d00", "evaluate"),  # wrong scalar kind
        ("20014200590d00", "20014200550d00", "execute"),  # reject zero like a negative ID
        ("2005a7210d", "2003a7210d", "execute"),            # tag written from the class
        ("20083602000b20032102", "20081a21080b20032102", "execute"),  # drop class bits, keep address in dead local
        ("200321020c000b2002", "200421020c000b2002", "complete"),  # return the key
        ("41c00010fd1741186a", "41c00010fd1741206a", "address"),  # read next as first
        ("20034200570d00", "20034200530d00", "check"),  # query roots for zero
    ]
    root, = [c for c in meta["callees"] if c["name"] == "root_struct_type"]
    helper = [
        ("ac4205510541000b", "ac4206510541000b", "execute"),  # another declaration kind
        ("428080808080800283", "428080808080800183", "execute"),  # adjacent flag
    ]
    for selected, (old, new, goal) in ([(meta, case) for case in mistakes] + [(root, case) for case in helper]):
        begin, stop = selected["instruction_offset"], selected["end_offset"]
        before, after = bytes.fromhex(old), bytes.fromhex(new)
        assert len(before) == len(after) and raw[begin:stop].count(before) == 1
        changed = raw[:begin] + raw[begin:stop].replace(before, after) + raw[stop:]
        subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                       input=changed, check=True)
        other_target = wasm.decode(ir, body, source, indices, layout(changed))
        quote, _ = other_target.modules(body, manual=True)
        # Check the step lemmas directly so we can identify each broken
        # instruction without instantiating the whole induction again.
        (path / "Target.bend").write_text(quote.partition("law execution:")[0])
        trial = subprocess.run(["bend", "SizeTurn.bend", "--check-only"], cwd=path, text=True,
                               capture_output=True, timeout=180)
        text = trial.stdout + trial.stderr
        assert trial.returncode and f"Location: {goal}\n" in text, text[-700:]
    (path / "Target.bend").write_text(through_execution)
    print(f"Rejected {len(mistakes) + len(helper)} re-quoted changes to the optimized query and writeback")
    wrong = [[i, 1 if i == idx else n] for i, n in meta["calls"]]
    reject("recursive function binding", kernel.audit_links, book, raw, {**meta, "calls": wrong})
    reject("recursive function binding", kernel.audit_links, book, raw, {**meta, "function_index": other})
    reject("Wasm back-reference", kernel.audit_links, book.replace("Target_3a_recursion :", "other :"), raw, meta)
    reject("missing direct", kernel.audit_links, book.replace("Target_3a_backedge :", "other :"), raw, meta)
    reject("recursive binding", kernel.audit_inputs, book, signature, body.evidence, entry["function"],
           {k: v for k, v in meta.items() if k != "recursive"})
    print(f"Checked {end-start} recursive body bytes, {len(meta['calls'])} links, nested visits and caller "
          f"restoration. Rejected {len(changes)} Wasm changes and 5 stale bindings")
