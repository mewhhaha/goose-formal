"""Test the recursive execution profile against the compiler's original bytes."""
from pathlib import Path
import shutil
import subprocess

from trusted import kernel, wasm
from trusted.layout import audit_layout, layout

ROOT = Path(__file__).resolve().parents[1]


def reject(expected, f, *args):
    try:
        f(*args)
    except ValueError as exc:
        assert expected in str(exc), exc
        return
    raise AssertionError(f"expected rejection of {expected}")


def check(path, body, ir, binary, indices, module):
    entry = body.evidence["functions"][0]
    source = Path(ir["sources"][entry["source"]])
    target = wasm.decode(ir, body, source, indices, binary)
    meta = target.metadata
    idx = meta["function_index"]
    assert meta["recursive"] and meta["calls"].count([idx, 2]) == 1
    # The byte and binding theorems are independent of execution. Leave
    # execution and compiled as obligations until the body proof is ready.
    quoted, _ = target.modules(body, manual=True)
    declarations, label, _ = quoted.partition("law execution:")
    assert label and "law backedge:" in declarations
    (path / "Target.bend").write_text(declarations)
    shutil.copyfile(ROOT / "tests/reentry.bend", path / "Reentry.bend")
    (path / "Checked.bend").write_text("import Base\nimport ./Target.bend as T\nimport ./Reentry.bend as R\n"
                                      "import ./SizeLoop.bend as P\n")
    # Concrete interpreter regressions. Evaluating a whole nested call
    # by reduction exceeds kernel fuel. These are execution tests only.
    # The schedule and relinking theorems below do go to the kernel.
    shutil.copyfile(ROOT / "tests/size_paths.bend", path / "SizePaths.bend")
    trial = subprocess.run(["bend", "SizePaths.bend", "--check-only"], cwd=path, text=True,
                           capture_output=True, timeout=180)
    assert trial.returncode == 0, (trial.stdout + trial.stderr)[-700:]
    print("Exercised seven optimized paths including a nested cache hit and a child write")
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
        ("4100764103712108", "4100764101712108", "execute"),  # read just one memo bit
        ("2903004203520d00", "2903004204520d00", "evaluate"),  # wrong scalar kind
        ("20014200590d00", "20014200550d00", "execute"),  # reject zero like a negative ID
        ("2005a7210d", "2003a7210d", "execute"),            # tag written from the class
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
        (path / "Target.bend").write_text(quote.partition("law execution:")[0])
        trial = subprocess.run(["bend", "SizeLoop.bend", "--check-only"], cwd=path, text=True,
                               capture_output=True, timeout=180)
        text = trial.stdout + trial.stderr
        assert trial.returncode and f"Location: {goal}\n" in text, text[-700:]
    (path / "Target.bend").write_text(declarations)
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
