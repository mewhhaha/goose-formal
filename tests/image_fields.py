"""Bind both kinds of recursive image search to the original compiler."""
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import reject_ir
from recursive_wasm import reject
from trusted import capture, kernel, syntax, wasm
from trusted.layout import audit_layout, layout

ROOT = Path(__file__).resolve().parents[1]


def challenge(ir, root, plan):
    rows = ir["nodes"]
    loop = rows[plan["loop"]]
    row = rows[rows[loop["right"]]["first"]]
    guard = rows[row["next"]]
    step = rows[guard["next"]]
    left, right = [rows[i] for i in plan["targets"]]
    changes = [(loop, "captures", root), (guard, "third", guard["right"]),
               (step, "left", step["right"]), (step, "right", guard["left"]),
               (row, "next", step["id"])]
    for call in (left, right):
        owner = rows[call["first"]]
        key = rows[owner["next"]]
        changes.extend([(call, "symbol", owner["symbol"]), (owner, "symbol", row["symbol"]),
                        (key, "left", owner["id"]), (call, "type_id", key["type_id"])])
    # A legitimate member of the other row is still the wrong key.
    changes.append((rows[right["first"]], "next", rows[left["first"]]["next"]))
    reject_ir(ir, root, changes)


def run(path, *args, reject=False):
    proof = subprocess.run(["bend", *args], cwd=path, text=True, capture_output=True, timeout=180)
    report = proof.stdout + proof.stderr
    if reject:
        assert proof.returncode and "- expected : " in report and "Location: " in report, report[-700:]
    else:
        assert proof.returncode == 0, report[-700:]
        if "--verdict" in args:
            assert proof.stdout.strip() == "ALL PROOFS CHECK", report[-700:]


def project(path, ir, root, checked):
    body = capture.capture_root(ir, root)
    entry = body.evidence["functions"][0]
    syntax.check_syntax(body.evidence, body.checked_rows,
                        {i: Path(name).read_bytes() for i, name in enumerate(ir["sources"])})
    with checked.open("rb") as source, (path / "Model.bend").open("wb") as out:
        subprocess.run([ROOT / "build/extract", entry["function"], str(root)], stdin=source,
                       stdout=out, check=True, timeout=60)
    code = body.modules(manual_translation=True)["Capture.bend"]
    (path / "Capture.bend").write_text(code)
    return body, entry, code


def check(ir, root, checked, binary, indices):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)
        for library in (ROOT / "src").glob("*.bend"):
            shutil.copyfile(library, path / library.name)
        body, entry, code = project(path, ir, root, checked)
        challenge(ir, root, entry["descent"])
        source = Path(ir["sources"][entry["source"]])
        target = wasm.decode(ir, body, source, indices, binary)
        meta = target.metadata
        idx = meta["function_index"]
        assert meta["recursive"] and meta["calls"].count([idx, 2]) == 2
        quoted, _ = target.modules(body, manual=True)
        declarations, label, _ = quoted.partition("law execution:")
        assert label and "law direct:" in declarations and "law backedge:" in declarations
        (path / "Target.bend").write_text(declarations)
        (path / "Checked.bend").write_text("import Base\nimport ./Target.bend as T\n"
                                          "import ./ImageAgreement.bend as A\n")
        run(path, "Checked.bend", "--verdict")
        run(path, "Checked.bend", "-o", "Proof.bendtt")
        book = (path / "Proof.bendtt").read_text()
        raw = (checked.parent / "Module.wasm").read_bytes()
        audit_layout(raw, meta, body.evidence["functions"])
        signature = {**entry, "parameters": body.parameters, "memory": body.memory}
        kernel.audit_inputs(book, signature, body.evidence, entry["function"], meta)
        kernel.audit_tree(book, code, body.evidence["functions"])
        kernel.audit_encoding(book, raw, meta)
        kernel.audit_links(book, raw, meta)
        changes = [("G.Ranked{0n, 5n, 4n", "G.Ranked{0n, 4n, 5n"),
                   ("G.Member{2n, 1n}", "G.Member{2n, 3n}"),
                   ("G.Member{4n, 10n}", "G.Member{4n, 6n}"),
                   ("G.Member{4n, 6n}", "G.Member{4n, 10n}"),
                   ("G.NamedPower{8n, 19n}", "G.NamedPower{8n, 18n}"),
                   ("G.Return{G.Boolean{False{}}}", "G.Return{G.Boolean{True{}}}")]
        for before, after in changes:
            assert code.count(before) == 1, before
            changed = code.replace(before, after)
            reject("capture", kernel.audit_tree, book, changed, body.evidence["functions"])
            (path / "Capture.bend").write_text(changed)
            run(path, "ImageAgreement.bend", "--check-only", reject=True)
        (path / "Capture.bend").write_text(code)
        for name in ("direct", "backedge"):
            stale = book.replace(f"Target_3a_{name} :", "other :")
            reject("missing direct", kernel.audit_links, stale, raw, meta)
        start, end = meta["instruction_offset"], meta["end_offset"]
        other, = [index for i, index in indices.items()
                  if ir["tokens"][ir["nodes"][i]["token"]]["text"] == "cc_image_type"]

        def call(i):
            assert 128 <= i < 16384
            return bytes([16, (i & 127) | 128, i >> 7])

        left, middle, right = raw[start:end].split(call(idx))
        for a, b in ((idx, other), (other, idx)):
            changed = raw[:start] + left + call(a) + middle + call(b) + right + raw[end:]
            subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                           input=changed, check=True)
            reject("instructions differ", kernel.audit_encoding, book, changed, meta)
            reject("two direct recursive calls", wasm.decode, ir, body, source, indices, layout(changed))
        print(f"Checked both child keys and {end-start} optimized bytes, rejected both retargeted calls")
        # These callers contain the revised size query and the read-only search.
        (path / "Checked.bend").write_text("import Base\nimport ./Capture.bend as C\n"
                                          "import ./Model.bend as M\n")
        remaining = {"cc_image_type", "cc_variable_enum_image"}
        for i in indices:
            name = ir["tokens"][ir["nodes"][i]["token"]]["text"]
            if name in remaining:
                remaining.remove(name)
                caller, function, captured = project(path, ir, i, checked)
                functions = caller.evidence["functions"]
                assert sum("descent" in f for f in functions) == sum("fold" in f for f in functions) == 1
                run(path, "Checked.bend", "-o", "Caller.bendtt")
                compiled = (path / "Caller.bendtt").read_text()
                kernel.audit_tree(compiled, captured, functions)
                abi = {**function, "parameters": caller.parameters, "memory": caller.memory}
                kernel.audit_inputs(compiled, abi, caller.evidence, name, None)
                print(f"Audited {len(functions)} captured bodies for {name}")
        assert not remaining
