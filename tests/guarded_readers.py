"""Re-read cc_flat_relative_image from an optimized compiler archive.

Run python3 tests/guarded_readers.py path/to/module.json. Check the
captured guard continuation for arbitrary answers and compare concrete
lowered answers to the flat rule. These fixtures issue no receipt.
"""
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from guarded_callers import goose
from changes import reject_ir
from guarded_dependencies import FLAT, ROOT, checked
from guarded_flat import probe
from recursive_wasm import reject
from tools import extractor
from trusted import capture, kernel, reference, syntax, wasm
from trusted.modulecheck import same


def inputs(path, work, *, binary=False):
    graph, ir, indices, compiled, archive = checked(path)
    root = graph["functions"][FLAT]["root"]
    projected = capture.read_root(ir, root)
    functions = projected.evidence["functions"]
    scan = functions[0]["guarded_scan"]
    same(scan["updating"], True, "updating guard")
    same(scan["slots"], [30, 31, 32], "cursor and flag slots")
    for change in ({"results": [5]}, {"revision": functions[0]["walk"][1]},
                   {"guarded_scan": {k: v for k, v in scan.items() if k != "updating"}}):
        reject("helper or updating guarded scan", capture.frame_queries,
               [{**functions[0], **change}, *functions[1:]])
    jumps = [ir["nodes"][i] for i in scan["jumps"]]
    same(sorted(n["kind"] for n in jumps), [34, 34, 35], "break and continue")
    reject_ir(ir, root, [(n, "symbol", root) for n in jumps] +
              [(n, "kind", 33) for n in jumps if n["kind"] == 34])
    sources = {}
    for i in syntax.indices(projected.checked_rows):
        name = ir["sources"][i]
        sources[i] = Path(name).read_bytes()
        same(kernel.digest(sources[i]), archive["sources_sha256"][name], name)
    syntax.check_syntax(projected.evidence, projected.checked_rows, sources)
    source = projected.modules()["Capture.bend"]
    (work / "Capture.bend").write_text(source)
    directory = path if path.is_dir() else path.parent
    if binary:
        file = Path(ir["sources"][functions[0]["source"]])
        target = wasm.decode(ir, projected, file, indices, compiled)
        module = (directory / "Module.wasm").read_bytes()
        same(kernel.digest(module), archive["wasm_sha256"], "compiled module")
    del ir

    file = directory / "Checked.json"
    command = extractor.command(file.stat().st_size)
    subprocess.run(["make", "-s", command[0].relative_to(ROOT)], cwd=ROOT, check=True)
    model, error = goose(file, FLAT, root, command)
    if error or not model:
        raise ValueError(f"Goose failed to read {FLAT}: {error}")
    same(kernel.digest(file.read_bytes()), archive["ir_sha256"], "Goose checked input")
    (work / "Model.bend").write_bytes(model)
    return (projected, target, module) if binary else functions


def variants(work):
    # Drop the receiver returned by the guard while still testing its
    # actual Boolean. The backup is the input of this visit in both trees.
    model = work / "Model.bend"
    text = model.read_text()
    move = text[text.index("def move0("):text.index("def done0(")]
    changed, count = re.subn(r"S.bind\(S.second\((v\d+)\), (\+v\d+ => S.choose\(S.first\(\1\))"
                             r"(?=, S.bind\(S.bit\(False)",
                             r"S.bind(v0, \2", move)
    same(count, 1, "model guard receiver")
    same(move.count("S.bind(S.bit(True{}),"), 1, "relative flag assignment")
    stale = move.replace("S.bind(S.bit(True{}),", "S.bind(S.bit(False{}),")
    model.write_text(text + "\n" + changed.replace("def move0(", "def lost(")
                     + stale.replace("def move0(", "def stale("))

    source = (work / "Capture.bend").read_text()
    tree = source.split("def tree() -> G.Expr:\n  ")[1].split("\n\ndef inputs(")[0]
    changed, count = re.subn(r"G.Let\{0n, G.Second\{G.Name\{(\d+n)\}\}, G.If\{G.First\{G.Name\{\1\}\}"
                             r"(?=, G.Let\{\d+n, G.Boolean\{False)",
                             r"G.Let{0n, G.Name{0n}, G.If{G.First{G.Name{\1}}", tree)
    same(count, 1, "capture guard receiver")
    return changed


def check(path):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for file in (ROOT / "src").glob("*.bend"):
            shutil.copy(file, work)
        for name in ("FlatScanReaders.bend", "FlatScanRule.bend"):
            shutil.copy(ROOT / "tests" / "guarded_steps" / name, work)
        functions = inputs(path, work)
        changed = variants(work)
        subprocess.run(["bend", "FlatScanReaders.bend", "-o", "Proof.bendtt"], cwd=work, check=True)
        proof = (work / "Proof.bendtt").read_text()
        kernel.audit_tree(proof, (work / "Capture.bend").read_text(), functions)
        kernel.kernel_check(work)
        reference.audit(work, proof, target=False, contracts=False)
        definitions = reference.declarations(proof)
        tree = "Capture_3a_tree"
        lost = "Capture_3a_lost"
        term = kernel.capture_term(changed, len(definitions[tree]))
        definitions[lost] = f"{lost} : Goose_3a_Expr =\n  {term}"
        for goal, original, edited in (("capture", tree, lost), ("failed", tree, lost),
                                       ("lowering", "Model_3a_move0", "Model_3a_lost"),
                                       ("stopped", "Model_3a_move0", "Model_3a_lost"),
                                       ("moved", "Model_3a_move0", "Model_3a_stale")):
            label = "stale flag" if goal == "moved" else "lost guard writes"
            probe(work, definitions, "original", {}, goal, check_encoding=False)
            probe(work, definitions, label, {original: edited}, goal, check_encoding=False)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
