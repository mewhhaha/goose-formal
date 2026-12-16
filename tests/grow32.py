"""Requote changed i32 grow loops so that encoding still agrees with execution's input."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from trusted import capture, wasm
from trusted.layout import Reader
from trusted.modulecheck import member

NAMES = {"gp_grow_opt_i32", "gp_grow_cc_names"}
MUTATIONS = (
    ("53450d01", "54450d01"),         # unsigned comparison
    ("53450d01", "53450d00"),         # back edge instead of exit
    ("410021032002", "410121032002"), # fill with one
    ("42042108", "42032108"),         # three-byte stride
    ("2003360200", "2003360204"),   # store beyond the reserved slot
    ("20052007360200", "20052006360200"), # stale cursor
    ("20022004360204", "20022004360200"), # overwrite base instead of length
    ("1a0c000b0b", "1a0c010b0b"),     # stop after one push
)


def changed_source(folder):
    rows = json.loads((folder / "CheckedRows.json").read_bytes())
    ir = {key: {n["id"]: n for n in rows[key]} for key in capture.TABLES}
    ir["pointer_bytes"] = rows["pointer_bytes"]
    guard, = [n for n in rows["nodes"] if n["kind"] == 19]
    zero, = [n for n in rows["nodes"] if n["kind"] == 12]
    bound = ir["nodes"][guard["right"]]
    for node, key, wrong, reason in (
        (guard, "integer", 40, "wrong growth guard"),
        (bound, "symbol", zero["symbol"], "wrong growth parameter"),
        (zero, "integer", 1, "expected one i32 zero push"),
    ):
        original, node[key] = node[key], wrong
        try:
            capture.capture_root(ir, rows["root"])
        except ValueError as exc:
            assert reason in str(exc), exc
        else:
            raise AssertionError(f"capture accepted a changed {key}")
        node[key] = original


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    assert name in NAMES and "grow_zero" in receipt["claims"]
    assert {"translation", "preservation", "total", "execution", "compiled", "certified"} <= receipt["checks"].keys()
    capture.replay_rows(folder)
    changed_source(folder)
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)

    target = receipt["wasm"]
    module = (folder / "Module.wasm").read_bytes()
    start, end = target["instruction_offset"], target["end_offset"]
    body = module[start:end]
    arities = dict(target["calls"])

    def quote(data):
        return wasm.Body.read(Reader(data), arities.get, []).declaration(None)

    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        shutil.copyfile(Path(__file__).with_suffix(".bend"), case / "Short.bend")
        subprocess.run(["bend", "Short.bend", "--verdict"], check=True, cwd=case)
        path = case / "receipt.json"
        target["growth_stride"] = 1
        path.write_text(json.dumps(receipt))
        verdict = subprocess.run([ROOT / "gooxedo", "replay", path, "--kernel-only"],
                                 capture_output=True, text=True)
        if not verdict.returncode or "invalid i32 growth reservation" not in verdict.stderr:
            raise AssertionError(verdict.stderr[-500:])

        program = case / "Target.bend"
        source = program.read_text()
        original = quote(body)
        assert source.count(original) == 1
        for before, after in MUTATIONS:
            old, new = bytes.fromhex(before), bytes.fromhex(after)
            assert len(old) == len(new) and body.count(old) == 1
            changed = body.replace(old, new)
            subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                           input=module[:start] + changed + module[end:], check=True)
            program.write_text(source.replace(original, quote(changed)))
            result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                                    capture_output=True, text=True)
            diagnostics = result.stdout + result.stderr
            if not result.returncode or "Location: one\n" not in diagnostics:
                raise AssertionError(f"unexpected {name} verdict for {after}: {diagnostics[-500:]}")
        print(f"{name} rejected a changed reservation and {len(MUTATIONS)} changed loop bodies.")


if __name__ == "__main__":
    path = Path(sys.argv[1])
    roots = {f["function"]: f["root"] for f in json.loads(path.read_bytes())["functions"]}
    for name in sorted(NAMES):
        check(member(path.parent, roots[name]).parent)
