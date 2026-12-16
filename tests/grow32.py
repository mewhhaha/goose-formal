"""Requote changed scalar growth loops so that encoding still agrees with execution's input."""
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

NAMES = {
    "gp_grow_u8": 1, "gp_grow_opt_u8": 1,
    "gp_grow_opt_i32": 4, "gp_grow_cc_names": 4,
    "gp_grow_opt_proofs": 8, "gp_grow_cg_symbol_ids": 8, "gp_grow_check_scope_column": 8,
}


def mutations(width):
    yield "53450d01", "54450d01"  # unsigned comparison
    yield "53450d01", "53450d00"  # back edge instead of exit
    yield "1a0c000b0b", "1a0c010b0b"  # stop after one push
    yield f"42{width:02x}2108", "42022108"  # wrong stride
    if width == 8:
        # The i64 fill uses a different local, shifting the i32 temporaries.
        yield "420021072002", "420121072002"  # fill with one
        yield "2007370300", "2007370308"  # store beyond the reserved slot
        yield "20042006360200", "20042005360200"  # stale cursor
        yield "20022003360204", "20022003360200"  # overwrite base
    else:
        yield "410021032002", "410121032002"
        yield "20052007360200", "20052006360200"
        yield "20022004360204", "20022004360200"
        # Swap i32.store and i32.store8 without changing the stack types.
        if width == 1:
            yield "20033a0000", "2003360200"
        else:
            yield "2003360200", "20033a0000"
            yield "2003360200", "2003360204"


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
        (zero, "integer", 1, "expected one scalar zero push"),
        (zero, "type_id", 5 if zero["type_id"] != 5 else 6, "expected one scalar zero push"),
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
    width = NAMES[name]
    assert target["growth_stride"] == width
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
        target["growth_stride"] = 4 if width == 1 else 1
        path.write_text(json.dumps(receipt))
        verdict = subprocess.run([ROOT / "gooxedo", "replay", path, "--kernel-only"],
                                 capture_output=True, text=True)
        if not verdict.returncode or "invalid scalar growth reservation" not in verdict.stderr:
            raise AssertionError(verdict.stderr[-500:])

        program = case / "Target.bend"
        source = program.read_text()
        original = quote(body)
        assert source.count(original) == 1
        cases = list(mutations(width))
        for before, after in cases:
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
        print(f"{name} rejected a changed reservation and {len(cases)} changed loop bodies.")


if __name__ == "__main__":
    path = Path(sys.argv[1])
    roots = {f["function"]: f["root"] for f in json.loads(path.read_bytes())["functions"]}
    for name in sorted(NAMES):
        check(member(path.parent, roots[name]).parent)
