"""Prove, run and change functions that replace a whole row of a table."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import reject_wasm
from trusted import capture

ROOT = Path(__file__).resolve().parents[1]
WASM = {
    "exchange": [
        ("copy from another record", "200121042003100f", "200021042003100f"),
        ("save the key in another field", "20053703002000100f", "20053703082000100f"),
        ("copy to the start of the table", "2006a7410d6c6a2103", "2006a741006c6a2103")],
    "restart": [
        ("clear the flag of the row", "41013a000c", "41003a000c"),
        ("store another number", "4100360208", "4101360208"),
        ("clear the flag", "41012105", "41002105"),
        ("test nothing", "2d0000450d000c01", "2d0000450d000c00")],
    "hand_over": [
        ("copy a part of the row", "410dfc0a0000", "410cfc0a0000"),
        ("read the record for the copy", "200329030021062004100f20063703000240", "200429030021062004100f20063703000240"),
        ("test another byte of the copy", "410c6a2d0000", "41086a2d0000"),
        ("store to the copy", "2004100f20053a0000", "2003100f20053a0000")],
}

# Other bodies of hand_over. Neither reader may take a local variable for the
# row that it was copied from when something else can change it.
COPIES = {
    "": None,
    "let old = b.rows[i]; poke(old); b.count = old.key;": "expected",
    "let old = b.rows[i]; swap(b, old); b.count = old.key;": "expected",
    "let old = b.rows[i]; old.key = 3; b.count = old.key;": "expected",
    "let old = b.rows[i]; let r: Row& = old; r.key = 3; b.count = old.key;": "expected",
    "var old = b.rows[i]; let r: Row& = old; r.key = 3; b.count = old.key;": "expected",
    "var old = b.rows[i]; swap(b, old); b.count = old.key;": "expected",
    "let old: const Row& = b.rows[i]; b.rows[i].key = 0; b.count = old.key;": None,
}
HELPERS = """
fn poke(r: Row&) { r.key = 7; }
fn swap(b: Book&, r: Row&) { r.key = b.count; b.count = 3; }
"""


# A `var` holds a copy too, so it keeps the key that the row had before. The name of a row leads to the new one.
KEYS = {"var old = b.rows[i]; b.rows[i].key = 0; b.count = old.key;": 6,
        "let old: const Row& = b.rows[i]; b.rows[i].key = 0; b.count = old.key;": 0,
        "let old: Row& = b.rows[i]; let new: const Row& = b.rows[i]; old.key = 9; b.rows[i].key = new.key - 9; b.count = old.key;": 0}
KEY = """
def key() -> {{run(1n, [[5n, 7n, 1n], [6n, 8n, 0n]], 1n)
    == S.Good{{S.Field{{0n, S.Word{{{}n}}, S.Field{{2n, S.Table{{[[5n, 7n, 1n], [0n, 8n, 0n]]}}, S.EmptyRecord{{}}}}}}}} : S.Value}}:
  {{==}}
"""


def copies(source):
    """Both readers refuse a copy that can change behind the reader's back."""
    text = (source / "rows.goose").read_text()
    head, body = text.split("fn hand_over(b: Book&, i: i64) {")
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "rows.goose"
        for change, why in COPIES.items():
            path.write_text(f"{head}{HELPERS}fn hand_over(b: Book&, i: i64) {{ {change} }}\n" if change else text)
            ir = json.loads(subprocess.check_output([os.environ["GOOSEW"], "--library", "--check", "--dump-ir", path]))
            words = {t["id"]: t["text"] for t in ir["tokens"]}
            root, = (n["id"] for n in ir["nodes"] if n["kind"] == 3 and words[n["token"]] == "hand_over")
            second = subprocess.run([ROOT / "gooxedo", "model", "--library", path, "hand_over"], capture_output=True)
            try:
                capture.capture_root(ir, root)
                error = None
            except ValueError as refusal:
                error = str(refusal)
            assert (error is None) == (why is None) == (second.returncode == 0), (change, error, second.stderr)
            assert why is None or why in error, (change, error)
        for file in (ROOT / "src").glob("*.bend"):
            shutil.copyfile(file, Path(work) / file.name)
        for change, key in KEYS.items():
            path.write_text(f"{head}fn hand_over(b: Book&, i: i64) {{ {change} }}\n")
            model = subprocess.check_output([ROOT / "gooxedo", "model", "--library", path, "hand_over"], text=True)
            (Path(work) / "Key.bend").write_text(model + KEY.format(key))
            result = subprocess.run(["bend", "Key.bend"], cwd=work, capture_output=True, text=True)
            assert "ALL PROOFS CHECK" in result.stdout, change + result.stdout + result.stderr
    print("Refused", sum(map(bool, COPIES.values())), "copies of a row that can change, and ran", len(KEYS), "bodies that read one")


def verify():
    source = ROOT / "examples/step_rows"
    copies(source)
    output = subprocess.check_output(
        [ROOT / "gooxedo", "batch", source / "rows.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([ROOT / "gooxedo", "replay", module, "--require-current", "--check-calls"], check=True)
    rows = json.loads(module.read_bytes())["functions"]
    assert len(rows) == len(WASM)
    for row in rows:
        folder = module.parent / f"function-{row['root']}"
        receipt = json.loads((folder / "receipt.json").read_bytes())
        subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
        reject_wasm(folder, receipt, WASM[receipt["function"]], "ran")


if __name__ == "__main__":
    verify()
