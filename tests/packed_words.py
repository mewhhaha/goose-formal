"""Read two u32 values that are packed into one u64 with the upper one first.

The Goose extractor and the Python capture have to select the same functions.
The kernel compares their terms only when a proof uses one."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from tools import extractor  # noqa: E402
from trusted import capture  # noqa: E402

JOINED = {
    "pack": "fn pack(a: u32, b: u32) -> u64 { return (a as u64) << 32 | (b as u64); }",
    "signed": "fn signed(a: i32, b: i32) -> u64 { return ((a as! u32) as u64) << 32 | ((b as! u32) as u64); }",
    "saved": "fn saved(a: u32, b: u32) -> u64 { let x = (a as u64) << 32 | (b as u64); return x ^ 5; }",
    "edited": "fn edited(r: Cell&, a: u32, b: u32) { r.x = (a as u64) << 32 | (b as u64); }",
}
ORDINARY = {
    "shorter": "fn shorter(a: u32, b: u32) -> u64 { return (a as u64) << 31 | (b as u64); }",
    "longer": "fn longer(a: u32, b: u32) -> u64 { return (a as u64) << 33 | (b as u64); }",
    "narrow": "fn narrow(a: u32, b: u16) -> u64 { return (a as u64) << 32 | (b as u64); }",
    "wide": "fn wide(a: u32, b: u64) -> u64 { return (a as u64) << 32 | b; }",
    "wrapping": "fn wrapping(a: i64, b: u32) -> u64 { return (a as! u64) << 32 | (b as u64); }",
    "exclusive": "fn exclusive(a: u32, b: u32) -> u64 { return (a as u64) << 32 ^ (b as u64); }",
}


def check(compiler):
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "packed.goose"
        path.write_text("struct Cell { x: u64 = 0, n: i64 = 0 }\n" + "\n".join([*JOINED.values(), *ORDINARY.values()]) + "\n")
        ir = subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", path])
        tables = json.loads(ir)
        command = extractor.command(len(ir))
        subprocess.run(["make", "-s", command[0].relative_to(ROOT), f"GOOSEW={compiler}"], cwd=ROOT, check=True)
        for name in (*JOINED, *ORDINARY):
            root, = [n["id"] for n in tables["nodes"] if n["kind"] == 3 and tables["tokens"][n["token"]]["text"] == name
                     and tables["sources"][tables["tokens"][n["token"]]["source"]] == str(path)]
            try:
                captured = "\n".join(capture.capture_root(tables, root).definitions)
            except ValueError:
                captured = None
            model = subprocess.run([*command, name, str(root)], input=ir, capture_output=True)
            read = model.stdout.decode() if model.returncode == 0 else None
            assert (captured is None) == (read is None), (name, model.stderr.decode())
            assert captured is not None or name not in JOINED, name
            for text in (captured or "", read or ""):
                assert ("S.Join{32n, False{}}" in text) == (name in JOINED), (name, text)
        for name in ("pack", "signed", "edited"):
            subprocess.run([ROOT / "gooxedo", "verify", path, name, "--library", "--auto", "--wasm", "-O2"],
                           check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    print("Read", len(JOINED), "packed words and", len(ORDINARY), "other shifts the same way in both readers")


if __name__ == "__main__":
    check(shutil.which(os.environ.get("GOOSEW", "goosew")))
