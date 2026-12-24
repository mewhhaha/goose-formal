"""Check proofs that leave open for which inputs the source has an answer (`--partial`)."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import kernel  # noqa: E402

SOURCE = """fn find_byte(s: const u8[:], wanted: i64) -> i64 {
    for c, i in s { if (c as i64) == wanted { return i; } }
    return 0;
}
fn main() { print(find_byte("abc", 98)); }
"""


def command(*args):
    result = subprocess.run([sys.executable, ROOT / "gooxedo", *args], capture_output=True, text=True)
    return result.returncode, result.stdout + result.stderr


def refused(label, reason, *args):
    code, out = command(*args)
    assert code and reason in out, f"{label}: expected a refusal with {reason!r}\n{out[-1500:]}"


def check(work):
    source = work / "find.goose"
    source.write_text(SOURCE)
    flags = ("verify", source, "find_byte", "--auto", "--general", "--wasm", "-O2")
    code, out = command(*flags, "--partial")
    assert code == 0, out[-3000:]
    folder = Path(next(line for line in out.splitlines() if line.endswith("/receipt.json"))).parent
    record = json.loads((folder / "receipt.json").read_bytes())
    assert record["partial"] is True and "contracts" not in record

    # The archived theorem is the weaker one. No receipt can present it as the usual one.
    def audit(name="find_byte", **options):
        return kernel.audit(folder, record["wasm"], record["signature"], name, record.get("contracts"), **options)

    audit(partial=True)
    for label, options in {"as a proof for all inputs": {}, "beside a stated result": dict(partial=True, post=["==", "result", 1])}.items():
        try:
            audit(**options)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted a partial proof {label}")

    for label, reason, change in (
        ("no mark", "unexpected Safety_3a_total statement", lambda r: r.pop("partial")),
        ("a false mark", "invalid mark of a partial proof", lambda r: r.update(partial=False)),
        ("a condition", "invalid mark of a partial proof", lambda r: r.update(contracts={"requires": True})),
    ):
        changed = work / label.replace(" ", "_")
        shutil.copytree(folder, changed)
        altered = json.loads(json.dumps(record))
        change(altered)
        (changed / "receipt.json").write_text(json.dumps(altered))
        refused(f"a receipt with {label}", reason, "replay", changed / "receipt.json")

    code, out = command("replay", folder / "receipt.json")
    assert code == 0, out[-3000:]
    conditions = work / "conditions.json"
    conditions.write_text("[]")
    refused("a condition", "--partial takes --auto", *flags, "--partial", "--contracts", conditions)
    print("Checked a proof without the total statement, and rejected its receipt as a full proof")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as folder:
        check(Path(folder))
