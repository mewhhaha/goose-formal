"""Reject changed tests, values and orders in two updates under one condition."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture

PROOFS = ROOT / "examples/emission/conditional-pair"
UPDATES = "flag = false; mask = 6; shift = mask + 1;"

WRONG_BYTES = {
    "changed value": "flag = false; mask = 5; shift = mask + 1;",
    "partial": "flag = false; mask = 6;",
    "reordered": "flag = false; shift = mask + 1; mask = 6;",
    "swapped targets": "flag = false; shift = 6; mask = shift + 1;",
    "second test": "mask = 6; shift = mask + 1;",
}
WRONG_SHAPE = {
    "write between": "flag = false; out.push(1); mask = 6;",
    "write after": "flag = false; mask = 6; out.push(1);",
    "nested choice": "flag = false; if wide { mask = 6; }",
    "new local": "let next = 6; mask = next;",
}


def check(work):
    source = (PROOFS / "pair.goose").read_text()
    assert source.count(UPDATES) == 1

    def verify(path):
        return subprocess.run([ROOT / "gooxedo", "verify", path, "pair", PROOFS], cwd=ROOT,
                              capture_output=True, text=True)

    def variant(item):
        name, updates = item
        path = work / (name.replace(" ", "-") + ".goose")
        path.write_text(source.replace(UPDATES, updates))
        result = verify(path)
        if name in WRONG_BYTES:
            assert result.returncode and "L.emit" in result.stderr, (name, result.stderr[-600:])
            return
        assert result.returncode and "extract failed" in result.stderr, (name, result.stderr[-600:])
        # The capture rejects the program without help from the extractor.
        ir = json.loads(subprocess.run([os.environ.get("GOOSEW", "goosew"), "--check", "--dump-ir", path],
                                       capture_output=True, check=True).stdout)
        try:
            capture.capture(ir, "pair")
        except ValueError as error:
            assert str(error).startswith("IR capture: "), (name, error)
        else:
            raise AssertionError(f"captured {name}")

    result = verify(PROOFS / "pair.goose")
    assert not result.returncode, result.stderr[-600:]
    with ThreadPoolExecutor(int(os.environ.get("GOOXEDO_JOBS", "4"))) as pool:
        list(pool.map(variant, [*WRONG_BYTES.items(), *WRONG_SHAPE.items()]))
    print(f"Two conditional updates rejected {len(WRONG_BYTES)} wrong values and {len(WRONG_SHAPE)} other shapes")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
