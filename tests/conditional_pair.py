"""Check two updates under one condition, and the literals that such locals start from."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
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

# Only an integer encoder reads a literal in bits. Any other reader needs
# the word itself.
PLAIN = {
    "compared": "var a = 127; if a == 5 { a = 1; } out.push(a as u8);",
    "narrowed": "var a = 255; out.push(a as u8);",
    "shifted": "var a = 128; a = a >> 3; out.push(a as u8);",
    "unsigned": "var a: u64 = 255; out.push(a as u8);",
    "passed on": "var a = 255; put(out, a);",
}


def literals(work):
    for name, body in PLAIN.items():
        path = work / (name.replace(" ", "-") + ".goose")
        path.write_text(f"""fn put(out: u8[>..]&, x: i64) {{ out.push(x as u8); }}
fn start(out: u8[>..]&) {{ {body} }}
fn main() {{ var out: u8[>..] = []; start(out); put(out, 1); print(out.len); }}
""")
        value = "128n" if name == "shifted" else "127n" if name == "compared" else "255n"
        model = subprocess.run([ROOT / "gooxedo", "model", path, "start"], cwd=ROOT,
                               capture_output=True, text=True, check=True).stdout
        assert f"S.bind(S.word({value})" in model, (name, model)
        ir = json.loads(subprocess.run([os.environ.get("GOOSEW", "goosew"), "--check", "--dump-ir", path],
                                       capture_output=True, check=True).stdout)
        tree = capture.capture(ir, "start").modules()["Capture.bend"]
        assert f"G.Integer{{{value}}}" in tree and "G.Boundary" not in tree and "G.Power" not in tree, (name, tree)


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
        assert result.returncode and re.search(r"extract\S* failed", result.stderr), (name, result.stderr[-600:])
        # The capture rejects the program without help from the extractor.
        ir = json.loads(subprocess.run([os.environ.get("GOOSEW", "goosew"), "--check", "--dump-ir", path],
                                       capture_output=True, check=True).stdout)
        try:
            capture.capture(ir, "pair")
        except ValueError as error:
            assert str(error).startswith("IR capture: "), (name, error)
        else:
            raise AssertionError(f"captured {name}")

    literals(work)
    result = verify(PROOFS / "pair.goose")
    assert not result.returncode, result.stderr[-600:]
    with ThreadPoolExecutor(int(os.environ.get("GOOXEDO_JOBS", "4"))) as pool:
        list(pool.map(variant, [*WRONG_BYTES.items(), *WRONG_SHAPE.items()]))
    print(f"Two conditional updates rejected {len(WRONG_BYTES)} wrong values and {len(WRONG_SHAPE)} other shapes, "
          f"and {len(PLAIN)} plain literals kept their words")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
