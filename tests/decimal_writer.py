"""Reject changed arithmetic, positions and copies in the decimal scratch writer."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture

PROOFS = ROOT / "examples/emission/decimal"

# Each change keeps a well-typed program within the captured syntax. The
# law must fail, not the extraction.
WRONG_BYTES = {
    "remainder": ("rest % 10", "rest % 8"),
    "quotient": ("rest /= 10", "rest /= 8"),
    "leading digit": ("rest > 0", "rest > 9"),
    "digit offset": ("start--; digits[start] = ('0' + rest % 10)", "start--; digits[start] = ('1' + rest % 10)"),
    "store before decrement": ("start--; digits[start] = ('0' + rest % 10) as u8;",
                               "digits[start] = ('0' + rest % 10) as u8; start--;"),
    "capacity": ("u8[20] = [0; 20]", "u8[19] = [0; 19]"),
}

# These programs have a different copy, initializer or final effect.
WRONG_SHAPE = {
    "prefix copy": ("digits[start..]", "digits[..start]"),
    "suffix from the end": ("digits[start..]", "digits[^start..]"),
    "whole copy": ("digits[start..]", "digits[..]"),
    "nonzero initializer": ("[0; 20]", "[1; 20]"),
    "wrong length": ("start = digits.len", "start = 20"),
    "second append": ("out.append(digits[start..]);", "out.append(digits[start..]); out.push(48);"),
    "extra effect": ("rest /= 10;", "rest /= 10; out.push(48);"),
}


def edited(source, change):
    old, new = change
    assert source.count(old) == 1, old
    return source.replace(old, new)


def run(command, *args):
    return subprocess.run([ROOT / "gooxedo", command, *args], cwd=ROOT, env=os.environ,
                          capture_output=True, text=True)


def check(work):
    source = (PROOFS / "decimal.goose").read_text()

    def variant(item):
        name, change, bytes_differ = item
        path = work / (name.replace(" ", "-") + ".goose")
        path.write_text(edited(source, change))
        if bytes_differ:
            result = run("verify", path, "unsigned", PROOFS)
            assert result.returncode and "L.emit" in result.stderr, (name, result.stderr[-900:])
        else:
            result = run("model", path, "unsigned")
            assert result.returncode and "extract failed" in result.stderr, (name, result.stderr[-900:])
            # The capture rejects the program without help from the extractor.
            goosew = os.environ.get("GOOSEW", "goosew")
            ir = json.loads(subprocess.run([goosew, "--check", "--dump-ir", path], 
                                           capture_output=True, check=True).stdout)
            try:
                capture.capture(ir, "unsigned")
            except ValueError as error:
                assert str(error).startswith("IR capture: "), (name, error)
            else:
                raise AssertionError(f"captured {name}")

    result = run("verify", PROOFS / "decimal.goose", "unsigned", PROOFS)
    assert not result.returncode, result.stderr[-900:]
    folder = Path(result.stdout.strip().splitlines()[-1]).parent
    cases = [(*item, True) for item in WRONG_BYTES.items()] + [(*item, False) for item in WRONG_SHAPE.items()]
    with ThreadPoolExecutor(int(os.environ.get("GOOXEDO_JOBS", "4"))) as pool:
        list(pool.map(variant, cases))

    # The model and the independent capture must agree on the loop budget.
    target = work / "budget"
    shutil.copytree(folder, target)
    quoted = target / "Capture.bend"
    quoted.write_text(edited(quoted.read_text(), ("G.Loop{21n", "G.Loop{20n")))
    result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=target, capture_output=True, text=True)
    assert result.returncode and "Location: translation" in result.stdout + result.stderr
    print(f"The decimal writer rejected {len(WRONG_BYTES)} wrong digit loops, "
          f"{len(WRONG_SHAPE)} other scratch uses and a shorter captured budget")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
