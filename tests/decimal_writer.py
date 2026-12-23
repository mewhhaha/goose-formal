"""Reject changed arithmetic, positions, copies and branches in the decimal writers."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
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

# The signed writer repeats that loop behind range checks. Every changed
# branch still gives a well-typed program.
SIGNED_BYTES = {
    "loop digit": ("rest % 10", "rest % 8"),
    "one digit bound": ("value < 10 {", "value < 11 {"),
    "one digit sign": ("value >= 0 &&", "value >= -1 &&"),
    "two digit bound": ("value < 100 {", "value < 101 {"),
    "first of two": ("value / 10", "value / 8"),
    "second of two": ("value % 10", "value % 8"),
    "two digit order": ("""out.push(('0' + value / 10) as u8);
        out.push(('0' + value % 10) as u8);""", """out.push(('0' + value % 10) as u8);
        out.push(('0' + value / 10) as u8);"""),
    "missing digit": ("        out.push(('0' + value / 10) as u8);\n", ""),
    "dropped sign": ("out.format(value);", "out.push(45);"),
    "negative digits": ("if value >= 100 {", "if value >= 100 || value < 0 {"),
}

SIGNED_SHAPE = {
    "missing return": ("""out.append(digits[start..]);
        return;""", "out.append(digits[start..]);"),
    "effect after the scratch": ("""out.append(digits[start..]);
        return;""", "out.append(digits[start..]); out.push(48);\n        return;"),
    "format another width": ("out.format(value);", "let word = value as! u64; out.format(word);"),
    "format an expression": ("out.format(value);", "out.format(value + 1);"),
    "nonzero initializer": ("[0; 20]", "[1; 20]"),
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
        function, name, change, bytes_differ = item
        path = work / f"{function}-{name.replace(' ', '-')}.goose"
        start = source.index(f"fn {function}(")
        end = source.index("\n}\n", start)
        path.write_text(source[:start] + edited(source[start:end], change) + source[end:])
        if bytes_differ:
            result = run("verify", path, function, PROOFS / function)
            assert result.returncode and "L.emit" in result.stderr, (name, result.stderr[-900:])
        else:
            result = run("model", path, function)
            assert result.returncode and re.search(r"extract\S* failed", result.stderr), (name, result.stderr[-900:])
            # The capture rejects the program without help from the extractor.
            goosew = os.environ.get("GOOSEW", "goosew")
            ir = json.loads(subprocess.run([goosew, "--check", "--dump-ir", path],
                                           capture_output=True, check=True).stdout)
            try:
                capture.capture(ir, function)
            except ValueError as error:
                assert str(error).startswith("IR capture: "), (name, error)
            else:
                raise AssertionError(f"captured {name}")

    def accepted(function):
        result = run("verify", PROOFS / "decimal.goose", function, PROOFS / function)
        assert not result.returncode, result.stderr[-900:]
        return Path(result.stdout.strip().splitlines()[-1]).parent

    groups = [("unsigned", WRONG_BYTES, True), ("unsigned", WRONG_SHAPE, False),
              ("signed", SIGNED_BYTES, True), ("signed", SIGNED_SHAPE, False)]
    cases = [(function, *item, differs) for function, items, differs in groups for item in items.items()]
    with ThreadPoolExecutor(int(os.environ.get("GOOXEDO_JOBS", "4"))) as pool:
        folder, _ = pool.map(accepted, ["unsigned", "signed"])
        list(pool.map(variant, cases))

    # The model and the independent capture must agree on the loop budget.
    target = work / "budget"
    shutil.copytree(folder, target)
    quoted = target / "Capture.bend"
    quoted.write_text(edited(quoted.read_text(), ("G.Loop{21n", "G.Loop{20n")))
    result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=target, capture_output=True, text=True)
    assert result.returncode and "Location: translation" in result.stdout + result.stderr
    print(f"The decimal writers rejected {len(WRONG_BYTES) + len(SIGNED_BYTES)} wrong bodies, "
          f"{len(WRONG_SHAPE) + len(SIGNED_SHAPE)} other shapes and a shorter captured budget")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
