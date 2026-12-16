"""Cross-check literal receipts with modified checked rows and Wasm bodies."""
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from trusted import literals, syntax
from trusted.kernel import digest
from trusted.layout import layout


def reject(fn, reason):
    try:
        fn()
    except ValueError as exc:
        if reason not in str(exc):
            raise
    else:
        raise AssertionError(f"expected {reason}")


# Maximum u64 is represented by -1 in the IR. Test a changed copy,
# not just the first occurrence of this token.
text = b"0xffff_ffff_ffff_ffff"
source = syntax.Source(text)
tokens = [dict(id=i, kind=2 if word else 0, text=word, line=1, column=pos+1, source=0)
          for i, (pos, word) in enumerate(source.tokens)]
nodes = [dict(id=i, kind=12, token=0, type_id=9, integer=-1, flags=512) for i in range(2)]
a = SimpleNamespace(tokens=tokens, nodes=nodes, scope={0}, paths=["main.goose"], sources={0: source},
                    files={0: text}, types=[None]*9+[dict(id=9, count=64, flags=1, kind=3)], counts=Counter())
assert literals.inventory(a)["sites"][0][1:] == (str(2**64-1), [0,1])
nodes[1]["integer"] = -2
reject(lambda: literals.inventory(a), "wrong literal payload")
nodes[1].update(integer=-1, flags=0)
reject(lambda: literals.inventory(a), "high bit")
nodes.clear()
reject(lambda: literals.inventory(a), "missing integer")
reject(lambda: literals.decode("18446744073709551616"), "exceeds u64")

path = Path(sys.argv[1])
report = json.loads(path.read_bytes())
binary = Path(sys.argv[2]).read_bytes()
assert digest(binary) == report["wasm_sha256"]
body = report["body"]
start, end = body["instruction_offset"], body["end_offset"]
for old, new, key in [
    ("4212530d00", "4213530d00", "decimal"),  # permit a nineteenth digit
    ("80580d00", "80540d00", "general"),      # reject exact maximum
]:
    code = binary[start:end]
    assert code.count(bytes.fromhex(old)) == 1
    modified = binary[:start] + code.replace(bytes.fromhex(old), bytes.fromhex(new)) + binary[end:]
    subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                   input=modified, check=True)
    reject(lambda: literals.machine(layout(modified), body["function_index"], report["helper"]),
           f"literal instruction sequence {key}")

with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    for name in literals.LIBRARIES:
        (folder/name).write_bytes((path.parent/name).read_bytes())
    original = (folder/"Literal.bend").read_text()
    for before, after, name in [
        ("Nat.is_le(x,Nat.div(Nat.sub(maximum,d)", "Nat.is_lt(x,Nat.div(Nat.sub(maximum,d)", "threshold"),
        ("Nat.mod(product,1n+maximum),d)", "Nat.mod(product,1n+maximum),1n+d)", "wrapped"),
    ]:
        assert original.count(before) == 1
        (folder/"Literal.bend").write_text(original.replace(before, after))
        result = subprocess.run(["bend", "Literal.bend", "--verdict"], cwd=folder, capture_output=True, text=True)
        if not result.returncode or f"Location: {name}" not in result.stdout + result.stderr:
            raise AssertionError(result)
print("Rejected changed literal copies, missing payloads, wrong thresholds and incorrect digit arithmetic.")
