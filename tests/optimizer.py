"""Check the observed prefixes, then try changing order and losing a failure."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from trusted import optimizer
from trusted.kernel import digest, kernel_check

path = Path(sys.argv[1])
report = json.loads(path.read_bytes())
proof = path.parent / "Proof.bendtt"
assert digest(proof.read_bytes()) == report["proof_sha256"]
arities = set()
for run in report["runs"]:
    inline = run["inline"]
    counts = {int(n): v for n, v in inline["arities"].items()}
    assert sum(counts.values()) == inline["calls"]
    assert sum(n * v for n, v in counts.items()) == inline["arguments"]
    assert sum(max(n-1, 0) * v for n, v in counts.items()) == inline["detached"]
    arities.update(counts)
    copies = run["copies"]
    assert copies.get("original", 0) == inline["calls"]
    if copies:
        assert copies["parameters"] + copies["locals"] == run["new_symbols"]
        assert copies["allocations"] == (copies["original"] + copies["nested"] + copies["parameters"]
                                          + copies["body_nodes"] + copies["detached_provenance"])
        assert 0 < copies["unchanged_spans"] <= copies["original"] + copies["nested"]
        assert copies["returns"] > 0 and copies["branches"] > 0
optimizer.audit(arities, proof)
kernel_check(path.parent)

assert 2 in arities
with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    code = (path.parent / "Arguments.bend").read_text()
    order = optimizer.proofs([2])
    for name, old, new in [
        ("Verify", "[0n,1n],[0n,1n]", "[0n,1n],[1n,0n]"),
        ("Arguments", "case Aborted{state}: Stopped{state}\n    case Value{x,state}: more(",
         "case Aborted{state}: more(state,stack)\n    case Value{x,state}: more("),
    ]:
        for unit, text in [("Verify", order), ("Arguments", code)]:
            if name == unit:
                assert text.count(old) == 1
                text = text.replace(old, new)
            (folder / f"{unit}.bend").write_text(text)
        result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=folder, capture_output=True, text=True)
        expected = "prefix2" if name == "Verify" else "step"
        if not result.returncode or f"Location: {expected}" not in result.stdout + result.stderr:
            raise AssertionError(result)
print("Rechecked inline argument proofs and rejected swapped arguments and a discarded failure.")
