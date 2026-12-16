"""Check the observed prefixes, then try changing order and losing a failure."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from trusted import guards, optimizer
from trusted.kernel import digest, kernel_check


def guard_probes(source):
    local = Path(__file__).resolve().parents[2] / "goose-to-wasm/build/bin/goosew"
    compiler = os.environ.get("GOOSEW", local if local.is_file() else "goosew")
    ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", source]))
    accesses = [n for n in ir["nodes"] if n["kind"] == 22]
    slices = [n for n in ir["nodes"] if n["kind"] == 23]
    assert len(accesses) == 12 and len(slices) == 2
    # Request every second index and both slices, including unsafe
    # eliminations that the compiler itself has no reason to make.
    for n in accesses[1::2] + slices:
        n["flags"] |= guards.PROVEN
    report = guards.collect(ir)
    assert report["repeats"] == [(accesses[1]["id"], accesses[0]["id"])]
    assert report["whole"] == [slices[1]["id"]]
    store = next(n["id"] for n in ir["nodes"] if n["kind"] == 36 and n["left"] == accesses[-2]["id"])
    assert report["framed"] == [(accesses[-1]["id"], (accesses[-2]["id"], (store,)))]
    assert report["remaining"] == {22: 4, 23: 1}
    accesses[0]["flags"] |= guards.PROVEN
    assert not guards.collect(ir)["repeats"]


guard_probes(Path(__file__).resolve().with_name("guards.goose"))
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
    group = run["guards"]
    matched = group["whole"] + [i for i, _ in group["repeats"] + group["framed"]]
    assert len(set(matched)) == len(matched)
    assert len(matched) + sum(group["remaining"].values()) == group["total"]
    if run["level"] == 2:
        assert group["whole"] and group["repeats"] and group["framed"]
optimizer.audit(arities, proof, optimizer.store_counts(report["runs"]))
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
with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    code = (path.parent / "Guards.bend").read_text()
    for old, new, name in [
        ("then(guard(ok,s),t => through(~step,writes,t))", "through(~step,writes,s)", "reuse"),
        ("slice(0n,n,n,s)", "slice(0n,1n+n,n,s)", "whole"),
    ]:
        assert code.count(old) == 1
        (folder / "Guards.bend").write_text(code.replace(old, new))
        result = subprocess.run(["bend", "Guards.bend", "--verdict"], cwd=folder, capture_output=True, text=True)
        if not result.returncode or f"Location: {name}" not in result.stdout + result.stderr:
            raise AssertionError(result)
print("Rejected guard removal after reassignments, calls, branch joins and index changes, and invalid slice bounds.")
