"""Compare the hosted cast patterns with direct probes and exact dyadic oracles."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import rounding
from trusted.kernel import digest
from trusted.layout import layout

compiler = os.environ.get("GOOSEW", ROOT.parent / "goose-to-wasm/build/bin/goosew")
source = Path(__file__).with_suffix(".goose").resolve()
reference = json.loads(Path(sys.argv[1]).read_bytes())


def reject(fn, reason):
    try:
        fn()
    except ValueError as exc:
        if reason not in str(exc):
            raise
    else:
        raise AssertionError(reason)


with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    wasm = folder / "rounding.wasm"
    for level in ("-O0", "-O2"):
        result = subprocess.check_output([ROOT/"gooxedo", "frontend", "--source", source,
                                          "--prove-rounding", "--json", level], text=True)
        path = Path(json.loads(result)["rounding"])
        report = json.loads(path.read_bytes())
        assert sorted(report["patterns"]) == sorted(reference["patterns"])
        assert sorted(b["pattern"] for b in report["bodies"].values()) == list(range(len(report["patterns"])))
        for debug in (False, True):
            flags = ["--debug"] if debug else []
            subprocess.run([compiler, "--library", level, *flags, source, "-o", wasm], check=True)
            subprocess.run(["node", source.with_suffix(".mjs"), wasm], check=True)
            if debug:
                continue
            binary = bytearray(wasm.read_bytes())
            assert digest(binary) == report["wasm_sha256"]
            body = next(b["info"] for b in report["bodies"].values() if b["name"] == "unsigned_single")
            index = body["function_index"]
            [(pos, op)] = rounding.instructions(layout(binary), index)
            assert op == 0xb5
            binary[pos] = 0xb4  # signed instead of unsigned, same Wasm type
            subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                           input=binary, check=True)
            changed = layout(binary)
            reject(lambda: rounding.machine(changed, index, 9, 10), "wrong floating conversion")
            reject(lambda: rounding.align([op], rounding.instructions(changed, index)), "missing conversion")
    reject(lambda: rounding.align([0xb6, 0xbb], [(1, 0xb6), (2, 0xb6), (3, 0xbb)]), "ambiguous")

    for name in rounding.LIBRARIES:
        (folder/name).write_bytes((ROOT/"src"/name).read_bytes())
    original = (folder/"Rounding.bend").read_text()
    for before, after in [("Bool.or(sticky(tail),odd))", "Bool.or(sticky(tail),True{}))"),
                          ("Bool.and(high,", "Bool.or(high,")]:
        assert original.count(before) == 1
        (folder/"Rounding.bend").write_text(original.replace(before, after))
        result = subprocess.run(["bend", "Rounding.bend", "--verdict"], cwd=folder, capture_output=True, text=True)
        if not result.returncode or "Location: round" not in result.stdout + result.stderr:
            raise AssertionError(result)
print("Rejected signedness changes, ambiguous opcode matches and incorrect rounding decisions.")
