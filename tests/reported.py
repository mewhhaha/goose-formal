"""Check the proofs that say nothing about inputs with an error report (`stops`)."""
import copy
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from changes import checked_rows, reject_ir, reject_wasm, shaped_model
from trusted import capture, kernel

CLI = ROOT / "gooxedo"
SOURCE = ROOT / "examples/reported/cursor.goose"
FLAGS = ("--auto", "--wasm", "-O2")
# Changes to the part of `expect` that runs without a report.
WASM = [
    ("report when the kind is right", "290308200252450d00", "290308200251450d00"),
    ("skip a token", "2106200442017c2105", "2106200442027c2105"),
    ("store the place as the kind", "20062005370300200421", "20062005370308200421"),
    ("answer with the next place", "200421030c00", "200521030c00"),
]


def refuse(reason, *command):
    run = subprocess.run([str(c) for c in command], capture_output=True, text=True)
    if not run.returncode or reason not in run.stderr:
        raise AssertionError(f"expected {reason!r}: {run.stdout[-300:]}{run.stderr[-600:]}")


def reject(label, action):
    try:
        action()
    except ValueError:
        return
    raise AssertionError(f"accepted {label}")


def readers(compiler):
    """Only a function that always ends in the report stands for one."""
    ir = json.loads(subprocess.check_output([compiler, "--library", "--check", "--dump-ir", SOURCE]))
    tokens = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {tokens[n["token"]]: n for n in ir["nodes"] if n["kind"] == 3}

    def read(name, ir=ir):
        evidence = capture.capture_root(ir, roots[name]["id"]).evidence
        return [f["function"] for f in evidence["functions"]], evidence.get("stops")

    assert read("expect") == (["expect"], ["fail"])
    # `complain` may return first, so its caller follows it to the report.
    assert read("close") == (["close", "complain"], ["diagnose"])
    nodes = {n["id"]: i for i, n in enumerate(ir["nodes"])}
    first = ir["nodes"][nodes[roots["fail"]["right"]]]["first"]
    value = ir["nodes"][nodes[first]]["right"]
    for kind in capture.LEAVES_EARLY:
        changed = copy.deepcopy(ir)
        changed["nodes"][nodes[value]]["kind"] = kind
        reject(f"kind {kind} before a report", lambda: read("expect", changed))
        rows = json.dumps(changed).encode()
        assert shaped_model(rows, "expect", roots["expect"]["id"]).returncode, f"the second reader accepts kind {kind} before a report"
    # An argument of the report may not leave the function either, or call something that does.
    report = next(n for n in ir["nodes"] if n["kind"] == 20 and n["symbol"] == roots["fail"]["symbol"])
    for kind in (20, 34, 35, *capture.LEAVES_EARLY):
        changed = copy.deepcopy(ir)
        changed["nodes"][nodes[report["first"]]]["kind"] = kind
        reject(f"kind {kind} in a report", lambda: read("expect", changed))
        rows = json.dumps(changed).encode()
        assert shaped_model(rows, "expect", roots["expect"]["id"]).returncode, f"the second reader accepts kind {kind} in a report"
    reject("a function that only reports", lambda: read("fail"))
    print("Followed a function that may return before its report, and refused", len(capture.LEAVES_EARLY), "early ends")


def requests():
    """The request has to name the report, and only a partial proof can end there."""
    verify = (CLI, "verify", "--library", SOURCE, "expect", *FLAGS)
    refuse("is proved only up to its call of fail", *verify, "--partial")
    refuse("is proved only up to its call of fail", *verify, "--partial", "--assumes", "diagnose")
    refuse("only a partial proof can end there", *verify, "--assumes", "fail")
    print("Rejected requests that hide the report")


def forged(folder, receipt, work):
    """No receipt, capture or audit can drop the mark."""
    evidence = json.loads((folder / "capture.json").read_bytes())
    text = (folder / "Capture.bend").read_text()
    kernel.audit_stops(evidence, text, True)
    for label, stops in {"no report": [], "another function": ["diagnose"], "the function itself": ["expect"], "a repeated report": ["fail", "fail"],
                         "a name alone": "fail"}.items():
        reject(label, lambda: kernel.audit_stops({**evidence, "stops": stops}, text, True))
    reject("a full proof", lambda: kernel.audit_stops(evidence, text, False))
    reject("a report that ends nothing", lambda: kernel.audit_stops(evidence, text.replace("G.Abort{}", "G.Skip{}"), True))
    for label, (reason, change) in {
        "without the mark": ("unproved call", lambda r, c: r.pop("assumes")),
        "with another report": ("unproved call", lambda r, c: r.update(assumes=["diagnose_at"])),
        "without the mark in the capture": ("capture.json differs from checked rows", lambda r, c: c.pop("stops")),
        "without any mark": ("capture.json differs from checked rows", lambda r, c: (r.pop("assumes"), c.pop("stops"))),
    }.items():
        case = work / label.replace(" ", "_")
        shutil.copytree(folder, case)
        altered, captured = copy.deepcopy(receipt), copy.deepcopy(evidence)
        change(altered, captured)
        if captured != evidence:
            (case / "capture.json").write_text(json.dumps(captured))
            altered["artifacts_sha256"]["capture.json"] = hashlib.sha256((case / "capture.json").read_bytes()).hexdigest()
        (case / "receipt.json").write_text(json.dumps(altered))
        refuse(reason, CLI, "replay", case / "receipt.json", "--kernel-only")
    print("Rejected", 7 + 4, "forged marks of a report")


def check(work, compiler):
    readers(compiler)
    requests()
    output = subprocess.check_output([CLI, "verify", "--library", SOURCE, "expect", *FLAGS, "--partial", "--assumes", "fail"], text=True)
    assert "Incomplete, says nothing about inputs that reach a call of fail\n" in output, output[-600:]
    path = Path(next(line for line in output.splitlines() if line.endswith("/receipt.json")))
    receipt = json.loads(path.read_bytes())
    assert receipt["assumes"] == ["fail"] and any("reach a call of fail, which has no proof" in a for a in receipt["assumptions"])
    subprocess.run([CLI, "replay", path, "--require-current"], check=True)
    forged(path.parent, receipt, work)
    ir, root, _ = checked_rows(path.parent)
    # Without its call neither `expect` nor `fail` ends in the report.
    calls = [n for n in ir["nodes"].values() if n["kind"] == 20 and ir["symbols"][n["symbol"]]["node"] != root]
    assert len(calls) == 2
    reject_ir(ir, root, [(call, "symbol", -1) for call in calls])
    reject_wasm(path.parent, receipt, WASM, "ran")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as folder:
        check(Path(folder), os.environ["GOOSEW"])
