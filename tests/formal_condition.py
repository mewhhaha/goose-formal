"""Replay the decoder condition separately from the source and Wasm checks."""
import copy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from formal_symbol import reject
from trusted import contracts, kernel, reference


def changed(rules, index, value):
    edit = copy.deepcopy(rules)
    prefix = edit[0]["requires"][3][2]
    assert prefix[0] == "counted-prefix"
    prefix[index] = value
    return json.dumps(edit).encode()


def malformed(rules, source):
    for index, value, reason in (
        (1, "p", "counted-prefix expects an observed table"),
        (2, "p", "counted-prefix expects an i64 index parameter"),
        (3, "missing", "expected an observed signed column 'missing'"),
        (4, 6, "expected a link column name"),
        (5, True, "counted-prefix expects a signed i64 count"),
        (5, ["cell", ["field", "p", "nodes"], "fn_node", "first"], "counted-prefix expects a signed i64 count"),
    ):
        reject("contract: " + reason, contracts.parse_contracts, changed(rules, index, value), source)
    for column in ("first", "next"):
        other = copy.deepcopy(source)
        table, = other["functions"][0]["projected"]["observed"]
        field, = [c for c in table["table"]["columns"] if c["name"] == column]
        field["type"] = 5
        reject("contract: counted-prefix expects signed i32 links", contracts.parse_contracts,
               json.dumps(rules).encode(), other)


def mutations(dest, rules, source, book):
    original = contracts.parse_contracts(json.dumps(rules).encode(), source)
    bindings = (kernel.contract_nat, kernel.constructor)
    original.audit(book, *bindings)
    before = contracts.render(original.entry, bindings)
    assert book.count(before) == 1
    # Keep the complete proof fixed except for the independently rendered
    # condition. A changed precondition must fail the exact quote lemma.
    for index, value in ((2, "sbase"), (3, "next"), (4, "first"), (5, "e")):
        alternate = contracts.parse_contracts(changed(rules, index, value), source)
        reject("contract: unexpected entry definition in BendTT", alternate.audit, book, *bindings)
        edited = book.replace(before, contracts.render(alternate.entry, bindings))
        alternate.audit(edited, *bindings)
        path = dest / "Changed.bendtt"
        path.write_text(edited)
        verdict = subprocess.run([kernel.kernel_path(), path], capture_output=True, text=True)
        assert verdict.returncode == 1 and verdict.stdout.startswith(
            "SOME PROOFS FAIL\nIn FormalGuard_3a_captured:\nexpected: ") and "\nobserved: " in verdict.stdout, (
                index, verdict.stdout[:250], verdict.stderr[:250])


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["function"] == "life_watch_decode_lsym" and receipt["wasm"]["function_index"] == 1558
    assert "decode" in receipt["claims"]
    assert {"translation", "total", "satisfiable", "execution", "compiled", "certified"} <= receipt["checks"].keys()
    source = json.loads((folder / "capture.json").read_bytes())
    rules = json.loads((folder / "contracts.json").read_bytes())
    malformed(rules, source)
    book = (folder / "Proof.bendtt").read_text()
    assert {"FormalGuard_3a_captured", "FormalPrefix_3a_valid", "FormalAdmit_3a_accepted",
            "FormalComplete_3a_accepts"} <= reference.declarations(book).keys()
    with tempfile.TemporaryDirectory() as work:
        dest = Path(work)
        for file in folder.glob("*.bend"):
            shutil.copy(file, dest)
        shutil.copy(ROOT / "src/Edges.bend", dest)
        for name in ("FormalCases", "FormalLocal", "FormalRepeat", "FormalContract"):
            shutil.copy(ROOT / "tests" / (name + ".bend"), dest)
        subprocess.run(["bend", "FormalContract.bend", "-o", "Proof.bendtt"], cwd=dest, check=True)
        kernel.kernel_check(dest)
        contracts.read_contracts(folder / "contracts.json", source).audit(
            (dest / "Proof.bendtt").read_text(), kernel.contract_nat, kernel.constructor)
        kernel.kernel_check(folder)
        mutations(dest, rules, source, book)
    print("Decoder contract checked direct, local, zero, repeated and several links, invalid rows and excess count")
    print("Rejected eight malformed conditions. Audit and BendTT each rejected four changed bindings.")
    subprocess.run(["node", ROOT / "tests/formal_symbol.mjs", folder / "Module.wasm", "1558"], check=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
