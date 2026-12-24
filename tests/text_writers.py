"""Compare the writers that append several texts and numbers with their Wasm.

Every changed instruction gives other output in Node, and the proof must
fail at the named lemma.
"""
from concurrent.futures import ThreadPoolExecutor
import copy
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import buffer_writers
from changes import reject_wasm
from trusted import kernel, layout
from trusted.contracts import read_contracts
from trusted.obligations import conditional_run

# Label, original bytes and changed bytes.
CHANGES = {
    "driver_link_flags": [
        ("target test", "200141ff0171", "200241ff0171"),
        ("first address", "42a5e18180c000", "42a6e18180c000"),
        ("second length", "42a9e18180e001", "42a9e18180d001"),
        ("stored end", "20072009360200", "20072008360200"),
    ],
    "driver_opt_flag": [
        ("zero test", "2001420052", "2001420352"),
        ("one test", "2001420152", "2001420252"),
        ("first address", "42cfe18180c000", "42d0e18180c000"),
        ("third length", "42d7e18180c000", "42d7e18180d000"),
    ],
    "diag_append_did_you_mean": [
        ("first address", "42a1ea82808002", "42a2ea82808002"),
        ("name length", "20012208422088a7", "20012208422188a7"),
        ("last length", "42b1ea828020", "42b1ea828010"),
    ],
    "cc_emit_indirect_wrap": [
        ("first address", "428ec485808001", "428fc485808001"),
        ("parameters", "2003210c", "2004210c"),
        ("space", "42c5a8838010", "42c6a8838010"),
    ],
    "cc_relative_origin": [
        ("pool column", "41e8006a", "41f0006a"),
        ("row stride", "41b4016c", "41b5016c"),
        ("sign test", "200a420053", "200a420153"),
        ("name address", "42bbd98580e001", "42bcd98580e001"),
        ("closing length", "42d687848020", "42d687848010"),
        ("zero address", "42e9d8818010", "42ead8818010"),
    ],
    "cc_alias_symbol": [
        ("directive address", "428ec485808001", "428fc485808001"),
        ("symbol table", "200041f60210fd1741306a", "200041f60210fd1741286a"),
        ("type column", "10fd1741086a410810fd17", "10fd1741106a410810fd17"),
        ("row stride", "41f0006c", "41f1006c"),
        ("type name", "429ac4858030", "429bc4858030"),
        ("cast length", "4296c48580c000", "4296c48580d000"),
        ("closing length", "42a9c4858030", "42a9c4858020"),
    ],
}
# The lemma that runs the code. Two bodies are small enough to run at once.
GOALS = {"driver_link_flags": "execution", "driver_opt_flag": "Target.execution"}
CASES = tuple(CHANGES)


def audited(folder, record):
    """The audits derive the runner, the premise and the views themselves."""
    source = json.loads((folder / "capture.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()
    module = (folder / "Module.wasm").read_bytes()
    conditions = folder / "contracts.json"
    contracts = read_contracts(conditions, source) if conditions.is_file() else None
    beside = "position" in source["functions"][0]["writer"]

    def audit(change=lambda data, receipt: None, book=proof, given=contracts):
        data, receipt = copy.deepcopy(source), copy.deepcopy(record)
        change(data, receipt)
        signature, target = receipt["signature"], receipt["wasm"]
        if beside:
            kernel.audit_output(data, data["functions"][0])
        kernel.audit_inputs(book, signature, data, record["function"], target)
        layout.audit_layout(module, target, data["functions"])
        return kernel.exact_checks(book, signature, target, given, None)

    def writers(data, receipt):
        return data["functions"][0]["writer"], receipt["signature"]["writer"]

    def both(**keys):
        return lambda d, r: [w.update(keys) for w in writers(d, r)]

    statements = audit()
    trials = {
        "a missing view": {"change": lambda d, r: r["wasm"]["static_views"].pop()},
        "another static byte": {"change": lambda d, r: r["wasm"]["static_views"][0]["bytes"].__setitem__(0, 36)},
        "a growing buffer": {"change": lambda d, r: d["functions"][0]["writer"].update(growth=1)},
        "less room": {"change": lambda d, r: r["wasm"].update(spare_bytes=r["wasm"]["spare_bytes"] - 1)},
    }
    if beside:
        trials["an ordinary writer"] = {"change": lambda d, r: [w.pop("deferred") for w in writers(d, r)]}
        trials["an ordinary source"] = {"change": lambda d, r: d["functions"][0]["writer"].pop("deferred")}
        trials["the record as the buffer"] = {"change": both(position=0)}
        trials["frames beside calls"] = {"change": both(frames=True)}
        # The statement about the compiled run has the condition as a premise,
        # but only beside a record and with an archived condition.
        writer = record["signature"]["writer"]
        first = {key: value for key, value in writer.items() if key != "position"}
        assert conditional_run(writer, contracts)
        assert not conditional_run(first, contracts) and not conditional_run(writer, None)
        premise = "{(Goose_3a_eval Requires_3a_entry "
        for name in ("execution", "compiled"):
            line = f"\nTarget_3a_{name} : {statements[name]} ="
            assert proof.count(line) == 1 and line.count(premise) == 1, name
            start = line.rindex("\u2200", 0, line.index(premise))
            shorter = line[:start] + line[line.index(" -> ", line.index(premise)) + 4:]
            trials[f"{name} without its premise"] = {"book": proof.replace(line, shorter)}
    else:
        trials["a deferred call"] = {"change": both(deferred=True)}
    for label, trial in trials.items():
        try:
            audit(**trial)
        except ValueError:
            continue
        raise AssertionError(f"accepted {label}")
    print(f"Rejected {len(trials)} changes to the evidence and the statements")


def check(folder):
    folder = Path(folder)
    record = json.loads((folder / "receipt.json").read_bytes())
    name, target = record["function"], record["wasm"]
    data = (folder / "Module.wasm").read_bytes()
    index, start = target["function_index"], target["instruction_offset"]
    body = data[start:target["end_offset"]]
    changes = []
    for label, old, new in CHANGES[name]:
        assert body.count(bytes.fromhex(old)) == 1, label
        changes.append((label, body.index(bytes.fromhex(old)), new))
    subprocess.run(["node", HERE / "text_writers.mjs", name, str(index), str(start), json.dumps(changes)],
                   input=data, check=True)
    (buffer_writers.audited if name == "cc_emit_indirect_wrap" else audited)(folder, record)
    jobs = int(os.environ.get("GOOXEDO_JOBS", "1"))
    goal = GOALS.get(name, "BACKEND.ran")
    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(lambda i: reject_wasm(folder, record, CHANGES[name][i::jobs], goal=goal, isolated=goal == "BACKEND.ran"),
                      range(min(jobs, len(changes)))))


if __name__ == "__main__":
    for path in sys.argv[1:]:
        check(path)
