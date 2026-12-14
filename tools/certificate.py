#!/usr/bin/env python3
"""Issue or check a pinned single-function certificate. Standard library only."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def artifacts(receipt, raw):
    record = json.loads(raw)
    require(record["format"] == 8 and record["verdict"] == "ALL PROOFS CHECK", "expected a format 8 proof")
    files = record["artifacts_sha256"]
    required = {"Proof.bendtt", "LAWS.bend", "Capture.bend", "Model.bend", "Goose.bend", "Semantics.bend",
                "CheckedRows.json", "capture.json", "Sources.json", "Safety.bend"}
    if "wasm" in record:
        required.update(("Module.wasm", "Wasm.bend", "Encode.bend", "Target.bend"))
    if "contracts" in record:
        required.update(("contracts.json", "Requires.bend", "Contracts.bend"))
    require(required <= files.keys(), "missing certificate input")
    retained = {}
    for name, expected in files.items():
        require(Path(name).name == name and name not in ("", ".", ".."), "invalid artifact name")
        data = (receipt.parent / name).read_bytes()
        require(sha(data) == expected, f"{name} digest mismatch")
        if name in ("Proof.bendtt", "Module.wasm", "LAWS.bend"):
            retained[name] = data
    return record, retained


def encoding(statement, name, data):
    # Decode the kernel's closed list, consuming unary naturals directly.
    prefix = "{(Encode_3a_bytes Target_3a_" + name + ") == "
    require(statement.startswith(prefix), "unexpected encoding statement")
    pos = len(prefix)

    def consume(token):
        nonlocal pos
        require(statement.startswith(token, pos), f"incorrect Wasm encoding for {name}")
        pos += len(token)

    for byte in data:
        consume("(.Con, (")
        consume("(.Succ, (" * byte)
        consume("(.Zero, ())")
        consume(", ()))" * byte)
        consume(", (")
    consume("(.Nil, ())")
    consume(", ())))" * len(data))
    consume(" : (List -.Q2 -Nat)}")
    require(pos == len(statement), "trailing encoding data")


def certificate(raw, record, files):
    # Parse complete declarations so an occurrence inside another
    # statement or a shadowed name cannot supply a required theorem.
    declarations = {}
    for block in files["Proof.bendtt"].decode().rstrip("\n").split("\n\n"):
        header, _, body = block.partition("\n")
        match = re.fullmatch(r"(?:opaque )?([a-zA-Z0-9_.]+) : (.+) =", header)
        require(match and body.startswith("  ") and "\n" not in body, "unexpected kernel declaration")
        require(match[1] not in declarations, "duplicate kernel declaration")
        declarations[match[1]] = (match[2], sha(block.encode()))

    laws = re.findall(r"^law ([A-Za-z][A-Za-z0-9_]*):", files["LAWS.bend"].decode(), re.M)
    require(laws and sorted(laws) == sorted(record["claims"]), "law name mismatch")
    goals = {"LAWS_3a_" + k.replace("_", "__"): v for k, v in record["claims"].items()}
    require(all(re.search(r"\bModel_3a_run\b", v) for v in goals.values()), "unrelated law")
    checks = record["checks"]
    for name in ("translation", "preservation", "certified"):
        goals[name] = checks[name]
    goals["Safety_3a_total"] = checks["total"]
    bindings = ["Model_3a_run", "Capture_3a_inputs", "Capture_3a_tree", "Goose_3a_eval"]
    if "contracts" in record:
        for field, term, goal in (("entry", "entry", "satisfiable"), ("calls", "rules", "calls")):
            if record["contracts"][field]:
                bindings.append("Requires_3a_" + term)
                goals["Safety_3a_" + goal] = checks[goal]
    if "wasm" in record:
        target = record["wasm"]
        bindings.extend(("Target_3a_inputs", "Target_3a_code", "Wasm_3a_run", "Encode_3a_bytes"))
        for name in ("execution", "compiled"):
            goals["Target_3a_" + name] = checks[name]
        for body in [target, *target.get("callees", [])]:
            start, end = body["instruction_offset"], body["end_offset"]
            require(0 <= start < end <= len(files["Module.wasm"]), "invalid code span")
            suffix = "" if body is target else str(body["function_index"])
            name = "callee" + suffix if suffix else "code"
            encoding(declarations["Target_3a_encoding" + suffix][0], name, files["Module.wasm"][start:end])
    for name, expected in goals.items():
        require(declarations[name][0] == expected, f"{name} statement mismatch")
    return {
        "format": "gooxedo-certificate-1", "function": record["function"],
        "receipt_sha256": sha(raw), "kernel_sha256": record["bendtt"]["sha256"],
        "book_sha256": sha(files["Proof.bendtt"]), "interpreters": checks["interpreters"],
        "bindings": {name: declarations[name][1] for name in bindings}, "statements": goals,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    issue = commands.add_parser("issue", help="rebuild with a trusted checkout and write a reviewable certificate")
    issue.add_argument("--gooxedo", type=Path, default=Path(__file__).resolve().parents[1] / "gooxedo")
    check = commands.add_parser("check", help="check the original pinned evidence offline with BendTT")
    check.add_argument("--expect", required=True, help="trusted SHA-256 of the certificate")
    check.add_argument("--kernel", required=True, type=Path, help="trusted local BendTT executable")
    for cmd in (issue, check):
        cmd.add_argument("receipt", type=Path)
        cmd.add_argument("certificate", type=Path)
    args = parser.parse_args()
    raw = args.receipt.read_bytes()
    if args.action == "issue":
        subprocess.run([args.gooxedo.resolve(), "replay", args.receipt, "--require-current"], check=True)
        require(raw == args.receipt.read_bytes(), "receipt changed during replay")
    else:
        approved = args.certificate.read_bytes()
        require(sha(approved) == args.expect, "unrecognized certificate digest")
        require(sha(raw) == json.loads(approved)["receipt_sha256"], "unrecognized receipt digest")
    record, files = artifacts(args.receipt, raw)
    view = certificate(raw, record, files)
    data = (json.dumps(view, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode()
    if args.action == "issue":
        with args.certificate.open("xb") as out:
            out.write(data)
        print("Certificate SHA-256", sha(data))
        return
    require(approved == data, "statement or interpretation differs from the certificate")
    require(sha(args.kernel.read_bytes()) == view["kernel_sha256"], "kernel binary mismatch")
    # Run the local kernel on exactly the bytes inspected above.
    with tempfile.TemporaryDirectory() as scratch:
        path = Path(scratch) / "Proof.bendtt"
        path.write_bytes(files["Proof.bendtt"])
        verdict = subprocess.check_output([args.kernel.resolve(), path], text=True,
                                          env=dict(os.environ, LEAN_STACK_SIZE_KB="4194304"))
        require(verdict.strip() == "ALL PROOFS CHECK", "no complete BendTT verdict")
    print("BendTT confirmed the pinned certificate for", record["function"], ", ".join(record["claims"]))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        sys.exit(f"certificate: {error}")
