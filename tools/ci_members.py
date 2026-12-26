"""Transfer checked Wasm members as a flat directory of SHA-256 blobs.

The caller binds the module index to this job and checks the assembled
inventory. A successful transfer alone gives no proof or replay credit.
"""

from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import stat

from trusted.contracts import unique_keys
from trusted.kernel import VERDICT, digest


WASM = "Module.wasm"
RECEIPT = "receipt.json"
# Mandatory outputs of gooxedo.hashes for current Wasm receipts.
REQUIRED = {WASM, "Proof.bendtt", "capture.json", "CheckedRows.json", "Sources.json",
            "Model.bend", "Capture.bend", "Verify.bend", "Safety.bend", "Target.bend",
            "LAWS.bend", "PROOF.bend", "Wasm.bend", "Encode.bend", "Semantics.bend",
            "Goose.bend", "Refine.bend", "Finite.bend", "Signed.bend", "Comparison.bend", "Bits.bend"}
CONTRACTS = {"contracts.json", "Contracts.bend", "Requires.bend"}


@contextmanager
def _directory(path, *, parent=None, create=False):
    # Open each component separately. O_NOFOLLOW on the last name alone
    # would still allow a link in a parent directory to redirect the copy.
    parts = Path(path).parts
    if ".." in parts or (create and not parts):
        raise ValueError("invalid transfer directory")
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    fd = os.open(".", flags, dir_fd=parent)
    try:
        for i, part in enumerate(parts):
            if create and i == len(parts) - 1:
                os.mkdir(part, mode=0o700, dir_fd=fd)
            child = os.open(part, flags, dir_fd=fd)
            os.close(fd)
            fd = child
        yield fd
    finally:
        os.close(fd)


def _read(folder, name, expected=None):
    fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=folder)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
            raise ValueError(f"expected a private regular file for {name}")
        data = stream.read()
    if expected is not None and digest(data) != expected:
        raise ValueError(f"digest mismatch for {name}")
    return data


def _write(folder, name, data):
    fd = os.open(name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600, dir_fd=folder)
    with os.fdopen(fd, "wb") as stream:
        stream.write(data)


def _sha(value):
    if not isinstance(value, str) or not re.fullmatch("[0-9a-f]{64}", value):
        raise ValueError("invalid SHA-256")
    return value


def _members(entries):
    if not isinstance(entries, list) or not entries:
        raise ValueError("expected a nonempty member list")
    members = {}
    receipts = set()
    for entry in entries:
        if not isinstance(entry, dict) or not isinstance(entry.get("function"), str):
            raise ValueError("invalid member entry")
        root = entry.get("root")
        sha = _sha(entry.get("receipt_sha256"))
        if type(root) is not int or not 0 <= root < 2**63:
            raise ValueError("invalid function root")
        name = f"function-{root}"
        if name in members or sha in receipts:
            raise ValueError("duplicate member")
        members[name] = entry
        receipts.add(sha)
    return members


def _artifacts(raw, entry, wasm_sha):
    record = json.loads(raw, object_pairs_hook=unique_keys)
    if (not isinstance(record, dict) or type(record.get("format")) is not int or record["format"] != 8
            or record.get("verdict") != VERDICT or not isinstance(record.get("wasm"), dict)
            or record.get("function") != entry["function"]):
        raise ValueError("expected matching current Wasm receipt")
    files = record.get("artifacts_sha256")
    if not isinstance(files, dict) or not REQUIRED <= files.keys() or files[WASM] != wasm_sha:
        raise ValueError("missing member artifacts or different Wasm")
    if "contracts" in record and not CONTRACTS <= files.keys():
        raise ValueError("missing contract artifacts")
    for name, sha in files.items():
        if (name not in REQUIRED and name not in CONTRACTS
                and not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{0,249}\.bend", name)):
            raise ValueError("invalid member artifact name")
        _sha(sha)
    return files


def _check_capture(data, entry):
    capture = json.loads(data, object_pairs_hook=unique_keys)
    if (not isinstance(capture, dict) or type(capture.get("root")) is not int
            or capture["root"] != entry["root"]):
        raise ValueError("mismatched capture root")


def pack(folder, archive, output):
    """Create output exclusively and verify every copy, even for repeated blobs."""
    members = _members(archive["functions"])
    stored = set()
    with _directory(folder) as src, _directory(output, create=True) as blobs:
        wasm_sha = _sha(archive["wasm_sha256"])
        _read(src, WASM, wasm_sha)
        if {name for name in os.listdir(src) if name.startswith("function-")} != members.keys():
            raise ValueError("unexpected member inventory")
        for name, entry in members.items():
            with _directory(name, parent=src) as member:
                sha = entry["receipt_sha256"]
                raw = _read(member, RECEIPT, sha)
                files = _artifacts(raw, entry, wasm_sha)
                if set(os.listdir(member)) != files.keys() | {RECEIPT}:
                    raise ValueError(f"unexpected artifact inventory for {name}")
                for filename, expected in {**files, RECEIPT: sha}.items():
                    data = raw if filename == RECEIPT else _read(member, filename, expected)
                    if filename == "capture.json":
                        _check_capture(data, entry)
                    if filename != WASM and expected not in stored:
                        _write(blobs, expected, data)
                        stored.add(expected)


def restore(source, destination, entries):
    """Rebuild fresh member directories using the coordinator's own Wasm."""
    members = _members(entries)
    with _directory(source) as blobs, _directory(destination) as dst:
        wasm = _read(dst, WASM)
        wasm_sha = digest(wasm)
        pending = {}
        expected = set()
        for name, entry in members.items():
            sha = entry["receipt_sha256"]
            raw = _read(blobs, sha, sha)
            files = _artifacts(raw, entry, wasm_sha)
            pending[name] = raw, files
            expected.add(sha)
            expected.update(value for key, value in files.items() if key != WASM)
        if set(os.listdir(blobs)) != expected:
            raise ValueError("unexpected or missing member blobs")
        for name, (raw, files) in pending.items():
            with _directory(name, parent=dst, create=True) as member:
                for filename, sha in files.items():
                    data = wasm if filename == WASM else _read(blobs, sha, sha)
                    if filename == "capture.json":
                        _check_capture(data, members[name])
                    _write(member, filename, data)
                _write(member, RECEIPT, raw)


def copy_subset(source, destination, entries, wasm_sha):
    """Carry just the checked blobs for these members into a new transfer."""
    members = _members(entries)
    with _directory(source) as src, _directory(destination, create=True) as dst:
        copied = set()
        for entry in members.values():
            sha = entry["receipt_sha256"]
            raw = _read(src, sha, sha)
            files = _artifacts(raw, entry, wasm_sha)
            for name, expected in {**files, RECEIPT: sha}.items():
                if name == WASM or expected in copied:
                    continue
                data = raw if name == RECEIPT else _read(src, expected, expected)
                if name == "capture.json":
                    _check_capture(data, entry)
                _write(dst, expected, data)
                copied.add(expected)
