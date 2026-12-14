"""Pin local Bend elaborations for interrupted batches. Never cache verdicts."""

import json
import os
from pathlib import Path
import re
import sys
import tempfile
from threading import Lock

from trusted.kernel import digest


def serialized(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def fingerprint(folder, receipt, bend, kernel, version):
    """Include actual generated files, transitive helpers and the checked compilation."""
    files = {}
    for item in folder.iterdir():
        content = item.read_bytes()
        files[item.name] = digest(content)
        if item.suffix != ".bend":
            continue
        # Imports outside this closed directory would have dependencies
        # missing from the index. Leave those proofs to normal elaboration.
        for line in content.decode().splitlines():
            text = line.partition("#")[0].strip()
            if re.match(r"import\b", text) and text != "import Base":
                local = re.fullmatch(r"import\s+\./(\w+\.bend)\s+as\s+\w+", text)
                if not local or not (folder / local[1]).is_file():
                    return None
    base = Path(os.environ.get("BEND_DIR", Path.home() / ".bend/bend2")) / "base.bend"
    if not base.is_file():
        return None
    return digest(serialized([version, receipt, files, bend, digest(kernel.read_bytes()),
                              digest(base.read_bytes())]))


class Checkpoints:
    """An immutable index per progress update. Only a supplied pin enables reads."""

    def __init__(self, build, pin):
        self.build = build
        self.directory = build / "checkpoints"
        self.lock = Lock()
        self.entries = {}
        if pin is not None:
            if not re.fullmatch("[a-f0-9]{64}", pin):
                raise ValueError("expected the SHA-256 printed by --checkpoint")
            data = (self.directory / (pin + ".json")).read_bytes()
            if digest(data) != pin:
                raise ValueError("checkpoint index mismatch")
            self.entries = json.loads(data)
        self.directory.mkdir(parents=True, exist_ok=True)

    def restore(self, key, proof):
        # A previous book is only a candidate. The caller must rerun the
        # kernel and the statement audits in the new proof directory.
        with self.lock:
            entry = self.entries.get(key)
        if entry is None:
            return False
        relative, expected = entry
        source = (self.build / relative).resolve()
        if not source.is_relative_to(self.build) or source.name != "Proof.bendtt":
            raise ValueError("invalid checkpoint member")
        if not source.is_file():
            return False
        data = source.read_bytes()
        if digest(data) != expected:
            raise ValueError("checkpoint proof mismatch")
        with proof.open("xb") as out:
            out.write(data)
        return True

    def publish(self, key, proof, expected):
        if key is None:
            return
        with self.lock:
            self.entries[key] = [str(proof.relative_to(self.build)), expected]
            data = serialized(self.entries)
            pin = digest(data)
            # No partial member or interrupted index can replace a prior pin.
            with tempfile.NamedTemporaryFile(dir=self.directory, delete=False) as out:
                out.write(data)
            os.replace(out.name, self.directory / (pin + ".json"))
            print(f"Checkpoint {pin}", file=sys.stderr, flush=True)
