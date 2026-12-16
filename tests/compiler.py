"""Exercise a verified compiler run and a build which emits a wrong local opcode."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import modulecheck
from trusted.kernel import digest


def check_group(report, module, archive):
    group = [fn for fn in archive["functions"] if fn["function"] in report["call_group"]]
    assert len(group) == 12
    pairs = modulecheck.group_obligations(module.parent, group)
    assert pairs[0].startswith("Matched 7 conditional "), pairs
    # wb_u is only reached via nested calls from the local emitters.
    missing = [fn for fn in group if fn["function"] != "wb_u"]
    try:
        modulecheck.group_obligations(module.parent, missing)
    except ValueError as error:
        assert any("cg_save " in line and " -> wb_u " in line and "no member proof" in line
                   for line in str(error).splitlines()), error
    else:
        raise AssertionError("an unproved nested writer passed the group check")


def wrong_opcode(checkout, level):
    # Change both the event and the actual emission. The compiler stays
    # type correct and the two outputs still agree with each other.
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
        root = Path(directory)
        src = root / "selfhost"
        src.mkdir()
        for path in (checkout / "selfhost").glob("*.goose"):
            shutil.copyfile(path, src / path.name)
        for folder in ("native", "scripts"):
            (root / folder).symlink_to(checkout / folder, target_is_directory=True)
        code = src / "codegen.goose"
        text = code.read_text()
        start = text.index("fn cg_get(")
        stop = text.index("fn cg_set(", start)
        assert text[start:stop].count("0x20") == 2
        code.write_text(text[:start] + text[start:stop].replace("0x20", "0x21") + text[stop:])
        env = os.environ.copy()
        env.setdefault("GOOSEW", str(checkout / "build/bin/goosew"))
        failed = subprocess.run([ROOT / "gooxedo", "compiler", root, f"-O{level}"],
                                text=True, capture_output=True, env=env)
        output = failed.stdout + failed.stderr
        assert failed.returncode and "cg_get (" in output and "expected opcode 0x20, got 0x21" in output, output[-800:]
        work, = (Path(s.removeprefix("Compiler directory ")) for s in output.splitlines()
                 if s.startswith("Compiler directory "))
        assert not (work / "compiler-check.json").exists() and not (work / "module.json").exists()
        assert "Proof directory " not in output


def check(path):
    report = json.loads(path.read_bytes())
    module = Path(report["compiler"])
    archive = json.loads(module.read_bytes())
    checkout = Path(archive["tree"]).parent
    assert report["wasm_sha256"] == archive["wasm_sha256"] == digest((module.parent / "Module.wasm").read_bytes())
    assert report["wasm_sha256"] == json.loads(Path(report["entry"]).read_bytes())["wasm_sha256"]
    assert sum(report["runtime_cases"].values()) == 264
    check_group(report, module, archive)
    wrong_opcode(checkout, report["optimization"])
    print("Rejected a missing nested writer and a compiler emitting local.set for local.get.")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
