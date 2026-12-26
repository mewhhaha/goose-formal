"""Move only the verified tools within one run. No proof results are transferred."""

import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.ci_members import _directory, _read, _sha, _write
from trusted.contracts import unique_keys
from trusted.kernel import digest

GOOSE = ROOT.parent / "goose-to-wasm"
BIN = GOOSE / "build/bin"
EXTRACT = ("Makefile", "tools/wtime-extractor.sh", "tools/extractor.py", "src/main.goose", "src/ir.goose", "src/lower.goose", "src/names.goose", "src/variables.goose")
BEND = ("bin", "bend2", "bend2/effs", "guide")
REQUIRED = {"extract-wtime", "goosew", "bendtt", "bend/bin/bend", "bend/bend2/base.bend",
            "bend/bend2/bendtt.lean", "bend/guide/GUIDE.md", "bend/guide/EFFECTS.md", "bend/guide/SHADERS.md"}


def check_inventory(index):
    if not REQUIRED <= index.keys() or any(
            not re.fullmatch(r"bend/bend2/effs/[a-z0-9_]+\.(c|js)", name)
            for name in index.keys() - REQUIRED):
        raise ValueError("unexpected tool paths")


def read(path):
    with _directory(path.parent) as folder:
        return _read(folder, path.name)


def files(path, *, skip=(), suffix=""):
    with _directory(path) as folder:
        return {name: _read(folder, name) for name in os.listdir(folder)
                if name not in skip and name.endswith(suffix)}


def hashes(data):
    return {name: digest(raw) for name, raw in data.items()}


def inputs(stdlib):
    # The workflow checks both Git revisions and binds their tree IDs, pins,
    # run and attempt to the independently recomputed context in each job.
    return dict(context=_sha(os.environ["CI_CONTEXT_SHA256"]),
                revision=os.environ["GOOSE_REVISION"],
                sources=hashes(files(GOOSE / "selfhost", suffix=".goose")),
                stdlib=hashes(stdlib),
                build={name: digest(read(ROOT / name)) for name in (*EXTRACT, "tools/ci-bend.sh")})


def pack(temp, target, stdlib):
    info = inputs(stdlib)
    report = json.loads(read(GOOSE / "build/toolchain.json"), object_pairs_hook=unique_keys)
    tools = {"goosew": read(BIN / "goosew"), "extract-wtime": read(ROOT / "build/extract-wtime"),
             "bendtt": read(temp / "bendtt")}
    if (report["fixed_point"] is not True or report["compiler_sha256"] != digest(tools["goosew"])
            or report["source_sha256"] != info["sources"] or files(BIN / "stdlib") != stdlib
            or report["stdlib_sha256"] != {k: v for k, v in info["stdlib"].items() if k.endswith(".goose")}):
        raise ValueError("bootstrap does not match pinned checkout")
    with _directory(temp / "bend") as bend:
        if set(os.listdir(bend)) != {"bin", "bend2", "guide"}:
            raise ValueError("unexpected Bend installation")
    for directory in BEND:
        skip = ("effs",) if directory == "bend2" else ()
        for name, raw in files(temp / "bend" / directory, skip=skip).items():
            tools[f"bend/{directory}/{name}"] = raw
    check_inventory(tools)
    index = hashes(tools)
    manifest = json.dumps(dict(inputs=info, tools=index), sort_keys=True).encode()
    with _directory(target, create=True) as out:
        _write(out, "index.json", manifest)
        for sha, raw in {index[name]: data for name, data in tools.items()}.items():
            _write(out, sha, raw)
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        print(f"digest={digest(manifest)}", file=output)


def install(folder, name, raw, executable=False):
    _write(folder, name, raw)
    if executable:
        os.chmod(name, 0o700, dir_fd=folder, follow_symlinks=False)


def restore(temp, target, stdlib):
    # The expected digest comes from needs, never from the download. Keep the
    # verified bytes in memory so nothing needs reopening after validation.
    with _directory(target) as src:
        raw = _read(src, "index.json", _sha(os.environ["CI_TOOLS_SHA256"]))
        manifest = json.loads(raw, object_pairs_hook=unique_keys)
        index = manifest["tools"]
        check_inventory(index)
        if manifest["inputs"] != inputs(stdlib) or set(os.listdir(src)) != set(index.values()) | {"index.json"}:
            raise ValueError("toolchain inputs or inventory changed")
        tools = {name: _read(src, _sha(sha), sha) for name, sha in index.items()}
    with _directory(temp) as runner, _directory("bend", parent=runner, create=True) as bend:
        install(runner, "bendtt", tools["bendtt"], True)
        for directory in BEND:
            with _directory(directory, parent=bend, create=True) as folder:
                for path, data in tools.items():
                    if Path(path).parent == Path("bend") / directory:
                        install(folder, Path(path).name, data, path == "bend/bin/bend")
    with _directory(GOOSE / "build", create=True) as build, _directory("bin", parent=build, create=True) as out:
        install(out, "goosew", tools["goosew"], True)
        with _directory("stdlib", parent=out, create=True) as lib:
            for name, data in stdlib.items():
                _write(lib, name, data)
    # A fresh write after checkout keeps make's timestamp check effective.
    (ROOT / "build").mkdir(exist_ok=True)
    with _directory(ROOT / "build") as build:
        install(build, "extract-wtime", tools["extract-wtime"], True)
    with open(os.environ["GITHUB_PATH"], "a") as path:
        print(temp / "bend/bin", file=path)
    # The bundle digest includes this attempt's identity. Also bind the
    # actual verified inputs independently of the run for base comparisons.
    stable = dict(manifest["inputs"])
    del stable["context"]
    portable = digest(json.dumps([stable, index], sort_keys=True).encode())
    with open(os.environ["GITHUB_ENV"], "a") as env:
        print(f"CI_TOOLCHAIN_SHA256={portable}", file=env)
        print(f"BEND_DIR={temp}/bend/bend2\nBENDTT={temp}/bendtt", file=env)


if __name__ == "__main__":
    _, mode, name = sys.argv
    temp, target = Path(os.environ["RUNNER_TEMP"]), Path(name)
    if (not temp.is_absolute() or target.parent != temp or target.name in ("..", "bend", "bendtt")
            or Path(os.environ["GOOSEW"]) != BIN / "goosew"
            or Path(os.environ["SELFHOST"]) != GOOSE / "selfhost"
            or not re.fullmatch(r"[0-9a-f]{40}", os.environ["GOOSE_REVISION"])):
        raise SystemExit("unexpected toolchain paths")
    {"pack": pack, "restore": restore}[mode](temp, target, files(GOOSE / "stdlib"))
