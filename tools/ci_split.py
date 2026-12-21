"""Check the pinned, development-only split recipe before using the compiler."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.ci_toolchain import GOOSE, digest, files, hashes, read, unique_keys


# Both outputs matched in the paired serial and split run at this exact pin.
REVISION = "2ac92981326333b71a1e6b3c911c69171c149cca"
SEED = "3b355f158f27ec39bc903dbbeb362570d4fe795a68d451a73f079834d45057a3"
GENERATED = "f999455c477e4ce44d83b7867acd4c71a42d62be3631599b3d11231c3d05deff"
FLAGS = ["-std=gnu11", "-O2", "-lm", "-ldl", "-pthread"]
TARGET = "x86_64-pc-linux-gnu"


def recipe(stage, cc):
    # The bootstrap has removed its staging directory. Compare recorded paths
    # as strings only. Concurrent compiles can finish in any order.
    yield "cc-version", stage, [cc, "--version"]
    yield "cc-target", stage, [cc, "-dumpmachine"]
    for name, exe, emit, output in (("build-seed", "seed", "compile-goose", "compiler.c"),
                                    ("build-goose", "goosew", "verify-selfhost", "next-generation.c")):
        folder = stage / ("cc-" + name)
        prefix = [cc, *FLAGS[:2]]
        yield name + "-runtime", folder, [*prefix, "-DG_RUNTIME_UNIT", "-c", "runtime.c", "-o", "runtime.o"]
        for i in range(3):
            yield f"{name}-unit{i}", folder, [*prefix, "-DG_UNITS=3", f"-DG_UNIT={i}", "-c", "seed.c", "-o", f"unit{i}.o"]
        binary = str(stage / exe)
        yield name, folder, [*prefix, "runtime.o", "unit0.o", "unit1.o", "unit2.o", *FLAGS[2:], "-o", binary]
        yield emit, stage, [binary, "sources/main.goose", "--stdlib", "stdlib", "--target", "native", "-O2",
                            "-o", str(stage / output)]


def verify(goose, cc, report, installed):
    binary = goose / "build/bin/goosew"
    sha = digest(read(binary))
    if (report["schema"] != "goose-bootstrap-v2" or installed["schema"] != "goose-toolchain-v2"
            or report["status"] != "passed" or report["fixed_point"] is not True or installed["fixed_point"] is not True
            or report["source_kind"] != "current-goose-sources" or "reused_toolchain" in report
            or "seed_emission_cache" in report or report["executable_sha256"] != sha
            or installed["compiler"] != str(binary) or installed["compiler_sha256"] != sha):
        raise ValueError("expected a clean verified bootstrap of this compiler")
    identity = dict(clang_major=18, target=TARGET, base_flags=FLAGS, c_basename="seed.c")
    if (report["profile_identity"] != identity or report["cc_target"] != TARGET
            or not re.search(r"\bclang version 18\.", report["cc_version"])
            or report["requested_goose_optimization"] != 2 or report["profile_used"] is not False
            or report["goose_optimization"] != 2 or report["seed_c_sha256"] != SEED
            or not (report["generated_c_sha256"] == report["next_generation_c_sha256"]
                    == report["executable_c_sha256"] == GENERATED)):
        raise ValueError("unexpected compiler profile or C fixed point")

    sources = files(goose / "selfhost", suffix=".goose")
    names = {m.decode() for raw in sources.values()
             for m in re.findall(rb'\bembed_file\(\s*"\.\./(native/[^"\n]+)"\s*\)', raw)}
    assets = {name: digest(read(goose / name)) for name in names}
    paths = ["selfhost/bootstrap.py", "bootstrap/seed.json", "bootstrap/seed.c.gz",
             "bootstrap/sources.tar.gz", "bootstrap/profile.json", "bootstrap/profile.profdata"]
    inputs = {str(goose / name): digest(read(goose / name)) for name in paths}
    inputs.update({str(goose / name): value for name, value in assets.items()})
    with cc.open("rb") as stream:
        inputs[str(cc)] = hashlib.file_digest(stream, "sha256").hexdigest()
    if (report["cc"] != str(cc) or report["cc_sha256"] != inputs[str(cc)]
            or report["input_sha256"] != inputs or report["input_sha256_after"] != inputs
            or report["asset_sha256"] != assets or report["source_sha256"] != hashes(sources)
            or report["stdlib_sha256"] != hashes(files(goose / "stdlib", suffix=".goose"))):
        raise ValueError("bootstrap inputs changed")
    fields = ("cc", "cc_sha256", "source_sha256", "stdlib_sha256", "asset_sha256", "seed_c_sha256",
              "goose_optimization", "executable_c_sha256", "profile_used", "executable_build")
    if any(installed[k] != report[k] for k in fields):
        raise ValueError("inconsistent installed compiler metadata")

    builds = report["builds"]
    if set(builds) != {"build-seed", "build-goose"} or report["executable_build"] != builds["build-goose"]:
        raise ValueError("unexpected bootstrap stages")
    for name, expected in (("build-seed", SEED), ("build-goose", GENERATED)):
        row = builds[name]
        if ("cache" in row or row.get("units") != 3 or row["profile_used"] is not False
                or row["goose_optimization"] != 2 or row["c_sha256"] != expected):
            raise ValueError("expected three unprofiled units per native stage")

    executable = Path(report["executable"])
    if not executable.is_absolute() or executable.name != "goosew":
        raise ValueError("unexpected staged compiler path")
    stage = executable.parent
    commands = {row["name"]: row for row in report["commands"]}
    expected = list(recipe(stage, str(cc)))
    if len(commands) != len(report["commands"]) or len(commands) != len(expected):
        raise ValueError("missing or duplicate bootstrap commands")
    for name, folder, args in expected:
        row = commands[name]
        if row["exit_code"] != 0 or row["cwd"] != str(folder) or row["command"] != args:
            raise ValueError(f"unexpected bootstrap command for {name}")
    return sha


if __name__ == "__main__":
    if os.environ["GOOSE_REVISION"] != REVISION or os.environ["CC"] != "clang-18":
        raise SystemExit("split qualification requires the paired Goosew and Clang pins")
    build = GOOSE / "build"
    report = json.loads(read(build / "bootstrap/report.json"), object_pairs_hook=unique_keys)
    installed = json.loads(read(build / "toolchain.json"), object_pairs_hook=unique_keys)
    cc = Path(shutil.which("clang-18")).resolve()
    if (subprocess.check_output([cc, "--version"], text=True) != report["cc_version"]
            or subprocess.check_output([cc, "-dumpmachine"], text=True).strip() != TARGET):
        raise SystemExit("split qualification compiler identity changed")
    sha = verify(GOOSE, cc, report, installed)
    print(f"Verified split bootstrap, 3 units per stage, no PGO, CC={report['cc_sha256']} C={GENERATED}")
    for row in report["commands"]:
        print(f"{row['name']} {row['seconds']:.3f}s")
    with open(os.environ["GITHUB_ENV"], "a") as output:
        print(f"CI_SPLIT_SHA256={sha}", file=output)
