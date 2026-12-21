"""Exercise split qualification on inert files without building or running tools."""

import copy
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools import ci_split as ci


class Split(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.goose = root = Path(temp.name)
        self.cc = root / "cc"
        inputs = {}
        for name in ("selfhost/bootstrap.py", "bootstrap/seed.json", "bootstrap/seed.c.gz",
                     "bootstrap/sources.tar.gz", "bootstrap/profile.json", "bootstrap/profile.profdata",
                     "native/runtime/main.h", "cc"):
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(name.encode())
            inputs[str(path)] = ci.digest(name.encode())
        source = b'embed_file("../native/runtime/main.h")'
        (root / "selfhost/main.goose").write_bytes(source)
        (root / "stdlib").mkdir()
        (root / "stdlib/main.goose").write_bytes(b"stdlib")
        binary = root / "build/bin/goosew"
        binary.parent.mkdir(parents=True)
        binary.write_bytes(b"compiler")

        builds = {name: dict(units=3, profile_used=False, goose_optimization=2, c_sha256=sha)
                  for name, sha in (("build-seed", ci.SEED), ("build-goose", ci.GENERATED))}
        common = dict(cc=str(self.cc), cc_sha256=inputs[str(self.cc)], fixed_point=True,
                      source_sha256={"main.goose": ci.digest(source)}, stdlib_sha256={"main.goose": ci.digest(b"stdlib")},
                      asset_sha256={"native/runtime/main.h": inputs[str(root / "native/runtime/main.h")]},
                      seed_c_sha256=ci.SEED, executable_c_sha256=ci.GENERATED, goose_optimization=2,
                      profile_used=False, executable_build=builds["build-goose"])
        self.installed = copy.deepcopy(dict(common, schema="goose-toolchain-v2", compiler=str(binary),
                                            compiler_sha256=ci.digest(b"compiler")))
        stage = root / "gone"
        commands = [dict(name=name, cwd=str(folder), command=args, exit_code=0)
                    for name, folder, args in ci.recipe(stage, str(self.cc))]
        commands[3], commands[5] = commands[5], commands[3]
        self.report = dict(common, schema="goose-bootstrap-v2", status="passed", source_kind="current-goose-sources",
                           executable=str(stage / "goosew"), executable_sha256=ci.digest(b"compiler"),
                           profile_identity=dict(clang_major=18, target=ci.TARGET, base_flags=ci.FLAGS, c_basename="seed.c"),
                           cc_target=ci.TARGET, cc_version="Ubuntu clang version 18.1.3", requested_goose_optimization=2,
                           generated_c_sha256=ci.GENERATED, next_generation_c_sha256=ci.GENERATED,
                           input_sha256=inputs, input_sha256_after=inputs.copy(), commands=commands, builds=builds)

    def check(self):
        return ci.verify(self.goose, self.cc, self.report, self.installed)

    def test_clean_pair_of_stages(self):
        self.assertEqual(self.check(), ci.digest(b"compiler"))

    def test_required_evidence(self):
        for key, value in (("fixed_point", False), ("reused_toolchain", {}), ("seed_emission_cache", {}),
                           ("profile_used", True), ("cc_version", "clang version 23.0"), ("input_sha256_after", {}),
                           ("generated_c_sha256", ci.SEED), ("next_generation_c_sha256", ci.SEED),
                           ("executable_sha256", "0" * 64), ("source_sha256", {})):
            with self.subTest(key=key), self.assertRaises(ValueError):
                ci.verify(self.goose, self.cc, self.report | {key: value}, self.installed)
        for stage in ("build-seed", "build-goose"):
            for key, value in (("units", 1), ("profile_used", True), ("cache", {})):
                report = copy.deepcopy(self.report)
                report["builds"][stage][key] = value
                with self.subTest(stage=stage, key=key), self.assertRaises(ValueError):
                    ci.verify(self.goose, self.cc, report, self.installed)

    def test_inputs_and_tool(self):
        for name in ("cc", "native/runtime/main.h", "bootstrap/seed.c.gz", "selfhost/main.goose",
                     "stdlib/main.goose", "build/bin/goosew"):
            path = self.goose / name
            original = path.read_bytes()
            path.write_bytes(b"changed")
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.check()
            path.write_bytes(original)

    def test_command_inventory_and_links(self):
        commands = self.report["commands"]
        for changed in (commands[:-1], [*commands, commands[0]], [commands[0], *commands[:-1]]):
            with self.assertRaises(ValueError):
                ci.verify(self.goose, self.cc, self.report | dict(commands=changed), self.installed)
        for row in commands:
            with self.subTest(name=row["name"]), self.assertRaises(ValueError):
                row["exit_code"] = 1
                self.check()
            row["exit_code"] = 0
            if row["name"] in ("build-seed", "build-goose"):
                row["command"].remove("unit2.o")
                with self.assertRaises(ValueError):
                    self.check()
                row["command"].insert(6, "unit2.o")


if __name__ == "__main__":
    unittest.main()
