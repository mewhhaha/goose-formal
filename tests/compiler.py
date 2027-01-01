"""Exercise a verified compiler run and a build which emits a wrong local opcode.

    compiler.py REPORT          all checks of a finished run
    compiler.py source MAIN     only those that prove functions of the source again
    compiler.py module MODULE   only those that read the checked members
    compiler.py report REPORT   only those that need the finished report

CI starts each group as soon as it has what the group needs.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import workers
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
    calls = modulecheck.compiler_obligations(module.parent, archive)
    assert calls == report["calls"]
    if len(archive["functions"]) > len(group):
        assert calls["conditional"] >= 47 and calls["pairs"] >= 201
        variants = calls["specializations"]
        # Two copies of same_bytes, and the copy of wb_raw for floating-point constants.
        named = {fn["root"]: fn["function"] for fn in archive["functions"]}
        copies = sorted(named[v["origin"]] for v in variants if "proof_sha256" not in v)
        expected = ["same_bytes"] * 2 + ["wb_raw"] * ("wb_f64" in report["functions"])
        if "ws_fn_is_eligible" in report["functions"]:
            expected.insert(0, "library_node")
        if "life_cycle_destination" in report["functions"]:
            expected.insert(0, "check_place_root")
        assert copies == expected, copies
        if "cg_ws_pack_hflags" in report["functions"]:
            minimum, = (v for v in variants if v.get("function") == "min")
            assert minimum["type_args"] == [["T", 5]] and minimum["proof_sha256"]
            assert calls["specialized_pairs"] >= 16
        else:
            assert calls["specialized_pairs"] == 15
    else:
        assert calls["conditional"] == 7 and calls["pairs"] == 28


def writer_pair(folder, archive):
    import known_calls
    members = {fn["function"]: modulecheck.member(folder, fn["root"]).parent for fn in archive["functions"]}
    with tempfile.TemporaryDirectory() as work:
        known_calls.writers(members["cc_run_skip"], members["cc_number"], Path(work))


def wrong_opcodes(checkout, report):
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
        failed = subprocess.run([ROOT / "gooxedo", "compiler", root, f"-O{report['optimization']}"],
                                text=True, capture_output=True, env=env)
        output = failed.stdout + failed.stderr
        assert failed.returncode and "cg_get (" in output and "expected opcode 0x20, got 0x21" in output, output[-800:]
        work, = (Path(s.removeprefix("Compiler directory ")) for s in output.splitlines()
                 if s.startswith("Compiler directory "))
        assert not (work / "compiler-check.json").exists() and not (work / "module.json").exists()
        assert "Proof directory " not in output

        if "wa_op" in report["functions"]:
            # The address opcode range must include rotate-right. This edit
            # still compiles, so the Bend emission law has to catch it.
            assert text.count("op <= 0x78") == 1
            code.write_text(text.replace("op <= 0x78", "op <= 0x77"))
            failed = subprocess.run([ROOT / "gooxedo", "batch", src / "main.goose",
                                     ROOT / "examples/compiler.json", "--only", "wa_op",
                                     "--wasm", "-O2", "--coverage", src], text=True, capture_output=True, env=env)
            output = failed.stdout + failed.stderr
            assert failed.returncode and "Location: L.emit" in output and "wa_op: bend failed" in output, output[-800:]
            work, = (Path(s.removeprefix("Module directory ")) for s in output.splitlines()
                     if s.startswith("Module directory "))
            assert not (work / "module.json").exists() and not list(work.glob("function-*/receipt.json"))
            print("The emission law rejected an address opcode range missing rotate-right.")


def altered_reports(report, checkout):
    """Reject changed claims before starting the expensive compiler replay."""
    programs = report["programs"]
    cases = [
        ({"functions": report["functions"][1:]}, "compiler body list"),
        ({"wasm_sha256": "0" * 64}, "compiler binary"),
        ({"unproved": 0}, "compiler exclusions"),
        ({"programs": []}, "missing compiler report programs"),
        ({"programs": [dict(programs[0], ir_sha256="0" * 64)]}, "compiler program"),
    ]
    if report["self_compile"] is not None:
        cases.append(({"self_compile": dict(report["self_compile"], regions_sha256="0" * 64)},
                      "compiler self-build"))
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
        summary = Path(directory) / "compiler-check.json"
        for change, expected in cases:
            summary.write_text(json.dumps(report | change))
            failed = subprocess.run([ROOT / "gooxedo", "replay", summary, "--checkout", checkout],
                                    text=True, capture_output=True)
            assert failed.returncode and expected in failed.stderr, failed.stderr[-400:]
            assert "Replaying " not in failed.stdout
        # A valid linked module cannot earn compiler replay credit if the
        # outer report overstates its coverage.
        summary.write_text(json.dumps(report | {"unproved": 0}))
        failed = subprocess.run([sys.executable, ROOT / "tools/manifest.py", summary,
                                 "--replay", "full", "--checkout", checkout], text=True, capture_output=True)
        assert failed.returncode and "compiler exclusions" in failed.stderr and not failed.stdout, failed
    print(f"Rejected {len(cases)} altered compiler reports.")


def bitmap_encoding(folder):
    """Check all three real scan bodies without assuming a loop invariant."""
    from trusted import layout, wasm

    names = {"life_next_live", "life_next_holder", "life_next_local_holder"}
    module = layout.layout((folder / "Module.wasm").read_bytes())
    stats = json.loads((folder / "Stats.json").read_bytes())
    indices = layout.checked_indices(json.loads((folder / "Checked.json").read_bytes()), module, stats)
    roots = {f["name"]: indices[f["id"]] for f in stats["function_names"] if f["name"] in names}
    assert set(roots) == names
    with tempfile.TemporaryDirectory() as work:
        dest = Path(work)
        for name in ("Bits", "Signed", "Semantics", "Wasm", "Encode"):
            shutil.copyfile(ROOT / "src" / f"{name}.bend", dest / f"{name}.bend")
        proof = "import Base\nimport ./Wasm.bend as W\nimport ./Encode.bend as E\n\n"
        for index in roots.values():
            reader, signature, _ = module.body(index)
            assert signature == (b"\x7f\x7e", b"\x7e")
            # Leave call targets opaque. This test checks their bytes only.
            body = wasm.Body.read(reader, lambda _: None, [])
            assert body.code.count("W.Ctz64{}") == 3 and body.code.count("W.Ones64{") == 1
            proof += body.declaration(index) + "\n"
        path = dest / "Scans.bend"
        path.write_text(proof)
        subprocess.run(["bend", path.name, "--verdict"], check=True, cwd=dest)
        path.write_text(proof.replace("W.Ctz64{}", "W.Eqz64{}", 1))
        run = subprocess.run(["bend", path.name, "--verdict"], cwd=dest, capture_output=True, text=True)
        if not run.returncode or "Location: encoding" not in run.stdout + run.stderr:
            raise AssertionError(f"unexpected scan verdict: {(run.stdout + run.stderr)[-350:]}")
    print("Bend checked nine i64.ctz sites in three compiler bodies and rejected a different instruction")


def initial_memory(report, module):
    subprocess.run(["node", ROOT / "tests/entry.mjs", report["entry"], module.parent / "Module.wasm"], check=True)


def source_checks(source):
    import open_calls
    import table_parameters
    return [(open_calls.check, source), (table_parameters.check, source)]


def module_checks(module):
    import bitmap_runtime
    import diagnostic_call
    import line_count
    import record_diagnostic
    archive = json.loads(module.read_bytes())
    assert archive["optimization"] == 2
    checks = [(diagnostic_call.check, module.parent), (record_diagnostic.check, module.parent),
              (bitmap_runtime.check, module), (line_count.check, module.parent)]
    if any(fn["function"] == "cc_run_skip" for fn in archive["functions"]):
        checks.append((writer_pair, module.parent, archive))
    return checks


def report_checks(path):
    report = json.loads(path.read_bytes())
    module = Path(report["compiler"])
    archive = json.loads(module.read_bytes())
    checkout = Path(archive["tree"]).parent
    assert report["wasm_sha256"] == archive["wasm_sha256"] == digest((module.parent / "Module.wasm").read_bytes())
    entry = json.loads(Path(report["entry"]).read_bytes())
    assert report["wasm_sha256"] == entry["wasm_sha256"]
    assert archive["ir_sha256"] == entry["ir_sha256"]
    assert sum(report["runtime_cases"].values()) == 264
    checks = [(wrong_opcodes, checkout, report), (altered_reports, report, checkout),
              (check_group, report, module, archive), (bitmap_encoding, module.parent)]
    assert entry["max_pages"] == modulecheck.SELFHOST_PAGES
    if report["self_compile"] is not None:
        # Compare actual WebAssembly memory and globals with the initializer
        # simulation under the large, nonuniform self-build memory layout.
        stats = json.loads((module.parent / "Stats.json").read_bytes())
        assert report["self_compile"] == {
            "ir_sha256": archive["ir_sha256"], "wasm_sha256": archive["wasm_sha256"],
            "regions_sha256": digest(modulecheck.REGIONS.read_bytes()),
            "function_bindings": len(stats["function_names"]),
        }
        checks.append((initial_memory, report, module))
    return checks


def all_checks(path):
    report = json.loads(path.read_bytes())
    if report["optimization"] != 2:
        return report_checks(path)
    module = Path(report["compiler"])
    source = Path(json.loads(module.read_bytes())["tree"]).parent / "selfhost/main.goose"
    return [*source_checks(source), *module_checks(module), *report_checks(path)]


def main(checks):
    # Every check only reads its inputs and works in a folder of its own. The longest come first.
    def run(job):
        fn, *args = job
        fn(*args)

    # The replay that the nightly run does beside them needs room for itself.
    jobs = 4 if os.environ.get("CI_FAST") else 2
    for _ in workers.settled(workers.ordered(workers.attempt(run, AssertionError), checks, jobs), AssertionError):
        pass
    print(f"Finished {len(checks)} checks of the compiler run: {', '.join(f'{fn.__module__}.{fn.__name__}' for fn, *_ in checks)}")


if __name__ == "__main__":
    group, path = ("all", *sys.argv[1:])[-2:]
    main({"all": all_checks, "source": source_checks, "module": module_checks, "report": report_checks}[group](Path(path)))
