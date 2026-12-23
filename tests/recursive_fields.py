"""Check both source projections of the compiler's recursive size-class query."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import reject_ir
import ranked_layout
import recursive_wasm
from tools import extractor
from trusted import capture, kernel, syntax

ROOT = Path(__file__).resolve().parents[1]


def challenge_ir(ir, root, entry):
    rows = ir["nodes"]
    loop = rows[entry["fold"]["loop"]]
    child = rows[entry["fold"]["target"]]
    receiver = rows[child["first"]]
    row = rows[rows[loop["right"]]["first"]]
    guard = rows[row["next"]]
    advance = rows[guard["next"]]
    change = rows[rows[rows[guard["right"]]["first"]]["next"]]
    assign = rows[rows[change["right"]]["first"]]
    reject_ir(ir, root, [
        (loop, "captures", root),
        (rows[loop["left"]], "type_id", 5),
        (row, "next", advance["id"]),
        (guard, "third", guard["right"]),
        (child, "symbol", receiver["symbol"]),
        (rows[child["left"]], "symbol", receiver["symbol"]),
        (receiver, "symbol", row["symbol"]),
        (child, "type_id", 4),
        (advance, "left", assign["left"]),
        (advance, "right", guard["left"]),
        (assign, "left", advance["left"]),
    ])


def audit(path, body, code):
    subprocess.run(["bend", "QueryAgreement.bend", "-o", "Proof.bendtt"], cwd=path,
                   check=True, capture_output=True, timeout=60)
    book = (path / "Proof.bendtt").read_text()
    evidence = json.loads(json.dumps(body.evidence))
    functions = evidence["functions"]
    signature = {**functions[0], "parameters": body.parameters, "memory": body.memory}
    kernel.audit_inputs(book, signature, evidence, evidence["function"], None)
    kernel.audit_tree(book, code, functions)
    changes = [
        ("region0(fold0())", "region0(gate0())"),
        ("gate0(), step0()", "step0(), gate0()"),
        ("G.Share{fields}", "G.Share{G.Abort{}}"),
        ("G.Recur{}", "G.Abort{}"),
        ("def step0()", "def step1()"),
        ("def inputs(", "def extra() -> G.Expr:\n  G.Abort{}\n\ndef inputs("),
    ]
    for before, after in changes:
        assert code.count(before) == 1, before
        try:
            kernel.audit_tree(book, code.replace(before, after), functions)
        except ValueError:
            continue
        raise AssertionError(f"accepted altered tree at {before}")
    print(f"Audited the recursive input bindings and rejected {len(changes)} stale or changed definitions")


def check(ir, root, checked, binary, indices):
    body = capture.capture_root(ir, root)
    entry = body.evidence["functions"][0]
    assert entry["function"] == "cc_size_class" and "fold" in entry
    syntax.check_syntax(body.evidence, body.checked_rows,
                        {i: Path(name).read_bytes() for i, name in enumerate(ir["sources"])})
    challenge_ir(ir, root, entry)
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)
        for library in (ROOT / "src").glob("*.bend"):
            shutil.copyfile(library, path / library.name)
        with checked.open("rb") as source, (path / "Model.bend").open("wb") as out:
            subprocess.run([*extractor.command(checked.stat().st_size), entry["function"], str(root)], stdin=source,
                           stdout=out, check=True, timeout=60)
        code = body.modules(manual_translation=True)["Capture.bend"]

        def verify(program, *, reject=False, goal="SizeSource.bend"):
            (path / "Capture.bend").write_text(program)
            flag = "--check-only" if reject else "--verdict"
            run = subprocess.run(["bend", goal, flag], cwd=path, text=True,
                                 capture_output=True, timeout=180)
            output = run.stdout + run.stderr
            if reject:
                assert run.returncode and "- expected : " in output and "Location: " in output, output[-600:]
            else:
                assert run.returncode == 0 and run.stdout.strip() == "ALL PROOFS CHECK", output[-600:]

        shutil.copyfile(ROOT / "examples/memo/size_class/BINDINGS.bend", path / "BINDINGS.bend")
        shutil.copyfile(ROOT / "tests/ranked_scope.bend", path / "Scope.bend")
        verify(code, goal="Scope.bend")
        verify(code)
        audit(path, body, code)
        ranked_layout.check(path, body)
        recursive_wasm.check(path, body, ir, binary, indices, checked.parent / "Module.wasm")
        # Keep each program well-typed. The opposite projection stays fixed.
        changes = [
            ("G.Recur{}", "G.Abort{}"),
            ("G.Integer{6n}", "G.Integer{4n}"),
            ("G.NamedPower{9n, 19n}", "G.NamedPower{9n, 18n}"),
            ("G.Second{G.Name{11n}}", "G.Name{0n}"),
            ("S.SignedGt{}, G.Name{10n}", "S.SignedLt{}, G.Name{10n}"),
            ("G.Second{G.Name{16n}}", "G.Name{0n}"),
        ]
        for before, after in changes:
            assert code.count(before) == 1, before
            verify(code.replace(before, after), reject=True, goal="QueryAgreement.bend")
        # With both projections intact, a wrong independent rule must
        # still fail. These change branch results, not the proof script.
        spec = (path / "SizeClass.bend").read_text()
        decisions = [
            ("case Class1{} Class2{}: Class2{}", "case Class1{} Class2{}: Class1{}"),
            ("Nat.is_eq(kind,2n)", "Nat.is_eq(kind,3n)"),
            ("case False{} True{} True{}: Some{Class2{}}", "case False{} True{} True{}: Some{Class1{}}"),
            ("1n+size(c)", "size(c)"),
        ]
        for before, after in decisions:
            assert spec.count(before) == 1, before
            (path / "SizeClass.bend").write_text(spec.replace(before, after))
            verify(code, reject=True)
    print(f"Bend proved size classification and frame preservation. Rejected {len(changes)} changed projections "
          f"and {len(decisions)} wrong decisions")
