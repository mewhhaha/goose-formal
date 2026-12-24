"""Check a table parameter that is a field of the same record, and an append of a whole slice.

record_diagnostic gets the program and one of its tables, `p.warnings` or
`p.diagnostics`, and appends its message to `p.messages`. Both loops of the
function are cut from a copy of the compiler, because the rule reads no
loops yet. warn_at then calls it, compiled into its own body.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import extractor
from trusted import kernel
from trusted.capture import capture_root

CLI = ROOT / "gooxedo"


def straight(compiler, folder):
    """Copy the compiler without the loops of record_diagnostic."""
    copy = folder / "selfhost"
    shutil.copytree(compiler, copy)
    # The compiler embeds files of its repository.
    for item in compiler.parent.iterdir():
        if item.name != compiler.name:
            (folder / item.name).symlink_to(item)
    path = copy / "model.goose"
    text = path.read_text()
    start = text.index("    for d in dest {\n", text.index("fn record_diagnostic("))
    end = text.index("    let at = p.messages.len;\n", start)
    changed = text[:start] + text[end:].replace("line: line, column: column,", "line: start, column: end,", 1)
    assert changed.count("line: start, column: end,") == 1
    path.write_text(changed)
    return copy


def prove(source, name):
    run = subprocess.run([CLI, "verify", source / "main.goose", name, "--library", "--module", source / "model.goose",
                          "--wasm", "-O2", "--auto"], capture_output=True, text=True)
    assert run.returncode == 0 and "ALL PROOFS CHECK" in run.stdout, run.stdout[-900:] + run.stderr[-900:]
    return Path(run.stdout.splitlines()[-1]).parent


def audited(folder):
    """The kernel derives the field, its name and the appended slices again."""
    raw, receipt = (folder / "capture.json").read_bytes(), json.loads((folder / "receipt.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()

    def audit(change=None):
        cap, sig, target = json.loads(raw), *json.loads(json.dumps([receipt["signature"], receipt["wasm"]]))
        if change:
            change(cap, sig, target)
        kernel.audit_inputs(proof, sig, cap, receipt["function"], target)

    audit()
    held = [i for i, f in enumerate(json.loads(raw)["functions"]) if "same" in f]
    assert len(held) == 1
    at, = held

    def same(*value):
        return lambda cap, sig, target: cap["functions"][at].update(same=list(value))

    def appends(value):
        return lambda cap, sig, target: cap["functions"][0]["emission"].update(appends=value)

    position, field, name = json.loads(raw)["functions"][at]["same"]
    changes = [
        ("another field", same(position, field + 1, name)), ("the code", same(position, 1, name)),
        ("the record itself", same(0, field, name)), ("a number", same(2, field, name)), ("no such parameter", same(9, field, name)),
        ("another row type", same(position, field, "Token[>..]&")), ("a flag as position", same(True, field, name)),
        ("no field", lambda cap, sig, target: cap["functions"][at].pop("same")),
        ("no slice", lambda cap, sig, target: cap["functions"][0]["emission"].pop("appends")),
        ("an empty list of slices", appends([])), ("a number as slice", appends([2])),
        ("less room", lambda cap, sig, target: target.update(spare_lengths=[])),
        ("fixed room", lambda cap, sig, target: target.update(spare_lengths=[], spare_bytes=8)),
        ("another rule", lambda cap, sig, target: cap["functions"][0]["emission"].pop("steps")),
    ]

    def another_argument(cap, sig, target):
        # The call hands over a table next to the one in the evidence.
        root = cap["functions"][0]
        node = next(n for n in cap["nodes"] if n["kind"] == 21 and n["symbol"] == root["projected"]["fields"][field])
        node["symbol"] = root["projected"]["fields"][field - 1]

    if at:
        changes.append(("another argument", another_argument))
    for label, change in changes:
        try:
            audit(change)
        except (ValueError, KeyError, IndexError):
            pass
        else:
            raise AssertionError(f"accepted {label}")
    print("Rejected", len(changes), "changes to the evidence of", receipt["function"])


FIXED = "[1n, 2n], [[9n, 9n, 9n, 9n, 9n, 9n, 9n, 9n]], 3n, 4n, 5n, [7n, 8n], 6n, 100n, 1000n, 2000n, 3000n, 4000n, 5000n"


def concrete(folder):
    """Run the compiled record_diagnostic with wrong plans, inputs and instructions."""
    text = (folder / "Target.bend").read_text()
    code = re.search(r"^def code\(\) -> W\.Code:\n(.*?)\n\n", text, re.S | re.M)[1]
    plan = re.search(r"^def plan\(\) -> W\.Plan:\n(.*?)\n\n", text, re.S | re.M)[1]
    fields = re.search(r"m, plan\(\), (\[[\dn, ]+\]), S\.count\(p5\), (\d+n)\)", text)
    defs, runs = [], []

    def run(label, body="T.code()", how="T.plan()", inputs=f"T.inputs({FIXED})", room="2n"):
        runs.append((label, f"W.run_procedure(0n, {body}, {inputs}, 4096n, {how}, {fields[1]}, {room}, {fields[2]})"))

    def variant(kind, label, term):
        name = f"{kind.lower()}{len(defs)}"
        defs.append(f"def {name}() -> W.{kind}:\n{re.sub(r'(callee[0-9]+)', r'T.\1', term)}\n")
        run(label, **{"body" if kind == "Code" else "how": f"{name}()"})

    run("honest")
    # The parameter must hold the address of this very header.
    for label, slot in [("another header", "W.Header{4999n, W.Unknown{}}"), ("a number", "W.Long{5000n}"),
                        ("the header of the bytes", "W.Header{3000n, W.Unknown{}}"), ("the record", "W.Record{1000n, 0n, W.Unknown{}}"),
                        ("nothing", "W.Unknown{}")]:
        run(label, inputs=f"W.SetAt{{1n, {slot}, T.inputs({FIXED})}}")
    # Its address alone is enough, because each part reads the field again.
    run("honest address", inputs=f"W.SetAt{{1n, W.Header{{5000n, W.Unknown{{}}}}, T.inputs({FIXED})}}")
    run("no room", room="1n")
    binds = [m.span() for m in re.finditer(r"W\.Rebind\{W\.\w+\{\w*\}, 1n, 52n, ", plan)]
    assert len(binds) == 3
    for number, (a, b) in enumerate(binds):
        bind = plan[a:b]
        part = re.match(r"W\.Rebind\{(W\.\w+\{\w*\})", bind)[1]
        for label, new in [("not bound", f"W.Switch{{{part}, "), ("bound to the bytes", f"W.Rebind{{{part}, 1n, 4n, "),
                           ("bound to no field", f"W.Rebind{{{part}, 1n, 56n, "), ("another local", f"W.Rebind{{{part}, 2n, 52n, ")]:
            if number < 2 and label == "not bound":
                continue  # The first parts open the frame and build the row there.
            variant("Plan", f"{label} at {number}", plan[:a] + new + plan[b:])
    variant("Plan", "bytes without their part", plan.replace("W.Buffer{}", "W.Cells{}", 1))
    # Each use of an argument and each store, one at a time.
    tokens = [m for m in re.finditer(r"W\.(Get\{([1-6])n\}|Store32\{4n\}|Store32\{0n\})", code)]
    for m in tokens:
        other = {"1": "0", "2": "3", "3": "4", "4": "3", "5": "1", "6": "2"}
        new = f"W.Get{{{other[m[2]]}n}}" if m[2] else "W.Store32{8n}"
        variant("Code", f"{m[0]} at {m.start()}", code[:m.start()] + new + code[m.end():])
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        (case / "Target.bend").write_text(text[:text.index("\nlaw linkage")] + "\n")
        source = f"G.eval(C.tree(), C.inputs({', '.join(re.findall(r'(?:\[\[.*?\]\]|\[.*?\]|\d+n)', FIXED)[:7])}), S.Modulo{{4096n}})"
        (case / "Runs.bend").write_text("\n".join([
            "import Base", "import ./Semantics.bend as S", "import ./Goose.bend as G", "import ./Capture.bend as C",
            "import ./Wasm.bend as W", "import ./Target.bend as T", "", *defs,
            # The first value is the record of the source.
            "def main() -> List<&2, S.Value>:", "  [" + ",\n   ".join([source, *(r for _, r in runs)]) + "]"]) + "\n")
        out = subprocess.run(["bend", "Runs.bend"], cwd=case, capture_output=True, text=True)
        assert out.returncode == 0, (out.stdout + out.stderr)[-1500:]
    answers = values(out.stdout)
    assert len(answers) == len(runs) + 1, out.stdout[-1500:]
    good, *answers = answers
    assert "Good" in good and "Fault" not in good, good
    for (label, _), answer in zip(runs, answers, strict=True):
        assert (answer == good) == label.startswith("honest"), (label, answer)
        # Only another program may end in another record.
        assert "Fault" in answer or answer == good or label.startswith("W."), (label, answer)
    print("Ran record_diagnostic on fixed inputs,", len(runs) - 2, "with a wrong plan, input or instruction")


def values(text):
    """Split the printed list at its outermost commas."""
    text = text[text.index("[") + 1:text.rindex("]")]
    found, depth, start = [], 0, 0
    for i, c in enumerate(text):
        depth += c in "{[(" or -(c in "}])")
        if c == "," and not depth:
            found.append(text[start:i].strip())
            start = i + 1
    return [re.sub(r"\s+", "", x) for x in [*found, text[start:].strip()]]


SMALL = """struct Row { at: i64, len: i64 }
struct Text { bytes: u8[>..]&, rows: Row[>..]&, others: Row[>..]&, n: i64 }
fn add(p: Text&, dest: Row[>..]&, s: const u8[:], n: i64) {
    let at = p.bytes.len; p.bytes.append(s); dest.push(Row { at: at, len: s.len }); p.n = n;
}
fn swap(p: Text&, q: Text&, dest: Row[>..]&, s: const u8[:]) { p.bytes.append(s); dest.push(Row { at: 1, len: 2 }); }
"""
SHAPES = [
    ("add(p, p.rows, s, 1);", True),
    ("p.n = 3; add(p, p.others, s, 1); p.rows.push(Row { at: 0, len: 0 });", True),
    ("add(p, p.rows, s, 1); add(p, p.rows, s, 2);", True),
    ("p.bytes.append(s); p.rows.push(Row { at: p.bytes.len, len: s.len });", True),
    # One proof of the callee cannot stand for two tables.
    ("add(p, p.rows, s, 1); add(p, p.others, s, 2);", False),
    # The table of another record.
    ("add(p, q.rows, s, 1);", False),
    ("swap(p, q, q.rows, s);", False),
    # Bytes of the record itself can move while they are copied.
    ("p.bytes.append(p.bytes[0..1]);", False),
    ("add(p, p.rows, p.bytes[..], 1);", False),
    ("add(p, p.rows, s[1..], 1);", False),
]


def shapes():
    """Both readers accept the same small functions."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "shapes.goose"
        goosew = os.environ.get("GOOSEW") or "goosew"
        for body, good in SHAPES:
            path.write_text(f"{SMALL}fn edit(p: Text&, q: Text&, s: const u8[:]) {{ {body} }}\n".replace(
                "q: Text&, s: const u8[:]) { " + body, ("q: Text&, " if "q" in body else "") + "s: const u8[:]) { " + body))
            tables = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", path]))
            names = {t["id"]: t["text"] for t in tables["tokens"]}
            root = next(n["id"] for n in tables["nodes"] if n["kind"] == 3 and names[n["token"]] == "edit")
            try:
                read = capture_root(tables, root).emission.get("steps", False)
            except ValueError as error:
                read = str(error)
            assert (read is True) == good, (body, read)
            raw = json.dumps(tables).encode()
            run = subprocess.run([*extractor.command(len(raw)), "edit", f"={root}"], input=raw, capture_output=True)
            assert (run.returncode == 0) == good, (body, run.stderr[-300:])
    print("Rejected", sum(not good for _, good in SHAPES), "calls with another table or slice in both readers")


def check(main):
    shapes()
    (ROOT / "build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as work:
        source = straight(main.parent, Path(work))
        for name in ("record_diagnostic", "warn_at"):
            folder = prove(source, name)
            audited(folder)
            if name == "record_diagnostic":
                concrete(folder)
            shutil.rmtree(folder)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    check(Path(sys.argv[1]).resolve())
