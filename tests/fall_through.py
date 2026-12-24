"""Prove, run and change functions with a block that does not end in a return."""
import json
from pathlib import Path
import subprocess

import scan_flags
from changes import checked_rows, reject_wasm
from trusted import capture

ROOT = Path(__file__).resolve().parents[1]
WASM = {
    "plain": [("store another value", "42062105", "42072105"), ("test the other flag", "2008450d00", "2009450d00")],
    "local": [("continue after a return", "420921020c020b", "420921020c010b"), ("test another kind", "4204520d00", "4203520d00")],
    "deep": [("store another value", "420821070b", "420921070b"), ("return the other local", "200621050c010b", "200721050c010b")],
    "last": [("test one flag twice", "2007450d00", "2006450d00")],
}


def statements(nodes, first):
    found = []
    while first >= 0:
        found.append(nodes[first])
        first = found[-1]["next"]
    return found


def verify():
    source = ROOT / "examples/fall_through"
    output = subprocess.check_output(
        [ROOT / "gooxedo", "batch", source / "branches.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([ROOT / "gooxedo", "replay", module, "--require-current", "--check-calls"], check=True)
    rows = json.loads(module.read_bytes())["functions"]
    assert len(rows) == len(WASM)
    for row in rows:
        folder = module.parent / f"function-{row['root']}"
        receipt = json.loads((folder / "receipt.json").read_bytes())
        name = receipt["function"]
        subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
        reject_wasm(folder, receipt, WASM[name], "Target.execution" if name == "local" else "execution")
        ir, root, original = checked_rows(folder)
        nodes = ir["nodes"]
        body = statements(nodes, nodes[nodes[root]["right"]]["first"])
        block = next(n for n in body if n["kind"] == 27 and n["third"] == -1
                     and statements(nodes, nodes[n["right"]]["first"])[-1]["kind"] != 33)
        inside = statements(nodes, nodes[block["right"]]["first"])
        changes = []
        if len(inside) > 1:
            changes.append((nodes[block["right"]], "first", inside[1]["id"]))
        if block["next"] != body[-1]["id"]:
            changes += [(inside[-1], "next", body[-1]["id"]), (block, "next", body[-1]["id"])]
        # These links make other programs, some of them valid.
        for node, key, link in changes:
            prior, node[key] = node[key], link
            try:
                assert capture.capture_root(ir, root).definitions != original.definitions, (name, key)
            except ValueError:
                pass
            finally:
                node[key] = prior


def refused(work, compiler):
    """A tail that would grow without bound. Only the general rule reads a loop in a tail."""
    many = "\n".join(f"    if b {{ x = {i}; y = {i + 1}; }}" for i in range(16))
    bad = work / "falls.goose"
    bad.write_text(f"""struct State {{ used: i64, extra: i64 }}
fn loops(s: const u8[:], b: bool) -> i64 {{
    var x = 1; var y = 2;
    if b {{ x = 3; y = 4; }}
    var i = 0;
    while i < s.len && s[i] == ' ' {{ i++; }}
    return i;
}}
fn grows(a: i64, b: bool) -> i64 {{
    var x = a; var y = a;
{many}
    if b {{ return y; }}
    return x;
}}
struct Row {{ a: i64, b: i64 }}
struct Table {{ rows: Row[>..]&, used: i64 }}
fn fills(t: Table&, a: i64, b: bool) -> i64 {{
    var x = a; var y = a;
{many}
    t.used = x;
    return y;
}}
fn end(a: i64, b: bool, c: bool) -> i64 {{
    var x = a; var y = 2;
    if b {{ y = 3; if c {{ x = 5; y = 6; }} }}
    return x + y;
}}
fn both(a: i64, b: bool, c: bool, d: bool) -> i64 {{
    var x = a; var y = 2;
    if b {{ if c {{ x = 5; y = 6; }} if d {{ return y; }} }}
    return x;
}}
fn add(t: Table&, a: i64) -> i64 {{ let i = t.rows.len; t.rows.push(Row {{ a: a, b: a }}); return i; }}
fn inside(t: Table&, a: i64, b: bool) -> i64 {{ var x = a; if b {{ let i = add(t, a); x = i; }} return x; }}
fn before(t: Table&, a: i64, b: bool, c: bool) -> i64 {{
    var x = a; var y = a;
    if c {{ let i = add(t, a); return i; }}
    if b {{ x = 1; y = 2; }}
    if c {{ return x; }}
    return y;
}}
fn shadows(a: i64, b: bool, c: bool) -> i64 {{
    let x = a;
    if b {{ let x = 7; if c {{ return x; }} let y = x; if y == a {{ return 3; }} }}
    return x;
}}
""")
    ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", bad]))

    def root(name):
        found, = [n["id"] for n in ir["nodes"] if n["kind"] == 3 and ir["tokens"][n["token"]]["text"] == name]
        return found

    for name in ("shadows", "end", "both"):
        goals = subprocess.check_output([ROOT / "gooxedo", "goals", bad, name, "--wasm", "-O2"], stderr=subprocess.DEVNULL, text=True)
        scan_flags.translated(Path(goals.strip()))
    for name, why in (("loops", "loop in returning guard"), ("grows", "too many paths behind a branch"),
                      ("fills", "too many paths behind a branch")):
        try:
            capture.capture_root(ir, root(name))
        except ValueError as exc:
            assert why in str(exc), exc
        else:
            raise AssertionError(f"accepted {name}")
        run = subprocess.run([ROOT / "gooxedo", "model", bad, name], capture_output=True, text=True)
        assert run.returncode == (0 if name == "loops" else 1) and "Traceback" not in run.stderr, run.stderr
    # The rule for writers of one record reads these one statement at a time.
    for name in ("inside", "before"):
        assert capture.capture_root(ir, root(name)).reading == "=", name
        subprocess.run([ROOT / "gooxedo", "model", bad, name], check=True, stdout=subprocess.DEVNULL)
    print("refused unbounded copies behind a branch")
