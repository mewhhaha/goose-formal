"""Check proofs that leave open for which inputs the source has an answer (`--partial`)."""
import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture, kernel, modulecheck  # noqa: E402

SOURCE = """fn find_byte(s: const u8[:], wanted: i64) -> i64 {
    for c, i in s { if (c as i64) == wanted { return i; } }
    return 0;
}
fn main() { print(find_byte("abc", 98)); }
"""

WALK = """struct Root { frame: i64 }
struct Alt { root: i64, next: i64 }
struct Sets { roots: Root[>..]&, alts: Alt[>..]&, marks: i64[>..]& }
fn walk(s: const Sets&, first: i64) -> i64 {
    var last: i64 = -1; var at = first;
    while at >= 0 { let frame = s.roots[s.alts[at].root].frame; if frame >= 0 { last = frame; } at = s.alts[at].next; }
    return last;
}
fn note(roots: Root[>..]&, frame: i64) { roots.push(Root { frame: frame }); }
fn grow(s: Sets&) { for r in s.roots { if r.frame > 0 { note(s.roots, 0); } } }
fn keep(s: Sets&) { for r in s.roots { if r.frame > 0 { print(r.frame); } } }
fn empty(s: Sets&) { for r in s.roots { if r.frame > 0 { s.roots.clear(); } } }
fn shorten(s: Sets&) { for r in s.roots { if r.frame > 0 { s.roots.pop(); } } }
fn keep_marks(s: Sets&) { for m, i in s.marks { if m > i { print(m); } } }
fn empty_marks(s: Sets&) { for m in s.marks { if m > 0 { s.marks.clear(); } } }
fn shorten_marks(s: Sets&) { for m in s.marks { if m > 0 { s.marks.pop(); } } }
fn grow_marks(s: Sets&) { for m in s.marks { if m > 0 { s.marks.push(m); } } }
fn search(s: const Sets&, frame: i64) -> i64 {
    var low = 0; var high = s.roots.len;
    while low < high {
        let middle = (low + high) / 2; let other = middle + 1;
        if s.marks[0] < s.roots[other - 1].frame { low = other; } else { high = middle; }
        if s.alts[middle].next == frame { break; }
    }
    return low;
}
fn main() { }
"""


# The code compares with the word that the constant stands for.
CONSTANT = """let LOW: i64 = -%d;
fn above(xs: const i64[:], at: i64) -> i64 { if xs[at] < LOW { return 0; } if xs[at] == LOW { return 1; } return 2; }
fn main() { print(above([3, -5], 0)); }
"""


def command(*args):
    result = subprocess.run([sys.executable, ROOT / "gooxedo", *args], capture_output=True, text=True)
    return result.returncode, result.stdout + result.stderr


def refused(label, reason, *args):
    code, out = command(*args)
    assert code and reason in out, f"{label}: expected a refusal with {reason!r}\n{out[-1500:]}"


def below(nodes, starts):
    """The nodes of the given declarations, without what follows them."""
    found, pending = {}, list(starts)
    while pending:
        i = pending.pop()
        if i in nodes and i not in found:
            found[i] = nodes[i]
            pending += [nodes[i][k] for k in ("left", "right", "first", "third")]
            if i not in starts:
                pending.append(nodes[i]["next"])
    return found


def loop_of(nodes, function):
    loop, = (n for n in below(nodes, [function["id"]]).values() if n["kind"] == 29)
    return loop


def walks(work):
    """A walk along links is limited by the table of the links, and a visited table keeps its length."""
    source = work / "walk.goose"
    source.write_text(WALK)
    ir = json.loads(subprocess.check_output([os.environ.get("GOOSEW", "goosew"), "--library", "--check", "--dump-ir", source]))
    tokens = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {tokens[n["token"]]: n for n in ir["nodes"] if n["kind"] == 3}
    found = capture.capture_root(ir, roots["walk"]["id"], general=True).evidence["functions"][0]["loops"]
    assert found == [{"limit": ["rows", 0, 1], "loops": []}], found
    # In a search the index is a name from each round. The first table that it reads that way gives the limit.
    found = capture.capture_root(ir, roots["search"]["id"], general=True).evidence["functions"][0]["loops"]
    assert found == [{"limit": ["rows", 0, 0], "loops": []}], found
    nodes = {n["id"]: n for n in ir["nodes"]}
    loop = loop_of(nodes, roots["grow"])
    field = nodes[loop["left"]]["symbol"]
    # The array goes to the helper under another name.
    given = nodes[roots["note"]["first"]]
    views = {given["symbol"]: (field, given["type_id"])}
    assert kernel.grows_inside(loop, field, nodes, tokens, views)
    assert not kernel.grows_inside(loop, -1, nodes, tokens, views)

    # The replay check also refuses a visit that only makes its table shorter.
    types = {t["id"]: t for t in ir["types"]}
    records = [types[t["id"]]["declaration"] for t in ir["types"] if t["kind"] == 8 and t["declaration"] >= 0]

    def layout(name):
        shown = below(nodes, [roots[name]["id"], *records])
        visited = nodes[loop_of(nodes, roots[name])["left"]]
        return kernel.table_layout(visited["symbol"], shown, tokens, types, outer=types[visited["type_id"]])

    layout("keep")
    # A visit reads the numbers of an array.
    assert [c["type"] for c in layout("keep_marks")["columns"]] == [5]
    for name in ("empty", "shorten", "empty_marks", "shorten_marks", "grow_marks"):
        try:
            layout(name)
        except ValueError as error:
            assert "a visited table changes" in str(error), error
        else:
            raise AssertionError(f"accepted {name}, which changes the table it visits")


def constants(work):
    """A named constant can be minus a power of two, and nothing else below zero."""
    source = work / "constant.goose"
    flags = ("verify", source, "above", "--auto", "--partial", "--wasm", "-O2")
    for magnitude in (1 << 31, 1 << 62):
        source.write_text(CONSTANT % magnitude)
        code, out = command(*flags)
        assert code == 0, f"{magnitude}: {out[-3000:]}"
    for magnitude in (1, 2, 1 << 62, 3, (1 << 31) + 1, (1 << 62) - 1):
        source.write_text(CONSTANT % magnitude)
        ir = json.loads(subprocess.check_output([os.environ.get("GOOSEW", "goosew"), "--library", "--check", "--dump-ir", source]))
        texts = {t["id"]: t["text"] for t in ir["tokens"]}
        root = next(n["id"] for n in ir["nodes"] if n["kind"] == 3 and texts[n["token"]] == "above")
        exponent = magnitude.bit_length() - 1
        try:
            tree = "".join(capture.capture_root(ir, root).definitions)
        except ValueError as error:
            assert magnitude != 1 << exponent and "minus a power of two" in str(error), (magnitude, error)
        else:
            assert magnitude == 1 << exponent and f"G.Boundary{{True{{}}, {exponent}n}}" in tree, (magnitude, tree)
    source.write_text(CONSTANT % 3)
    refused("the constant -3", "unsupported global", *flags)
    print("Checked named constants that are minus a power of two, and refused others")


def check(work):
    walks(work)
    constants(work)
    source = work / "find.goose"
    source.write_text(SOURCE)
    flags = ("verify", source, "find_byte", "--auto", "--general", "--wasm", "-O2")
    code, out = command(*flags, "--partial")
    assert code == 0, out[-3000:]
    folder = Path(next(line for line in out.splitlines() if line.endswith("/receipt.json"))).parent
    record = json.loads((folder / "receipt.json").read_bytes())
    assert record["partial"] is True and "contracts" not in record

    # The archived theorem is the weaker one. No receipt can present it as the usual one.
    def audit(name="find_byte", **options):
        return kernel.audit(folder, record["wasm"], record["signature"], name, record.get("contracts"), **options)

    audit(partial=True)
    for label, options in {"as a proof for all inputs": {}, "beside a stated result": dict(partial=True, post=["==", "result", 1])}.items():
        try:
            audit(**options)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted a partial proof {label}")

    for label, reason, change in (
        ("no mark", "unexpected Safety_3a_total statement", lambda r: r.pop("partial")),
        ("a false mark", "invalid mark of a partial proof", lambda r: r.update(partial=False)),
        ("a condition", "invalid mark of a partial proof", lambda r: r.update(contracts={"requires": True})),
    ):
        changed = work / label.replace(" ", "_")
        shutil.copytree(folder, changed)
        altered = json.loads(json.dumps(record))
        change(altered)
        (changed / "receipt.json").write_text(json.dumps(altered))
        refused(f"a receipt with {label}", reason, "replay", changed / "receipt.json")

    code, out = command("replay", folder / "receipt.json")
    assert code == 0, out[-3000:]
    plan = work / "plan.json"
    plan.write_text(json.dumps([{"function": "find_byte", "auto": True, "general": True, "partial": True}]))
    refused("a partial member in a check of calls", "has no statement of when there is an answer",
            "batch", source, plan, "--wasm", "-O2", "--check-group")
    printed = io.StringIO()
    entry = {"function": "find_byte", "root": 0, "requires": None}
    with contextlib.redirect_stdout(printed):
        modulecheck.summarize({"functions": [entry, {**entry, "partial": True}], "wasm": False, "source": "find.goose"})
    assert printed.getvalue() == (
        "Checked 1/2 implemented top-level functions in find.goose\n1 without and 0 with entry preconditions\n"
        "1 more without a statement of when there is an answer, not counted\n"), printed.getvalue()
    conditions = work / "conditions.json"
    conditions.write_text("[]")
    refused("a condition", "--partial takes --auto", *flags, "--partial", "--contracts", conditions)
    print("Checked a proof without the total statement, and rejected its receipt as a full proof")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as folder:
        check(Path(folder))
