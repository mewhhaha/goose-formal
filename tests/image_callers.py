"""Run the callers of the record-image recursion on the tables of its own test.

Run python3 tests/image_callers.py path/to/goals. The folder comes from
gooxedo goals for one of the functions in CALLERS with --wasm -O2. The
recursion, the byte-record loop inside it and the frame-owner walk are
all called from another function here. This checks selected tables, not a
general theorem.
"""
import json
from pathlib import Path
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture, kernel
import record_image
from receiver_tables import check_changes, links, reject_links, replace

CALLERS = ("cg_image_owner", "cg_region_value", "cg_named_array_mode")


def outcomes(name):
    """The answer and the memos written, from an independent reading of the source."""
    byte = lambda i: (i, (i + 1) << 16 | 1)
    # A byte record is an image owner too.
    results = {**record_image.outcomes(), "bytes": (True, [])}
    if name == "cg_image_owner":
        return results
    # The frame-owner walk runs first. It accepts the growing array in
    # plain, and it needs the tail of a record with a cached image answer.
    return {**results, "plain": (True, [byte(14), byte(13)]), "cached": None, "child": None}


def cases(name):
    """The trials of the recursion with the machine statement of this caller."""
    text = (ROOT / "tests" / record_image.CASES).read_text()
    before = text[text.index("def machine("):text.index("def one(")]
    linked = "W.embedded(T.code(),T.leaves(),1n+S.rows(ys),1n+S.rows(xs))"
    keys = "i,i" if name == "cg_named_array_mode" else "i"
    values = f"T.inputs(xs,ys,{keys},f,1n,4n,2n,5n,3n),0n"
    record = "ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs"
    body = (f"W.nested_queries({linked},{values},T.queries(),{record})" if name == "cg_image_owner" else
            f"W.walk_framed(W.embedded({linked},T.queries(),1n+S.rows(ys),1n+S.rows(xs)),{values},{record})")
    text = text.replace(before, f"""def machine(t: R.Trial) -> S.Value:
  match t:
    case R.Run{{+xs,+ys,+i,f}}:
      {body}

""")
    if name != "cg_named_array_mode":
        return text
    # Ask about one type twice, so that an owner of storage gives true.
    return (text.replace("case R.Run{xs,ys,i,f}:", "case R.Run{xs,ys,+i,f}:").replace("Model.run(xs,ys,i,f)", "Model.run(xs,ys,i,i,f)")
            .replace("C.inputs(xs,ys,i,f)", "C.inputs(xs,ys,i,i,f)"))


def indices(target, name):
    """The function indices in one list of the generated target."""
    body, = re.findall(rf"^def {name}\(\) -> List<&2,W\.Immediate>:\n  \[([^\]]*)\]", target, re.M)
    return [int(a) + 128 * int(b) for a, b in re.findall(r"W\.Groups\{(\d+)n, (\d+)n\}", body)]


def bindings(name):
    """The kernel terms must name the same recursion, loops and calls as the module."""
    def check(folder, work, target):
        book, raw, calls, callees, _ = links(folder, work, target)
        looped = {int(i): value == "True" for i, value in
                  re.findall(r"^law (?:field_loop|straight)(\d+):\n  \{W\.looping\(callee\d+\(\)\) == (True|False)\{\}", target, re.M)}
        nested, leaves = indices(target, "queries"), indices(target, "leaves")
        cursors = [i for i, loop in looped.items() if loop and i not in leaves]
        wrappers = [i for i, loop in looped.items() if not loop and i not in nested]
        keys = 2 if name == "cg_named_array_mode" else 1
        root = {"function_index": -1, "parameters": ["i32"] + ["i64"] * keys, "results": ["bool"], "calls": calls,
                "callees": callees, "index_encoding": "uleb2", "nested": nested, "leaves": leaves,
                "cursors": cursors, "wrappers": wrappers}
        assert len(nested) == len(leaves) == 1 and len(cursors) == (name != "cg_image_owner")
        kernel.audit_links(book, raw, root)
        loop, recursion = leaves[0], nested[0]
        without = lambda *drop: {k: v for k, v in root.items() if k not in drop}
        changes = [(book, without(k)) for k in ("nested", "leaves", "cursors", "wrappers")]
        changes += [(book, without("leaves", "cursors", "wrappers"))]
        changes += [(book, dict(root, **change)) for change in [
            {"leaves": []}, {"leaves": nested, "nested": leaves}, {"leaves": [loop, recursion]}, {"nested": [loop]},
            {"leaves": [], "cursors": [loop, *cursors]}, {"wrappers": [loop], "leaves": []}, {"nested": []},
            {"recursive": True}, {"cursor": True}, {"scan": loop}, {"descent": True}, {"results": ["i64"]},
            {"calls": calls[1:]}, {"calls": calls + [[recursion, 2]]}]]
        for law in ("queries", "leaves", f"field__loop{loop}", "straight", f"straight{recursion}",
                    f"direct{recursion}", f"target{recursion}", f"return{recursion}"):
            assert f"\nTarget_3a_{law} : " in book, law
            changes.append((book.replace(f"\nTarget_3a_{law} : ", f"\nTarget_3a_other_{law} : "), root))
        reject_links(raw, changes)
    return check


def variants(name, recursion):
    """Changed instructions in the recursion and in its smallest caller."""
    changed = {"nested", "plain", "variable", "fixed", "child"}
    if name != "cg_image_owner":
        changed -= {"plain", "child"}
    changes = [("recursion stores another memo", str(recursion), "2000 2001 4202 2000 2003 ac10 a913",
                "2000 2001 4201 2000 2003 ac10 a913", changed)]
    if name == "cg_image_owner":
        changes.append(("caller loses the byte record's answer", "", "10a0 1304 7f41 0105", "10a0 1304 7f41 0005", {"bytes"}))
    return lambda _: changes


def check(folder):
    folder = Path(folder)
    functions = json.loads((folder / "capture.json").read_bytes())["functions"]
    capture.replay_rows(folder)
    name = functions[0]["function"]
    assert name in CALLERS
    recursion, = indices((folder / "Target.bend").read_text(), "queries")
    with tempfile.TemporaryDirectory() as work:
        trials = Path(work) / "Trials.bend"
        trials.write_text(cases(name))
        check_changes(trials, outcomes(name), folder, {}, variants(name, recursion), bindings(name))


if __name__ == "__main__":
    check(sys.argv[1])
