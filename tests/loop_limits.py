"""Run compiled loops with a limit for each of them, and refuse limits that do not fit."""
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from tools import extractor
from trusted import capture, loops, wasm
from trusted.layout import layout


def compiled(goosew, source, wanted=None):
    """Quote functions of a library with their callees, by name. A callee comes before its caller."""
    with tempfile.TemporaryDirectory() as tmp:
        binary, stats = Path(tmp) / "Module.wasm", Path(tmp) / "Stats.json"
        subprocess.run([goosew, "--library", "-O2", source, "--wasm-stats", stats, "-o", binary],
                       check=True, stdout=subprocess.DEVNULL)
        module = layout(binary.read_bytes())
        names = [f["name"] for f in json.loads(stats.read_text())["function_names"]]
    codes = {}

    def quote(i):
        if i not in codes:
            reader, signature, _ = module.body(i)
            codes[i] = None
            try:
                quoted = wasm.sequence(reader, quote), len(signature[0])
            except ValueError:
                # The handler of a failed check has no rules. A call of it stops the run.
                if wanted is None or i in index.values():
                    raise
                quoted = None
            del codes[i]
            codes[i] = quoted
        return codes[i] and codes[i][1]

    index = {name: module.imported + i for i, name in enumerate(names) if wanted is None or name in wanted}
    for i in index.values():
        quote(i)
    return index, {i: quoted[0] for i, quoted in codes.items() if quoted}


def trips(*items):
    """Limits as nested pairs of a count and the loops inside."""
    out = "W.NoTrips{}"
    for item in reversed(items):
        if item == "kept":
            out = f"W.Kept{{{out}}}"
            continue
        count, inside = item
        out = f"W.Trip{{{count}n, {trips(*inside)}, {out}}}"
    return out


def forwarded_literals(goosew):
    """A comparison in a helper receives its fixed text from the outer call."""
    source = r"""
fn main() {}
fn equal(a: const u8[:], b: const u8[:]) -> bool {
    if a.len != b.len { return false; }
    for i in 0..a.len {
        if a[i] != b[i] { return false; }
    }
    return true;
}
fn compare(x: const u8[:], text: const u8[:]) -> bool {
    return equal(x[0..x.len], text);
}
"""
    values = {"blank": "", "encoded": r"α\n", "last": "x" * loops.LITERAL, "longer": "x" * (loops.LITERAL + 1)}
    for name, value in values.items():
        source += f'fn {name}(x: const u8[:]) -> bool {{ return compare(x, "{value}"); }}\n'
    source += r"""
fn varied(x: const u8[:]) -> bool {
    return compare(x, "inline") || compare(x, "checkfree") || compare(x, "trusted") || compare(x, "coro");
}
"""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "forward.goose"
        path.write_text(source)
        data = subprocess.check_output([goosew, "--library", "--check", "--dump-ir", path])
    lookup = capture.Selector(json.loads(data))
    equal = lookup.select("equal", None, 0)["id"]

    def limits(name):
        cap = lookup.capture(name, general=True)
        root = lookup.select(name, None, 0)["id"]
        model = subprocess.check_output([*extractor.command(len(data)), name, cap.reading + str(root)], input=data)
        # Both readers count the bytes of the argument that stays
        # fixed, even though the loop indexes the first argument.
        assert model.count(b"S.visits(v1)") == 1 and b"S.visits(v0)" not in model
        return capture.query_loops(cap.evidence["functions"])[1][equal]

    for name, n in (("blank", 0), ("encoded", 3), ("last", loops.LITERAL)):
        assert limits(name) == [(("sum", ("literal", n), ("literal", 1)), [])]
    assert limits("compare") == [(("bytes", 1), [])]

    # Repeated calls into the same wrapper have one checked body.
    # Copies take the length at each call and get a final exit test.
    wrapper = lookup.select("compare", None, 0)["id"]
    funcs = lookup.capture("varied", general=True).evidence["functions"]
    def write(copied):
        return loops.write_limits(
            {"width": 1, "callees": [], "copied": copied}, *capture.query_loops(funcs),
            call=lambda name, *args: (name, *args), number=lambda n, term: n,
            plus=lambda a, b: a + b)[1]
    expected = ("W.NoTrips",)
    for length in (4, 7, 9, 6):
        expected = ("W.Trip", length + 1, ("W.NoTrips",), expected)
    assert write([(wrapper, 1), (equal, 1)]) == expected
    assert write([]) == ("W.NoTrips",)
    for bad in (-1, True, loops.LITERAL + 1):
        changed = copy.deepcopy(funcs)
        changed[0]["loops"][1]["literal"] = bad
        try:
            capture.query_loops(changed)
        except ValueError as exc:
            assert "invalid literal" in str(exc), exc
        else:
            raise AssertionError("accepted an invalid call width")
    try:
        write([(wrapper, 2), (equal, 1)])
    except ValueError as exc:
        assert "expected copied text scans" in str(exc), exc
    else:
        raise AssertionError("accepted a different number of copied loops")

    try:
        limits("longer")
    except ValueError as exc:
        assert "the slice is not an input" in str(exc), exc
    else:
        raise AssertionError("used a literal beyond the limit")


def forwarded_integers(goosew):
    """Match the named argument at the callee's length position."""
    source = """
struct Holder { marker: i64 }
fn main() {}
fn find(key: i64, data: const i64[:]) -> i64 {
    for k in 0..data.len { if data[k] == key { return k; } }
    return -1;
}
fn first(list: const i64[:], key: i64) -> i64 { return find(key, list); }
fn second(keys: const i64[:], data: const i64[:]) -> i64 { return find(keys[0], data); }
fn with_record(s: const Holder&, key: i64, data: const i64[:]) -> i64 {
    if key < 0 { return s.marker; }
    return find(key, data);
}
fn nested(list: const i64[:], key: i64) -> i64 { return first(list, key); }
fn text(data: const i64[:], label: const u8[:]) -> i64 {
    if data.len != label.len { return -1; }
    for k in 0..data.len { if data[k] == 0 { return k; } }
    return label.len;
}
fn caller(label: const u8[:], data: const i64[:]) -> i64 { return text(data, label); }
"""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "integer.goose"
        path.write_text(source)
        data = subprocess.check_output([goosew, "--library", "--check", "--dump-ir", path])
    lookup = capture.Selector(json.loads(data))

    from proof_loops import forwarded_integer_scan

    def limit(name, kind, i):
        cap = lookup.capture(name, general=True)
        assert forwarded_integer_scan(cap) == (kind == "rows")
        caller, called = cap.evidence["functions"]
        assert called["loops"] == [{"limit": ["length", 1], "loops": [], "bound": ["length", i]}]
        _, helpers = capture.query_loops([caller, called])
        assert helpers == {called["root"]: [((kind, i), [])]}

    limit("first", "rows", 0)
    limit("second", "rows", 1)
    limit("with_record", "rows", 2)
    # The earlier byte limit of a compared pair still takes precedence.
    limit("caller", "bytes", 0)
    through = lookup.capture("nested", general=True)
    assert not forwarded_integer_scan(through)
    try:
        capture.query_loops(through.evidence["functions"])
    except ValueError as exc:
        assert "the slice is not an input" in str(exc), exc
    else:
        raise AssertionError("borrowed an integer limit through another caller")


def fixture(goosew):
    forwarded_literals(goosew)
    forwarded_integers(goosew)
    index, codes = compiled(goosew, Path(__file__).with_suffix(".goose"))
    nesting = {"subset": [[[]]], "both": [[], []], "paired": [[[], []]], "blend": [[]], "shifts": [[]],
               "only": [[]], "alike": [[], []], "mostly": [[]], "apart": []}
    assert {name: loops.compiled_shape(codes[i]) for name, i in index.items()} == nesting

    def ints(*slices):
        locals_ = "W.BaseLocals{}"
        for i, xs in enumerate(slices):
            rows = ", ".join(f"[{x}n]" for x in xs)
            slot = f"W.Rows{{{(i + 1) * 4096}n, 4n, W.Column{{0n, 0n, W.Dword{{}}, W.Unknown{{}}}}, [{rows}]}}"
            locals_ = f"W.SetAt{{{i}n, {slot}, {locals_}}}"
        return locals_

    def words(*values):
        locals_ = "W.BaseLocals{}"
        for i, x in enumerate(values):
            locals_ = f"W.SetAt{{{i}n, W.Long{{{x}n}}, {locals_}}}"
        return locals_

    def blend(xs):
        p = list(range(1, 14))
        for x in xs:
            p = [*p[1:], p[0] + x]
        return f"S.word({p[0] * 3 + p[1] * 5 + p[12] * 7 + p[11]}n)"

    yes, no, fault = "S.bit(True{})", "S.bit(False{})", "S.Fault{}"
    target = f"W.Groups{{{index['mostly'] & 127}n, {index['mostly'] >> 7}n}}"
    mostly = lambda *items: f"W.Callee{{{target}, {loops.local_width(codes[index['mostly']])}n, {trips(*items)}, W.NoCallee{{}}}}"
    last = f"W.SetAt{{2n, W.Full32{{5n}}, {ints([1, 5], [2, 5, 6])}}}"
    cases = [
        ("subset", ints([3, 4], [4, 7, 3]), trips((3, [(4, [])])), yes),
        ("subset", ints([3, 5], [4, 7, 3]), trips((3, [(4, [])])), no),
        ("subset", ints([], []), trips((1, [(1, [])])), yes),
        ("subset", ints([3, 4], [4, 7, 3]), trips((9, [(9, [])])), yes),
        # One round too few, for the outer and the inner loop.
        ("subset", ints([3, 4], [4, 7, 3]), trips((2, [(4, [])])), fault),
        ("subset", ints([3, 4], [4, 7, 3]), trips((3, [(2, [])])), fault),
        # A loop without a limit gets no round. A limit without a loop has no effect.
        ("subset", ints([3, 4], [4, 7, 3]), trips(), fault),
        ("subset", ints([3, 4], [4, 7, 3]), trips((9, [])), fault),
        ("subset", ints([3, 4], [4, 7, 3]), trips((9, [(9, [])]), (9, [])), yes),
        ("subset", ints([3, 4], [4, 7, 3]), trips((9, [(9, [(9, [])])])), yes),
        ("subset", ints([3, 4], [4, 7, 3]), trips((9, []), (9, [])), fault),
        # Each loop has its own limit, in the order of the code.
        ("both", last, trips((2, []), (2, [])), yes),
        ("both", last, trips((1, []), (4, [])), fault),
        ("both", last, trips((4, []), (1, [])), fault),
        ("paired", ints([0, 8, 2, 6], [6, 2], [9, 7, 6]), trips((4, [(3, []), (4, [])])), yes),
        ("paired", ints([0, 8, 2], [6, 2], [9, 7, 6]), trips((4, [(3, []), (4, [])])), no),
        ("paired", ints([0, 8, 2], [6, 2], [9, 7, 6]), trips((4, [(4, []), (3, [])])), fault),
        ("blend", ints([]), trips((1, [])), blend([])),
        ("blend", ints([5, 9, 2]), trips((4, [])), blend([5, 9, 2])),
        ("blend", ints(range(1, 21)), trips((21, [])), blend(range(1, 21))),
        ("shifts", words(7, 9), trips((65, [])), "S.word(16n)"),
        ("shifts", words(7, 9), trips((6, [])), "S.word(16n)"),
        ("shifts", words(7, 9), trips((5, [])), fault),
        ("alike", ints([3, 3], [1, 3]), trips((3, []), (3, [])), yes),
        # A kept loop runs under the rules for loops in a callee.
        ("alike", ints([3, 3], [1, 3]), trips("kept", "kept"), yes),
        ("alike", ints([3, 3], [1, 4]), trips((3, []), "kept"), no),
        ("alike", ints([3, 3], [1, 3]), trips("kept", (2, [])), fault),
        ("alike", ints([3, 3], [1, 3]), trips("kept"), fault),
        ("apart", ints([3, 4, 5], [2, 1, 5]), (trips(), mostly((4, []))), no),
        ("apart", ints([1, 2, 5], [9, 1, 2]), (trips(), mostly((4, []))), yes),
        ("apart", ints([3, 4, 5], [2, 1, 5]), (trips(), mostly((3, []))), fault),
        ("apart", ints([3, 4, 5], [2, 1, 5]), (trips(), mostly((9, []), (9, []))), no),
        ("apart", ints([3, 4, 5], [2, 1, 5]), (trips(), mostly()), fault),
    ]
    parts = ["import Base\nimport ./Semantics.bend as S\nimport ./Wasm.bend as W\n"]
    order = [i for i in codes if i not in index.values()] + [index[n] for n in ("mostly", *(k for k in index if k != "mostly"))]
    parts += [f"def callee{i}() -> W.Code:\n  {codes[i]}\n" for i in order]
    # A round forgets the locals above the width.
    short = f"W.looped(callee{index['blend']}(), {ints([5, 9])}, 4096n, 9n, {trips((3, []))}, W.NoCallee{{}})"
    parts.append(f"law width: {{{short} == {fault} : S.Value}}\ndef width(): {{==}}\n")
    for i, (name, locals_, limits, value) in enumerate(cases):
        limits = limits if isinstance(limits, tuple) else (limits, "W.NoCallee{}")
        run = f"W.looped(callee{index[name]}(), {locals_}, 4096n, {loops.local_width(codes[index[name]])}n, {', '.join(limits)})"
        parts.append(f"law case{i}: {{{run} == {value} : S.Value}}\ndef case{i}(): {{==}}\n")
    with tempfile.TemporaryDirectory() as tmp:
        for path in (ROOT / "src").glob("*.bend"):
            (Path(tmp) / path.name).write_bytes(path.read_bytes())
        (Path(tmp) / "Cases.bend").write_text("\n".join(parts))
        result = subprocess.run(["bend", "Cases.bend"], cwd=tmp, capture_output=True, text=True)
        assert result.returncode == 0 and "ALL PROOFS CHECK" in result.stdout, (result.stdout + result.stderr)[:2000]
    print(f"Ran {len(cases) + 1} compiled loops with their limits")
    evidence()


def evidence():
    """Accept only limits that depend on the inputs of the query."""
    record = {"id": 40, "element": 30}
    root = {"root": 1, "slots": [0, 1], "projected": record, "loops": [
        {"limit": ["rows", 0, 2], "loops": [{"limit": ["sum", ["length", 1], ["literal", 65]], "loops": []}]}]}
    callee = {"root": 2, "slots": [3], "projected": record, "loops": [{"limit": ["rows", 3, 2], "loops": []}]}
    observed, lengths = {(0, 2): 1}, {1: ("bytes", 4)}
    check = lambda *functions: loops.loop_limits(functions, observed, lengths)
    limits = [(("rows", 1), [(("sum", ("bytes", 4), ("literal", 65)), [])])]
    assert check(root, callee) == (limits, {2: [(("rows", 1), [])]})
    # The callee can borrow the same record read-only.
    assert check(root, {**callee, "projected": {**record, "id": 41}}) == check(root, callee)
    assert check({k: v for k, v in root.items() if k != "loops"}) is None
    assert loops.source_shape(root["loops"], {}) == [[[]]]

    # A callee's loop over a slice takes its limit from the call.
    across = {"root": 2, "slots": [3, 4], "loops": [{"limit": ["length", 0], "loops": [], "bound": ["length", 1]}]}
    assert check(root, across) == (limits, {2: [(("bytes", 4), [])]})
    across["loops"][0]["bound"] = ["rows", 0, 2]
    assert check(root, across) == (limits, {2: [(("rows", 1), [])]})
    assert loops.loop_limits((root, across), observed, lengths, {1})[1] == {2: [(("bytes", 1), [])]}
    stepping = {**root, "emission": {"steps": True}}
    assert check(stepping, across) == check(root, across)

    # The compiler copies one callee into the root. It has limits of its own
    # or keeps its loops.
    calling = {**root, "loops": [{"callee": 2}, *root["loops"], {"callee": 3}]}
    other = {"root": 3, "slots": [4]}
    assert loops.source_shape(calling["loops"], {2: [[]], 3: [[[]], []]}) == [[], [[]], [[]], []]
    write = lambda *copied: loops.write_limits(
        {"width": 7, "callees": [], "copied": copied}, *check(calling, callee, other),
        call=lambda name, *args: f"{name}({','.join(args)})", number=lambda n, term: f"{n}" + (f"+{term}" if term else ""),
        plus=lambda a, b: f"{a}+{b}")
    main = "W.Trip(1+S.rows(input1),W.Trip(1+S.count(input4)+65,W.NoTrips(),W.NoTrips()),"
    assert write() == ("7", main + "W.NoTrips())", "W.NoCallee()")
    assert write([2, 1], [3, 2])[1] == ("W.Trip(1+S.rows(input1),W.NoTrips()," + main + "W.Kept(W.Kept(W.NoTrips()))))")

    # A query that calls itself up to a limit brings the table of that limit.
    query = {"root": 4, "slots": [5], "projected": record, "deep": {"table": 2}, "walk": [5, 2]}
    assert check({**root, "walk": [0, 2]}, callee, query) == check(root, callee)

    def refuse(change, where=0, functions=(root, callee)):
        functions = copy.deepcopy([*functions])
        change(functions[where])
        try:
            check(*functions)
        except ValueError as error:
            assert str(error).startswith("loop limits: "), error
        else:
            raise AssertionError("accepted invalid loop limits")

    def limit(value):
        return lambda f: f["loops"][0].update(limit=value)

    wrong = [["rows", 0, 3], ["rows", 1, 2], ["rows", 0], ["length", 0], ["length", 2], ["literal", 66], ["literal", -1],
             ["literal", True], ["sum", ["literal", 1]], ["steps", 1], [], 65, None]
    for value in wrong:
        refuse(limit(value))
    for value in (["rows", 0, 2], ["length", 1]):  # another function's slot
        refuse(limit(value), where=1)
    deep = ["literal", 1]
    for _ in range(9):
        deep = ["sum", deep, ["literal", 1]]
    refuse(limit(deep))
    refuse(lambda f: f["loops"][0].pop("loops"))
    refuse(lambda f: f["loops"][0].update(bound=1))
    refuse(lambda f: f["loops"][0].update(bound=["length", 1]))  # the checked function has inputs of its own
    for value in (["rows", 0, 3], ["length", 0], ["steps", 1], [], None):
        refuse(lambda f: f["loops"][0].update(bound=value), where=1, functions=(root, across))
    refuse(lambda f: f.update(emission={"steps": False}))
    refuse(lambda f: f["loops"].append({"callee": 4}))
    refuse(lambda f: f.update(loops={}))
    refuse(lambda f: f.update(projected={"id": 41, "element": 31}), where=1)
    for key in ("rounds", "fold", "writer"):
        refuse(lambda f: f.update({key: {"id": 1}}))
        refuse(lambda f: f.update({key: {"id": 1}}), where=1)
    refuse(lambda f: f.update(walk=[0, 2]))
    refuse(lambda f: f.update(walks=[[0, 2], [0, 3]]), functions=(root, callee, query))
    refuse(lambda f: f.update(deep={"table": 2}), functions=(root, callee, query))
    refuse(lambda f: f.update(loops=[]), where=2, functions=(root, callee, query))
    refuse(lambda f: f.update(walk=[3, 2]), where=1, functions=(root, callee, query))
    for key in ("stores", "resized", "lists", "counter_loop", "span", "rounds"):
        refuse(lambda f: f.update({key: 0}), where=2, functions=(root, callee, query))
    print("Refused 37 lists of loop limits")


if __name__ == "__main__":
    fixture(os.environ["GOOSEW"])
