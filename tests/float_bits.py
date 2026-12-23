"""The bits of a floating-point value, read back from the bytes of a one-element array."""
import json
from pathlib import Path
import subprocess
import sys

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from tools import extractor
from trusted import capture, wasm


SOURCE = """fn bits(value: f64) -> i64 {
    let values: f64[1] = [value];
    let bytes = bytes_of(values);
    var bits: u64 = 0;
    for i in 0..8 { bits |= (bytes[i] as u64) << (i * 8); }
    return bits as! i64;
}
fn main() { print(bits(1.5)); }
"""


def shapes(work, compiler):
    """Both readers of the source take the same loops and arrays, and no others."""
    source = work / "float_bits.goose"

    def captured(text):
        source.write_text(text)
        raw = subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", source])
        ir = json.loads(raw)
        root = next(n["id"] for n in ir["nodes"] if n["kind"] == 3 and ir["tokens"][n["token"]]["text"] == "bits")
        run = subprocess.run([*extractor.command(len(raw)), "bits", str(root)], input=raw, capture_output=True)
        try:
            tree = "\n".join(map(str, capture.capture(ir, "bits").definitions))
        except ValueError as exc:
            assert run.returncode, "only the extractor accepted\n" + text
            return None, str(exc)
        assert run.returncode == 0, run.stderr.decode() + text
        return tree, run.stdout.decode()

    loop = "for i in 0..8 {"
    update = "bits |= (bytes[i] as u64) << (i * 8);"
    declared, view = "let values: f64[1] = [value];", "let bytes = bytes_of(values);"
    for trips, old, new in [
        (8, loop, loop), (1, loop, "for i in 0..1 {"), (16, loop, "for i in 0..16 {"),
        (8, "value: f64", "value: f32"), (8, update, update + " bits += 1;"),
    ]:
        text = SOURCE.replace(old, new)
        if "f32" in new:
            text = text.replace("f64[1]", "f32[1]")
        tree, model = captured(text)
        assert tree is not None, model
        assert tree.count("G.FloatBytes{") == model.count("S.float_bytes(") >= 1
        assert tree.count("S.ShiftLeft{") == model.count("S.ShiftLeft{") == trips, (trips, tree, model)
    # A function with the name of the builtin is an ordinary call.
    tree, model = captured("fn bytes_of(x: i64) -> i64 { return x; }\nfn bits(x: i64) -> i64 { return bytes_of(x); }\n"
                           "fn main() { print(bits(1)); }\n")
    assert tree is not None and "FloatBytes" not in tree and "float_bytes" not in model
    # Here the array is gone when the caller reads the bytes. The compiler
    # refuses this only in functions that a program reaches.
    leak = "fn bits(value: f64) -> const u8[:] { let values: f64[1] = [value]; return bytes_of(values); }\n"
    for text in (leak + "fn main() { print(1); }\n",
                 leak.replace("bits(", "view(") + "fn bits(x: f64) -> i64 { return view(x)[0] as i64; }\nfn main() { print(1); }\n"):
        tree, reason = captured(text)
        assert tree is None and "no view as the result" in reason, reason
    wrong = {
        "too many trips": (loop, "for i in 0..17 {"),
        "another start": (loop, "for i in 1..8 {"),
        "a trip that can leave": (update, "if i == 3 { break; } " + update),
        "a local in the loop": (update, "let k = i; " + update),
        "two values": (declared, "let values: f64[2] = [value, value];"),
        "integers": (declared, "let values: i64[1] = [value as! i64];"),
        "an array that can change": (declared, "var values: f64[1] = [value];"),
        "a changed array": (declared + "\n    " + view,
                            "var values: f64[1] = [value];\n    " + view + "\n    values[0] = 1.0;"),
        "a copy of the array": (view, "let other = values; let bytes = bytes_of(other);"),
        "a value read from the array": ("return bits as! i64;", "if values[0] == 1.0 { return 0; } return bits as! i64;"),
    }
    for name, (old, new) in wrong.items():
        text = SOURCE.replace(old, new)
        assert text != SOURCE, name
        tree, reason = captured(text)
        assert tree is None, f"accepted {name}"
        print("reject", name, reason)
    print("Captured 5 loops over the bytes of a value and rejected", len(wrong), "other shapes")


def source_checks(folder):
    ir, root, original = checked_rows(folder)
    nodes, tokens = ir["nodes"], ir["tokens"]
    values = nodes[nodes[nodes[root]["right"]]["first"]]
    view = nodes[values["next"]]
    total = nodes[view["next"]]
    loop = nodes[total["next"]]
    literal, call = nodes[values["right"]], nodes[view["right"]]
    argument, builtin = nodes[call["first"]], nodes[call["left"]]
    span, counter = nodes[loop["left"]], nodes[loop["first"]]
    update = nodes[nodes[loop["right"]]["first"]]
    array = ir["types"][values["type_id"]]
    reject_ir(ir, root, [
        (literal, "type_id", 12), (nodes[literal["first"]], "type_id", 10), (nodes[literal["first"]], "next", argument["id"]),
        (array, "count", 2), (array, "element", 9), (array, "storage", 1), (array, "size", 16),
        (argument, "symbol", total["symbol"]), (argument, "type_id", 12), (builtin, "symbol", total["symbol"]),
        (tokens[ir["symbols"][call["symbol"]]["name_token"]], "text", "len"),
        (span, "integer", 18), (nodes[span["left"]], "integer", 1), (nodes[span["right"]], "integer", 17),
        (counter, "type_id", 9), (loop, "third", span["id"]), (loop, "right", update["id"]), (update, "integer", 33),
    ])
    end = nodes[span["right"]]
    end["integer"], tokens[end["token"]]["text"] = 7, "7"
    assert capture.capture_root(ir, root) != original, "seven trips"


def setter_checks(folder):
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    write = nodes[nodes[nodes[root]["right"]]["first"]]
    field, call = nodes[write["left"]], nodes[write["right"]]
    value = nodes[call["first"]]
    reject_ir(ir, root, [
        (value, "type_id", 10), (value, "symbol", nodes[field["left"]]["symbol"]), (call, "symbol", value["symbol"]),
        (write, "integer", 33), (field, "type_id", 9),
    ])


def writer_checks(folder, single):
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    opcode = nodes[nodes[nodes[root]["right"]]["first"]]
    values = nodes[opcode["next"]]
    view = nodes[values["next"]]
    raw = nodes[view["next"]]
    item = nodes[nodes[values["right"]]["first"]]
    call, last = nodes[view["right"]], nodes[nodes[raw["first"]]["next"]]
    reject_ir(ir, root, [
        (values, "flags", values["flags"] | 1), (item, "type_id", 11 if single else 10),
        (nodes[call["first"]], "symbol", view["symbol"]), (last, "symbol", values["symbol"]), (last, "type_id", 11),
        (opcode, "symbol", raw["symbol"]), (ir["types"][values["type_id"]], "count", 2),
    ])
    # The bytes to reserve come from the only array that the view can name.
    functions = json.loads((folder / "capture.json").read_bytes())["functions"]
    tables = {**ir, **{k: capture.ReadTable(ir[k]) for k in capture.TABLES}}
    assert wasm.writer_space(tables, functions) == (5 if single else 9, [])
    view["flags"] |= 1
    try:
        wasm.writer_space(tables, functions)
    except ValueError as exc:
        assert "never changes" in str(exc), exc
    else:
        raise AssertionError("reserved the bytes of a view that can change")


def writer(folder, record):
    single = record["function"] == "wb_f32"
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    writer_checks(folder, single)
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    code, size = (67, 4) if single else (68, 8)

    def answer(*last):
        written = "Nil{}"
        for byte in reversed((code, *last, *[0] * (size - len(last)))):
            written = f"Con{{{byte}n, {written}}}"
        return f"S.Good{{S.Buffer{{Con{{7n, Nil{{}}}}, {written}}}}}"

    # Small numbers of units round to zero in f32.
    check_examples(folder, [("[7n],0n", True, answer()), ("[7n],258n", True, answer() if single else answer(2, 1))], model=True)
    offset, load = ("04", "28") if single else ("08", "29")
    reject_wasm(folder, record, [
        ("write the other opcode", f"41{code | 128:02x}002105", f"41{(code ^ 7) | 128:02x}002105"),
        ("read the array before it is written", f"200541{offset}10fd17" + load, f"200441{offset}10fd17" + load),
        ("leave the old cursor", "200620083602", "200620073602"),
        ("copy to the start of the output", "2007200aa72004fc0a0000", "2006200aa72004fc0a0000"),
        ("keep the frame", "200224000b", "200324000b"),
        ("copy the length of the output", "2007200aa72004fc0a0000", "2007200aa72005fc0a0000"),
        ("store behind the array", "200541006a2106", "200541016a2106"),
    ], goal="machine" if single else "Target.execution", isolated=True)


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    if record["function"] in ("wb_f32", "wb_f64"):
        return writer(folder, record)
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    # The checked terms nest one level for each converted bit.
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    setter = record["function"] != "float_bits"
    (setter_checks if setter else source_checks)(folder)

    def answer(x):
        word = f"S.Word{{{x}n}}"
        return f"S.Good{{S.Field{{0n, {word}, S.EmptyRecord{{}}}}}}" if setter else f"S.Good{{{word}}}"

    check_examples(folder, [(f"9n,{x}n" if setter else f"{x}n", True, answer(x)) for x in (0, 1, 256, 770)], model=True)
    changes = [
        ("read the next byte", "2d0000ad", "2d0001ad"),
        ("begin with the second byte", "42002105", "42012105") if setter else ("begin with the second byte", "42002104", "42012104"),
        ("stop after seven bytes", "42082106", "42072106") if setter else ("stop after seven bytes", "42082105", "42072105"),
        ("shift by seven bits", "42087e86", "42077e86"),
        ("shift to the right", "7e8684", "7e8884"),
        ("keep only common bits", "7e8684", "7e8683"),
    ]
    if setter:
        changes.append(("store the first word of the frame", "1720023703000b", "1742003703000b"))
    else:
        changes.append(("add the address twice", "2002a72006a76a", "2002a72002a76a"))
    reject_wasm(folder, record, changes, goal="machine", isolated=True)
