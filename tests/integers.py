"""Recheck narrow and mixed-width integer operations against altered IR and compiler bytes."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm, shaped_model
from trusted import capture
from trusted.contracts import condition, render

# Each edit keeps the body valid Wasm, so only the proof can reject it.
CASES = {
    "add_u8": [("subtract", "200420056a", "200420056b"), ("drop the low bit", "6a41ff0171", "6a41fe0171")],
    "add_letter": [("add 33", "41206a", "41216a"), ("subtract", "41206a", "41206b")],
    "mul_i32": [("add", "200020016c", "200020016a"), ("subtract", "200020016c", "200020016b")],
    "negate_i32": [("subtract from one", "410020006b", "410120006b"), ("add", "410020006b", "410020006a")],
    "flip_i32": [("leave the low bit", "417f73", "417e73"), ("OR", "417f73", "417f72")],
    "sign_i32": [("shift by 30", "421fa775", "421ea775"), ("logical shift", "421fa775", "421fa776")],
    "shift_i32": [("shift by five", "4204a774", "4205a774")],
    "shift_i32_32": [("unsigned right shift", "2000200174", "2000200176"),
                     ("shift by the value", "2000200174", "2000200074"),
                     ("shift the count", "2000200174", "2001200174"),
                     ("subtract", "2000200174", "200020016b")],
    "shift_u8": [("lose a count bit", "41077174", "41067174"), ("shift right", "41077174", "41077176"),
                 ("drop a result bit", "7441ff0171", "7441fe0171")],
    "shift_u8_32": [("truncate to an even count", "200141ff0171", "200141fe0171"),
                    ("keep four count bits", "41077174", "410f7174"),
                    ("shift right", "41077174", "41077176"),
                    ("keep a ninth result bit", "7441ff0171", "7441ff0371")],
    "shift_u8_4": [("shift by five", "4204a7", "4205a7")],
    "packed_shift_u8": [("change the count", "417b41ff01", "417a41ff01"),
                        ("shift right", "41077174", "41077176")],
    "packed_shift_u32": [("change the count", "417b74", "417a74"),
                         ("shift right", "417b74", "417b76")],
    "packed_shift_i64": [("change the count", "417bac86", "417aac86"),
                         ("shift right", "417bac86", "417bac88")],
    "shift_i64_32": [("shift right", "ac86", "ac87"), ("add", "ac86", "ac7c")],
    "to_i8": [("extend 16 bits", "a7c0", "a7c1"), ("return zero", "2000a7c0", "4200a7c0")],
    "to_i16": [("extend eight bits", "a7c1", "a7c0"), ("return zero", "2000a7c1", "4200a7c1")],
    "i32_to_i8": [("test for zero", "2000c0", "200045"), ("return zero", "2000c0", "4100c0")],
    "i32_to_i16": [("extend eight bits", "2000c1", "2000c0"), ("return zero", "2000c1", "4100c1")],
    "i32_wrap_i8": [("extend 16 bits", "2000c0", "2000c1"), ("return zero", "2000c0", "4100c0")],
    "i32_wrap_i16": [("extend eight bits", "2000c1", "2000c0"), ("return zero", "2000c1", "4100c1")],
    "or_i32": [("AND", "2000200172", "2000200171")],
    "xor_i32": [("OR", "2000200173", "2000200172")],
    "xor_i64": [("OR", "2000200185", "2000200184")],
    "and_u16": [("OR", "2004200571", "2004200572")],
    "or_u16": [("XOR", "2004200572", "2004200573"), ("AND", "2004200572", "2004200571"),
               ("repeat the first argument", "2004200572", "2004200472")],
    "xor_u16": [("OR", "2004200573", "2004200572"), ("AND", "2004200573", "2004200571"),
                ("repeat the first argument", "2004200573", "2004200473")],
    "flip_u8": [("keep the high bits", "417f7341ff0171", "417f7341ff0371"), ("leave the low bit", "417f73", "417e73")],
    "flip_u16": [("drop a high bit", "417f7341ffff0371", "417f7341ffff0171")],
    "add_mixed": [("subtract", "2004ad7c", "2004ad7d"), ("truncate the byte", "41ff017121", "41fe017121")],
    "sub_mixed": [("add", "2004ad7d", "2004ad7c")],
    "wide_bits": [("zero extend", "2000ac", "2000ad")],
    "from_i8": [("extend 16 bits", "2000c0ac", "2000c1ac"), ("zero extend the word", "2000c0ac", "2000c0ad")],
    "from_u16": [("drop a high bit", "41ffff0371", "41ffff0171")],
    "to_u32": [("return zero", "2000", "4100")],
    "from_u32": [("return zero", "2000", "4100")],
    "bits_u32": [("return zero", "2000", "4100")],
    "bits_i32": [("return zero", "2000", "4100")],
    "to_u64": [("zero extend", "2000ac", "2000ad")],
    "same_i8": [("check inequality", "2004200546", "2004200547"), ("extend 16 bits", "2001c021", "2001c121")],
    "packed_u32": [("keep a different low word", "41042000", "41052000"),
                   ("check inequality", "20004621", "20004721")],
    "packed_u8": [("keep a different byte", "410446", "410546"),
                  ("check inequality", "410446", "410447")],
    "packed_u16": [("keep a different halfword", "410446", "410546"),
                   ("check inequality", "410446", "410447")],
    "packed_high_u16": [("lose the low bit", "4181800246", "4180800246"),
                        ("check inequality", "4181800246", "4181800247")],
    "is_two": [("compare with three", "41024621", "41034621")],
    "below_i16": [("unsigned order", "2004200548", "2004200549"), ("extend eight bits", "2001c121", "2001c021")],
    "reach_i16": [("strict order", "200420054e", "200420054a")],
    "negative_i16": [("include zero", "41004821", "41004c21")],
    "other_u16": [("check equality", "2004200547", "2004200546")],
    "below_u16": [("include equality", "2004200549", "200420054d")],
    "above_mixed": [("zero extend", "c1ac200155", "c1ad200155"), ("unsigned order", "ac200155", "ac200156")],
    "below_mixed": [("zero extend", "ac200153", "ad200153"), ("unsigned order", "ac200153", "ac200154")],
    "equal_mixed": [("check inequality", "ad51", "ad52")],
    "at_most_minus": [("compare with -3", "427ea74c", "427da74c"), ("strict order", "427ea74c", "427ea748")],
    "below_minus": [("unsigned order", "a748", "a749")],
    "above_minus": [("include equality", "a74a", "a74e")],
    "over_minus_one": [("include equality", "a74a", "a74e")],
    "to_minus_one": [("strict order", "a74c", "a748")],
    "under_minus_one": [("compare with -2", "427fa748", "427ea748")],
    "at_least_minus": [
        ("compare with -6", "427ba74e", "427aa74e"),
        ("exclude equality", "427ba74e", "427ba74a"),
        ("unsigned order", "427ba74e", "427ba74f"),
    ],
    "at_least_minus_one": [("compare with -2", "427fa74e", "427ea74e")],
    "at_least_minus_64": [("exclude -64", "a74e", "a74a"), ("compare with -32", "4240a74e", "4260a74e")],
    "at_least_lowest": [("exclude the minimum", "a74e", "a74a")],
}

# Conditions on a = b = 3 and c = 9 with their values. Bend counts a natural
# number up in unary, so the inputs stay small. The literals don't.
VALUES = [
    (["==", "a", ["i32", -1]], False),
    (["!=", "a", ["i32", -5]], True),
    (["signed<", "a", ["i32", -5]], False),
    (["signed<=", "a", ["i32", -1]], False),
    (["signed>", "a", ["i32", -(1 << 31)]], True),
    (["signed>=", "a", ["i32", -5]], True),
    (["signed<", ["i32.add", "a", 1], 4], False),
    (["signed<=", ["i32.sub", "a", 1], 2], True),
    (["==", ["i32.mul", "a", 3], 9], True),
    (["==", ["i32.mul", "a", 8192], 24576], True),
    # Products with zero must succeed for every compact literal shape.
    (["defined", ["i32.mul", ["i32.sub", "a", "a"], 8192]], True),
    (["defined", ["i32.mul", 8193, ["i32.sub", "a", "a"]]], True),
    (["defined", ["i32.mul", ["i32.sub", "a", "a"], (1 << 31) - 1]], True),
    (["defined", ["i32.sub", "a", 1]], True),
    (["add-safe", "b", ["signed", "c"]], True),
    (["==", ["u64.mul", ["unsigned", "b"], 5], 15], True),
    (["==", ["u64.mul", ["unsigned", ["i64.sub", "b", 3]], 11400714819323198485], 0], True),
    (["==", ["i64.cast", ["u64.add", ["u64.cast", "b"], "c"]], 12], True),
    (["==", ["u64.cast", "b"], 3], True),
]

# The source text of a cast decides whether it is checked.
NARROW32 = {"i32_to_i8", "i32_to_i16", "i32_wrap_i8", "i32_wrap_i16"}
SIGN32 = {"to_u32", "from_u32", "bits_u32", "bits_i32"}
EXPLICIT32 = NARROW32 | SIGN32
PACKED32 = {"packed_u8", "packed_u16", "packed_high_u16", "packed_u32"}
CASTS = EXPLICIT32 | {"to_i8", "to_i16", "wide_bits", "wrap_i32", "from_i8", "from_u16", "from_u64", "to_u64"}


def reject_cast(ir, name, root, reason):
    try:
        capture.capture_root(ir, root)
    except ValueError as exc:
        assert reason in str(exc), exc
    else:
        raise AssertionError(f"captured {name} despite {reason}")
    model = shaped_model(json.dumps(ir).encode(), name, root)
    assert model.returncode and reason.encode() in model.stderr, model


def wrapping_label(ir, cast):
    """Exercise the saved destination and the tokens of a wrapping i64 to i32 cast."""
    label = ir["nodes"][cast["right"]]
    token = ir["tokens"][label["token"]]
    bang = ir["tokens"][cast["token"] + 1]
    assert cast["flags"] & 512 and label["type_id"] == cast["type_id"] == 4
    return [(label, "type_id", 6), (label, "kind", 17), (label, "token", cast["token"] + 1),
            (label, "left", cast["left"]), (label, "coerced_type", 6),
            (token, "text", "u8"), (token, "kind", 95), (bang, "text", "~"), (bang, "kind", 84)]


def cast_flags(goosew, source):
    """The extractor must distinguish two policies with identical release instructions."""
    dump = subprocess.check_output([goosew, "--library", "--check", "--dump-ir", source])
    ir = json.loads(dump)
    roots = {ir["tokens"][n["token"]]["text"]: n for n in ir["nodes"] if n["kind"] == 3}
    names = EXPLICIT32 | PACKED32 | {"wrap_i32"}
    for name in sorted(names):
        fn = roots[name]
        root = fn["id"]
        ret = ir["nodes"][ir["nodes"][fn["right"]]["first"]]
        cast = ir["nodes"][ret["first"]]
        if name in PACKED32:
            cast = ir["nodes"][cast["left" if name == "packed_u32" else "right"]]
        wraps = "wrap" in name or name.startswith("bits_")
        assert cast["kind"] == 45 and bool(cast["flags"] & 512) == wraps
        reading = capture.capture_root(ir, root).modules()["Capture.bend"]
        model = shaped_model(dump, name, root)
        assert model.returncode == 0, model
        if name in PACKED32 or name == "wrap_i32":
            wrapped = ir["nodes"][cast["left"]] if name in PACKED32 else cast
            assert "G.Narrow{32n," in reading and b"~S.narrow, S.word(32n)" in model.stdout
            # Keep the expression type, spelling and flag. A stale u8
            # destination would change the low word 32769 into 1.
            target = ir["nodes"][wrapped["right"]]
            assert wrapped["flags"] & 512 and target["type_id"] == wrapped["type_id"] == 4
            target["type_id"] = 6
            reject_cast(ir, name, root, "expected an explicit i32 cast")
            target["type_id"] = 4
            if name in ("packed_u32", "wrap_i32"):
                continue
        if name in PACKED32:
            assert "G.CheckedNarrow{" in reading and b"~S.checked_narrow" in model.stdout
        elif name in SIGN32:
            assert ("G.Reinterpret{32n," if wraps else "G.CheckedSigned{31n,") in reading
            assert (b"S.seq(v0, v0)" if wraps else b"S.checked_signed(") in model.stdout
        else:
            assert ("G.Narrow{" if wraps else "G.CastInt{") in reading
            assert (b"~S.narrow" if wraps else b"S.cast_int(") in model.stdout
        if name in NARROW32:
            cast["flags"] ^= 512
            reject_cast(ir, name, root, "expected an explicit i32 cast")
            cast["flags"] ^= 512
        else:
            # A checked u32 to i32 cast needs a destination directly
            # after as. This rules out stale wrapping flags in wb_i32.
            if name == "bits_i32":
                cast["flags"] ^= 512
                reject_cast(ir, name, root, "expected an explicit i32 cast")
                cast["flags"] ^= 512
            target = ir["nodes"][cast["right"]]
            for node, key, wrong in ((cast, "flags", cast["flags"] ^ 512),
                                     (target, "type_id", ir["nodes"][cast["left"]]["type_id"]),
                                     (target, "token", cast["token"]), (target, "kind", 17)):
                prior = node[key]
                assert prior != wrong
                node[key] = wrong
                if name in PACKED32:
                    reject_cast(ir, name, root, "expected an explicit i32 cast")
                else:
                    bad = shaped_model(json.dumps(ir).encode(), name, root)
                    assert bad.returncode and b"expected an explicit i32 cast" in bad.stderr, bad
                node[key] = prior
    print("Rejected stale flags or mismatched destination nodes in", len(names), "cast examples")


def narrowing_operands(goosew):
    """A packed -5 fits both signed destinations but the word rules would fault."""
    lines = ["let V: i32 = -5;"]
    refused = []
    for name in sorted(NARROW32):
        target = name.split("_")[-1]
        cast = ("as! " if "wrap" in name else "as ") + target
        lines.append(f"fn {name}(x: i32) -> {target} {{ return x {cast}; }}")
        for suffix, body in (("global", f"return V {cast};"), ("alias", f"let v = V; return v {cast};"),
                             ("complement", f"return (~x) {cast};"), ("callee", f"return {name}(V);")):
            probe = f"{name}_{suffix}"
            lines.append(f"fn {probe}(x: i32) -> {target} {{ {body} }}")
            refused.append(probe)
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "narrow.goose"
        source.write_text("\n".join(lines) + "\n")
        ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", source]))
    roots = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    for name in refused:
        reject_cast(ir, name, roots[name], "signed narrowing requires an i32 entry parameter")
    print("Both readers rejected", len(refused), "unsupported signed narrowing operands")


def refused_shifts(goosew):
    """Reject unmodeled widths, directions and operands accepted by Goose."""
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "shifts.goose"
        source.write_text("""fn byte_half(a: u8, n: i16) -> u8 { return a << n; }
fn byte_word(a: u8, n: u32) -> u8 { return a << n; }
fn byte_long(a: u8, n: i64) -> u8 { return a << n; }
fn byte_right_wide(a: u8, n: i32) -> u8 { return a >> n; }
fn byte_right(a: u8, n: u8) -> u8 { return a >> n; }
fn half_left(a: u16, n: u16) -> u16 { return a << n; }
fn signed_right(a: i64, n: i32) -> i64 { return a >> n; }
fn large_literal(a: u8) -> u8 { return a << 8; }
fn i32_right(a: i32, n: i32) -> i32 { return a >> n; }
fn i32_unsigned(a: i32, n: u32) -> i32 { return a << n; }
fn i32_long(a: i32, n: i64) -> i32 { return a << n; }
fn i32_negative(a: i32) -> i32 { return a << -1; }
fn i32_large(a: i32) -> i32 { return a << 32; }
let V: i32 = -5;
fn variable(a: i32, n: i32) -> i32 { return a << n; }
fn indirect_left(n: i32) -> i32 { return V << n; }
fn indirect_right(a: i32) -> i32 { return a << V; }
fn indirect_local(n: i32) -> i32 { let v = V; return v << n; }
fn indirect_alias(a: i32) -> i32 { let v = V; return a << v; }
fn indirect_value(a: i32, n: i32) -> i32 { return (~a) << n; }
fn indirect_count(a: i32, n: i32) -> i32 { return a << (~n); }
fn indirect_callee(n: i32) -> i32 { return variable(V, n); }
fn indirect_arg(a: i32) -> i32 { return variable(a, V); }
""")
        dump = subprocess.check_output([goosew, "--library", "--check", "--dump-ir", source])
    ir = json.loads(dump)
    words = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    # The same body is admissible as an entry point, but a caller
    # can bind either parameter to the compact constant V.
    direct = roots.pop("variable")
    capture.capture_root(ir, direct)
    assert shaped_model(dump, "variable", direct).returncode == 0
    assert len(roots) == 21
    for name, root in roots.items():
        try:
            capture.capture_root(ir, root)
        except ValueError as exc:
            assert "shift" in str(exc), exc
        else:
            raise AssertionError(f"captured {name}")
        model = shaped_model(dump, name, root)
        reason = b"constant i32 shift" if name.startswith("i32_") else b"word shift"
        if name.startswith("indirect_"):
            reason = b"variable i32 shift requires entry parameters"
        assert model.returncode and reason in model.stderr, model
    print("Both readers rejected", len(roots), "unsupported shifts")


def checked_bounds(goosew):
    """Check the word and compact forms, including compact arguments to callees."""
    cases = [
        (True, "fn lower(a: i32) -> bool { return a >= -8; }"),
        (False, "fn lower(a: i64) -> bool { let v = (a as! u32) as! i32; return v >= -8; }"),
        (False, "let V: i32 = -5; fn lower(a: i32) -> bool { return V >= -8; }"),
        (False, "let V: i32 = -9; fn lower(a: i32) -> bool { let v = V; return v >= -8; }"),
        (False, "let V: i32 = -5; fn test(v: i32) -> bool { return v >= -8; } "
                "fn lower(a: i32) -> bool { return test(V); }"),
    ]
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "bound.goose"
        for parameter, code in cases:
            source.write_text(code + "\n")
            ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", source]))
            root, = [n["id"] for n in ir["nodes"] if n["kind"] == 3 and ir["tokens"][n["token"]]["text"] == "lower"]
            comparison, = [n for n in ir["nodes"] if n["kind"] == 19]
            neg = ir["nodes"][comparison["right"]]
            literal = ir["nodes"][neg["left"]]
            for magnitude in (8, 5, 0, (1 << 31) + 1, 1 << 32):
                # Keep the spelling and node consistent so both readers reach the range check.
                literal["integer"] = magnitude
                ir["tokens"][literal["token"]]["text"] = str(magnitude)
                model = shaped_model(json.dumps(ir).encode(), "lower", root)
                if magnitude in (8, 5):
                    tree = capture.capture_root(ir, root).modules()["Capture.bend"]
                    assert model.returncode == 0, model
                    if not parameter and magnitude == 8:
                        assert "S.SignedGe{}, G.Widen32{" in tree and b"S.SignedGe{}, S.Exact{}, S.widen32(" in model.stdout
                        assert "G.Boundary{True{}, 3n}" in tree and b"S.boundary(True{}, 3n)" in model.stdout
                    else:
                        assert "S.SignedGe32{}" in tree and b"S.SignedGe32{}" in model.stdout
                    continue
                try:
                    capture.capture_root(ir, root)
                except ValueError as exc:
                    assert "expected a negated i32 literal" in str(exc), exc
                else:
                    raise AssertionError(f"captured the bound -{magnitude}")
                assert model.returncode and b"expected a negated i32 literal" in model.stderr, model
    print("Both readers checked ordinary and compact i32 lower bounds")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    other = nodes[root]["symbol"]
    if name in CASTS:
        cast, = [n for n in nodes.values() if n["kind"] == 45]
        changes = [(cast, "type_id", 1), (cast, "symbol", other), (nodes[cast["left"]], "type_id", 1)]
        if name == "wrap_i32":
            changes.extend(wrapping_label(ir, cast))
        if name in ("to_i8", "to_i16") or name in NARROW32:
            changes.extend([(cast, "flags", cast["flags"] ^ 512), (nodes[cast["left"]], "coerced_type", 4)])
        if name in NARROW32:
            label = nodes[cast["right"]]
            changes.extend([(cast, "coerced_type", 5), (cast, "third", cast["left"]), (cast, "right", -1),
                            (cast, "aux", 4), (label, "kind", 17), (label, "type_id", 4),
                            (label, "coerced_type", 4), (label, "symbol", other), (label, "left", cast["left"]),
                            (ir["tokens"][cast["token"]], "text", "is"), (ir["tokens"][cast["token"]], "kind", 47),
                            (ir["tokens"][label["token"]], "text", "i32"), (ir["tokens"][label["token"]], "kind", 93)])
            if cast["flags"] & 512:
                bang = ir["tokens"][cast["token"] + 1]
                changes.extend([(bang, "kind", 84), (bang, "text", "~")])
        if name in SIGN32:
            changes.extend([(cast, "coerced_type", 5), (cast, "third", cast["left"]), (cast, "right", -1),
                            (cast, "aux", 4), (cast, "first", cast["left"]), (nodes[cast["left"]], "coerced_type", 4),
                            (ir["tokens"][cast["token"]], "text", "is"), (ir["tokens"][cast["token"]], "kind", 47)])
            if name == "from_u32":
                label = nodes[cast["right"]]
                changes.extend([(label, "kind", 17), (label, "type_id", 8), (label, "symbol", other),
                                (label, "left", cast["left"]), (label, "coerced_type", 4),
                                (ir["tokens"][label["token"]], "kind", 92),
                                (ir["tokens"][label["token"]], "text", "i16")])
            if name == "bits_i32":
                changes.append((cast, "flags", cast["flags"] ^ 512))
            else:
                reject_stale_source(folder, ir, root, original,
                                    [(cast, "flags", cast["flags"] ^ 512)], reading=original.reading)
    else:
        binary = [n for n in nodes.values() if n["kind"] == 19]
        if binary:
            node, = binary
            changes = [(node, "aux", 1), (node, "integer", 48), (node, "right", -1), (nodes[node["left"]], "type_id", 1)]
        else:
            node, = [n for n in nodes.values() if n["kind"] == 18]
            changes = [(node, "integer", 43), (node, "right", node["left"]), (nodes[node["left"]], "type_id", 1)]
        if name in ("or_u16", "xor_u16"):
            token = ir["tokens"][node["token"]]
            changes.extend([(node, "aux", 6), (node, "integer", 49), (token, "kind", 49), (token, "text", "&")])
            # Matching node and token codes must still agree with the spelling.
            assert node["integer"] == token["kind"] == (50 if name == "or_u16" else 51)
            for wrong in (49, 50, 51):
                if wrong != node["integer"]:
                    token["kind"] = wrong
                    reject_ir(ir, root, [(node, "integer", wrong)])
                    token["kind"] = node["integer"]
            for side in ("left", "right"):
                operand = nodes[node[side]]
                changes.extend([(operand, "type_id", 6), (operand, "coerced_type", 4)])
        if name in PACKED32:
            checked = nodes[node["left" if name == "packed_u32" else "right"]]
            wrapped = nodes[checked["left"]]
            changes.extend(wrapping_label(ir, wrapped))
            literal, = [n for n in nodes.values() if n["kind"] == 12]
            changes.extend([(node, "aux", 4), (node, "aux", -1),
                            (literal, "integer", (1 << 32) + 5), (literal, "type_id", 4), (literal, "coerced_type", 4),
                            (wrapped, "type_id", 1)])
            for cast in (wrapped, checked):
                changes.extend([(cast, "symbol", other), (cast, "coerced_type", 5), (cast, "captures", 0)])
            # Flipping the inner flag describes a different source
            # program. Wrapping the outer subword cast is unsupported.
            casts = [wrapped, checked]
            if name != "packed_u32":
                changes.extend([(checked, "flags", checked["flags"] ^ 512), (checked, "first", checked["left"]),
                                (checked, "aux", 4), (checked, "third", checked["left"]), (checked, "right", -1),
                                (ir["tokens"][checked["token"]], "text", "is"),
                                (ir["tokens"][checked["token"]], "kind", 47)])
                label = nodes[checked["right"]]
                token = ir["tokens"][label["token"]]
                changes.extend([(label, "left", checked["left"]), (label, "aux", 4),
                                (label, "symbol", other), (label, "coerced_type", 4),
                                (token, "text", "i32"), (token, "kind", 93)])
                casts = [wrapped]
            reject_stale_source(folder, ir, root, original,
                                [(cast, "flags", cast["flags"] ^ 512) for cast in casts], reading=original.reading)
        if name.startswith("packed_shift_"):
            literal, = [n for n in nodes.values() if n["kind"] == 12]
            changes.extend([(literal, "integer", 6), (literal, "type_id", 1), (node, "integer", 44),
                            (nodes[node["right"]], "type_id", 1), (nodes[node["right"]], "coerced_type", 5)])
            if name == "packed_shift_u32":
                # Changing as! to as would fault on the negative constant.
                cast, = [n for n in nodes.values() if n["kind"] == 45]
                reject_stale_source(folder, ir, root, original,
                                    [(cast, "flags", cast["flags"] ^ 512)], reading=original.reading)
        if name == "at_least_minus":
            neg = nodes[node["right"]]
            literal = nodes[neg["left"]]
            changes.extend([(node, "integer", 40), (node, "aux", 8),
                            (neg, "integer", 48), (neg, "type_id", 4), (neg, "coerced_type", 4),
                            (neg, "symbol", other), (neg, "aux", 5), (literal, "integer", 6),
                            (literal, "type_id", 4), (literal, "coerced_type", 4)])
        if name in ("shift_u8", "shift_u8_32", "shift_i32_32", "shift_i64_32", "shift_u8_4"):
            changes.append((nodes[node["right"]], "type_id", 10))
        if name in ("shift_u8_32", "shift_i32_32"):
            changes.extend([(node, "integer", 44), (nodes[node["right"]], "type_id", 8)])
        if name == "shift_i32_32":
            token = ir["tokens"][node["token"]]
            for side in ("left", "right"):
                operand = nodes[node[side]]
                changes.extend([(operand, "type_id", 5), (operand, "kind", 12)])
            changes.extend([(token, "kind", 44), (token, "text", ">>")])
        if name == "shift_u8_4":
            changes.extend((nodes[node["right"]], "integer", n) for n in (-1, 8))
        if name in ("mul_i32", "shift_u8", "shift_u8_32", "shift_i32_32", "shift_i64_32", "shift_u8_4"):
            changes.extend((nodes[node[side]], "coerced_type", 5) for side in ("left", "right"))
        changes.extend([(node, "symbol", other), (node, "type_id", 10)])
    reject_ir(ir, root, changes)
    subprocess.run(["node", Path(__file__).with_name("integers.mjs"), folder], check=True)
    if name in CASES:
        goal = "Target.execution" if (folder / "BACKEND.bend").exists() else "execution"
        reject_wasm(folder, record, CASES[name], goal)


def conditions(folder):
    """The condition forms for narrow integers reject operands of another width."""
    args = {"a": ("i32", 0), "b": ("i64", 1), "c": ("word", 2)}
    for form in (["i32", 1], ["i32", -(1 << 31) - 1], ["i32", True], ["i32", "a"], ["i32.add", "a", "b"],
                 ["i32.mul", "a", "b"], ["i32.mul", "a", 1 << 31], ["i32.mul", "a"],
                 ["i32.sub", 0, 1], ["i32.sub", "a", 1 << 31], ["i32.sub", -1, "a"], ["defined", "c"],
                 ["==", "b", ["i32", -1]], ["!=", "c", ["i32", -1]], ["<", "a", ["i32", -1]],
                 ["signed<", ["i32", -5], "a"], ["==", 3, ["i32", -1]], ["defined", ["i32", -1]], ["mask", 32, "a", ["i32", -1]],
                 ["if", True, "a", ["i32", -1]], ["i32.add", "a", ["i32", -1]],
                 ["defined", ["==", "a", 0]], ["signed", "a"], ["signed", ["+", "c", "c"]], ["signed", 3],
                 ["signed", ["u64.shr", ["+", "c", "c"], 0]], ["i64.cast", ["+", "c", "c"]], ["i64.cast", ["u64.shr", ["+", "c", "c"], 1]],
                 ["unsigned", "c"], ["unsigned", "a"], ["u64.cast", "c"], ["i64.cast", "b"], ["i64.cast", 3], ["u64.add", 1, 2],
                 ["u64.add", "b", "c"], ["u64.mul", "b", 3], ["u64.mul", "c", 0], ["u64.mul", "c", 1 << 64], ["u64.mul", 3, 3]):
        try:
            condition(form, args)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted condition {form}")
    with tempfile.TemporaryDirectory() as work:
        for module in ("Bits", "Goose", "Semantics", "Signed"):
            shutil.copy(folder / f"{module}.bend", work)
        checks = ["import Base\nimport ./Bits.bend as B\nimport ./Goose.bend as G\nimport ./Semantics.bend as S\n\n"
                  "def met(v: S.Value) -> Bool:\n  match v:\n    case S.Good{S.Bit{x}}: x\n    case _: False{}\n"]
        env = "G.Bind{2n, S.word(9n), G.Bind{1n, S.word(3n), G.Bind{0n, S.word(3n), G.EmptyEnv{}}}}"
        for i, (form, answer) in enumerate(VALUES):
            term = render(condition(form, args)[1])
            checks.append(f"def check{i}() -> {{met(G.eval({term},{env},S.Exact{{}})) == {answer}{{}} : Bool}}:\n  {{==}}\n")
        # Exhaust the shared signed range check at four bits. This covers
        # both signs of the endpoint without expanding a 2^31 numeral in Bend.
        for x in range(-8, 8):
            for y in range(-8, 8):
                a, b = x % 16, y % 16
                fits = -8 <= x * y < 8
                checks.append(f"def product_{a}_{b}() -> {{S.product_fits_at(3n,{a}n,{b}n) == {fits}{{}} : Bool}}:\n  {{==}}\n")
        path = Path(work, "Check.bend")
        path.write_text("\n".join(checks))
        subprocess.run(["bend", path], check=True, stdout=subprocess.DEVNULL)
    print("Evaluated", len(VALUES), "conditions")
