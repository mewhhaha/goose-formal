"""Recompute source integer values and check both lexer accumulation paths."""
from collections import Counter
from pathlib import Path

from . import division, lexer, resize, syntax
from .capture import TYPES, row
from .frontend import require
from .kernel import nat
from .layout import layout

FORMAT = "gooxedo-literals-1"
WASM = True
LIBRARIES = (*division.LIBRARIES, "Slices.bend", "Literal.bend")
MAXIMUM = (1 << 64) - 1


def decode(text):
    expected = syntax.integer(text)
    if text.startswith("'"):
        return "byte", expected
    base = 16 if text.startswith(("0x", "0X")) else 10
    digits = text[2:] if base == 16 else text
    value = 0
    for char in digits:
        if char == "_":
            continue
        d = int(char, base)
        require(value <= (MAXIMUM - d) // base, "literal exceeds u64")
        value = value * base + d
    require(value == expected, "literal accumulation differs from source")
    return "hex" if base == 16 else "decimal", value


def inventory(a):
    # Re-lex with floats enabled. A decimal run inside a float is not an
    # integer token. Missing rows must be detected in both directions.
    buckets = {idx: [] for idx in a.scope}
    for i, t in enumerate(a.tokens):
        require(t["id"] == i and 0 <= t["source"] < len(a.paths), "wrong token identity")
        if t["source"] in buckets:
            buckets[t["source"]].append(t)
    sites = {}
    kinds = Counter()
    for idx, tokens in buckets.items():
        lexer.stream(a.files[idx], a.sources[idx].lines, tokens)
        for t in tokens:
            if t["kind"] == 2:
                kind, value = decode(t["text"])
                kinds[kind] += 1
                sites[t["id"]] = (t["text"], str(value), [])
    types = Counter()
    for i, n in enumerate(a.nodes):
        if n["kind"] != 12:
            continue
        t = row(a.tokens, n["token"])
        if t["source"] not in a.scope:
            continue
        if t["kind"] != 2:
            # Unary minus and complement may acquire synthetic results.
            require(t["kind"] in (22, 48), "unexpected synthesized integer")
            a.counts["synthetic_integers"] += 1
            continue
        _, decimal, ids = sites[t["id"]]
        value = int(decimal)
        high = value >= 1 << 63
        signed = value - (1 << 64) if high else value
        require(n["id"] == i and type(n["integer"]) is int and n["integer"] == signed
                and bool(n["flags"] & 512) == high, f"wrong literal payload or high bit at node {i}")
        ty = n["type_id"]
        require(ty == -1 or ty in range(2, 10), f"noninteger literal type at node {i}")
        if ty != -1:
            _, _, kind, width, unsigned = TYPES[ty]
            actual = row(a.types, ty)
            require((actual["kind"], actual["count"], actual["flags"]) == (kind, width, unsigned)
                    and value < 1 << (width if unsigned else width - 1), f"literal out of range at node {i}")
        ids.append(i)
        types[ty] += 1
    require(sites and all(ids for _, _, ids in sites.values()), "missing integer literal node")
    a.counts.update(literal_tokens=len(sites), literal_nodes=sum(types.values()), untyped_literals=types[-1])
    return dict(sites=sites, kinds=dict(kinds), types=dict(types))


def source(a, root):
    idx, start, end = a.bodies[root]
    require(Path(a.paths[idx]).name == "lexer.goose", "wrong literal scanner owner")
    words = [w for _, w in a.sources[idx].tokens[start:end+1]]
    for fragment in (b"""if d >= '0' && d <= '9' {
        if at - start >= 18 { simple = false; break; }
        bits = bits * 10 + (d - 48) as u64; at++;
    }""", b"""var radix: i64 = 10;
    if c == '0' && (lex_peek(p, l, 1) == 'x' || lex_peek(p, l, 1) == 'X') {
        radix = 16; lex_take(p, l); lex_take(p, l);
    }
    let digits_start = l.at; var bits: u64 = 0; var overflow = false;
    loop {
        if lex_peek(p, l) == '_' { lex_separator(p, l, token_id, radix); continue; }
        let d = lex_hex(lex_peek(p, l));
        if d < 0 || d >= radix { break; }
        if bits > (0xffffffffffffffff - d as u64) / radix as u64 { overflow = true; }
        bits = bits * radix as u64 + d as u64; lex_take(p, l);
    }""", b"""t.kind = T_INTLIT as u8; t.integer = bits as! i64;
    if bits > 0x7fffffffffffffff { t.flags = 1; }"""):
        target = [w for _, w in syntax.tokenize(fragment) if w]
        require(sum(words[i:i+len(target)] == target for i in range(len(words))) == 1,
                "unexpected source digit accumulation")


def machine(binary, index, helper):
    reader, signature, info = binary.body(index)
    require(signature == (b"\x7f\x7f", b""), "wrong lex_tokens signature")
    # The pinned builds allocate different locals and inline lex_peek at -O2.
    if info["local_groups"] == [[12, "i64"], [17, "i32"]]:
        byte, pos, start, simple, bits, radix, digit, den, num, overflow = 23, 9, 7, 22, 10, 8, 11, 12, 13, 20
        accept = f"Call:{helper} Tee:11 I64:0 LtS64 BrIf:1 Get:11 Get:8 GeS64 BrIf:1"
    else:
        require(info["local_groups"] == [[123, "i32"], [17, "i64"], [2, "f64"]], "wrong lex_tokens locals")
        byte, pos, start, simple, bits, radix, digit, den, num, overflow = 110, 135, 133, 108, 136, 134, 137, 138, 139, 106
        accept = f"""Call:{helper} Set:137 Block:64 Block:64 Get:137 I64:0 LtS64 BrIf:0
                     Get:137 Get:134 LtS64 BrIf:1 End Get:109 WriteGlobal:3 Get:110 WriteGlobal:11 Br:2 End"""
    fast = f"""Block:64 Block:64 Get:{byte} I32:48 Lt32 BrIf:0 Get:{byte} I32:57 Gt32 BrIf:0
               Block:64 Get:{pos} Get:{start} Sub64 I64:18 LtS64 BrIf:0 I32:0 I32:255 And32
               Set:{simple} Br:4 End Get:{bits} I64:10 Mul64 Get:{byte} I32:48 Sub32 I32:255
               And32 Extend32 Add64 Set:{bits} Get:{pos} I64:1 Add64 Set:{pos} Br:1 End"""
    slow = f"""{accept} Block:64 Get:{bits} I64:-1 Get:{digit} Sub64 Get:{radix}
               Set:{den} Set:{num} Get:{den} Eqz64 If:64 I32:387 Call:3087 Unreachable End
               Get:{num} Get:{den} DivU64 Le64 BrIf:0 I32:1 I32:255 And32 Set:{overflow} End
               Get:{bits} Get:{radix} Mul64 Get:{digit} Add64 Set:{bits}"""
    # Match decoded instructions, never an arbitrary byte substring.
    # Stop at the second update. Float parsing later in this body is out of scope.
    ops = resize.decode(reader)
    seen = []
    end = None
    for key, pattern in [
        ("decimal", fast), ("base10", f"I64:10 Set:{radix}"), ("base16", f"I64:16 Set:{radix}"),
        ("initial", f"I64:0 Set:{bits} I32:0 I32:255 And32 Set:{overflow}"), ("general", slow)
    ]:
        target = pattern.split()
        start = len(seen)
        for op, arg in ops:
            if op == "DivU64":
                end = len(seen) + 14
            seen.append(op if arg is None else f"{op}:{arg}")
            if len(seen) - start >= len(target) and seen[-len(target):] == target:
                info[key] = len(seen) - len(target)
                break
            require(end is None or len(seen) < end, f"wrong literal instruction sequence {key}")
        else:
            raise ValueError(f"missing literal instruction sequence {key}")
    return info


def collect(a, wasm, report):
    result = inventory(a)
    funcs = report["wasm"]["functions"]
    def ident(name):
        root, = [r for r, f in a.functions.items() if f[0] == name]
        return root, funcs[root]["index"]
    root, index = ident("lex_tokens")
    source(a, root)
    _, helper = ident("lex_hex")
    _, main = ident("main")
    body = machine(layout(wasm), index, helper)
    return dict(**result, root=root, body=body, helper=helper, main=main, wasm_sha256=report["wasm_sha256"],
                shapes=[("threshold", 10), ("threshold", 16), ("scan", 10), ("scan", 16)])


def proofs(shapes):
    lines = ["import Base", "import ./Literal.bend as L", ""]
    for name, base in shapes:
        arg = f"{base-1}n"
        if name == "threshold":
            lines += [f"def threshold{base}(+d: Nat, +room: Nat, +x: Nat) -> L.Threshold({arg},d,room,x):",
                      f"  L.threshold({arg},d,room,x)", ""]
        else:
            lines += [f"def scan{base}(+maximum: Nat, +digits: List<&2,Nat>, +x: Nat) -> L.Scan({arg},maximum,digits,x):",
                      f"  ok => L.scan({arg},maximum,digits,x,ok)", ""]
    return "\n".join(lines)


def audit(shapes, proof):
    entries = set(proof.read_text().splitlines())
    for name, base in shapes:
        second = "Nat" if name == "threshold" else "(List -.Q2 -Nat)"
        term = f"(Literal_3a_{name.title()} +{nat(base-1)} +x0 +x1 +x2)"
        require(f"{name}{base} : ∀+x0 : Nat -> ∀+x1 : {second} -> ∀+x2 : Nat -> {term} =" in entries,
                "incorrect literal kernel statement")
