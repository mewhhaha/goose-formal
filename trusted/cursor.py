"""ParseCursor transitions on token acceptance, including inlined refresh loops."""
from . import lexer, resize, syntax
from .capture import row
from .frontend import require
from .kernel import nat
from .layout import layout

FORMAT = "gooxedo-cursor-1"
WASM = True
LIBRARIES = ("Signed.bend", "Bits.bend", "Semantics.bend", "Goose.bend", "Refine.bend", "Bounds.bend",
             "Wasm.bend", "Memory.bend", "Store.bend", "Loan.bend", "Summary.bend", "Cursor.bend",
             "CursorFrame.bend", "CursorCall.bend")
SOURCE = {
    "parse_kind": "{ if c.half_angle { return T_GT; } return c.kind; }",
    "parse_refresh": """{
        let end = c.end; let tokens = c.tokens; var at = c.at; var kind = T_EOF as u8;
        if at < end {
            kind = tokens[at].kind;
            while kind == T_INVALID && at + 1 < end { at++; kind = tokens[at].kind; }
        }
        c.at = at; c.kind = kind;
    }""",
    "parse_next": """{
        let token = c.at; c.half_angle = false; let next = token + 1;
        if next < c.end {
            c.at = next; c.kind = c.tokens[next].kind;
            if c.kind == T_INVALID { parse_refresh(c); }
        } else { parse_refresh(c); }
        return token;
    }""",
    "parse_accept": "{ if parse_kind(c) != kind { return false; } parse_next(c); return true; }",
}


def source(a):
    roots = {}
    for name, body in SOURCE.items():
        root, = [r for r, f in a.functions.items() if f[0] == name]
        idx, start, end = a.bodies[root]
        extra = ", kind: i64" if name == "parse_accept" else ""
        result = {"parse_kind": " -> i64", "parse_next": " -> i64", "parse_accept": " -> bool"}.get(name, "")
        header = f"inline fn {name}(c: ParseCursor&{extra}){result}"
        begin = a.position(a.nodes[root], idx) - 2
        tokens = [text for _, text in a.sources[idx].tokens[begin:end+1]]
        require(begin < start and tokens == [text for _, text in syntax.tokenize((header+body).encode()) if text],
                f"unexpected source in {name}")
        roots[name] = root
    for name, root in roots.items():
        seen, calls = set(), []
        todo = [a.nodes[root]["right"]]
        while todo:
            i = todo.pop()
            if i == -1 or i in seen:
                continue
            seen.add(i)
            n = row(a.nodes, i)
            if n["kind"] == 20:
                calls.append(row(a.symbols, n["symbol"])["node"])
            todo.extend(n[key] for key in ("first", "next", "left", "right", "third"))
        expected = {"parse_accept": ["parse_kind", "parse_next"],
                    "parse_next": ["parse_refresh", "parse_refresh"]}.get(name, [])
        require(sorted(calls) == sorted(roots[callee] for callee in expected), "wrong cursor IR call graph")
    for name, width, fields in [
        ("ParseCursor", 86, {"at": 8, "end": 16, "tokens": 24, "kind": 32, "half_angle": 37}),
        ("Token", 32, {"kind": 30}),
    ]:
        decl = a.records[name]
        require(a.types[decl["type_id"]]["size"] == width, f"wrong {name} size")
        members = a.members[decl["id"]]
        for field, offset in fields.items():
            member = members[field]
            require(member["integer"] == offset, f"wrong {name}.{field} offset")
            if field == "tokens":
                ty = row(a.types, member["type_id"])
                require(ty["kind"] == 6 and ty["flags"] == 4 and ty["size"] == 8
                        and ty["element"] == a.records["Token"]["type_id"], "wrong token slice")
            else:
                expected = {"kind": 6, "half_angle": 1, "at": 5, "end": 5}
                require(member["type_id"] == expected[field], f"wrong {name}.{field} type")
    # Constants are declared in the module that defines Token.
    model = a.sources[a.tokens[a.records["Token"]["token"]]["source"]]
    words = [w for _, w in model.tokens]
    for name, value in (("T_INVALID", 255), ("T_EOF", 0), ("T_GT", lexer.OPS[">"])):
        pos = lexer.literal(words, name, [":", "i64", "="])
        require(words[pos:pos+2] == [str(value), ";"], "wrong special token kind")
    return roots


def address(ptr, field):
    width = 8 if field < 32 else 1
    return f"Get:{ptr} I32:86 Resolve I32:{field} Add32 I32:{width} Resolve"


def read(ptr, field):
    width = 8 if field < 32 else 1
    return f"{address(ptr,field)} I32:{width} Resolve Load{8*width}:0"


def kind(m, ptr, result):
    m.match(f"""Block:64 Block:64 {read(ptr,37)} Eqz32 BrIf:0 I64:40 Set:{result} Br:1 End
                {read(ptr,32)} Extend32 Set:{result} Br:0 End""")


def token(m, idx, base, size, tee=False, cached=False):
    # The cursor contract excludes the bounds failure. Both immutable
    # slice components are cached before the optimized loop.
    test = f"Tee:{idx}" if tee else f"Get:{idx}"
    length = f"Get:{size}" if cached else f"Get:{size} I64:32 Shr64"
    pointer = f"Get:{base}" if cached else f"Get:{base} Wrap64"
    m.match(f"""{test} {length} Ge64 If:64 I32:* Call:* Unreachable End
                {pointer} Get:{idx} Wrap64 I32:5 Shl32 Add32 I32:32 Resolve
                I32:30 Add32 I32:1 Resolve I32:1 Resolve Load8:0""")


def refresh(m, ptr, end, rows, at, reg, tmp, dest, cached):
    m.match(f"""Block:64 {read(ptr,16)} Set:{end} {read(ptr,24)} Set:{rows} {read(ptr,8)} Set:{at}
                I32:0 I32:255 And32 Set:{reg} Block:64 Get:{at} Get:{end} GeS64 BrIf:0""")
    token(m, at, rows, rows)
    m.match(f"I32:255 And32 Set:{reg}")
    if cached:
        m.match(f"Get:{rows} Wrap64 Set:{tmp} Get:{rows} I64:32 Shr64 Set:{rows}")
    m.match(f"""Block:64 Loop:64 Get:{reg} Extend32 I64:255 Ne64 BrIf:1
                Get:{at} I64:1 Add64 Get:{end} GeS64 BrIf:1 Get:{at} I64:1 Add64""")
    token(m, at, tmp if cached else rows, rows, tee=True, cached=cached)
    m.match(f"""I32:255 And32 Set:{reg} Br:0 End End End
                {address(ptr,8)} Set:{tmp} Get:{at} Set:{end} Get:{tmp} I32:8 Resolve Get:{end} Store64:0
                {address(ptr,32)} Set:{dest} Get:{dest} I32:1 Resolve Get:{reg} Store8:0 End""")


def advance(m, ids, inline, embedded=False):
    ptr, old, nxt, saved, addr, byte = ((3, 7, 9, 10, 4, 5) if embedded else
                                       (0, 2, 3, 4, 6, 7) if inline else (0, 2, 3, 4, 5, 6))
    m.match(f"""Block:64 {read(ptr,8)} Set:{old} {address(ptr,37)} Set:{addr} I32:0 Set:{byte}
                Get:{addr} I32:1 Resolve Get:{byte} Store8:0 Get:{old} I64:1 Add64 Set:{nxt}
                Block:64 Block:64 Get:{nxt} {read(ptr,16)} GeS64 BrIf:0
                {address(ptr,8)} Set:{addr} Get:{nxt} Set:{saved} Get:{addr} I32:8 Resolve Get:{saved} Store64:0
                {address(ptr,32)} Set:{addr} {read(ptr,24)} Set:{saved}""")
    token(m, nxt, saved, saved)
    m.match(f"""Set:{byte} Get:{addr} I32:1 Resolve Get:{byte} Store8:0
                Block:64 {read(ptr,32)} Extend32 I64:255 Ne64 BrIf:0""")
    for fallback in (False, True):
        if not inline:
            m.match(f"Get:0 Call:{ids['parse_refresh']}")
        elif embedded and fallback:
            refresh(m, 3, 9, 10, 11, 4, 5, 3, True)
        else:
            m.match(f"Get:{ptr} Set:{addr}")
            refresh(m, addr, nxt, saved, saved+1, byte, byte+1, addr, True)
        m.match("End" if fallback else "End Br:1 End")
    m.match(f"Get:{old} Set:{8 if embedded else 1} Br:0 End")


def machine(binary, ids):
    methods = {}
    for name in SOURCE:
        ins = b"\x7f\x7e" if name == "parse_accept" else b"\x7f"
        out = b"" if name == "parse_refresh" else b"\x7f" if name == "parse_accept" else b"\x7e"
        methods[name] = resize.Machine(binary, ids[name], ins, out)
    m = methods["parse_kind"]
    m.match("Global:1 Set:2")
    kind(m, 0, 1)
    m.match("Get:2 WriteGlobal:1 Get:1 End")
    m = methods["parse_accept"]
    m.match("Block:64 Block:64 Get:0")
    inline = m.code[m.i][0] == "Set"
    if inline:
        m.match("Set:3")
        kind(m, 3, 7)
        m.match("Get:7")
    else:
        m.match(f"Call:{ids['parse_kind']}")
    m.match("Get:1 Eq64 BrIf:0 I32:0 Set:2 Br:1 End Get:0")
    if inline:
        m.match("Set:3")
        advance(m, ids, True, True)
        m.match("Get:8")
    else:
        m.match(f"Call:{ids['parse_next']}")
    m.match("Drop I32:1 Set:2 Br:0 End Get:2 End")
    advance(methods["parse_next"], ids, inline)
    methods["parse_next"].match("Get:1 End")
    refresh(methods["parse_refresh"], 0, 1, 2, 3, 4, 5, 5, inline)
    methods["parse_refresh"].match("End")
    require(all(m.i == len(m.code) for m in methods.values()), "trailing cursor instructions")
    return dict(inline=inline, bodies={name: m.info for name, m in methods.items()})


def collect(a, wasm, report):
    roots = source(a)
    ids = {name: report["wasm"]["functions"][root]["index"] for name, root in roots.items()}
    result = machine(layout(wasm), ids)
    a.counts["cursor_bodies"] = len(ids)
    return dict(roots=roots, wasm_sha256=report["wasm_sha256"], **result,
                shapes=[("advance", 40, 255), ("updates", 8, 32, 37), ("linked", 40, 255)])


def proofs(shapes):
    lines = ["import Base", "import ./Cursor.bend as C", "import ./CursorFrame.bend as F",
             "import ./CursorCall.bend as A", ""]
    for (name, *values), theorem, proof in zip(shapes, ("C.Contract", "F.Updates", "A.Call"),
                                               ("C.checked(40n,255n)", "F.checked()", "A.checked(40n,255n)"), strict=True):
        args = ",".join(f"{n}n" for n in values)
        lines.extend([f"def {name}() -> {theorem}({args}):", f"  {proof}", ""])
    return "\n".join(lines)


def audit(shapes, proof):
    entries = set(proof.read_text().splitlines())
    for (name, *values), theorem in zip(shapes, ("Cursor_3a_Contract", "CursorFrame_3a_Updates",
                                                "CursorCall_3a_Call"), strict=True):
        args = " ".join(f"+{nat(n)}" for n in values)
        require(f"{name} : ({theorem} {args}) =" in entries, f"wrong kernel cursor statement {name}")
