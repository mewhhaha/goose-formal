import ir;

// Names in Bend are positional. Resolve Goose uses by symbol, never by
// spelling. A byte slice can only be observed through the builtin len.
struct Binding { symbol: i64, ty: i64, parameter: bool }
struct Context { ir: IR, bindings: const Binding[:] }

fn reject(ir: IR, n: Node, why: const u8[:]) {
    let line = if n.token >= 0 { ir.tokens[n.token].line } else { 0 };
    fail(str("line ", line, " (node kind ", n.kind, "): ", why));
}

fn find_function(ir: IR) -> Node {
    var found = -1;
    var id = ir.nodes[0].first;
    while id >= 0 {
        let n = ir.nodes[id];
        if n.kind == N_FUNCTION && ir.tokens[n.token].source == 0 && ir.tokens[n.token].target {
            if found >= 0 { fail("ambiguous function name in input module"); }
            found = id;
        }
        id = n.next;
    }
    if found < 0 { fail("no such top-level function in input module"); }
    let f = ir.nodes[found];
    let disallowed = F_GENERIC | 65536 | 18014398509481984; // thread and coroutine
    if (f.flags & (F_CHECKED | disallowed)) != F_CHECKED || f.right < 0 || f.third >= 0 {
        reject(ir, f, "expected a checked, non-generic function body");
    }
    if f.left < 0 || ir.nodes[f.left].ty != BOOL || ir.nodes[f.left].next >= 0 {
        reject(ir, f, "expected a single bool result");
    }
    return f;
}

fn bend_type(ty: i64) -> const u8[:] {
    if ty == BOOL { return "Bool"; }
    if ty == U8 || ty == U64 || ty == I64 || ty == BYTES { return "Nat"; }
    fail("unsupported type, expected bool, u8, u64, i64 or const u8[:]");
    return "";
}

fn binary_op(ir: IR, n: Node) -> const u8[:] {
    let a = ir.nodes[n.left].ty;
    let b = ir.nodes[n.right].ty;
    if a == BOOL && b == BOOL && n.ty == BOOL {
        if n.integer == 52 { return "S.And{}"; }
        if n.integer == 53 { return "S.Or{}"; }
    }
    if (a == U64 || a == U8) && b == a && n.aux == a {
        if n.integer == 22 && a == U64 && n.ty == U64 { return "S.Sub{}"; }
        if n.ty == BOOL {
            if n.integer == 37 { return "S.Eq{}"; }
            if n.integer == 38 { return "S.Ne{}"; }
            if n.integer == 39 { return "S.Lt{}"; }
            if n.integer == 40 { return "S.Gt{}"; }
            if n.integer == 41 { return "S.Le{}"; }
            if n.integer == 42 { return "S.Ge{}"; }
        }
    }
    reject(ir, n, "unsupported binary operator or operand types");
    return "";
}

recursive fn expr(c: Context, id: i64, out: u8[>..]&) {
    let ir = c.ir;
    let n = ir.nodes[id];
    if n.coerced >= 0 { reject(ir, n, "implicit conversion"); }
    if n.kind == N_NAME {
        for b, i in c.bindings {
            if b.symbol == n.symbol && b.ty == n.ty {
                if b.parameter {
                    out.append(if b.ty == BOOL { "S.Bit{" } else { "S.Word{" });
                    out.append(str("p", i, "}"));
                }
                else { out.append(str("v", i)); }
                return;
            }
        }
        reject(ir, n, "unbound name or global");
    } else if n.kind == N_BOOL && n.ty == BOOL {
        out.append(if n.integer == 0 { "S.Bit{False{}}" } else { "S.Bit{True{}}" });
    } else if n.kind == N_INTEGER && (n.ty == U64 || n.ty == U8) && n.integer >= 0 {
        out.append(str("S.Word{", n.integer, "n}"));
    } else if n.kind == N_UNARY && n.integer == 47 && n.ty == BOOL && ir.nodes[n.left].ty == BOOL {
        out.append("S.invert("); expr(c, n.left, out); out.push(')');
    } else if n.kind == N_BINARY {
        out.append("S.binary("); out.append(binary_op(ir, n)); out.append(", S.Exact{}, ");
        expr(c, n.left, out); out.append(", ");
        expr(c, n.right, out); out.push(')');
    } else if n.kind == N_CAST && n.ty == U64 && ir.nodes[n.left].ty == I64 {
        // i64 parameters are already represented by their u64 bit patterns.
        // A checked conversion is only total on a slice length.
        if (n.flags & F_WRAPPING_CAST) == 0 && ir.nodes[n.left].kind != N_CALL {
            reject(ir, n, "checked signed cast requires a slice length");
        }
        expr(c, n.left, out);
    } else if n.kind == N_CALL && n.ty == I64 && n.symbol >= 0 && n.first >= 0 {
        let s = ir.symbols[n.symbol];
        let arg_node = ir.nodes[n.first];
        if (s.flags & S_BUILTIN) == 0 || s.declaration != -1 || s.name < 0 ||
            !ir.tokens[s.name].len_name || arg_node.ty != BYTES || arg_node.next >= 0 {
            reject(ir, n, "only builtin byte slice length is supported");
        }
        expr(c, n.first, out);
    } else if n.kind == N_IF && n.ty == BOOL && n.third >= 0 {
        out.append("S.choose("); expr(c, n.left, out);
        out.append(", "); expr(c, n.right, out);
        out.append(", "); expr(c, n.third, out); out.push(')');
    } else if n.kind == N_BLOCK && n.first >= 0 && ir.nodes[n.first].next == -1 && ir.nodes[n.first].ty == n.ty {
        expr(c, n.first, out);
    } else {
        reject(ir, n, "unsupported expression");
    }
}

fn lower(ir: IR, out: u8[>..]&) {
    let f = find_function(ir);
    var bindings: Binding[>..] = [];
    out.append("import Base\nimport ./Semantics.bend as S\n\ndef run(");
    var id = f.first;
    while id >= 0 {
        let p = ir.nodes[id];
        if p.kind != N_PARAM || p.symbol < 0 { reject(ir, p, "unsupported parameter"); }
        if bindings.len > 0 { out.append(", "); }
        out.append(str("+p", bindings.len, ": ", bend_type(p.ty)));
        bindings.push(Binding { symbol: p.symbol, ty: p.ty, parameter: true });
        id = p.next;
    }
    out.append(") -> Maybe<&2, Bool>:\n");
    let count = bindings.len;
    if ir.nodes[f.right].kind != N_BLOCK { reject(ir, f, "expected a function block"); }
    id = ir.nodes[f.right].first;
    while id >= 0 && ir.nodes[id].kind == N_VARIABLE {
        let n = ir.nodes[id];
        if (n.flags & F_VAR) != 0 || n.symbol < 0 || n.right < 0 || n.ty != ir.nodes[n.right].ty {
            reject(ir, n, "expected immutable let without conversion");
        }
        out.append(str("  +v", bindings.len, " : S.Value = "));
        expr(Context { ir: ir, bindings: bindings }, n.right, out);
        out.push(10);
        bindings.push(Binding { symbol: n.symbol, ty: n.ty, parameter: false });
        id = n.next;
    }
    if id < 0 { reject(ir, f, "missing return"); }
    let ret = ir.nodes[id];
    if ret.kind != N_RETURN || ret.symbol != f.symbol || ret.next >= 0 || ret.first < 0 ||
        ir.nodes[ret.first].next >= 0 || ir.nodes[ret.first].ty != BOOL {
        reject(ir, ret, "expected a single final bool return");
    }
    out.append("  S.predicate(");
    for i in count..bindings.len {
        out.append(str("S.seq(v", i, ", "));
    }
    expr(Context { ir: ir, bindings: bindings }, ret.first, out);
    for i in count..bindings.len { out.push(')'); }
    out.append(")\n");
}
