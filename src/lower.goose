import ir;

// Keep each direct callee as a separate Bend function. Only the public
// wrapper converts input data to Goose values. A call evaluates all of
// its arguments, even if a parameter is unused in the body.
struct Binding { symbol: i64, ty: i64 }
struct Context { ir: IR, bindings: const Binding[:], function: Node }
struct Work { memory: bool = false, pending: i64[>..] }

fn reject(ir: IR, n: Node, why: const u8[:]) {
    let line = if n.token >= 0 { ir.tokens[n.token].line } else { 0 };
    fail(str("line ", line, " (node kind ", n.kind, "): ", why));
}

fn find_function(ir: IR, selected: const u8[:]) -> i64 {
    var found = -1;
    var id = ir.nodes[0].first;
    while id >= 0 {
        let n = ir.nodes[id];
        if n.kind == N_FUNCTION && ir.tokens[n.token].source == 0 && ir.tokens[n.token].target &&
            (selected.len == 0 || str(id) == selected) {
            if found >= 0 { fail("ambiguous function name in input module"); }
            found = id;
        }
        id = n.next;
    }
    if found < 0 { fail("no such top-level function in input module"); }
    return found;
}

fn check_function(ir: IR, f: Node) {
    let disallowed = F_GENERIC | 65536 | 18014398509481984; // thread and coroutine
    if f.kind != N_FUNCTION || (f.flags & (F_CHECKED | disallowed)) != F_CHECKED || f.right < 0 || f.third >= 0 {
        reject(ir, f, "expected a checked, non-generic function body");
    }
    if f.left < 0 { reject(ir, f, "expected a result"); }
    let a = ir.nodes[f.left];
    if a.next >= 0 && ir.nodes[a.next].next >= 0 { reject(ir, f, "expected one or two results"); }
}

fn bend_type(ty: i64, memory: bool) -> const u8[:] {
    if ty == BOOL { return "Bool"; }
    if ty == BYTES && memory { return "List<&2, Nat>"; }
    if ty == I8 || ty == U8 || ty == U64 || ty == I64 || ty == BYTES { return "Nat"; }
    fail("unsupported type, expected bool, i8, u8, u64, i64 or const u8[:]");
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

recursive fn expr(c: Context, id: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let n = ir.nodes[id];
    if n.coerced >= 0 { reject(ir, n, "implicit conversion"); }
    if n.kind == N_NAME {
        for b, i in c.bindings {
            if b.symbol >= 0 && b.symbol == n.symbol && b.ty == n.ty {
                out.append(str("v", i));
                return;
            }
        }
        reject(ir, n, "unbound name or global");
    } else if n.kind == N_BOOL && n.ty == BOOL {
        out.append(if n.integer == 0 { "S.bit(False{})" } else { "S.bit(True{})" });
    } else if n.kind == N_INTEGER && (n.ty == U64 || n.ty == U8 || n.ty == I64) && n.integer >= 0 {
        out.append(str("S.word(", n.integer, "n)"));
    } else if n.kind == N_UNARY && n.integer == 47 && n.ty == BOOL && ir.nodes[n.left].ty == BOOL {
        out.append("S.invert("); expr(c, n.left, work, out); out.push(')');
    } else if n.kind == N_BINARY {
        out.append("S.binary("); out.append(binary_op(ir, n)); out.append(", S.Exact{}, ");
        expr(c, n.left, work, out); out.append(", ");
        expr(c, n.right, work, out); out.push(')');
    } else if n.kind == N_CAST && n.ty == I8 && ir.nodes[n.left].ty == U8 && (n.flags & F_WRAPPING_CAST) != 0 {
        out.append("S.wrap_i8("); expr(c, n.left, work, out); out.push(')');
    } else if n.kind == N_CAST && n.ty == U64 && ir.nodes[n.left].ty == I64 {
        // i64 parameters are already represented by their u64 bit patterns.
        // A checked conversion is only total on a slice length.
        if (n.flags & F_WRAPPING_CAST) == 0 && (ir.nodes[n.left].kind != N_CALL ||
            (ir.symbols[ir.nodes[n.left].symbol].flags & S_BUILTIN) == 0) {
            reject(ir, n, "checked signed cast requires a slice length");
        }
        expr(c, n.left, work, out);
    } else if n.kind == N_INDEX && n.ty == U8 && ir.nodes[n.left].ty == BYTES && ir.nodes[n.right].ty == I64 {
        work.memory = true;
        out.append("S.apply(~S.index, "); expr(c, n.left, work, out); out.append(", ");
        expr(c, n.right, work, out); out.push(')');
    } else if n.kind == N_CALL && n.symbol >= 0 {
        let s = ir.symbols[n.symbol];
        if (s.flags & S_BUILTIN) != 0 {
            if n.ty != I64 || s.declaration != -1 || s.name < 0 || !ir.tokens[s.name].len_name ||
                n.first < 0 || ir.nodes[n.first].ty != BYTES || ir.nodes[n.first].next >= 0 {
                reject(ir, n, "unsupported builtin call");
            }
            out.append("S.length("); expr(c, n.first, work, out); out.push(')');
        } else {
            if s.declaration < 0 || n.left < 0 || ir.nodes[n.left].kind != N_NAME ||
                ir.nodes[n.left].symbol != n.symbol { reject(ir, n, "expected a direct call"); }
            let f = ir.nodes[s.declaration];
            check_function(ir, f);
            if ir.nodes[f.left].next < 0 && ir.nodes[f.left].ty != n.ty {
                reject(ir, n, "call result conversion");
            }
            var seen = false;
            for k in work.pending { if k == s.declaration { seen = true; } }
            if !seen { work.pending.push(s.declaration); }
            out.append(str("fn", s.declaration, "("));
            var arg_id = n.first;
            var param_id = f.first;
            while arg_id >= 0 && param_id >= 0 {
                if ir.nodes[arg_id].ty != ir.nodes[param_id].ty { reject(ir, n, "argument conversion"); }
                if arg_id != n.first { out.append(", "); }
                expr(c, arg_id, work, out);
                arg_id = ir.nodes[arg_id].next;
                param_id = ir.nodes[param_id].next;
            }
            if arg_id >= 0 || param_id >= 0 { reject(ir, n, "wrong argument count"); }
            out.push(')');
        }
    } else if n.kind == N_IF && n.ty == BOOL && n.third >= 0 {
        out.append("S.choose("); expr(c, n.left, work, out);
        out.append(", "); expr(c, n.right, work, out);
        out.append(", "); expr(c, n.third, work, out); out.push(')');
    } else if n.kind == N_BLOCK && n.first >= 0 && ir.nodes[n.first].next == -1 && ir.nodes[n.first].ty == n.ty {
        expr(c, n.first, work, out);
    } else {
        reject(ir, n, "unsupported expression");
    }
}

fn emit_result(c: Context, id: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    if id < 0 { reject(ir, c.function, "missing return"); }
    let ret = ir.nodes[id];
    let expected = ir.nodes[c.function.left];
    if ret.kind != N_RETURN || ret.symbol != c.function.symbol || ret.next >= 0 || ret.first < 0 ||
        ir.nodes[ret.first].ty != expected.ty {
        reject(ir, ret, "expected a final return without conversion");
    }
    let second = ir.nodes[ret.first].next;
    if (expected.next >= 0) != (second >= 0) { reject(ir, ret, "result count differs"); }
    if expected.ty == BYTES { work.memory = true; }
    if second >= 0 {
        if ir.nodes[second].ty != ir.nodes[expected.next].ty || ir.nodes[second].next >= 0 {
            reject(ir, ret, "expected two matching results");
        }
        if ir.nodes[second].ty == BYTES { work.memory = true; }
        out.append("S.apply(~S.pair, ");
    }
    expr(c, ret.first, work, out);
    if second >= 0 {
        out.append(", "); expr(c, second, work, out); out.push(')');
    }
}

fn emit_function(ir: IR, index: i64, work: Work&, out: u8[>..]&) {
    let f = ir.nodes[index];
    check_function(ir, f);
    var bindings: Binding[>..] = [];
    out.append(str("def fn", index, "("));
    var id = f.first;
    while id >= 0 {
        let p = ir.nodes[id];
        if p.kind != N_PARAM || p.symbol < 0 { reject(ir, p, "unsupported parameter"); }
        if bindings.len > 0 { out.append(", "); }
        out.append(str("+v", bindings.len, ": S.Value"));
        bindings.push(Binding { p.symbol, p.ty });
        id = p.next;
    }
    out.append(") -> S.Value:\n");
    if ir.nodes[f.right].kind != N_BLOCK { reject(ir, f, "expected a function block"); }
    id = ir.nodes[f.right].first;
    while id >= 0 && ir.nodes[id].kind == N_VARIABLE {
        let n = ir.nodes[id];
        if (n.flags & F_VAR) != 0 || n.symbol < 0 || n.right < 0 ||
            ((n.flags & F_MULTI) == 0 && n.ty != ir.nodes[n.right].ty) {
            reject(ir, n, "expected immutable let without conversion");
        }
        out.append(str("  +v", bindings.len, " : S.Value = "));
        expr(Context { ir, bindings, f }, n.right, work, out);
        out.push(10);
        if (n.flags & F_MULTI) != 0 {
            if n.first < 0 || ir.nodes[n.first].next < 0 || ir.nodes[n.right].kind != N_CALL {
                reject(ir, n, "expected a pair from a direct call");
            }
            let a = ir.nodes[n.first];
            let b = ir.nodes[a.next];
            if a.kind != N_BINDING || b.kind != N_BINDING || b.next >= 0 || a.symbol != n.symbol ||
                b.symbol < 0 || (a.flags & F_VAR) != 0 || (b.flags & F_VAR) != 0 {
                reject(ir, n, "expected two immutable bindings");
            }
            let pair = bindings.len;
            bindings.push(Binding { -1, ir.nodes[n.right].ty });
            out.append(str("  +v", bindings.len, " : S.Value = S.first(v", pair, ")\n"));
            bindings.push(Binding { a.symbol, a.ty });
            out.append(str("  +v", bindings.len, " : S.Value = S.second(v", pair, ")\n"));
            bindings.push(Binding { b.symbol, b.ty });
        } else {
            bindings.push(Binding { n.symbol, n.ty });
        }
        id = n.next;
    }
    let c = Context { ir, bindings, f };
    out.append("  ");
    for i in bindings.len { out.append(str("S.seq(v", i, ", ")); }
    var close = bindings.len;
    while id >= 0 && ir.nodes[id].kind == N_IF {
        let branch = ir.nodes[id];
        if branch.third >= 0 || branch.ty != 0 || ir.nodes[branch.left].ty != BOOL ||
            ir.nodes[branch.right].kind != N_BLOCK { reject(ir, branch, "expected a returning guard"); }
        out.append("S.choose("); expr(c, branch.left, work, out); out.append(", ");
        emit_result(c, ir.nodes[branch.right].first, work, out);
        out.append(",\n    ");
        close += 1;
        id = branch.next;
    }
    emit_result(c, id, work, out);
    for i in close { out.push(')'); }
    out.append("\n\n");
}

// Bend checks definitions in file order. Emit each dependency first
// and reject recursive call graphs instead of unfolding them.
struct Definition { start: i64 = -1, end: i64 = -1, emitted: bool = false }

fn lower(ir: IR, selected: const u8[:], out: u8[>..]&) {
    let root = find_function(ir, selected);
    let f = ir.nodes[root];
    var defs: Definition[>..] = [];
    for i in ir.nodes.len { defs.push(Definition { .. }); }
    var stack: i64[>..] = [root];
    var bodies: u8[>..] = [];
    var memory = false;
    out.append("import Base\nimport ./Semantics.bend as S\n\n");
    while stack.len > 0 {
        let index = stack.pop();
        if index < 0 {
            let item = defs[-1 - index];
            out.append(bodies[item.start..item.end]);
            defs[-1 - index].emitted = true;
            continue;
        }
        if defs[index].emitted { continue; }
        if defs[index].start >= 0 { reject(ir, ir.nodes[index], "recursive call graph"); }
        var work = Work { pending: [], .. };
        defs[index].start = bodies.len;
        emit_function(ir, index, work, bodies);
        defs[index].end = bodies.len;
        if work.memory { memory = true; }
        stack.push(-1 - index);
        for callee in work.pending { stack.push(callee); }
    }

    out.append("def run(");
    var args: u8[>..] = [];
    var i = 0;
    var id = f.first;
    while id >= 0 {
        let ty = ir.nodes[id].ty;
        if i > 0 { out.append(", "); args.append(", "); }
        out.append(str("+p", i, ": ", bend_type(ty, memory)));
        let convert = if ty == BOOL { "bit" } else if ty == I8 { "i8" } else if ty == BYTES {
            if memory { "view" } else { "extent" }
        } else { "word" };
        args.append(str("S.", convert, "(p", i, ")"));
        i += 1;
        id = ir.nodes[id].next;
    }
    let predicate = ir.nodes[f.left].ty == BOOL && ir.nodes[f.left].next < 0;
    out.append(if predicate { ") -> Maybe<&2, Bool>:\n  S.predicate(" } else { ") -> S.Value:\n  " });
    out.append(str("fn", root, "(")); out.append(args); out.push(')');
    if predicate { out.push(')'); }
    out.push(10);
}
