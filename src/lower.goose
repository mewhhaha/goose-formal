import ir;

// Keep each direct callee as a separate Bend function. Only the public
// wrapper converts input data to Goose values. A call evaluates all of
// its arguments, even if a parameter is unused in the body.
struct Binding { symbol: i64, ty: i64 }
struct Context { ir: IR, bindings: const Binding[:], function: Node, cell: i64 }
// An array parameter and its field in the record of updates.
struct ArrayView { symbol: i64, ty: i64, field: i64 }
struct IndexedFold {
    loop_id: i64, condition: i64, child: i64, action: i64, advance: i64,
    cursor: Binding, acc: Binding,
}
// A loop whose child queries may sit anywhere in its body, also behind a
// helper that calls the query back.
struct FrameLoop {
    loop_id: i64, advance: i64, cursor: Binding, acc: Binding,
}
struct BreakScan {
    loop_id: i64, test: i64, child: i64, advance: i64, cursor: Binding, acc: Binding,
}
// A statement list to run after the current one, and the one after that.
struct Later { id: i64 = -1, link: i64 = -1 }

root struct Work {
    constants: i64[>..], lifting: bool = false,
    scans: BreakScan[>..], depth: i64 = -1, indexed_child: i64 = -1,
    finding: bool = false, querying: bool = false, tailing: bool = false, outer: Binding = Binding { -1, -1 },
    lending: i64 = -1, text_guard: i64 = -1,
    ordinal: i64 = 0, row_push: bool = false, raw_cell: bool = false, memory: bool = false, arithmetic: bool = false,
    field_writer: bool = false, counted: i64 = -1, field_ordinal: i64 = -1, counter: i64 = 0,
    revising: bool = false, stages: i64 = 0, counted_link: bool = false, guard_literal: i64 = -1,
    guarded_scan: bool = false, fold: i64 = -1, cursor: i64 = -1, acc: i64 = -1,
    indexed: IndexedFold[>..], keys: i64 = -1, links: i64 = -1,
    search: i64 = -1, edges: i64 = 0, child_row: i64 = -1, deep: bool = false, nest: i64 = -1, limit: i64 = 0, locals: i64 = 0,
    row_argument: i64 = -1, byte_field: i64 = -1, stored_bytes: i64 = -1, sequence: bool = false, procedure: bool = false, trace: i64 = -1,
    repeats: i64 = 0, origin: i64 = -1, extent: i64 = -1, probing: bool = false,
    // The self call inside a setter's argument, and an argument whose
    // answer is already bound to a local.
    nested_child: i64 = -1, answered: i64 = -1, answer: i64 = -1,
    // Walks inside a bounded query, and the most locals that one keeps.
    child_walks: i64 = 0, walk_locals: i64 = 0,
    // The loop of a bounded query that marks its rows.
    marked_loop: i64 = -1,
    // Loops over integers, and one walk inside another with its return.
    rounds: i64 = 0, inner_walk: i64 = -1, inner_return: i64 = -1, inner: Binding[>..],
    // A query with several field loops, a tail call and a mutual helper.
    // `back` is set while that helper is extracted: calls to this function
    // go to the caller's child query.
    framed: bool = false, helper: i64 = -1, back: i64 = -1, frames: FrameLoop[>..],
    // Read any nesting of loops one statement at a time, in the whole graph.
    // Such a loop can change one record, at this position, and go through a
    // local array, with a limit of its own.
    general: bool = false, text: u8[>..], list_limit: Text = Text { .. }, written: i64 = -1,
    // The fields that loops change, see Changed.
    changes: i64[>..],
    // The local that holds the written record as it was at first, if there are several loops.
    first_version: i64 = -1,
    copied: i64 = -1, copied_item: i64 = -1,
    // The checked function, and the arguments of its first call of this one.
    root: i64 = -1, loop_caller: i64 = -1, given_first: i64 = -1, initial_groups: bool = false, initial_power: bool = false,
    initial_magnitude: bool = false,
    pending: i64[>..], fields: i64[>..], later: Later[>..], cleared_bytes: i64[>..],
    // Recursive functions used by the definition being written.
    helpers: u8[>..],
    // The code behind branches of a function that places rows.
    tails: u8[>..],
    flags: i64[>..], shared: i64[>..], views: ArrayView[>..],
    pair_first: bool = false, pair_second: bool = false, pair_growth: bool = false,
    // The fields of the byte arrays read as one view.
    byte_reads: i64[>..], walks: i64 = 0,
    // Field writers that get the whole record from this one.
    passes: i64[>..], passed: bool = false,
    // Where a block that falls off its end continues.
    resumes: Resume[>..],
    // The slot of the record that a procedure writes, and the parts of
    // its expressions that already have a slot of their own.
    edited: i64 = 0, joined: i64[>..], lifted: Lifted[>..],
    // The field behind a table parameter, and those that this function
    // passes to its callees.
    same_field: i64 = -1, given: Same[>..],
    // The position of such a parameter, which has no value of its own.
    absent: i64 = -1
}

// Thread the module flags read by this call graph through every
// generated definition. A flag is the value at entry, even when its
// checked declaration has a literal initializer.
fn flag_args(shared: const i64[:], has_args: bool, signature: bool, out: u8[>..]&) {
    for sym, i in shared {
        if i > 0 || has_args { out.append(", "); }
        if signature { out.push('+'); }
        // A negative entry stands for the answers of a function with its own proof.
        out.append(if sym < 0 { str("a", -1 - sym) } else { str("g", sym) });
        if signature { out.append(if sym < 0 { ": S.Atom" } else { ": Bool" }); }
    }
}

fn collect_flag(flags: i64[>..]&, sym: i64) {
    for id in flags { if id == sym { return; } }
    var i = flags.len;
    flags.push(sym);
    while i > 0 && flags[i - 1] > sym {
        flags[i] = flags[i - 1];
        i -= 1;
    }
    flags[i] = sym;
}

fn reject(ir: IR, n: Node, why: const u8[:]) {
    let line = if n.token >= 0 { ir.tokens[n.token].line } else { 0 };
    fail(str("line ", line, " (node kind ", n.kind, "): ", why));
}

fn find_function(ir: IR, target: i64, selected: const u8[:]) -> i64 {
    var found = -1;
    for module, index in ir.nodes {
        if module.kind != N_MODULE || (selected.len == 0 && index != 0) { continue; }
        var id = module.first;
        while id >= 0 {
            let n = ir.nodes[id];
            if n.kind == N_FUNCTION && ir.tokens[n.token].target == target &&
                ir.tokens[n.token].source == ir.tokens[module.token].source &&
                (selected.len == 0 || str(id) == selected) {
                if found >= 0 { fail("ambiguous function name in input module"); }
                found = id;
            }
            id = n.next;
        }
    }
    if found < 0 { fail("no such top-level function in input module"); }
    return found;
}

// A leading exclusive reference to an ordinary dynamic byte array.
// A writer returns its post-state in the model and no Goose value.
fn buffer_type(ir: IR, ty: i64) -> bool {
    if ty < 0 { return false; }
    let r = ir.types[ty];
    if r.kind != 7 || r.flags != 0 || r.element < 0 { return false; }
    let a = ir.types[r.element];
    return a.kind == 5 && a.array_kind == 3 && a.storage == 0 && a.flags == 0 && a.element == U8;
}

fn growth_type(ir: IR, ty: i64) -> bool {
    if ty < 0 { return false; }
    let r = ir.types[ty];
    if r.kind != 7 || r.flags != 0 || r.element < 0 { return false; }
    let a = ir.types[r.element];
    return a.kind == 5 && a.array_kind == 3 && a.storage == 0 && a.flags == 0 && a.count == -1 &&
           (a.element == I32 || a.element == I64 || (a.element >= 0 && ir.types[a.element].kind == 8));
}

// The array reference can be a field of an ordinary record. Identify
// it from the length read. emit_growth checks both uses of this address.
fn growth_member(ir: IR, f: Node) -> i64 {
    let ret = ir.nodes[ir.nodes[f.right].first];
    let loop_node = ir.nodes[ret.first];
    if loop_node.left < 0 { return -1; }
    let test = ir.nodes[loop_node.left];
    if test.kind != N_BINARY || test.integer != 41 || test.left < 0 { return -1; }
    let length = ir.nodes[test.left];
    if length.kind != N_CALL || length.first < 0 { return -1; }
    let arg = ir.nodes[length.first];
    if arg.kind != N_UNARY || arg.left < 0 { return -1; }
    let field = ir.nodes[arg.left];
    if field.kind != N_MEMBER || !growth_type(ir, field.ty) ||
       ir.types[ir.types[ir.types[field.ty].element].element].kind != 8 { return -1; }
    return arg.left;
}

// Byte arrays also support ordinary writers. Other arrays can be edited
// like a record. Only a terminal while expression can be the growth
// profile checked by emit_growth.
fn growth_loop(ir: IR, f: Node) -> bool {
    if f.first < 0 || f.right < 0 { return false; }
    let ty = ir.nodes[f.first].ty;
    if f.left >= 0 { return false; }
    let first = ir.nodes[f.right].first;
    if first < 0 { return false; }
    let ret = ir.nodes[first];
    if ret.kind != N_RETURN || ret.first < 0 || ir.nodes[ret.first].kind != N_WHILE { return false; }
    return growth_type(ir, ty) || buffer_type(ir, ty) ||
           (projected(ir, ty) && ir.types[ty].flags == 0 && growth_member(ir, f) >= 0);
}

// The position of the byte buffer that a void function appends to. It
// may stand anywhere if every other reference is a record to read from.
fn output_slot(ir: IR, f: Node) -> i64 {
    if f.first < 0 { return -1; }
    var found = -1;
    var records = false;
    var slot = 0;
    var id = f.first;
    while id >= 0 {
        let ty = ir.nodes[id].ty;
        if buffer_type(ir, ty) {
            if found >= 0 { return if buffer_type(ir, ir.nodes[f.first].ty) { 0 } else { -1 }; }
            found = slot;
        } else if ty >= 0 && ir.types[ty].kind == 7 && !cursor_type(ir, ty) && projected(ir, ty) { records = true; }
        id = ir.nodes[id].next;
        slot++;
    }
    return if found == 0 || records && f.left < 0 { found } else { -1 };
}

fn writer(ir: IR, f: Node) -> bool {
    return output_slot(ir, f) >= 0 || growth_loop(ir, f);
}

fn reads_records(ir: IR, f: Node) -> bool {
    if output_slot(ir, f) < 0 { return false; }
    var id = f.first;
    while id >= 0 {
        if projected(ir, ir.nodes[id].ty) { return true; }
        id = ir.nodes[id].next;
    }
    return false;
}

fn output_param(ir: IR, f: Node) -> Node {
    return parameter(ir, f, if growth_loop(ir, f) { 0 } else { output_slot(ir, f) });
}

// A tail link has two destinations. The endpoints are either two i64
// references, or a second record accompanying a length and push.
fn link_mode(ir: IR, f: Node) -> i64 {
    if f.left >= 0 || f.first < 0 || f.right < 0 { return 0; }
    let owner = ir.nodes[f.first];
    if owner.next < 0 || !projected(ir, owner.ty) || ir.types[owner.ty].flags != 0 { return 0; }
    let other = ir.nodes[owner.next];
    if other.ty < 0 || other.next < 0 { return 0; }
    let start = ir.nodes[f.right].first;
    let arg = ir.nodes[other.next];
    if other.ty == I64 && arg.ty == I64 && arg.next < 0 && start >= 0 &&
       ir.nodes[start].kind == N_IF && ir.nodes[start].next >= 0 &&
       ir.nodes[ir.nodes[start].next].kind == N_VARIABLE &&
       ir.nodes[ir.nodes[start].next].ty >= 0 &&
       ir.types[ir.nodes[ir.nodes[start].next].ty].kind == 7 { return 3; }
    let ref = ir.types[other.ty];
    if ref.kind != 7 || ref.flags != 0 { return 0; }
    if ref.element == I64 && arg.ty == other.ty && arg.next >= 0 &&
       ir.nodes[arg.next].ty == I64 && ir.nodes[arg.next].next < 0 { return 1; }
    if projected(ir, other.ty) && arg.ty == I64 && arg.next < 0 && start >= 0 &&
       ir.nodes[start].kind == N_VARIABLE && ir.nodes[start].next >= 0 &&
       push_builtin(ir, ir.nodes[ir.nodes[start].next]) { return 2; }
    return 0;
}

// A statement procedure claims nothing about inputs that lead to an error
// report: a call of `diagnose`, or of a function that always ends in one, such
// as `cg_fail`.
recursive fn stops_claim(ir: IR, f: Node, depth: i64) -> bool {
    if !ir.steps || depth == 0 || f.kind != N_FUNCTION || f.right < 0 { return false; }
    if ir.tokens[f.token].stops { return true; }
    var id = ir.nodes[f.right].first;
    if id < 0 { return false; }
    while ir.nodes[id].next >= 0 {
        if leaves_early(ir, id) { return false; }
        id = ir.nodes[id].next;
    }
    return ends_claim(ir, id, depth);
}

// Whether a statement is such a call, also as the value of a return. The
// arguments hold no call and nothing that ends a loop or a function.
recursive fn ends_claim(ir: IR, id: i64, depth: i64) -> bool {
    var at = id;
    if ir.nodes[at].kind == N_RETURN && ir.nodes[at].first >= 0 { at = ir.nodes[at].first; }
    let n = ir.nodes[at];
    if !ir.steps || n.kind != N_CALL || n.symbol < 0 { return false; }
    var arg = n.first;
    while arg >= 0 {
        if leaves_early(ir, arg) || contains_kind(ir, arg, N_CALL, N_CALL) || contains_kind(ir, arg, N_BREAK, N_CONTINUE) { return false; }
        arg = ir.nodes[arg].next;
    }
    let root = ir.symbols[n.symbol].declaration;
    return root >= 0 && stops_claim(ir, ir.nodes[root], depth - 1);
}

// Whether anything in a statement can leave the function early.
fn leaves_early(ir: IR, id: i64) -> bool {
    return contains_kind(ir, id, N_RETURN, N_RETURN) || contains_kind(ir, id, N_GUARD, N_GUARD)
        || contains_kind(ir, id, N_RESULT, N_DEFER) || contains_kind(ir, id, N_YIELD, N_YIELD);
}

let CLAIM_DEPTH = 32;

// A mutable parameter may be used for reads only. Follow its symbol
// through direct reborrows, including a change in argument position.
// This selects the result slot. edit still checks every assignment.
fn writes_parameter(ir: IR, f: Node, symbol: i64) -> bool {
    if stops_claim(ir, f, CLAIM_DEPTH) { return false; }
    var todo: ReceiverPath[>..] = [];
    var seen: ReceiverPath[>..] = [];
    todo.push(ReceiverPath { f.right, symbol });
    while todo.len > 0 {
        let path = todo[todo.len - 1];
        todo.pop();
        if path.statement < 0 { continue; }
        var found = false;
        for old in seen {
            if old.statement == path.statement && old.receiver == path.receiver { found = true; break; }
        }
        if found { continue; }
        seen.push(path);
        let n = ir.nodes[path.statement];
        if n.next >= 0 { todo.push(ReceiverPath { n.next, path.receiver }); }
        if n.kind == N_VARIABLE || n.kind == N_ASSIGN { todo.push(ReceiverPath { n.right, path.receiver }); }
        if n.kind == N_UNARY || n.kind == N_BINARY || n.kind == N_CAST || n.kind == N_IF {
            todo.push(ReceiverPath { n.left, path.receiver });
        }
        if n.kind == N_BINARY { todo.push(ReceiverPath { n.right, path.receiver }); }
        if n.kind == N_CALL { todo.push(ReceiverPath { n.first, path.receiver }); }
        if n.kind == N_BLOCK || n.kind == N_RETURN {
            todo.push(ReceiverPath { n.first, path.receiver });
        } else if n.kind == N_IF || n.kind == N_WHILE || n.kind == N_FOR || n.kind == N_LOOP {
            todo.push(ReceiverPath { n.right, path.receiver });
            if n.kind == N_IF {
                if path.receiver == ir.nodes[f.first].symbol && updating_query(ir, f, n.left) { return true; }
                todo.push(ReceiverPath { n.third, path.receiver });
            }
        } else if n.kind == N_ASSIGN {
            var base = n.left;
            while base >= 0 {
                let b = ir.nodes[base];
                if b.kind == N_NAME && b.symbol == path.receiver { return true; }
                if b.kind != N_MEMBER && b.kind != N_INDEX && !(b.kind == N_UNARY && b.integer == 23) { break; }
                base = b.left;
            }
        } else if n.kind == N_CALL && n.symbol >= 0 {
            // A push to a borrowed array names the array directly.
            if push_builtin(ir, n) && n.first >= 0 && ir.nodes[n.first].kind == N_NAME &&
               ir.nodes[n.first].symbol == path.receiver { return true; }
            if fills_field(ir, n, path.receiver) { return true; }
            if ir.steps && (clear_builtin(ir, n) || push_builtin(ir, n) || resize_builtin(ir, n)) && changes_field(ir, n, path.receiver) { return true; }
            let at = ir.symbols[n.symbol].declaration;
            if at < 0 { continue; }
            let callee = ir.nodes[at];
            if callee.kind != N_FUNCTION || callee.right < 0 || stops_claim(ir, callee, CLAIM_DEPTH) { continue; }
            var arg = n.first;
            var param = callee.first;
            while arg >= 0 && param >= 0 {
                let a = ir.nodes[arg];
                let p = ir.nodes[param];
                if a.kind == N_NAME && a.symbol == path.receiver && projected(ir, p.ty) {
                    todo.push(ReceiverPath { callee.right, p.symbol });
                }
                arg = a.next;
                param = p.next;
            }
        }
    }
    return false;
}

// A call that writes through an exclusive array of the record.
fn fills_field(ir: IR, n: Node, receiver: i64) -> bool {
    if n.first < 0 || ir.nodes[n.first].kind != N_MEMBER || ir.nodes[n.first].left < 0 { return false; }
    let field = ir.nodes[n.first];
    let base = ir.nodes[field.left];
    if ir.types[field.ty].kind != 7 || ir.types[field.ty].flags != 0 { return false; }
    return base.kind == N_UNARY && base.integer == 23 && base.left >= 0 &&
           ir.nodes[base.left].kind == N_NAME && ir.nodes[base.left].symbol == receiver;
}

// The one argument that is a growing array behind a field of a record that
// is an argument itself, or -1. The caller passes both `p` and `p.field`.
fn given_field(ir: IR, call: Node) -> i64 {
    var found = -1;
    var arg = call.first;
    var param = ir.nodes[ir.symbols[call.symbol].declaration].first;
    var at = 0;
    while arg >= 0 && param >= 0 {
        let a = ir.nodes[arg];
        let ty = ir.types[ir.nodes[param].ty];
        if ty.kind == 7 && ty.flags == 0 && ir.types[ty.element].kind == 5 && a.kind == N_MEMBER && a.left >= 0 {
            let base = ir.nodes[a.left];
            if base.kind == N_UNARY && base.integer == 23 {
                let name = ir.nodes[base.left];
                var beside = 0;
                var other = call.first;
                while other >= 0 {
                    let o = ir.nodes[other];
                    if o.kind == N_NAME && o.symbol == name.symbol && o.ty == name.ty { beside++; }
                    other = o.next;
                }
                if name.kind == N_NAME && beside == 1 {
                    if found >= 0 { return -1; }
                    found = at;
                }
            }
        }
        arg = a.next;
        param = ir.nodes[param].next;
        at++;
    }
    return if arg >= 0 || param >= 0 { -1 } else { found };
}

fn argument(ir: IR, call: Node, position: i64) -> Node {
    var arg = call.first;
    for i in position { arg = ir.nodes[arg].next; }
    return ir.nodes[arg];
}

// Only the first call of each function counts. The checked function has no
// caller, so this call decides which field its parameter stands for.
fn find_same(ir: IR, out: Same[>..]&) {
    var seen: bool[>..] = [];
    for i in ir.symbols.len { seen.push(false); }
    for n in ir.nodes {
        if n.kind != N_CALL || n.symbol < 0 || n.first < 0 || seen[n.symbol] { continue; }
        let root = ir.symbols[n.symbol].declaration;
        if root < 0 || ir.nodes[root].kind != N_FUNCTION { continue; }
        seen[n.symbol] = true;
        let at = given_field(ir, n);
        if at >= 0 { out.push(Same { root, at, argument(ir, n, at).symbol }); }
    }
}

// The position of such a parameter of f, or -1.
fn same_position(ir: IR, f: Node) -> i64 {
    if !ir.steps { return -1; }
    for s in ir.same { if ir.nodes[s.function].symbol == f.symbol { return s.position; } }
    return -1;
}

// The position of the one record that a procedure writes, or -1. Other
// exclusive records may stand beside it if the body only reads them.
fn written_slot(ir: IR, f: Node) -> i64 {
    var slots: i64[>..] = [];
    written_slots(ir, f, slots);
    return if slots.len == 1 { slots[0] } else { -1 };
}

// Like record_argument in the independent reader, find the first
// argument that the call writes, even when a number comes before it.
fn first_written_argument(ir: IR, call: Node, f: Node) -> i64 {
    var slots: i64[>..] = [];
    written_slots(ir, f, slots);
    if slots.len == 0 { return -1; }
    var arg = call.first;
    for _ in slots[0] {
        if arg < 0 { return -1; }
        arg = ir.nodes[arg].next;
    }
    return arg;
}

// The positions of all records that a function writes.
fn written_slots(ir: IR, f: Node, out: i64[>..]&) {
    var id = f.first;
    var slot = 0;
    while id >= 0 {
        let p = ir.nodes[id];
        if projected(ir, p.ty) && ir.types[p.ty].flags == 0 && slot != same_position(ir, f) && writes_parameter(ir, f, p.symbol) {
            out.push(slot);
        }
        id = p.next;
        slot++;
    }
}

// No single slot holds the output of a procedure that writes several
// exclusive records. store_actions returns all of them instead.
let SEVERAL = -2;

// One exclusive record can take stores into a slice and into another
// slice or field. Every action is then a store or a scalar binding. This
// form is only for a loop, a constructed row or stores into two slices.
recursive fn mixed_store(ir: IR, id: i64, first: i64&, several: bool&, slice: i64&, special: bool&) -> bool {
    var at = id;
    while at >= 0 {
        let n = ir.nodes[at];
        if n.kind == N_WHILE { special = true; }
        if n.kind == N_BLOCK || n.kind == N_RETURN {
            if !mixed_store(ir, n.first, &first, &several, &slice, &special) { return false; }
        } else if n.kind == N_IF || n.kind == N_WHILE {
            if !mixed_store(ir, n.right, &first, &several, &slice, &special) { return false; }
            if n.kind == N_IF && !mixed_store(ir, n.third, &first, &several, &slice, &special) { return false; }
        } else if n.kind == N_CALL { return false;
        } else if n.kind == N_ASSIGN && n.left >= 0 && ir.nodes[n.left].kind != N_NAME {
            var access = ir.nodes[n.left];
            if access.kind == N_MEMBER && access.left >= 0 && ir.nodes[access.left].kind == N_INDEX { access = ir.nodes[access.left]; }
            let indexed = access.kind == N_INDEX && access.left >= 0;
            if indexed { access = ir.nodes[access.left]; }
            if access.kind != N_MEMBER || (indexed && ir.types[access.ty].kind != 6) { return false; }
            if indexed {
                if row_store(ir, n) || (slice >= 0 && slice != access.symbol) { special = true; }
                slice = access.symbol;
            }
            if first >= 0 && first != access.symbol { several = true; }
            first = access.symbol;
        }
        at = n.next;
    }
    return true;
}

fn mixed_record(ir: IR, f: Node) -> bool {
    if f.left >= 0 || f.first < 0 || f.right < 0 { return false; }
    let owner = ir.nodes[f.first];
    if !projected(ir, owner.ty) || ir.types[owner.ty].flags != 0 || (owner.next >= 0 && projected(ir, ir.nodes[owner.next].ty)) {
        return false;
    }
    var first: i64 = -1;
    var several = false;
    var slice: i64 = -1;
    var special = false;
    return mixed_store(ir, f.right, &first, &several, &slice, &special) && several && slice >= 0 && special;
}

// A void function can also expose the final scalar fields of a single
// exclusive record. Cursors have a separate, fixed state representation.
fn edit_slot(ir: IR, f: Node) -> i64 {
    if f.left >= 0 || writer(ir, f) || reports(ir, f) { return -1; }
    if link_mode(ir, f) != 0 { return 0; }
    if mixed_record(ir, f) || writes_loan(ir, f) { return SEVERAL; }
    var id = f.first;
    var slot: i64 = 0;
    var result: i64 = -1;
    while id >= 0 {
        let p = ir.nodes[id];
        if projected(ir, p.ty) && ir.types[p.ty].flags == 0 {
            if result >= 0 {
                var candidate = f.first;
                var position = 0;
                var output = -1;
                while candidate >= 0 {
                    let r = ir.nodes[candidate];
                    if projected(ir, r.ty) && ir.types[r.ty].flags == 0 && writes_parameter(ir, f, r.symbol) {
                        if output >= 0 { return SEVERAL; }
                        output = position;
                    }
                    candidate = r.next;
                    position++;
                }
                if output < 0 { reject(ir, p, "expected one writable record"); }
                return output;
            }
            result = slot;
        }
        id = p.next;
        slot += 1;
    }
    return result;
}

// A function that ends by passing an error to a reporter. It only reads
// its record, and its result lists the token and the message.
fn reports(ir: IR, f: Node) -> bool {
    return f.symbol >= 0 && f.first >= 0 && ir.symbols[f.symbol].declaration >= 0 &&
           ir.reports[ir.symbols[f.symbol].declaration] && projected(ir, ir.nodes[f.first].ty);
}

fn edits(ir: IR, f: Node) -> bool {
    return edit_slot(ir, f) != -1;
}

// An observation is a list of (stderr, bytes) events, terminated by
// true for normal return. A fault at any call invalidates the trace.
fn output_body(ir: IR, f: Node) -> bool {
    if f.left >= 0 { return false; }
    if f.first < 0 { return true; }
    let p = ir.nodes[f.first];
    return p.next < 0 && p.right < 0 && (p.ty == I64 || p.ty == BYTES);
}

// An ordinary helper can supply the suffix of a stream, including
// the whole diagnostic before a status return.
fn output_call(ir: IR, n: Node) -> bool {
    if n.kind != N_CALL || n.ty != 0 || n.symbol < 0 { return false; }
    let decl = ir.symbols[n.symbol].declaration;
    return decl >= 0 && (ir.nodes[decl].flags & 8) == 0 && output_body(ir, ir.nodes[decl]);
}

fn output_status(c: Context, id: i64, work: Work&, out: u8[>..]&) -> bool {
    let ir = c.ir;
    let f = c.function;
    if id < 0 || f.first >= 0 || f.left < 0 || ir.nodes[f.left].ty != I64 ||
       ir.nodes[f.left].next >= 0 || !output_call(ir, ir.nodes[id]) || ir.nodes[id].next < 0 { return false; }
    let ret = ir.nodes[ir.nodes[id].next];
    if ret.kind != N_RETURN || ret.first < 0 || ret.next >= 0 ||
       ir.nodes[ret.first].next >= 0 || ir.nodes[ret.first].ty != I64 ||
       ir.nodes[ret.first].kind != N_INTEGER { reject(ir, ret, "expected one final status code"); }
    out.append("  S.apply(~S.pair, ");
    expr(c, id, work, out, true);
    out.append(", ");
    expr(c, ret.first, work, out);
    out.append(")\n\n");
    return true;
}

fn emit_output(c: Context, start: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    work.memory = start >= 0 || (c.function.first >= 0 && ir.nodes[c.function.first].ty == BYTES);
    out.append("  ");
    var id = start;
    var count = 0;
    var tail = false;
    while id >= 0 {
        let n = ir.nodes[id];
        if n.next < 0 && output_call(ir, n) {
            expr(c, id, work, out, true);
            tail = true;
            break;
        }
        if n.kind != N_CALL || n.ty != 0 || n.first < 0 || n.symbol < 0 || n.left < 0 ||
           ir.nodes[n.left].kind != N_NAME || ir.nodes[n.left].symbol != n.symbol ||
           (ir.symbols[n.symbol].flags & S_FUNCTION) == 0 || ir.symbols[n.symbol].declaration < 0 {
            reject(ir, n, "expected a direct output call");
        }
        let callee = ir.nodes[ir.symbols[n.symbol].declaration];
        let a = ir.nodes[n.first];
        if callee.kind != N_FUNCTION || callee.symbol != n.symbol || (callee.flags & 8) == 0 ||
           callee.left >= 0 || callee.right >= 0 || callee.first < 0 || callee.integer < 0 ||
           ir.nodes[callee.first].ty != BYTES || ir.nodes[callee.first].next >= 0 ||
           a.next >= 0 || a.ty != BYTES || (a.kind != N_STRING && a.kind != N_NAME) {
            reject(ir, n, "expected an external stream write of one byte view");
        }
        let stream = ir.tokens[callee.integer].stream;
        if stream < 0 { reject(ir, n, "unknown output stream"); }
        out.append("S.apply(~S.pair, S.apply(~S.pair, S.bit(");
        out.append(if stream == 0 { "False{}), " } else { "True{}), " });
        var payload = n.first;
        if a.kind == N_NAME && a.symbol >= 0 && ir.symbols[a.symbol].flags == 2 &&
           ir.symbols[a.symbol].declaration >= 0 {
            let decl = ir.nodes[ir.symbols[a.symbol].declaration];
            if decl.kind != N_VARIABLE || decl.symbol != a.symbol || decl.ty != BYTES ||
               decl.flags != F_CHECKED || decl.right < 0 || decl.coerced >= 0 ||
               ir.nodes[decl.right].kind != N_STRING || ir.nodes[decl.right].ty != BYTES {
                reject(ir, a, "expected an immutable byte literal");
            }
            payload = decl.right;
        }
        expr(c, payload, work, out);
        out.append("),\n    ");
        count++;
        id = n.next;
    }
    if !tail { out.append("S.bit(True{})"); }
    for i in count { out.push(')'); }
    out.append("\n\n");
}

fn check_function(ir: IR, f: Node) {
    let disallowed = F_GENERIC | 65536 | 18014398509481984; // thread and coroutine
    if f.kind != N_FUNCTION || (f.flags & (F_CHECKED | disallowed)) != F_CHECKED || f.right < 0 || f.third >= 0 {
        reject(ir, f, "expected a checked, non-generic function body");
    }
    if writer(ir, f) {
        if f.left >= 0 { reject(ir, f, "expected a void array writer"); }
        return;
    }
    if output_body(ir, f) || slice_groups(ir, f) || reports(ir, f) || edits(ir, f) { return; }
    if f.left < 0 { reject(ir, f, "expected a result"); }
    let a = ir.nodes[f.left];
    if a.next >= 0 && ir.nodes[a.next].next >= 0 { reject(ir, f, "expected one or two results"); }
}

// Recognize the layout, independent of the record and field names.
fn cursor_value(ir: IR, ty: i64) -> bool {
    if ty < 0 { return false; }
    let product = ir.types[ty];
    if product.kind != 8 || product.first < 0 || product.flags != 0 || product.declaration < 0 ||
       (ir.nodes[product.declaration].flags & F_ROOT) != 0 { return false; }
    let a = ir.nodes[product.first];
    if a.kind != N_FIELD || a.ty != BYTES || a.next < 0 { return false; }
    let b = ir.nodes[a.next];
    return b.kind == N_FIELD && b.ty == I64 && b.next < 0;
}

fn cursor_type(ir: IR, ty: i64) -> bool {
    if ty < 0 { return false; }
    let ref_type = ir.types[ty];
    if ref_type.kind != 7 || ref_type.flags != 0 || ref_type.element < 0 { return false; }
    return cursor_value(ir, ref_type.element);
}

// A borrowed growing array points to its header. It has the layout of a
// record whose only field is that array. An exclusive byte array is an
// output buffer instead.
fn array_reference(ir: IR, ty: i64) -> bool {
    if ty < 0 || ir.types[ty].kind != 7 || buffer_type(ir, ty) { return false; }
    return row_type(ir, ty) >= 0;
}

// A borrowed number that a function read one statement at a time may store
// to. It has the layout of a record whose only field is that number.
fn scalar_output(ir: IR, ty: i64) -> bool {
    if !ir.steps || ty < 0 { return false; }
    let r = ir.types[ty];
    return r.kind == 7 && r.flags == 0 && (r.element == BOOL || scalar_element(r.element));
}

// A plain record reference can be observed through scalar fields. For
// a non-void function every use must still be a read or a reborrow
// by a read-only helper. No reference value may escape.
fn projected(ir: IR, ty: i64) -> bool {
    if ty < 0 || cursor_type(ir, ty) { return false; }
    if array_reference(ir, ty) || scalar_output(ir, ty) { return true; }
    let r = ir.types[ty];
    if r.kind != 7 || (r.flags != 0 && r.flags != 4) || r.element < 0 { return false; }
    let t = ir.types[r.element];
    return t.kind == 8 && t.flags == 0;
}

// A plain record passed by value is read like a borrowed one. A whole
// row that is only appended stays a list of cells.
fn value_record(ir: IR, ty: i64) -> bool {
    if ty < 0 { return false; }
    let t = ir.types[ty];
    return t.kind == 8 && t.flags == 0 && t.declaration >= 0 && (ir.nodes[t.declaration].flags & F_ROOT) == 0;
}

fn appended_record(ir: IR, f: Node, param: Node) -> bool {
    if param.next >= 0 || f.first < 0 || ir.nodes[f.first].next < 0 || f.right < 0 ||
       ir.nodes[ir.nodes[f.first].next].next >= 0 { return false; }
    let first = ir.nodes[f.right].first;
    if first < 0 || ir.nodes[first].next < 0 { return false; }
    return push_builtin(ir, ir.nodes[ir.nodes[first].next]);
}

fn read_value(ir: IR, f: Node, param: Node) -> bool {
    return param.kind == N_PARAM && value_record(ir, param.ty) &&
           (ir.steps || f.left >= 0 && !appended_record(ir, f, param));
}

// A table field stores an embedded or borrowed array header or a packed
// slice. Integer elements occupy column zero of one-word rows. Byte
// arrays also support read-only views of bounded intervals.
fn scalar_element(ty: i64) -> bool {
    ty == I32 || ty == U32 || ty == I64 || ty == U64
}

fn integer_slice(t: Ty) -> bool {
    t.kind == 6 && t.flags == 4 && t.array_kind == 5 && t.storage == 0 &&
    t.count == -1 && (scalar_element(t.element) || t.element == BOOL)
}

// An exclusive i64[:] remains a separate table throughout a record
// update. Its contents can change, but its length and address cannot.
fn word_loan(t: Ty) -> bool {
    t.kind == 6 && t.flags == 0 && t.element == I64 && t.array_kind == 5 &&
    t.count == -1 && t.size == 8 && t.storage == 0
}

fn writes_loan(ir: IR, f: Node) -> bool {
    if f.first < 0 { return false; }
    let record = ir.nodes[f.first];
    if record.next < 0 || !projected(ir, record.ty) || ir.types[record.ty].flags != 0 { return false; }
    let loan = ir.nodes[record.next];
    if !word_loan(ir.types[loan.ty]) || !writes_parameter(ir, f, loan.symbol) { return false; }
    var id = loan.next;
    while id >= 0 {
        if ir.nodes[id].ty != I64 { return false; }
        id = ir.nodes[id].next;
    }
    return writes_parameter(ir, f, record.symbol);
}

// A table of borrowed byte views. Each row begins with its data address.
// Both slices have a packed i32 pointer and i32 length.
fn text_table(ir: IR, ty: i64) -> bool {
    if ty < 0 { return false; }
    let table = ir.types[ty];
    if table.kind != 6 || table.flags != 0 || table.size != 8 || table.array_kind != 5 ||
       table.count != -1 || table.storage != 0 || table.element < 0 { return false; }
    let text = ir.types[table.element];
    return text.kind == 6 && text.flags == 0 && text.size == 8 && text.array_kind == 5 &&
           text.count == -1 && text.storage == 0 && text.element == U8;
}

fn text_query(ir: IR, f: Node) -> bool {
    if f.first < 0 || f.left < 0 || ir.nodes[f.left].ty != BYTES || ir.nodes[f.left].next >= 0 { return false; }
    let table = ir.nodes[f.first];
    if !text_table(ir, table.ty) || table.next < 0 { return false; }
    let record = ir.nodes[table.next];
    return record.next < 0 && projected(ir, record.ty) && ir.types[record.ty].flags == 4 &&
           !writes_parameter(ir, f, table.symbol) && !writes_parameter(ir, f, record.symbol);
}

// A read-only slice of packed records. A parameter of this type is a
// table on its own, without a record that holds it.
fn row_slice(ir: IR, ty: i64) -> bool {
    if ty < 0 { return false; }
    let t = ir.types[ty];
    return t.kind == 6 && t.flags == 4 && t.array_kind == 5 && t.element >= 0 &&
           ir.types[t.element].kind == 8 && row_type(ir, ty) == t.element;
}

fn row_type(ir: IR, ty: i64) -> i64 {
    if ty < 0 { return -1; }
    let outer = ir.types[ty];
    if integer_slice(outer) { return outer.element; }
    var element = -1;
    if outer.kind == 7 && (outer.flags == 0 || outer.flags == 4) && outer.element >= 0 {
        let a = ir.types[outer.element];
        if a.kind == 5 && a.array_kind == 3 && a.storage == 0 && a.flags == 0 { element = a.element; }
    } else if outer.kind == 5 && outer.array_kind == 3 && outer.storage == 0 && outer.flags == 0 {
        element = outer.element;
    } else if outer.kind == 6 && (outer.flags == 4 || outer.flags == 0) && outer.array_kind == 5 &&
              outer.storage == 0 && outer.count == -1 && outer.element >= 0 {
        if outer.flags == 0 && ir.types[outer.element].kind != 8 && !scalar_element(outer.element) { return -1; }
        element = outer.element;
    }
    if element < 0 { return -1; }
    if element == U8 || scalar_element(element) || ir.steps && element == BOOL { return element; }
    let t = ir.types[element];
    if t.kind != 8 || t.flags != 0 || t.declaration < 0 ||
       (ir.nodes[t.declaration].flags & F_ROOT) != 0 { return -1; }
    return element;
}

// A read-only call may take several record parameters of the same
// type. Resolve the actual binding by symbol, including reborrows.
fn record_local(c: Context, arg: Node) -> i64 {
    let ir = c.ir;
    if arg.kind == N_NAME && arg.coerced < 0 && (projected(ir, arg.ty) || value_record(ir, arg.ty)) {
        var id = c.function.first;
        var slot = 0;
        while id >= 0 {
            let param = ir.nodes[id];
            if arg.symbol == param.symbol && arg.ty == param.ty {
                // Each append or field write shadows the original borrow.
                var i = c.bindings.len;
                while i > slot + 1 {
                    i--;
                    if c.bindings[i].symbol == arg.symbol { return i; }
                }
                return if c.cell >= 0 && slot == edit_slot(ir, c.function) { c.cell } else { slot };
            }
            id = param.next;
            slot += 1;
        }
        // The latest version of a changeable local record.
        let local = latest(c.bindings, arg.symbol);
        if local >= 0 && c.bindings[local].ty == arg.ty &&
           (built_record(ir, c.function, arg.ty) || kept_record(ir, arg.ty) && keeps_record(ir, ir.nodes[ir.symbols[arg.symbol].declaration])) {
            return local;
        }
    }
    reject(ir, arg, "expected a direct record reborrow");
    return -1;
}

// A record stored inside another one. The checker borrows it implicitly.
fn embedded(ir: IR, arg: Node) -> bool {
    arg.kind == N_UNARY && arg.integer == 49 && arg.coerced < 0 && arg.left >= 0 && projected(ir, arg.ty) &&
    !array_reference(ir, arg.ty) && ir.types[arg.ty].flags == 0 && ir.nodes[arg.left].kind == N_MEMBER
}

fn embedded_record(c: Context, arg: Node, work: Work&) -> i64, i64 {
    let ir = c.ir;
    let field = ir.nodes[arg.left];
    if !embedded(ir, arg) || field.left < 0 || field.coerced >= 0 || field.ty != ir.types[arg.ty].element {
        reject(ir, arg, "expected an embedded record");
    }
    let base = ir.nodes[field.left];
    if base.kind != N_UNARY || base.integer != 23 || base.coerced >= 0 || base.left < 0 {
        reject(ir, arg, "expected dereferenced record");
    }
    let owner = ir.nodes[base.left];
    let slot = record_local(c, owner);
    let parent = ir.types[base.ty];
    if base.ty != ir.types[owner.ty].element || ir.types[owner.ty].flags != 0 ||
       (ir.nodes[parent.declaration].flags & F_ROOT) != 0 || base.ty == field.ty {
        reject(ir, arg, "expected a field of an exclusive ordinary record");
    }
    var ordinal = 0;
    var id = parent.first;
    while id >= 0 {
        if field.symbol == id && ir.nodes[id].kind == N_FIELD && ir.nodes[id].ty == field.ty {
            work.fields.push(id);
            work.memory = true;
            return slot, ordinal;
        }
        ordinal += 1;
        id = ir.nodes[id].next;
    }
    reject(ir, arg, "field outside the borrowed record");
    return -1, -1;
}

// Restoring the callee's result makes the next parent version. Its
// binding matches an ordinary field update, not a direct call.
fn refreshes(ir: IR, id: i64) -> bool {
    if !effect_call(ir, id) { return false; }
    var arg = ir.nodes[id].first;
    while arg >= 0 {
        if embedded(ir, ir.nodes[arg]) { return false; }
        arg = ir.nodes[arg].next;
    }
    return true;
}

fn field_count(ir: IR, ty: i64) -> i64 {
    var count = 0;
    var id = ir.types[ty].first;
    while id >= 0 { count += 1; id = ir.nodes[id].next; }
    return count;
}

// A field of the record behind a reference that a parameter stores. The
// two records are one flat record, with the same keys as above.
fn referenced_member(c: Context, n: Node, work: Work&, table: bool) -> i64, i64 {
    let ir = c.ir;
    let inner = ir.nodes[n.left];
    let holder = ir.nodes[inner.left];
    if holder.coerced >= 0 || holder.left < 0 || edits(ir, c.function) || c.cell >= 0 {
        reject(ir, n, "expected a read through a stored reference");
    }
    let ref = ir.types[holder.ty];
    let base = ir.nodes[holder.left];
    if ref.kind != 7 || (ref.flags != 0 && ref.flags != 4) || ref.element != inner.ty || ir.types[inner.ty].kind != 8 ||
       base.kind != N_UNARY || base.integer != 23 || base.coerced >= 0 || base.left < 0 {
        reject(ir, n, "expected a read through a stored reference");
    }
    let arg = ir.nodes[base.left];
    let slot = record_local(c, arg);
    if base.ty != ir.types[arg.ty].element { reject(ir, base, "wrong record type"); }
    var ordinal = field_count(ir, base.ty);
    var at = ir.types[inner.ty].first;
    while at >= 0 {
        if n.symbol == at {
            let supported = if table { row_type(ir, n.ty) >= 0 }
                            else { n.ty == BOOL || n.ty == U8 || n.ty == I64 || n.ty == U64 || n.ty == I32 || n.ty == U32 };
            if n.ty != ir.nodes[at].ty || !supported { reject(ir, n, "unsupported field behind a stored reference"); }
            work.fields.push(-2 - at - holder.symbol * ir.nodes.len);
            work.memory = true;
            return slot, ordinal;
        }
        ordinal += 1;
        at = ir.nodes[at].next;
    }
    reject(ir, n, "field outside the record behind a stored reference");
    return -1, -1;
}

fn member(c: Context, n: Node, work: Work&, table: bool = false) -> i64, i64 {
    let ir = c.ir;
    if table && n.kind == N_NAME && work.same_field >= 0 && work.procedure && n.coerced < 0 &&
       n.symbol == parameter(ir, c.function, same_position(ir, c.function)).symbol {
        let key = field_ordinal(ir, ir.types[parameter(ir, c.function, work.edited).ty].element, work.same_field);
        if key < 0 || n.ty != ir.nodes[work.same_field].ty { reject(ir, n, "expected a table of the same record"); }
        work.fields.push(work.same_field);
        work.memory = true;
        return work.edited, key;
    }
    if n.kind != N_MEMBER || c.function.first < 0 || n.left < 0 { reject(ir, n, "expected record member"); }
    var base = ir.nodes[n.left];
    // A field of a record stored in the parent. Its key follows the
    // parent's own fields, so both kinds share one flat record.
    let inner = table && base.kind == N_MEMBER && base.coerced < 0 && base.left >= 0;
    let holder = base.ty;
    let outer = base.symbol;
    if inner { base = ir.nodes[base.left]; }
    let value = !inner && base.kind == N_NAME && value_record(ir, base.ty);
    if !value && (base.kind != N_UNARY || base.integer != 23 || base.coerced >= 0 || base.left < 0) {
        reject(ir, n, "expected dereferenced record");
    }
    if !value && !inner && ir.nodes[base.left].kind == N_MEMBER { return referenced_member(c, n, work, table); }
    let arg = if value { base } else { ir.nodes[base.left] };
    let slot = record_local(c, arg);
    if !value && base.ty != ir.types[arg.ty].element { reject(ir, base, "wrong record type"); }
    var ordinal = 0;
    if inner {
        if ir.types[holder].kind != 8 { reject(ir, n, "expected a field of an embedded record"); }
        ordinal = field_count(ir, base.ty);
        var at = ir.types[holder].first;
        while at >= 0 {
            if n.symbol == at {
                if row_type(ir, n.ty) < 0 || n.ty != ir.nodes[at].ty { reject(ir, n, "unsupported embedded table"); }
                work.fields.push(-2 - at - outer * ir.nodes.len);
                work.memory = true;
                return slot, ordinal;
            }
            ordinal += 1;
            at = ir.nodes[at].next;
        }
        reject(ir, n, "field outside the embedded record");
    }
    var id = ir.types[base.ty].first;
    while id >= 0 {
        let field = ir.nodes[id];
        if field.kind != N_FIELD { reject(ir, field, "expected field declaration"); }
        if n.symbol == id {
            let readable = c.cell < 0 || writer(ir, c.function) || places_rows(ir, c.function);
            let supported = if table { (n.ty == BYTES || row_type(ir, n.ty) >= 0) && (readable || edits(ir, c.function) || work.written >= 0) }
                            else { n.ty == BOOL || n.ty == U8 || n.ty == I64 || n.ty == U64 ||
                                   n.ty == I32 || n.ty == U32 };
            if n.ty != field.ty || !supported {
                reject(ir, n, "unsupported record field type");
            }
            work.fields.push(id);
            work.memory = true;
            return slot, ordinal;
        }
        ordinal += 1;
        id = field.next;
    }
    reject(ir, n, "field outside the borrowed record");
    return -1, -1;
}

// The declared field of a byte array, or -1 for a parameter.
fn byte_source(ir: IR, base: Node) -> i64 {
    let owner = if base.kind == N_UNARY && base.left >= 0 { ir.nodes[base.left] } else { base };
    return if owner.kind == N_MEMBER { owner.symbol } else { -1 };
}

// Whether the walks of a function can read rows of a parameter.
fn has_table(ir: IR, f: Node) -> bool {
    if record_parameters(ir, f) > 0 { return true; }
    var id = f.first;
    while id >= 0 {
        if row_slice(ir, ir.nodes[id].ty) { return true; }
        id = ir.nodes[id].next;
    }
    return false;
}

// The position reported for a slice parameter. The caller has to
// name such a table with table_name, or the generated Bend is invalid.
let SLICE = -1;

fn table_name(slot: i64, pos: i64, out: u8[>..]&) {
    if pos == SLICE { out.append(str("v", slot)); }
    else { out.append(str("S.member(v", slot, ", ", pos, "n)")); }
}

// A growing local array of integers is a table with one column.
fn growing_local(ir: IR, n: Node) -> bool {
    if n.kind != N_NAME || n.ty < 0 || n.coerced >= 0 { return false; }
    let t = ir.types[n.ty];
    return t.kind == 5 && t.array_kind == 3 && t.element == I64 && t.storage == 0 && t.flags == 0 && t.count == -1;
}

// A zero-initialized fixed i64 array holds exactly count singleton rows.
// These are local values, never borrowed input storage or growing lists.
fn fixed_words(ir: IR, ty: i64) -> bool {
    if ty < 0 { return false; }
    let t = ir.types[ty];
    return t.kind == 5 && t.array_kind == 0 && t.element == I64 && t.storage == 0 && t.flags == 0 &&
           t.count > 0 && t.count <= 65 && t.size == t.count * 8 && t.first < 0 && t.declaration < 0;
}

fn fixed_local(ir: IR, n: Node) -> bool {
    if n.kind != N_NAME || n.symbol < 0 || n.coerced >= 0 || n.captures >= 0 || !fixed_words(ir, n.ty) { return false; }
    let id = ir.symbols[n.symbol].declaration;
    if id < 0 { return false; }
    let decl = ir.nodes[id];
    return decl.kind == N_VARIABLE && decl.symbol == n.symbol && decl.ty == n.ty && (decl.flags & F_VAR) != 0 &&
           decl.right >= 0 && ir.nodes[decl.right].kind == N_ARRAY_REPEAT;
}

fn fixed_index(ir: IR, n: Node) -> bool {
    if n.kind != N_INDEX || n.left < 0 || !fixed_local(ir, ir.nodes[n.left]) { return false; }
    if n.ty != I64 || n.integer != 0 || n.aux >= 0 || n.first >= 0 || n.third >= 0 || n.symbol >= 0 ||
       n.coerced >= 0 || n.captures >= 0 || relative_bound(n) || n.right < 0 || ir.nodes[n.right].ty != I64 {
        reject(ir, n, "expected an indexed cell of a fixed i64 array");
    }
    return true;
}

fn table_member(c: Context, base: Node, work: Work&) -> i64, i64 {
    let ir = c.ir;
    if work.general && (growing_local(ir, base) || fixed_local(ir, base)) {
        let slot = latest(c.bindings, base.symbol);
        if slot < 0 || c.bindings[slot].ty != base.ty { reject(ir, base, "local array out of scope"); }
        work.memory = true;
        return slot, SLICE;
    }
    let name = if base.kind == N_UNARY && base.integer == 23 && base.left >= 0 { ir.nodes[base.left] } else { base };
    if work.absent >= 0 && base.kind == N_NAME && base.symbol == parameter(ir, c.function, work.absent).symbol {
        return member(c, base, work, true);
    }
    if work.views.len > 0 && name.kind == N_NAME && name.coerced < 0 && base.coerced < 0 {
        for view in work.views {
            if view.symbol == name.symbol && view.ty == name.ty { return c.cell, view.field; }
        }
    }
    if base.kind == N_NAME && base.coerced < 0 && c.cell < 0 && row_slice(ir, base.ty) {
        let slot = latest(c.bindings, base.symbol);
        if slot < 0 || c.bindings[slot].ty != base.ty { reject(ir, base, "slice out of scope"); }
        work.memory = true;
        return slot, SLICE;
    }
    if base.coerced < 0 && base.kind == N_UNARY && base.integer == 23 && base.left >= 0 {
        let owner = ir.nodes[base.left];
        if owner.ty >= 0 && ir.types[owner.ty].kind == 7 && ir.types[owner.ty].element == base.ty &&
           owner.coerced < 0 {
            if owner.kind == N_NAME && array_reference(ir, owner.ty) &&
               (work.same_field < 0 || owner.symbol != parameter(ir, c.function, same_position(ir, c.function)).symbol) {
                work.memory = true;
                return record_local(c, owner), 0;
            }
            return member(c, owner, work, true);
        }
    } else if base.coerced < 0 && base.kind == N_MEMBER && base.ty >= 0 &&
              (ir.types[base.ty].kind == 5 || ir.types[base.ty].kind == 6) {
        return member(c, base, work, true);
    }
    reject(ir, base, "expected a record table");
    return -1, -1;
}

fn check_row(ir: IR, row: Node) {
    if row.kind != N_INDEX || row.left < 0 || row.right < 0 || row.ty < 0 || row.coerced >= 0 ||
       row.integer != 0 || row.symbol >= 0 || row.first >= 0 || row.third >= 0 || row.aux >= 0 ||
       (ir.nodes[row.right].ty != I64 && ir.nodes[row.right].ty != I32 && ir.nodes[row.right].ty != U16) ||
       ir.nodes[row.left].ty < 0 || ir.types[ir.nodes[row.left].ty].element != row.ty ||
       ir.types[row.ty].kind != 8 {
        reject(ir, row, "expected a record row and signed index");
    }
}

// A let can borrow a row or copy it. All observations are reads. The
// index expression and bounds check stay at the original binding site.
fn row_value(ir: IR, value: Node) -> i64 {
    if value.ty < 0 || value.coerced >= 0 { return -1; }
    let ty = ir.types[value.ty];
    if value.kind == N_UNARY && value.integer == 49 && value.left >= 0 &&
       ty.kind == 7 && (ty.flags == 4 || ir.steps && ty.flags == 0) && ty.element == ir.nodes[value.left].ty &&
       ir.nodes[value.left].kind == N_INDEX {
        return value.left;
    }
    return -1;
}

// A row borrowed from another record stays as it was if the procedure
// never writes that parameter. Only accept a direct field of the owner.
fn read_only_row(ir: IR, f: Node, n: Node, written: i64) -> bool {
    if !const_row(ir, n.ty) || n.right < 0 { return false; }
    let index = row_value(ir, ir.nodes[n.right]);
    if index < 0 || ir.nodes[index].left < 0 { return false; }
    var field = ir.nodes[ir.nodes[index].left];
    if field.kind == N_UNARY && field.integer == 23 && field.left >= 0 { field = ir.nodes[field.left]; }
    if field.kind != N_MEMBER || field.left < 0 { return false; }
    let base = ir.nodes[field.left];
    if base.kind != N_UNARY || base.integer != 23 || base.left < 0 { return false; }
    let name = ir.nodes[base.left];
    let slot = named_parameter(ir, f, name.symbol);
    return name.kind == N_NAME && projected(ir, name.ty) && slot >= 0 && slot != written &&
           !writes_parameter(ir, f, name.symbol) && !live_borrow(ir, f, n.ty);
}

// Whether a function, or one that it calls, assigns to a record of this
// type or to a part of one.
fn stores_record(ir: IR, f: Node, record: i64) -> bool {
    var seen: i64[>..] = [f.symbol];
    var todo: i64[>..] = [f.right];
    while todo.len > 0 {
        let id = todo.pop();
        if id < 0 { continue; }
        let n = ir.nodes[id];
        // A block that the compiler has not parsed keeps a token on its left.
        if n.kind != N_BLOCK { todo.push(n.left); }
        todo.push(n.right); todo.push(n.third); todo.push(n.first); todo.push(n.next);
        if n.kind == N_ASSIGN {
            var at = n.left;
            while at >= 0 {
                let part = ir.nodes[at];
                if part.ty == record || part.ty >= 0 && ir.types[part.ty].kind == 7 && ir.types[part.ty].element == record { return true; }
                at = if part.kind == N_MEMBER || part.kind == N_INDEX || part.kind == N_UNARY { part.left } else { -1 };
            }
        } else if n.kind == N_CALL && n.symbol >= 0 && ir.symbols[n.symbol].declaration >= 0 {
            let called = ir.nodes[ir.symbols[n.symbol].declaration];
            if called.kind != N_FUNCTION || called.right < 0 { continue; }
            var known = false;
            for old in seen { if old == n.symbol { known = true; break; } }
            if !known { seen.push(n.symbol); todo.push(called.right); }
        }
    }
    return false;
}

// Whether a function, or one that it calls, gives an array of these records
// to a built-in call other than push and len. Such a call can take rows away.
fn drops_record(ir: IR, f: Node, record: i64) -> bool {
    var seen: i64[>..] = [f.symbol];
    var todo: i64[>..] = [f.right];
    while todo.len > 0 {
        let id = todo.pop();
        if id < 0 { continue; }
        let n = ir.nodes[id];
        if n.kind != N_BLOCK { todo.push(n.left); }
        todo.push(n.right); todo.push(n.third); todo.push(n.first); todo.push(n.next);
        if n.kind != N_CALL || n.symbol < 0 { continue; }
        let s = ir.symbols[n.symbol];
        if s.declaration >= 0 {
            let called = ir.nodes[s.declaration];
            if called.kind != N_FUNCTION || called.right < 0 { continue; }
            var known = false;
            for old in seen { if old == n.symbol { known = true; break; } }
            if !known { seen.push(n.symbol); todo.push(called.right); }
        } else if s.flags == (S_FUNCTION | S_BUILTIN) && s.name >= 0 && !ir.tokens[s.name].push_name && !ir.tokens[s.name].len_name &&
                  n.first >= 0 && ir.nodes[n.first].ty >= 0 {
            var array = ir.types[ir.nodes[n.first].ty];
            if array.kind == 7 && array.element >= 0 { array = ir.types[array.element]; }
            if array.kind == 5 && array.element == record { return true; }
        }
    }
    return false;
}

// Whether a borrowed row can change while the statement rule uses its name.
// The name then holds the checked index, and every use reads the row anew.
fn live_borrow(ir: IR, f: Node, ty: i64) -> bool {
    return ir.steps && ty >= 0 && ir.types[ty].kind == 7 &&
           (ir.types[ty].flags == 0 || stores_record(ir, f, ir.types[ty].element));
}

// The row behind a name that a statement assigns to, or -1.
fn named_row(ir: IR, n: Node) -> i64 {
    if !ir.steps || n.kind != N_ASSIGN || n.left < 0 || ir.nodes[n.left].kind != N_MEMBER || ir.nodes[n.left].left < 0 { return -1; }
    let base = ir.nodes[ir.nodes[n.left].left];
    if base.kind != N_UNARY || base.integer != 23 || base.left < 0 || base.coerced >= 0 { return -1; }
    let name = ir.nodes[base.left];
    if name.kind != N_NAME || name.symbol < 0 || name.coerced >= 0 || ir.symbols[name.symbol].declaration < 0 { return -1; }
    let decl = ir.nodes[ir.symbols[name.symbol].declaration];
    if decl.kind != N_VARIABLE || decl.right < 0 || (decl.flags & F_VAR) != 0 || decl.ty != name.ty ||
       name.ty < 0 || ir.types[name.ty].flags != 0 { return -1; }
    return row_value(ir, ir.nodes[decl.right]);
}

// A read-only reference to a row, as a query can return it.
fn const_row(ir: IR, ty: i64) -> bool {
    return ty >= 0 && ir.types[ty].kind == 7 && ir.types[ty].flags == 4 && ir.types[ty].element >= 0 &&
           ir.types[ir.types[ty].element].kind == 8;
}

// The call whose returned row this field belongs to, or -1.
fn row_call(ir: IR, field: Node) -> i64 {
    if field.left < 0 { return -1; }
    let base = ir.nodes[field.left];
    if base.kind != N_UNARY || base.integer != 23 || base.left < 0 || base.coerced >= 0 || field.coerced >= 0 { return -1; }
    let call = ir.nodes[base.left];
    if call.kind != N_CALL || call.coerced >= 0 || !const_row(ir, call.ty) || ir.types[call.ty].element != base.ty { return -1; }
    return base.left;
}

// Whether a local starts as a copy of a row. It stays as it is when the
// table changes.
fn copies_row(ir: IR, local: Node) -> bool {
    return local.right >= 0 && ir.nodes[local.right].kind == N_INDEX && local.ty >= 0 && ir.types[local.ty].kind == 8;
}

fn local_row(c: Context, field: Node) -> i64 {
    let ir = c.ir;
    if field.left < 0 { return -1; }
    let base = ir.nodes[field.left];
    let by_ref = base.kind == N_UNARY && base.integer == 23 && base.left >= 0;
    let name = if by_ref { ir.nodes[base.left] } else { base };
    if name.kind != N_NAME || name.symbol < 0 { return -1; }
    let slot = latest(c.bindings, name.symbol);
    let at = ir.symbols[name.symbol].declaration;
    if slot < 0 || at < 0 { return -1; }
    if ir.nodes[at].kind == N_BINDING && !by_ref && ir.nodes[at].ty == name.ty &&
       name.ty == c.bindings[slot].ty && name.coerced < 0 && name.ty >= 0 &&
       ir.types[name.ty].kind == 8 { return slot; }
    if ir.nodes[at].kind != N_VARIABLE { return -1; }
    let decl = ir.nodes[at];
    if decl.ty != name.ty || name.ty != c.bindings[slot].ty || decl.right < 0 ||
       (decl.flags & F_VAR) != 0 || name.coerced >= 0 || base.coerced >= 0 { return -1; }
    let origin = ir.nodes[decl.right];
    let index = if by_ref { row_value(ir, origin) } else { decl.right };
    if index < 0 || ir.nodes[index].kind != N_INDEX || base.ty != ir.nodes[index].ty { return -1; }
    check_row(ir, ir.nodes[index]);
    return slot;
}

// A narrow signed column holds the unsigned bits. Reading it gives a signed
// value, but a cell that is copied into another row keeps its bits.
fn taken_raw(work: Work&) -> bool {
    let raw = work.raw_cell;
    work.raw_cell = false;
    return raw;
}

fn open_narrow(ty: i64, raw: bool, out: u8[>..]&) {
    if ty == I16 { out.append("S.wrap_i16("); }
    if ty == I8 && !raw { out.append("S.wrap_i8("); }
}

fn close_narrow(ty: i64, raw: bool, out: u8[>..]&) {
    if ty == I16 || ty == I8 && !raw { out.push(')'); }
}

fn column_key(ir: IR, row: Node, access: Node) -> i64 {
    if access.ty != I64 && access.ty != I32 && access.ty != I16 && access.ty != I8 && access.ty != BOOL &&
       access.ty != U64 && access.ty != U32 && access.ty != U16 && access.ty != U8 {
        reject(ir, row, "expected a scalar column");
    }
    var ordinal = 0;
    var id = ir.types[row.ty].first;
    while id >= 0 {
        let field = ir.nodes[id];
        if field.kind == N_FIELD && id == access.symbol && field.ty == access.ty { return ordinal; }
        ordinal += 1;
        id = field.next;
    }
    reject(ir, access, "field outside the indexed row");
    return -1;
}

fn stateful(ir: IR, f: Node) -> bool {
    return f.first >= 0 && (cursor_type(ir, ir.nodes[f.first].ty) || word_cell(ir, f) >= 0 ||
                           writer(ir, f) || edits(ir, f));
}

fn word_reference(ir: IR, ty: i64) -> bool {
    if ty < 0 { return false; }
    let r = ir.types[ty];
    return r.kind == 7 && r.flags == 0 && r.element == I64;
}

// The position of the sole exclusive i64& in a function with results. Its
// current value is one more binding, and every return carries the last one.
fn word_cell(ir: IR, f: Node) -> i64 {
    if f.left < 0 { return -1; }
    var id = f.first;
    var slot: i64 = 0;
    var found: i64 = -1;
    while id >= 0 {
        let ty = ir.nodes[id].ty;
        if word_reference(ir, ty) {
            if found >= 0 { return -1; }
            found = slot;
        } else if ty >= 0 && ir.types[ty].kind == 7 { return -1; }
        id = ir.nodes[id].next;
        slot++;
    }
    return found;
}

fn parameter(ir: IR, f: Node, position: i64) -> Node {
    var id = f.first;
    for i in position { id = ir.nodes[id].next; }
    return ir.nodes[id];
}

// The bits used by an unsigned value gathered from the low end: a widened
// narrower word, or such a value with another word shifted just above it.
recursive fn gathered(ir: IR, n: Node) -> i64 {
    if n.symbol >= 0 || n.coerced >= 0 || (n.ty != U32 && n.ty != U64) { return 0; }
    if n.kind == N_CAST {
        let from = ir.nodes[n.left].ty;
        if (n.flags & F_WRAPPING_CAST) != 0 || from < U8 || from >= n.ty { return 0; }
        return 8 << (from - U8);
    }
    if n.kind != N_BINARY || n.integer != 50 || n.aux != n.ty { return 0; }
    let shift = ir.nodes[n.right];
    if shift.kind != N_BINARY || shift.integer != 43 || shift.ty != n.ty || shift.aux != n.ty ||
       shift.symbol >= 0 || shift.coerced >= 0 || ir.nodes[shift.left].kind != N_CAST { return 0; }
    let count = ir.nodes[shift.right];
    let low = gathered(ir, ir.nodes[n.left]);
    let high = gathered(ir, ir.nodes[shift.left]);
    if low == 0 || high == 0 || count.kind != N_INTEGER || count.ty != I64 || count.coerced >= 0 ||
       count.integer != low || low + high > (8 << (n.ty - U8)) { return 0; }
    return low + high;
}

// Two u32 values in one u64, with the upper one written first:
// `(high as u64) << 32 | (low as u64)`.
fn upper_first(ir: IR, n: Node) -> bool {
    if n.kind != N_BINARY || n.integer != 50 || n.ty != U64 || n.aux != U64 || n.symbol >= 0 || n.coerced >= 0 {
        return false;
    }
    let shift = ir.nodes[n.left];
    if shift.kind != N_BINARY || shift.integer != 43 || shift.ty != U64 || shift.aux != U64 ||
       shift.symbol >= 0 || shift.coerced >= 0 { return false; }
    let high = ir.nodes[shift.left];
    let count = ir.nodes[shift.right];
    let low = ir.nodes[n.right];
    return high.kind == N_CAST && low.kind == N_CAST && gathered(ir, high) == 32 && gathered(ir, low) == 32 &&
           count.kind == N_INTEGER && count.ty == I64 && count.coerced < 0 && count.integer == 32;
}

// Two fresh names for the results of one direct call.
fn pair_bindings(ir: IR, n: Node) -> Node, Node {
    if n.first < 0 || ir.nodes[n.first].next < 0 || ir.nodes[n.right].kind != N_CALL {
        reject(ir, n, "expected a pair from a direct call");
    }
    let a = ir.nodes[n.first];
    let b = ir.nodes[a.next];
    if a.kind != N_BINDING || b.kind != N_BINDING || b.next >= 0 || a.symbol != n.symbol ||
        b.symbol < 0 || (a.flags & F_VAR) != 0 || (b.flags & F_VAR) != 0 {
        reject(ir, n, "expected two immutable bindings");
    }
    return a, b;
}

// A name is the cell only if it is the parameter itself. A local
// reference or a copy of its value has a different symbol.
fn cell_name(c: Context, id: i64) -> bool {
    let at = word_cell(c.ir, c.function);
    if at < 0 || c.cell < 0 || id < 0 { return false; }
    let n = c.ir.nodes[id];
    let p = parameter(c.ir, c.function, at);
    return n.kind == N_NAME && n.symbol == p.symbol && n.ty == p.ty && n.coerced < 0;
}

// The binding of the mutable i64 local whose address a direct call receives.
// The callee holds the only reference, so its last value comes back after it.
fn lent_local(c: Context, id: i64) -> i64 {
    let ir = c.ir;
    if word_cell(ir, c.function) >= 0 || id < 0 { return -1; }
    let n = ir.nodes[id];
    if n.kind != N_UNARY || n.integer != 49 || !word_reference(ir, n.ty) || n.left < 0 ||
       n.symbol >= 0 || n.coerced >= 0 { return -1; }
    let name = ir.nodes[n.left];
    if name.kind != N_NAME || name.symbol < 0 || name.ty != I64 || name.coerced >= 0 { return -1; }
    let decl = ir.symbols[name.symbol].declaration;
    if decl < 0 || ir.nodes[decl].kind != N_VARIABLE || (ir.nodes[decl].flags & F_VAR) == 0 { return -1; }
    return latest(c.bindings, name.symbol);
}

// The argument that lends a local to a call, or -1.
fn lent_argument(c: Context, id: i64) -> i64 {
    let ir = c.ir;
    if !effect_call(ir, id) { return -1; }
    let f = ir.nodes[ir.symbols[ir.nodes[id].symbol].declaration];
    let at = word_cell(ir, f);
    var arg = ir.nodes[id].first;
    for i in at { if arg >= 0 { arg = ir.nodes[arg].next; } }
    return if at >= 0 && lent_local(c, arg) >= 0 { arg } else { -1 };
}

fn cell_update(c: Context, n: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    if n.ty != 0 || n.coerced >= 0 || n.symbol >= 0 || n.right < 0 || ir.nodes[n.right].ty != I64 {
        reject(ir, n, "expected an i64 assignment through the cursor");
    }
    if n.integer == 36 {
        expr(c, n.right, work, out);
    } else if n.integer == 26 || n.integer == 27 {
        work.arithmetic = true;
        out.append(if n.integer == 26 { "S.calculate(S.Plus{}, " } else { "S.calculate(S.Minus{}, " });
        out.append(str("False{}, S.Exact{}, v", c.cell, ", "));
        expr(c, n.right, work, out);
        out.push(')');
    } else { reject(ir, n, "unsupported cursor assignment"); }
}

// Whether a body only binds scalars, assigns record fields, calls
// setters, branches and returns. Such a function can return a number.
fn plain_update(ir: IR, first: i64) -> bool {
    var todo: i64[>..] = [first];
    while todo.len > 0 {
        let id = todo.pop();
        if id < 0 { continue; }
        let n = ir.nodes[id];
        todo.push(n.next);
        if n.kind == N_IF { todo.push(n.right); todo.push(n.third); }
        else if n.kind == N_BLOCK { todo.push(n.first); }
        else if n.kind == N_ASSIGN {
            if n.left < 0 || ir.nodes[n.left].kind != N_MEMBER || ir.nodes[ir.nodes[n.left].left].kind == N_INDEX { return false; }
        } else if n.kind == N_CALL {
            if n.ty != 0 || n.symbol < 0 || ir.symbols[n.symbol].declaration < 0 { return false; }
            // A callee that takes one of the record's arrays appends to it.
            var arg = n.first;
            while arg >= 0 {
                let kind = if ir.nodes[arg].ty >= 0 { ir.types[ir.nodes[arg].ty].kind } else { 0 };
                if ir.nodes[arg].kind == N_MEMBER && (kind == 6 || kind == 7) { return false; }
                arg = ir.nodes[arg].next;
            }
        } else if n.kind != N_VARIABLE && n.kind != N_RETURN { return false; }
    }
    return true;
}

// A query can publish its findings in scalar fields of one
// exclusive record. Find the parameters assigned directly in its body.
// emit_answer checks every statement and rejects a different owner.
fn answer_slot(ir: IR, f: Node) -> i64 {
    if f.first < 0 || f.left < 0 || f.right < 0 || ir.nodes[f.left].next >= 0 { return -1; }
    let result = ir.nodes[f.left].ty;
    if result != BOOL && ((result != I32 && result != I64 && result != U64) ||
                          !plain_update(ir, ir.nodes[f.right].first)) { return -1; }
    var todo: i64[>..] = [ir.nodes[f.right].first];
    var output = -1;
    while todo.len > 0 {
        let id = todo.pop();
        if id < 0 { continue; }
        let n = ir.nodes[id];
        todo.push(n.next);
        if n.kind == N_IF { todo.push(n.right); todo.push(n.third); }
        else if n.kind == N_BLOCK { todo.push(n.first); }
        else if n.kind == N_ASSIGN && n.left >= 0 && ir.nodes[n.left].kind == N_MEMBER &&
                ir.nodes[n.left].left >= 0 {
            let base = ir.nodes[ir.nodes[n.left].left];
            if base.kind != N_UNARY || base.integer != 23 || base.left < 0 ||
               ir.nodes[base.left].kind != N_NAME { continue; }
            var param = f.first;
            var slot = 0;
            while param >= 0 {
                if projected(ir, ir.nodes[param].ty) && ir.nodes[param].symbol == ir.nodes[base.left].symbol {
                    if ir.types[ir.nodes[param].ty].flags != 0 || (output >= 0 && output != slot) {
                        reject(ir, n, "expected one writable record in a Boolean query");
                    }
                    output = slot;
                }
                param = ir.nodes[param].next;
                slot++;
            }
        }
    }
    return output;
}

// Select one return convention for the entire function, including
// exits before a write. A predicate can reborrow the first record on
// just one branch. A specified start limits the scan to that subtree.
// expr still checks each actual argument when emitting the program.
struct Lifted { node: i64, slot: i64 }
struct ReceiverPath { statement: i64, receiver: i64, owner: i64 = -1 }

// An assignment to a column of a table in the given record.
fn receiver_column(ir: IR, n: Node, receiver: i64) -> bool {
    if !column_assignment(ir, n) { return false; }
    let row = ir.nodes[ir.nodes[n.left].left];
    if row.left < 0 { return false; }
    var base = ir.nodes[row.left];
    while (base.kind == N_UNARY || base.kind == N_MEMBER || base.kind == N_INDEX) && base.left >= 0 {
        base = ir.nodes[base.left];
    }
    return base.kind == N_NAME && base.symbol == receiver;
}

// A plain write, or a guard with nothing but writes in its block.
fn finish_write(ir: IR, n: Node, receiver: i64) -> bool {
    if n.kind != N_IF || n.third >= 0 || n.right < 0 { return receiver_column(ir, n, receiver); }
    var item = ir.nodes[n.right].first;
    if item < 0 { return false; }
    while item >= 0 {
        if !receiver_column(ir, ir.nodes[item], receiver) { return false; }
        item = ir.nodes[item].next;
    }
    return true;
}

// Whether a top-level loop is followed by a write to the receiver. This
// selects the return convention. edit() checks each write and its table.
fn writes_after_walk(ir: IR, f: Node) -> bool {
    var after = false;
    var id = ir.nodes[f.right].first;
    while id >= 0 {
        let n = ir.nodes[id];
        if after && finish_write(ir, n, ir.nodes[f.first].symbol) { return true; }
        if n.kind == N_WHILE { after = true; }
        id = n.next;
    }
    return false;
}

fn candidate_receiver(ir: IR, f: Node) -> bool {
    if f.first < 0 || f.left < 0 || f.right < 0 || ir.nodes[f.left].next >= 0 { return false; }
    let p = ir.nodes[f.first];
    let result = ir.nodes[f.left].ty;
    return projected(ir, p.ty) && ir.types[p.ty].flags == 0 && (result == I64 || result == BOOL);
}

fn returns_receiver(ir: IR, f: Node, start: i64 = -1) -> bool {
    return candidate_receiver(ir, f) && reaches_setter(ir, f, if start >= 0 { start } else { f.right });
}

// A condition can update the first record in a function without a result.
fn updating_query(ir: IR, f: Node, id: i64) -> bool {
    return id >= 0 && f.first >= 0 && projected(ir, ir.nodes[f.first].ty) &&
           ir.types[ir.nodes[f.first].ty].flags == 0 && reaches_setter(ir, f, id);
}

fn reaches_setter(ir: IR, f: Node, start: i64) -> bool {
    var todo: ReceiverPath[>..] = [];
    var seen: i64[>..] = [];
    todo.push(ReceiverPath { start, ir.nodes[f.first].symbol, ir.symbols[f.symbol].declaration });
    while todo.len > 0 {
        let path = todo[todo.len - 1];
        todo.pop();
        let id = path.statement;
        if id < 0 { continue; }
        var found = false;
        for previous in seen { if previous == id { found = true; break; } }
        if found { continue; }
        seen.push(id);
        let n = ir.nodes[id];
        if n.kind == N_BLOCK {
            var member = n.first;
            while member >= 0 {
                todo.push(ReceiverPath { member, path.receiver, path.owner });
                member = ir.nodes[member].next;
            }
        } else if n.kind == N_IF || n.kind == N_BINARY || n.kind == N_UNARY {
            todo.push(ReceiverPath { n.left, path.receiver, path.owner });
            if n.kind != N_UNARY { todo.push(ReceiverPath { n.right, path.receiver, path.owner }); }
            if n.kind == N_IF { todo.push(ReceiverPath { n.third, path.receiver, path.owner }); }
        } else if n.kind == N_VARIABLE || n.kind == N_ASSIGN || n.kind == N_WHILE {
            if receiver_column(ir, n, path.receiver) && writes_after_walk(ir, ir.nodes[path.owner]) { return true; }
            todo.push(ReceiverPath { n.right, path.receiver, path.owner });
        } else if n.kind == N_RETURN && n.first >= 0 && ir.nodes[n.first].next < 0 {
            todo.push(ReceiverPath { n.first, path.receiver, path.owner });
        } else if n.kind == N_CALL {
            if n.symbol < 0 || n.first < 0 || ir.nodes[n.first].kind != N_NAME ||
               ir.nodes[n.first].symbol != path.receiver { continue; }
            let target = ir.symbols[n.symbol].declaration;
            if target < 0 { continue; }
            let callee = ir.nodes[target];
            if callee.kind != N_FUNCTION || callee.right < 0 || callee.first < 0 { continue; }
            if callee.left < 0 { return true; }
            if candidate_receiver(ir, callee) {
                todo.push(ReceiverPath { callee.right, ir.nodes[callee.first].symbol, target });
            }
        }
    }
    return false;
}

fn revised_call(ir: IR, id: i64) -> bool {
    if id < 0 { return false; }
    let call = ir.nodes[id];
    if call.kind != N_CALL || call.symbol < 0 { return false; }
    let target = ir.symbols[call.symbol].declaration;
    return target >= 0 && returns_receiver(ir, ir.nodes[target]);
}

// The final argument of a call can itself update the receiver. The other
// arguments must not depend on when that update runs.
fn query_argument(ir: IR, f: Node, id: i64) -> i64 {
    if id < 0 || ir.nodes[id].kind != N_CALL { return -1; }
    var last = ir.nodes[id].first;
    if last < 0 { return -1; }
    while ir.nodes[last].next >= 0 { last = ir.nodes[last].next; }
    if last == ir.nodes[id].first || !updating_query(ir, f, last) { return -1; }
    var at = ir.nodes[ir.nodes[id].first].next;
    while at != last {
        let arg = ir.nodes[at];
        if arg.coerced >= 0 || arg.ty != I64 || (arg.kind != N_NAME && arg.kind != N_INTEGER) {
            reject(ir, arg, "expected a local or literal before a nested receiver query");
        }
        at = arg.next;
    }
    return last;
}

// Find return f(.., key, a || f(.., child)) at the end of a recursive query.
fn nested_child(ir: IR, f: Node) -> i64 {
    if (f.flags & 16) == 0 || f.right < 0 { return -1; }
    var id = ir.nodes[f.right].first;
    while id >= 0 && ir.nodes[id].next >= 0 { id = ir.nodes[id].next; }
    if id < 0 || ir.nodes[id].kind != N_RETURN { return -1; }
    let arg = query_argument(ir, f, ir.nodes[id].first);
    if arg < 0 || ir.nodes[arg].kind != N_BINARY || ir.nodes[arg].integer != 53 { return -1; }
    let child = ir.nodes[arg].right;
    if child < 0 || ir.nodes[child].kind != N_CALL || ir.nodes[child].symbol != f.symbol { return -1; }
    return child;
}

fn local_init(ir: IR, f: Node, name: Node) -> i64 {
    if name.kind != N_NAME || name.coerced >= 0 || (name.ty != I64 && name.ty != I32) { return -1; }
    var id = ir.nodes[f.right].first;
    while id >= 0 {
        let item = ir.nodes[id];
        if item.kind == N_VARIABLE && item.symbol == name.symbol && (item.flags & (F_VAR | F_MULTI)) == 0 {
            return item.right;
        }
        id = item.next;
    }
    return -1;
}

fn revised_init(ir: IR, item: Node) -> bool {
    return item.kind == N_VARIABLE && revised_call(ir, item.right);
}

fn revised_return(c: Context, id: i64) -> bool {
    let ir = c.ir;
    if id < 0 || ir.nodes[id].kind != N_RETURN { return false; }
    let value = ir.nodes[id].first;
    if !revised_call(ir, value) { return false; }
    let call = ir.nodes[value];
    let f = c.function;
    if call.next >= 0 || call.first < 0 || ir.nodes[call.first].kind != N_NAME ||
       ir.nodes[call.first].symbol != ir.nodes[f.first].symbol || call.ty != ir.nodes[f.left].ty {
        reject(ir, call, "expected a tail call on the same receiver and result type");
    }
    return true;
}

fn effect_call(ir: IR, id: i64) -> bool {
    if id < 0 { return false; }
    let n = ir.nodes[id];
    if n.kind != N_CALL || n.symbol < 0 { return false; }
    let decl = ir.symbols[n.symbol].declaration;
    return decl >= 0 && stateful(ir, ir.nodes[decl]);
}

fn cursor_field(c: Context, n: Node) -> i64 {
    let ir = c.ir;
    if n.kind != N_MEMBER || c.cell < 0 || n.left < 0 { reject(ir, n, "unsupported field"); }
    let base = ir.nodes[n.left];
    let param = ir.nodes[c.function.first];
    if base.kind != N_UNARY || base.integer != 23 || base.left < 0 || ir.nodes[base.left].kind != N_NAME ||
        ir.nodes[base.left].symbol != param.symbol || base.ty != ir.types[param.ty].element {
        reject(ir, n, "expected member of the exclusive reference");
    }
    let first = ir.types[base.ty].first;
    if n.symbol == first && n.ty == BYTES { return 0; }
    if n.symbol == ir.nodes[first].next && n.ty == I64 { return 1; }
    reject(ir, n, "unknown cursor field");
    return -1;
}

fn bend_type(ty: i64, memory: bool) -> const u8[:] {
    if ty == BOOL { return "Bool"; }
    if ty == BYTES && memory { return "List<&2, Nat>"; }
    if (ty >= I8 && ty <= F64) || ty == BYTES { return "Nat"; }
    fail("unsupported type, expected bool, integer, float bits or const u8[:]");
    return "";
}

// A negated i32 literal can keep its i64 type in checked IR.
// Check it before choosing its representation.
fn low_magnitude(ir: IR, neg: Node) -> i64 {
    if neg.kind != N_UNARY || neg.integer != 22 || neg.left < 0 || neg.ty != I64 || neg.coerced >= 0 ||
       neg.symbol >= 0 || neg.captures >= 0 || neg.first >= 0 || neg.right >= 0 || neg.third >= 0 || neg.aux >= 0 {
        reject(ir, neg, "expected a negated i32 literal");
    }
    let magnitude = ir.nodes[neg.left];
    if magnitude.kind != N_INTEGER || magnitude.ty != I64 || magnitude.coerced >= 0 ||
       magnitude.symbol >= 0 || magnitude.captures >= 0 || magnitude.integer <= 0 || magnitude.integer > 2147483648 {
        reject(ir, neg, "expected a negated i32 literal");
    }
    return magnitude.integer;
}

fn emit_low(ir: IR, neg: Node, out: u8[>..]&) {
    var rest = 4294967296 - low_magnitude(ir, neg);
    out.append("S.literal32([");
    while rest > 0 {
        out.append(str(rest & 127, "n"));
        rest = rest >> 7;
        if rest != 0 { out.append(", "); }
    }
    out.append("])");
}

// A contextual u32 mask can retain the type i64 on the literal shift.
// Both the shift and its implicit conversion must be exact.
fn flag_literal(n: Node) -> bool {
    return n.kind == N_INTEGER && n.ty == I64 && n.coerced < 0 && n.symbol < 0 &&
           n.first < 0 && n.left < 0 && n.right < 0 && n.third < 0 && n.next < 0 && n.aux < 0;
}

fn flag_bit(ir: IR, n: Node) -> i64 {
    if n.kind != N_BINARY || n.integer != 43 || n.ty != I64 || n.aux != I64 ||
       n.symbol >= 0 || n.coerced >= 0 || n.first >= 0 || n.third >= 0 || n.next >= 0 ||
       n.left < 0 || n.right < 0 {
        reject(ir, n, "expected a constant flag shift");
    }
    let one = ir.nodes[n.left];
    let bit = ir.nodes[n.right];
    if !flag_literal(one) || !flag_literal(bit) || one.integer != 1 || bit.integer < 0 || bit.integer >= 32 {
        reject(ir, n, "expected a shifted one representable as u32");
    }
    return bit.integer;
}

fn zero_word(ir: IR, at: i64) -> bool {
    let n = ir.nodes[at];
    return n.kind == N_INTEGER && n.integer == 0;
}

fn binary_op(ir: IR, n: Node, shift_count: bool = false) -> const u8[:] {
    let left = ir.nodes[n.left].ty;
    let right = ir.nodes[n.right].ty;
    let promote = (n.aux == I32 && ((left == I16 && right == I32) || (left == I32 && right == I16))) ||
                  (n.aux == I64 && ((left == I32 && right == I64) || (left == I64 && right == I32)));
    let a = if promote { n.aux } else { left };
    let b = if promote { n.aux } else { right };
    if a == BOOL && b == BOOL && n.ty == BOOL {
        if n.aux == -1 && n.integer == 37 { return "S.Eq{}"; }
        if n.aux == -1 && n.integer == 38 { return "S.Ne{}"; }
        if n.integer == 52 { return "S.And{}"; }
        if n.integer == 53 { return "S.Or{}"; }
    }
    if a == b && n.aux == a && n.ty == a && n.integer == 49 {
        if a == I64 || a == U64 { return "S.BitAnd{64n}"; }
        if a == U8 { return "S.BitAnd{8n}"; }
        if a == U32 || a == I32 { return "S.BitAnd{32n}"; }
    }
    // A byte has the same magnitude after zero-extension to i64.
    if n.aux == I64 && n.ty == BOOL && ((a == U8 && b == I64) || (a == I64 && b == U8)) {
        if n.integer == 37 { return "S.Eq{}"; }
        if n.integer == 38 { return "S.Ne{}"; }
    }
    // Floating comparisons require equal widths and produce a Boolean.
    let floating = (a == F32 || a == F64) && n.ty == BOOL;
    if (a == U64 || a == U32 || a == U8 || a == I64 || a == I32 || floating) && b == a && n.aux == a {
        if n.integer == 21 && n.ty == a && n.symbol < 0 {
            if a == U32 { return "S.WrapAdd{32n}"; }
            if a == U64 { return "S.WrapAdd{64n}"; }
        }
        if n.integer == 22 && n.ty == a {
            if a == U8 { return "S.WrapSub{8n}"; }
            if a == U32 { return "S.WrapSub{32n}"; }
            // Only a masked shift count can discard a borrow here.
            // Ordinary u64 subtraction must be defined under Exact.
            // `0 - x` is the negated word. It borrows for every other x.
            if a == U64 { return if shift_count || zero_word(ir, n.left) { "S.WrapSub{64n}" } else { "S.Sub{}" }; }
        }
        if n.ty == BOOL {
            if n.integer == 37 { return "S.Eq{}"; }
            if n.integer == 38 { return "S.Ne{}"; }
            if a == I32 {
                if n.integer == 39 { return "S.SignedLt32{}"; }
                if n.integer == 40 { return "S.SignedGt32{}"; }
                if n.integer == 41 { return "S.SignedLe32{}"; }
                if n.integer == 42 { return "S.SignedGe32{}"; }
            }
            if a == I64 {
                if n.integer == 39 { return "S.SignedLt{}"; }
                if n.integer == 40 { return "S.SignedGt{}"; }
                if n.integer == 41 { return "S.SignedLe{}"; }
                if n.integer == 42 { return "S.SignedGe{}"; }
            }
            if n.integer == 39 { return "S.Lt{}"; }
            if n.integer == 40 { return "S.Gt{}"; }
            if n.integer == 41 { return "S.Le{}"; }
            if n.integer == 42 { return "S.Ge{}"; }
        }
    }
    reject(ir, n, "unsupported binary operator or operand types");
    return "";
}

// A loop over a few constant integers that only updates locals is written
// out, one binding per trip and update. Return the number of trips, or 0.
fn repeats(ir: IR, n: Node) -> i64 {
    if n.kind != N_FOR || n.ty != 0 || n.left < 0 || n.right < 0 || n.first < 0 || n.third >= 0 || n.next < 0 { return 0; }
    let range = ir.nodes[n.left];
    if range.kind != N_RANGE || range.ty != I64 || range.integer != 17 || range.left < 0 || range.right < 0 { return 0; }
    let name = ir.nodes[n.first];
    if name.kind != N_BINDING || name.ty != I64 || name.symbol < 0 || name.next >= 0 { return 0; }
    let start = ir.nodes[range.left];
    let end = ir.nodes[range.right];
    if start.kind != N_INTEGER || start.ty != I64 || start.integer != 0 || start.coerced >= 0 ||
       end.kind != N_INTEGER || end.ty != I64 || end.integer < 1 || end.integer > 16 || end.coerced >= 0 { return 0; }
    var at = ir.nodes[n.right].first;
    if ir.nodes[n.right].kind != N_BLOCK || at < 0 { return 0; }
    while at >= 0 {
        let item = ir.nodes[at];
        if item.kind != N_ASSIGN || item.left < 0 || ir.nodes[item.left].kind != N_NAME { return 0; }
        at = item.next;
    }
    return end.integer;
}

// A signed range can reject an end position before the first
// byte read. Use checked i64 arithmetic for its guard and indices.
fn signed_range(ir: IR, f: Node) -> bool {
    if f.right < 0 { return false; }
    if word_cell(ir, f) >= 0 { return true; }
    var todo: i64[>..] = [ir.nodes[f.right].first];
    while todo.len > 0 {
        let id = todo.pop();
        if id < 0 { continue; }
        let n = ir.nodes[id];
        todo.push(n.next);
        if n.kind == N_FOR && n.left >= 0 && ir.nodes[n.left].kind == N_RANGE { return true; }
        if n.kind == N_IF { todo.push(n.right); todo.push(n.third); }
        else if n.kind == N_BLOCK || n.kind == N_RETURN { todo.push(n.first); }
    }
    return false;
}

recursive fn emit_sum(c: Context, at: Node, work: Work&, out: u8[>..]&) {
    out.append("S.apply(~S.endpoint, ");
    expr(c, at.left, work, out); out.append(", ");
    expr(c, at.right, work, out); out.push(')');
}

// A mutable slice may be read as the source of a copy. The supported
// writer statements can only update their leading exclusive buffer.
fn byte_slice(t: Ty) -> bool {
    t.kind == 6 && t.element == U8 && t.count < 0 && t.storage == 0 &&
        ((t.array_kind == 0 && t.flags == 4) || (t.array_kind == 5 && (t.flags == 0 || t.flags == 4)))
}

// A local array that holds one floating-point value.
fn float_array(ir: IR, ty: i64) -> bool {
    if ty < 0 { return false; }
    let t = ir.types[ty];
    return t.kind == 5 && t.array_kind == 0 && (t.element == F32 || t.element == F64) && t.count == 1 &&
        t.storage == 0 && t.flags == 0;
}

fn fixed_bytes(t: Ty) -> bool {
    t.kind == 5 && t.array_kind == 0 && t.element == U8 && t.storage == 0 && t.flags == 0 && t.count > 0
}

// A writer can begin by reinterpreting a wrapped u32 as i32. Keep
// large literal arguments in bit form through both casts and the
// signed group tests. The callee still executes the casts itself.
fn wrapped_input(ir: IR, f: Node, param: Node) -> bool {
    if param.ty != I64 || f.right < 0 || !writer(ir, f) { return false; }
    let first = ir.nodes[f.right].first;
    if first < 0 || ir.nodes[first].kind != N_VARIABLE || ir.nodes[first].right < 0 { return false; }
    let outer = ir.nodes[ir.nodes[first].right];
    if outer.kind != N_CAST || outer.ty != I32 || (outer.flags & F_WRAPPING_CAST) == 0 || outer.left < 0 { return false; }
    let inner = ir.nodes[outer.left];
    if inner.kind != N_CAST || inner.ty != U32 || (inner.flags & F_WRAPPING_CAST) == 0 || inner.left < 0 { return false; }
    let arg = ir.nodes[inner.left];
    return arg.kind == N_NAME && arg.symbol == param.symbol;
}

struct Use { target: i64, param: i64 }

// Collect the calls reading a name directly. False if anything else reads it.
fn argument_uses(ir: IR, f: Node, symbol: i64, uses: Use[>..]&) -> bool {
    var pending: i64[>..] = [];
    pending.push(f.right);
    while pending.len > 0 {
        let id = pending.pop();
        if id < 0 { continue; }
        let n = ir.nodes[id];
        if n.kind == N_NAME && n.symbol == symbol { return false; }
        pending.push(n.next);
        pending.push(n.right);
        pending.push(n.third);
        if n.kind == N_CALL {
            pending.push(n.left);
            let target = if n.symbol >= 0 { ir.symbols[n.symbol].declaration } else { -1 };
            var param = if target >= 0 { ir.nodes[target].first } else { -1 };
            var arg = n.first;
            while arg >= 0 {
                let value = ir.nodes[arg];
                if value.kind == N_NAME && value.symbol == symbol {
                    if param < 0 { return false; }
                    uses.push(Use { target, param });
                } else {
                    pending.push(value.left);
                    pending.push(value.right);
                    pending.push(value.third);
                    pending.push(value.first);
                }
                if param >= 0 { param = ir.nodes[param].next; }
                arg = value.next;
            }
            continue;
        }
        pending.push(n.first);
        let assigned = n.kind == N_ASSIGN && n.integer == 36 && n.left >= 0 &&
                       ir.nodes[n.left].kind == N_NAME && ir.nodes[n.left].symbol == symbol;
        if !assigned { pending.push(n.left); }
    }
    return true;
}

// A local passed only to integer encoders keeps its literal in bits. Each
// callee wraps the value itself or hands it on to one that does. Other
// operators have no meaning for the compact form.
fn encoded_local(ir: IR, f: Node, symbol: i64) -> bool {
    var uses: Use[>..] = [];
    if !argument_uses(ir, f, symbol, uses) || uses.len == 0 { return false; }
    for i in uses.len {
        let use = uses[i];
        let target = ir.nodes[use.target];
        if target.kind != N_FUNCTION { return false; }
        if wrapped_input(ir, target, ir.nodes[use.param]) { continue; }
        var inner: Use[>..] = [];
        if !argument_uses(ir, target, ir.nodes[use.param].symbol, inner) { return false; }
        var found = false;
        for j in inner.len {
            let last = ir.nodes[inner[j].target];
            if last.kind == N_FUNCTION && wrapped_input(ir, last, ir.nodes[inner[j].param]) { found = true; }
        }
        if !found { return false; }
    }
    return true;
}

// The exponent of a power of two.
fn exponent(power: i64) -> i64 {
    var rest = power;
    var bits = 0;
    while rest > 1 {
        rest = rest >> 1;
        bits += 1;
    }
    return bits;
}

fn magnitude_groups(value: i64, out: u8[>..]&) {
    var rest = value;
    out.push('[');
    while rest > 0 {
        out.append(str(rest & 127, "n"));
        rest = rest >> 7;
        if rest != 0 { out.append(", "); }
    }
    out.push(']');
}

fn relative_bound(n: Node) -> bool {
    return (n.kind == N_INDEX || n.kind == N_SLICE) && (n.flags & (F_FROM_END | F_TO_END)) != 0;
}

// The bit width of an integer type, or zero.
fn integer_width(ty: i64) -> i64 {
    if ty >= I8 && ty <= I64 { return 8 << (ty - I8); }
    if ty >= U8 && ty <= U64 { return 8 << (ty - U8); }
    return 0;
}

// Whether a call can pass this type for an i64 without a cast.
fn widens_argument(ty: i64) -> bool { return ty == I32 || (ty >= U8 && ty < U64); }

// Convert an operand to the wider type at which the checker compares or
// adds it. Narrow signed fields keep their own width until they widen.
recursive fn emit_promoted(c: Context, id: i64, target: i64, work: Work&, out: u8[>..]&) {
    let from = c.ir.nodes[id].ty;
    if from == target && from != I8 && from != I16 { expr(c, id, work, out); return; }
    if from >= U8 && from < U64 { out.append("S.widen_unsigned("); }
    else if from == I32 || target == I64 { out.append("S.widen32("); }
    if from == I8 { out.append("S.widen8("); }
    if from == I16 { out.append("S.widen16("); }
    expr(c, id, work, out);
    if from == I8 || from == I16 { out.push(')'); }
    if (from >= U8 && from < U64) || from == I32 || target == I64 { out.push(')'); }
}

// A literal beside an i8 or i16 has its value at the comparison width.
recursive fn emit_compared(c: Context, id: i64, target: i64, work: Work&, out: u8[>..]&) {
    let n = c.ir.nodes[id];
    if n.kind == N_INTEGER && (n.ty == I8 || n.ty == I16) {
        if n.coerced >= 0 || n.integer < 0 || n.integer >= 1 << (integer_width(n.ty) - 1) {
            reject(c.ir, n, "expected a nonnegative literal of the narrow type");
        }
        out.append(str("S.word(", n.integer, "n)"));
    } else { emit_promoted(c, id, target, work, out); }
}

// Only entry parameters are guaranteed to be ordinary words. Callee
// arguments, locals and expressions may carry compact bit patterns.
fn entry_parameter(c: Context, id: i64, work: const Work&) -> bool {
    return work.ordinal == 0 && work.back < 0 && is_parameter(c.ir, c.function, c.ir.nodes[id]);
}

// The flag selects checked or wrapping semantics. Both the type node
// and its position relative to the cast token must support that choice.
fn check_word_cast(ir: IR, n: Node, wraps: bool) {
    if n.right < 0 { reject(ir, n, "missing integer cast destination"); }
    let label = ir.nodes[n.right];
    // Only a wrapping cast has a token between `as` and the type.
    let dest = if wraps { n.token + 2 } else { n.token + 1 };
    if n.token < 0 || label.token != dest || label.kind != N_TYPE_NAME || label.ty != n.ty ||
       label.coerced >= 0 || label.captures >= 0 || label.symbol >= 0 || label.first >= 0 ||
       label.left >= 0 || label.right >= 0 || label.third >= 0 || label.aux >= 0 ||
       n.captures >= 0 || n.symbol >= 0 || n.first >= 0 || n.third >= 0 || n.aux >= 0 {
        reject(ir, n, "expected an explicit i32 cast with a matching destination");
    }
}

// Integer operations at the narrow widths, mixed operands and the casts
// between them. Checked operations fault on overflow. Wrapping casts
// explicitly take the low bits.
recursive fn emit_integer(c: Context, id: i64, work: Work&, out: u8[>..]&) -> bool {
    let ir = c.ir;
    let n = ir.nodes[id];
    if n.left < 0 { return false; }
    let a = ir.nodes[n.left].ty;
    if n.kind == N_UNARY && n.symbol < 0 && n.right < 0 && n.third < 0 && n.first < 0 && n.aux < 0 && a == n.ty {
        if n.integer == 22 && n.ty == I32 {
            out.append("S.calculate_at(31n, S.Minus{}, False{}, S.Exact{}, S.word(0n), ");
            expr(c, n.left, work, out); out.push(')');
            return true;
        }
        if n.integer == 48 && (n.ty == I32 || n.ty == U8 || n.ty == U16) {
            out.append(str("S.binary(S.BitXor{", integer_width(n.ty), "n}, S.Exact{}, "));
            expr(c, n.left, work, out);
            out.append(if n.ty == I32 { ", S.literal32([127n,127n,127n,127n,15n]))" }
                       else if n.ty == U16 { ", S.literal32([127n,127n,3n]))" } else { ", S.literal32([127n,1n]))" });
            return true;
        }
        return false;
    }
    if n.kind == N_CAST && ((a == I32 && (n.ty == I8 || n.ty == I16 || n.ty == U8 || n.ty == U16 || n.ty == U32)) ||
                           (a == U32 && n.ty == I32)) {
        let wraps = (n.flags & F_WRAPPING_CAST) != 0;
        check_word_cast(ir, n, wraps);
        if n.ty == I32 || n.ty == U32 {
            // The bits are unchanged. In exact mode both directions
            // require a clear sign bit unless the cast is unchecked.
            if !wraps { out.append("S.checked_signed(S.Exact{}, 31n, "); }
            expr(c, n.left, work, out);
            if !wraps { out.push(')'); }
            return true;
        }
    }
    if n.kind == N_CAST && n.symbol < 0 {
        let wraps = (n.flags & F_WRAPPING_CAST) != 0;
        if a == n.ty && (a == I32 || a == I64) && !wraps { expr(c, n.left, work, out); return true; }
        if n.ty == U64 && a == I32 {
            // Sign extension. A checked cast first requires a clear sign bit.
            out.append(if wraps { "S.widen32(" } else { "S.widen32(S.checked_signed(S.Exact{}, 31n, " });
            expr(c, n.left, work, out);
            out.append(if wraps { ")" } else { "))" });
            return true;
        }
        if n.ty == I32 && a == I64 && wraps {
            // Code generation converts to the requested type first,
            // even when an enclosing cast narrows the result again.
            check_word_cast(ir, n, wraps);
            out.append("S.apply(~S.narrow, S.word(32n), "); expr(c, n.left, work, out); out.push(')');
            return true;
        }
        if n.ty == I32 && a == U64 && !wraps {
            out.append("S.apply(~S.narrow, S.word(32n), S.checked_signed(S.Exact{}, 31n, ");
            expr(c, n.left, work, out); out.append("))");
            return true;
        }
        if n.ty == I32 && (a == U8 || a == U16) && !wraps {
            out.append("S.widen_unsigned("); expr(c, n.left, work, out); out.push(')');
            return true;
        }
        if n.ty == I64 && (a == I8 || a == I16) && !wraps {
            emit_promoted(c, n.left, I64, work, out);
            return true;
        }
        if (n.ty == I8 || n.ty == I16) && (a == I32 || (a == I64 && !wraps)) {
            if a == I32 && !entry_parameter(c, n.left, work) {
                reject(ir, n, "signed narrowing requires an i32 entry parameter");
            }
            if wraps {
                let width = integer_width(n.ty);
                out.append(str("S.wrap_i", width, "(S.apply(~S.narrow, S.word(", width, "n), "));
                expr(c, n.left, work, out); out.append("))");
                return true;
            }
            // The signed range check compares 64-bit representations.
            out.append(str("S.cast_int(S.Exact{}, ", integer_width(n.ty) - 1, "n, "));
            emit_promoted(c, n.left, I64, work, out); out.push(')');
            return true;
        }
        return false;
    }
    if n.kind != N_BINARY || n.symbol >= 0 || n.right < 0 { return false; }
    let b = ir.nodes[n.right].ty;
    if n.integer == 21 && n.ty == U8 && n.aux == U8 && a == U8 && b == U8 {
        out.append("S.binary(S.WrapAdd{8n}, S.Exact{}, ");
        expr(c, n.left, work, out); out.append(", "); expr(c, n.right, work, out); out.push(')');
        return true;
    }
    if (n.integer == 21 || n.integer == 22) && n.ty == I64 && n.aux == I64 && a == I64 && b == U8 {
        work.arithmetic = true;
        out.append(if n.integer == 21 { "S.calculate(S.Plus{}, " } else { "S.calculate(S.Minus{}, " });
        out.append("False{}, S.Exact{}, ");
        expr(c, n.left, work, out); out.append(", ");
        emit_promoted(c, n.right, I64, work, out); out.push(')');
        return true;
    }
    if n.ty == n.aux && a == n.ty && b == n.ty &&
       ((n.integer == 49 && n.ty == U16) || (n.integer == 50 && n.ty == I32) || (n.integer == 51 && (n.ty == I32 || n.ty == I64))) {
        let op = if n.integer == 49 { "BitAnd" } else if n.integer == 50 { "BitOr" } else { "BitXor" };
        out.append(str("S.binary(S.", op, "{", integer_width(n.ty), "n}, S.Exact{}, "));
        expr(c, n.left, work, out); out.append(", "); expr(c, n.right, work, out); out.push(')');
        return true;
    }
    if (n.integer == 43 || n.integer == 44) && n.ty == I32 && n.aux == I32 && a == I32 {
        let count = ir.nodes[n.right];
        if n.integer == 43 && count.ty == I32 {
            // Only direct entry parameters are guaranteed to be ordinary
            // words here. A global or a computed value can hold compact bits.
            if !entry_parameter(c, n.left, work) || !entry_parameter(c, n.right, work) {
                reject(ir, n, "variable i32 shift requires entry parameters");
            }
            // A signed i32 count selects the same five bits as i32.shl.
            out.append("S.binary(S.ShiftLeft{32n}, S.Exact{}, "); expr(c, n.left, work, out);
            out.append(", S.apply(~S.narrow, S.word(5n), "); expr(c, n.right, work, out); out.append("))");
            return true;
        }
        if count.kind != N_INTEGER || count.ty != I64 || count.coerced >= 0 || count.integer < 0 || count.integer >= 32 {
            reject(ir, n, "expected a constant i32 shift");
        }
        if n.integer == 43 { out.append("S.binary(S.ShiftLeft{32n}, S.Exact{}, "); expr(c, n.left, work, out); }
        else {
            // Shift the sign-extended word and keep its low half.
            out.append("S.apply(~S.narrow, S.word(32n), S.apply(~S.shr_signed, S.widen32(");
            expr(c, n.left, work, out); out.push(')');
        }
        out.append(str(", S.word(", count.integer, if n.integer == 43 { "n))" } else { "n)))" }));
        return true;
    }
    if n.integer < 37 || n.integer > 42 || n.ty != BOOL { return false; }
    let order = n.integer - 37;
    if n.aux == I32 {
        // For this case the checker leaves a negated literal at i64.
        if a != I32 || b != I64 { return false; }
        // An entry parameter is a word. Other operands, including
        // callee parameters, can hold compact bits. Preserve those
        // by sign extension when the bound is a negative power of two.
        if order == 5 && !entry_parameter(c, n.left, work) {
            let m = low_magnitude(ir, ir.nodes[n.right]);
            if (m & (m - 1)) == 0 {
                out.append("S.binary(S.SignedGe{}, S.Exact{}, S.widen32(");
                expr(c, n.left, work, out);
                out.append(str("), S.boundary(True{}, ", exponent(m), "n))"));
                return true;
            }
        }
    } else if n.aux == I8 || n.aux == I16 {
        if a != n.aux || b != n.aux { return false; }
    } else if n.aux == I64 {
        let left = a == I64 || a == I16 || a == U16;
        let right = b == I64 || b == I16 || b == U16;
        let mixed = (a == I32 && b == I64) || (a == I64 && b == I32);
        if !mixed && (!left || !right || (a == I64 && b == I64)) { return false; }
    } else if n.aux != U16 || a != U16 || b != U16 { return false; }
    if n.aux == U16 {
        out.append(if order == 0 { "S.binary(S.Eq{}" } else if order == 1 { "S.binary(S.Ne{}" }
                   else if order == 2 { "S.binary(S.Lt{}" } else if order == 3 { "S.binary(S.Gt{}" }
                   else if order == 4 { "S.binary(S.Le{}" } else { "S.binary(S.Ge{}" });
    } else {
        out.append(if order == 0 { "S.binary(S.Eq" } else if order == 1 { "S.binary(S.Ne" }
                   else if order == 2 { "S.binary(S.SignedLt" } else if order == 3 { "S.binary(S.SignedGt" }
                   else if order == 4 { "S.binary(S.SignedLe" } else { "S.binary(S.SignedGe" });
        // Narrow signed fields and i32 bounds both compare at width 32.
        out.append(if order >= 2 && n.aux <= I32 { "32{}" } else { "{}" });
    }
    out.append(", S.Exact{}, ");
    let at = if n.aux == U16 { U16 } else if n.aux <= I32 { I32 } else { I64 };
    emit_compared(c, n.left, at, work, out); out.append(", ");
    if n.aux == I32 { emit_low(ir, ir.nodes[n.right], out); }
    else { emit_compared(c, n.right, at, work, out); }
    out.push(')');
    return true;
}

// One i64 operand. Narrower integers keep their value.
recursive fn widened(c: Context, id: i64, work: Work&, out: u8[>..]&) {
    let ty = c.ir.nodes[id].ty;
    if ty == I32 { out.append("S.widen32("); }
    else if ty == U8 || ty == U16 { out.append("S.widen_unsigned("); }
    expr(c, id, work, out);
    if ty != I64 { out.push(')'); }
}

// Append each literal and signed number in turn. Later parts are read after
// earlier ones are written, so none of them may look at the buffer.
recursive fn format_parts(c: Context, first: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let buffer = output_param(ir, c.function);
    var id = first;
    var closes = 0;
    while id >= 0 {
        let part = ir.nodes[id];
        if part.coerced >= 0 || (part.kind != N_STRING && part.ty != I64) || mentions(ir, first, buffer.symbol) {
            reject(ir, part, "expected a literal or an i64 in formatted text");
        }
        if part.next >= 0 { out.append("S.bind("); }
        if part.kind != N_STRING {
            out.append("S.bind(");
            expr(c, id, work, out);
            out.append(", +number => ");
        }
        out.append("S.apply(~S.splice, ");
        if closes == 0 { out.append(str("v", c.cell, ", ")); }
        else { out.append(str("text", closes - 1, ", ")); }
        if part.kind == N_STRING { expr(c, id, work, out); }
        else { out.append("S.signed_text(number))"); }
        out.push(')');
        if part.next >= 0 {
            out.append(str(", +text", closes, " => "));
            closes++;
        }
        id = part.next;
    }
    for i in closes { out.push(')'); }
}

// A negative literal can expand into a unary natural before the proof
// knows whether the turn is taken. Keep the exponent or first payload
// symbolic until the length of the single read-only integer slice is known.
// Both cases of the emitted helper return their argument unchanged.
fn literal_table(c: Context, work: const Work&, result_type: i64) -> i64 {
    let result = c.function.left;
    if !work.general || work.root >= 0 || result < 0 || c.ir.nodes[result].ty != result_type ||
       c.ir.nodes[result].next >= 0 || !general_loop(c.ir, c.function) { return -1; }
    var table: i64 = -1;
    var at = c.function.first;
    var slot: i64 = 0;
    while at >= 0 {
        let arg = c.ir.nodes[at];
        if arg.ty >= 0 && integer_slice(c.ir.types[arg.ty]) {
            if table >= 0 || slot >= c.bindings.len || c.bindings[slot].ty != arg.ty { return -1; }
            table = slot;
        }
        at = arg.next;
        slot++;
    }
    return table;
}

recursive fn expr(c: Context, id: i64, work: Work&, out: u8[>..]&, allow_effect: bool = false,
                  shift_count: bool = false, updating: i64 = -1, compact: bool = false, text_slice: bool = false,
                  negated: bool = false) {
    let ir = c.ir;
    let n = ir.nodes[id];
    if n.coerced >= 0 { reject(ir, n, "implicit conversion"); }
    for part in work.lifted { if part.node == id { out.append(str("v", part.slot)); return; } }
    if work.text_guard >= 0 && length_builtin(ir, n) && ir.nodes[n.first].symbol == ir.nodes[work.text_guard].symbol {
        text_length(c, n, work.text_guard, out);
        return;
    }
    if relative_bound(n) { reject(ir, n, "indexing from the end is unsupported"); }
    if n.kind == N_BINARY && (n.left < 0 || n.right < 0 || n.third != -1 || n.first != -1 || n.symbol != -1) {
        reject(ir, n, "expected two operands for a built-in binary expression");
    }
    if (n.kind == N_UNARY || n.kind == N_BINARY || n.kind == N_CAST) && emit_integer(c, id, work, out) { return; }
    if n.kind == N_STRING && n.token >= 0 && ir.tokens[n.token].literal_len >= 0 &&
       ir.types[n.ty].kind == 6 && ir.types[n.ty].element == U8 {
        work.memory = true;
        let t = ir.tokens[n.token];
        if t.literal_len == 0 {
            out.append("S.view(Nil{})");
        } else {
            out.append("S.view([");
            for i in t.literal_len {
                if i != 0 { out.append(", "); }
                out.append(str(ir.literals[t.literal_at + i] as i64, "n"));
            }
            out.append("])");
        }
    } else if n.kind == N_ARRAY && float_array(ir, n.ty) {
        if n.first < 0 || ir.nodes[n.first].next >= 0 || ir.nodes[n.first].ty != ir.types[n.ty].element {
            reject(ir, n, "expected one floating-point element");
        }
        expr(c, n.first, work, out);
    } else if n.kind == N_ARRAY && fixed_bytes(ir.types[n.ty]) && writer(ir, c.function) {
        let count = ir.types[n.ty].count;
        var item = n.first;
        var size = 0;
        while item >= 0 {
            if ir.nodes[item].ty != U8 { reject(ir, n, "expected byte array elements"); }
            size++;
            item = ir.nodes[item].next;
        }
        if size != count { reject(ir, n, "array length mismatch"); }
        for i in count { out.append("S.apply(~S.push, "); }
        out.append("S.buffer(Nil{})");
        item = n.first;
        while item >= 0 {
            out.append(", "); expr(c, item, work, out); out.push(')');
            item = ir.nodes[item].next;
        }
    } else if n.kind == N_PRODUCT && (built_record(ir, c.function, n.ty) || kept_record(ir, n.ty)) {
        record_literal(c, n, work, out);
    } else if (n.kind == N_NAME || n.kind == N_UNARY && n.integer == 23) && (built_record(ir, c.function, n.ty) || kept_record(ir, n.ty)) {
        whole_record(c, n, work, out);
    } else if n.kind == N_PRODUCT && cursor_value(ir, n.ty) && n.first >= 0 {
        let data = ir.nodes[n.first];
        if data.next < 0 { reject(ir, n, "missing cursor field"); }
        let pos = ir.nodes[data.next];
        let first = ir.types[n.ty].first;
        if data.kind != N_BINDING || pos.kind != N_BINDING || pos.next >= 0 ||
           data.symbol != first || pos.symbol != ir.nodes[first].next ||
           data.ty != BYTES || pos.ty != I64 || data.right < 0 || pos.right < 0 ||
           ir.nodes[data.right].ty != BYTES || ir.nodes[pos.right].ty != I64 {
            reject(ir, n, "expected a cursor literal in declaration order");
        }
        work.memory = true;
        out.append("S.apply(~S.pair, ");
        expr(c, data.right, work, out); out.append(", ");
        expr(c, pos.right, work, out); out.push(')');
    } else if n.kind == N_INDEX && n.left >= 0 && text_table(ir, ir.nodes[n.left].ty) {
        let base = ir.nodes[n.left];
        if !text_query(ir, c.function) || base.kind != N_NAME || latest(c.bindings, base.symbol) != 0 ||
           n.ty != ir.types[base.ty].element || n.right < 0 || ir.nodes[n.right].ty != I64 ||
           n.third >= 0 || n.first >= 0 || n.symbol >= 0 || n.integer != 0 {
            reject(ir, n, "expected a byte slice table and a signed index");
        }
        work.memory = true;
        out.append("S.as_slice(S.apply(~S.index, ");
        expr(c, n.left, work, out); out.append(", ");
        expr(c, n.right, work, out); out.append("))");
    } else if n.kind == N_INDEX && (scalar_element(n.ty) || n.ty == BOOL) {
        if n.left < 0 || n.right < 0 || n.third >= 0 || n.symbol >= 0 ||
           (row_type(ir, ir.nodes[n.left].ty) != n.ty && !(work.general && fixed_index(ir, n))) ||
           (ir.nodes[n.right].ty != I64 && ir.nodes[n.right].ty != I32) {
            reject(ir, n, "expected an integer table and signed index");
        }
        let base = ir.nodes[n.left];
        if n.ty == BOOL { out.append("S.binary(S.Ne{}, S.Exact{}, "); }
        if base.kind == N_NAME && (integer_slice(ir.types[base.ty]) ||
           (word_loan(ir.types[base.ty]) && writes_loan(ir, c.function) && latest(c.bindings, base.symbol) == 1)) {
            out.append("S.apply(~S.column, "); expr(c, n.left, work, out);
            out.append(", S.apply(~S.pair, ");
        } else {
            let slot, pos = table_member(c, base, work);
            out.append("S.apply(~S.column, ");
            table_name(slot, pos, out);
            out.append(", S.apply(~S.pair, ");
        }
        if ir.nodes[n.right].ty == I32 { out.append("S.widen32("); }
        expr(c, n.right, work, out);
        if ir.nodes[n.right].ty == I32 { out.push(')'); }
        out.append(", S.word(0n)))");
        if n.ty == BOOL { out.append(", S.word(0n))"); }
    } else if n.kind == N_MEMBER && n.left >= 0 && ir.nodes[n.left].kind == N_INDEX {
        let row = ir.nodes[n.left];
        check_row(ir, row);
        let key = column_key(ir, row, n);
        let raw = taken_raw(work);
        let slot, pos = table_member(c, ir.nodes[row.left], work);
        if n.ty == BOOL { out.append("S.binary(S.Ne{}, S.Exact{}, "); }
        open_narrow(n.ty, raw, out);
        out.append("S.apply(~S.column, "); table_name(slot, pos, out); out.append(", S.apply(~S.pair, ");
        widened(c, row.right, work, out);
        out.append(str(", S.word(", key, "n)))"));
        if n.ty == BOOL { out.append(", S.word(0n))"); }
        close_narrow(n.ty, raw, out);
    } else if (n.kind == N_INDEX && n.ty >= 0 && ir.types[n.ty].kind == 8) || row_value(ir, n) >= 0 {
        let row = if n.kind == N_INDEX { n } else { ir.nodes[n.left] };
        check_row(ir, row);
        let slot, pos = table_member(c, ir.nodes[row.left], work);
        // A live borrow holds the original index. Its bounds check must
        // happen here even if no later statement uses the reference.
        let named = n.kind != N_INDEX && live_borrow(ir, c.function, n.ty);
        // A live index needs its row. A snapshot of a borrow must also
        // stay valid if the owner is written. Another parameter can
        // lose a row of this type without changing a read-only owner.
        if ir.steps && n.kind != N_INDEX && drops_record(ir, c.function, ir.types[n.ty].element) &&
           (named || slot < 0 || slot >= c.bindings.len || writes_parameter(ir, c.function, c.bindings[slot].symbol)) {
            reject(ir, n, "a row is borrowed from a table that can lose it");
        }
        let live = n.kind != N_INDEX && work.revising && !ir.steps || named;
        if live { out.append("S.bind("); }
        else { out.append("S.apply(~S.index, "); table_name(slot, pos, out); out.append(", "); }
        widened(c, row.right, work, out);
        if live {
            out.append(str(", +at => S.second(S.apply(~S.pair, S.apply(~S.index, S.member(v",
                           slot, ", ", pos, "n), at), at))"));
        }
        out.push(')');
    } else if n.kind == N_MEMBER && row_call(ir, n) >= 0 {
        // The returned row gets a name, as in the checked source.
        let key = column_key(ir, ir.nodes[n.left], n);
        let raw = taken_raw(work);
        out.append("S.bind(");
        expr(c, row_call(ir, n), work, out);
        out.append(", +at => ");
        if n.ty == BOOL { out.append("S.binary(S.Ne{}, S.Exact{}, "); }
        open_narrow(n.ty, raw, out);
        out.append(str("S.member(at, ", key, "n)"));
        if n.ty == BOOL { out.append(", S.word(0n))"); }
        close_narrow(n.ty, raw, out);
        out.push(')');
    } else if n.kind == N_MEMBER && local_row(c, n) >= 0 {
        let slot = local_row(c, n);
        let key = column_key(ir, ir.nodes[n.left], n);
        let raw = taken_raw(work);
        if n.ty == BOOL { out.append("S.binary(S.Ne{}, S.Exact{}, "); }
        open_narrow(n.ty, raw, out);
        let decl = ir.nodes[ir.symbols[c.bindings[slot].symbol].declaration];
        if ir.nodes[n.left].kind == N_UNARY && (work.revising && !ir.steps || live_borrow(ir, c.function, decl.ty)) {
            let row = ir.nodes[row_value(ir, ir.nodes[decl.right])];
            let receiver, field = table_member(c, ir.nodes[row.left], work);
            out.append(str("S.apply(~S.column, S.member(v", receiver, ", ", field,
                           "n), S.apply(~S.pair, v", slot, ", S.word(", key, "n)))"));
        } else {
            out.append(str("S.member(v", slot, ", ", key, "n)"));
        }
        if n.ty == BOOL { out.append(", S.word(0n))"); }
        close_narrow(n.ty, raw, out);
    } else if n.kind == N_MEMBER && (c.cell < 0 || edits(ir, c.function) || reads_records(ir, c.function) || work.written >= 0 ||
               places_rows(ir, c.function)) {
        let slot, position = member(c, n, work);
        out.append(str("S.member(v", slot, ", ", position, "n)"));
    } else if n.kind == N_MEMBER {
        let field = cursor_field(c, n);
        out.append(str(if field == 0 { "S.first(v" } else { "S.second(v" }, c.cell, ")"));
    } else if n.kind == N_NAME {
        if cursor_type(ir, n.ty) || projected(ir, n.ty) { reject(ir, n, "reference escape"); }
        let i = latest(c.bindings, n.symbol);
        if i >= 0 && n.symbol >= 0 && c.bindings[i].ty == n.ty {
            out.append(str("v", i));
            return;
        }
        if n.ty == BOOL && n.symbol >= 0 && ir.symbols[n.symbol].flags == 10 && ir.symbols[n.symbol].declaration >= 0 {
            let decl = ir.nodes[ir.symbols[n.symbol].declaration];
            if decl.kind == N_VARIABLE && decl.symbol == n.symbol && decl.ty == BOOL &&
               decl.flags == (F_CHECKED | F_VAR) && decl.right >= 0 && decl.coerced < 0 &&
               ir.nodes[decl.right].kind == N_BOOL {
                collect_flag(work.flags, n.symbol);
                out.append(str("S.bit(g", n.symbol, ")"));
                return;
            }
        }
        // A module constant has a checked immutable declaration, a
        // literal initializer and no conversions. Resolve by symbol.
        if n.symbol >= 0 && ir.symbols[n.symbol].flags == 2 && ir.symbols[n.symbol].declaration >= 0 {
            let decl = ir.nodes[ir.symbols[n.symbol].declaration];
            if decl.kind == N_VARIABLE && decl.symbol == n.symbol && decl.ty == n.ty &&
               decl.flags == F_CHECKED && decl.right >= 0 && decl.coerced < 0 {
                let value = ir.nodes[decl.right];
                if value.kind == N_INTEGER && value.ty == n.ty {
                    expr(c, decl.right, work, out);
                    return;
                }
                // A negative i32 is its 32-bit pattern.
                if n.ty == I32 && value.kind == N_UNARY && value.integer == 22 && value.ty == I64 &&
                   value.coerced < 0 && value.symbol < 0 && value.left >= 0 {
                    let magnitude = ir.nodes[value.left];
                    if magnitude.kind == N_INTEGER && magnitude.ty == I64 && magnitude.coerced < 0 &&
                       magnitude.integer > 0 && magnitude.integer <= 2147483648 {
                        out.append("S.literal32(");
                        magnitude_groups(4294967296 - magnitude.integer, out);
                        out.push(')');
                        return;
                    }
                }
                if n.ty == I64 && value.kind == N_UNARY && value.integer == 22 && value.ty == I64 &&
                   value.coerced < 0 && value.symbol < 0 && value.left >= 0 {
                    let power = ir.nodes[value.left];
                    if power.kind == N_INTEGER && power.ty == I64 && power.coerced < 0 && power.integer > 0 &&
                       (power.integer & (power.integer - 1)) == 0 {
                        out.append(str("S.boundary(True{}, ", exponent(power.integer), "n)"));
                        return;
                    }
                }
            }
        }
        reject(ir, n, "unbound name or unsupported global");
    } else if n.kind == N_BOOL && n.ty == BOOL {
        out.append(if n.integer == 0 { "S.bit(False{})" } else { "S.bit(True{})" });
    } else if n.kind == N_UNARY && n.integer == 23 && n.ty == I64 && cell_name(c, n.left) {
        out.append(str("v", c.cell));
    } else if n.kind == N_UNARY && n.integer == 23 && n.left >= 0 && scalar_output(ir, ir.nodes[n.left].ty) {
        if n.ty != ir.types[ir.nodes[n.left].ty].element || n.coerced >= 0 { reject(ir, n, "wrong type behind a reference"); }
        work.memory = true;
        out.append(str("S.member(v", record_local(c, ir.nodes[n.left]), ", 0n)"));
    } else if n.kind == N_UNARY && n.integer == 22 && n.ty == I64 && n.left >= 0 {
        let v = ir.nodes[n.left];
        if v.ty != I64 || v.coerced >= 0 || n.symbol >= 0 {
            reject(ir, n, "expected built-in i64 negation");
        }
        if v.kind == N_INTEGER && v.integer > 0 && (v.integer & (v.integer - 1)) == 0 {
            let table = literal_table(c, work, I32);
            if table >= 0 {
                work.initial_power = true;
                out.append(str("S.boundary(True{}, initial_power(Nat.sub(S.visits(v", table, "),1n),", exponent(v.integer), "n))"));
            } else {
                out.append(str("S.boundary(True{}, ", exponent(v.integer), "n)"));
            }
        } else {
            work.arithmetic = true;
            out.append("S.calculate(S.Minus{}, False{}, S.Exact{}, S.word(0n), ");
            expr(c, n.left, work, out, false, false, -1, false, false, true);
            out.push(')');
        }
    } else if n.kind == N_INTEGER && n.ty == I64 && n.integer == -9223372036854775808 {
        out.append("S.boundary(True{}, 63n)");
    } else if n.kind == N_INTEGER && n.ty == U64 && n.integer < 0 {
        // Preserve the high bit of the signed carrier. Nine complete
        // groups leave just bit 63 for the tenth payload.
        var bits = n.integer as! u64;
        out.append("S.magnitude([");
        for group in 9 {
            out.append(str((bits & 127) as i64, "n, "));
            bits = bits >> 7;
        }
        out.append("1n])");
    } else if n.kind == N_INTEGER && n.ty == U32 && n.integer > 8191 {
        if n.integer > 4294967295 { reject(ir, n, "u32 literal out of range"); }
        // The first round of a called loop can widen its initial u32 to
        // a unary natural before the caller even knows the input length.
        // Keep these groups symbolic until that length is known.
        let initial = work.general && work.root >= 0 && c.bindings.len == 1 && c.bindings[0].ty >= 0 &&
                      byte_slice(ir.types[c.bindings[0].ty]) && general_loop(ir, c.function);
        if initial { work.initial_groups = true; }
        var rest = n.integer;
        out.append(if initial { "S.literal32(initial_groups(Nat.sub(S.visits(v0),1n),[" } else { "S.literal32([" });
        while rest > 0 {
            out.append(str(rest & 127, "n"));
            rest = rest >> 7;
            if rest != 0 { out.append(", "); }
        }
        out.append(if initial { "]))" } else { "])" });
    } else if n.kind == N_INTEGER && (n.ty == I64 || n.ty == U64) &&
              (n.integer > 8191 || (compact && n.integer >= 64)) {
        var value = n.integer;
        var bits = 0;
        while (value & 1) != 0 {
            value = value >> 1;
            bits += 1;
        }
        if value == 0 {
            out.append(str("S.boundary(False{}, ", bits, "n)"));
        } else if (n.integer & (n.integer - 1)) == 0 {
            var power = n.integer;
            var shift = 0;
            while power > 1 {
                power = power >> 1;
                shift += 1;
            }
            out.append(str("S.power(", shift, "n)"));
        } else {
            // A counted returning guard can repeat a large signed
            // literal in its test and initializer. Pass that exact payload
            // once so the proof can work over symbolic bit groups.
            if n.ty == I64 && work.guard_literal == 0 { work.guard_literal = n.integer; }
            if n.ty == I64 && work.guard_literal == n.integer {
                out.append("S.magnitude(groups)");
            } else {
                out.append("S.magnitude(");
                let table = if negated { literal_table(c, work, BOOL) } else { -1 };
                if table >= 0 {
                    work.initial_magnitude = true;
                    out.append(str("initial_magnitude(Nat.sub(S.visits(v", table, "),1n),", n.integer & 127, "n) <> "));
                    magnitude_groups(n.integer >> 7, out);
                } else {
                    magnitude_groups(n.integer, out);
                }
                out.push(')');
            }
        }
    } else if n.kind == N_INTEGER && n.ty >= I32 && n.ty <= U64 && n.integer >= 0 {
        out.append(str("S.word(", n.integer, "n)"));
    } else if n.kind == N_INTEGER && n.ty == I8 && ir.steps && n.integer >= 0 && n.integer < 128 {
        out.append(str("S.wrap_i8(S.word(", n.integer, "n))"));
    } else if n.kind == N_UNARY && n.integer == 48 && (n.ty == U32 || n.ty == I64 || n.ty == U64) &&
              n.symbol < 0 && n.left >= 0 && ir.nodes[n.left].ty == n.ty &&
              n.right < 0 && n.third < 0 && n.first < 0 && n.aux < 0 {
        // Keep the all-ones operand compact when inverting a mask in place.
        if updating >= 0 && n.ty == U64 && ir.nodes[n.left].kind == N_NAME && ir.nodes[n.left].symbol == updating {
            out.append("S.binary(S.BitXor{64n}, S.Exact{}, S.boundary(True{}, 0n), ");
            expr(c, n.left, work, out); out.push(')');
            return;
        }
        out.append(if n.ty == U32 { "S.binary(S.BitXor{32n}, S.Exact{}, " }
                   else { "S.binary(S.BitXor{64n}, S.Exact{}, " });
        expr(c, n.left, work, out);
        out.append(if n.ty == U32 { ", S.literal32([127n,127n,127n,127n,15n]))" }
                   else { ", S.boundary(True{}, 0n))" });
    } else if n.kind == N_UNARY && n.integer == 47 && n.ty == BOOL && ir.nodes[n.left].ty == BOOL {
        out.append("S.invert("); expr(c, n.left, work, out); out.push(')');
    } else if n.kind == N_BINARY && n.integer == 21 && n.ty == I64 && n.aux == I64 &&
              ir.nodes[n.left].ty == I64 && ir.nodes[n.right].ty == I64 &&
              c.function.first >= 0 && ir.nodes[c.function.first].ty == BYTES && !signed_range(ir, c.function) &&
              !(work.general && general_loop(ir, c.function)) {
        // In the offset rule a successful addition must fit the leading slice.
        // A general loop can instead build an integer greater than the slice length.
        work.memory = true;
        out.append("S.apply(~S.capped, v0, ");
        emit_sum(c, n, work, out); out.push(')');
    } else if n.kind == N_BINARY && (n.integer == 21 || n.integer == 22) &&
              n.ty == I32 && n.aux == I32 && n.symbol < 0 &&
              ir.nodes[n.right].ty == I32 && (ir.nodes[n.left].ty == I32 ||
              (n.integer == 22 && ir.nodes[n.left].ty == I64 && n.first < 0 && n.third < 0)) {
        out.append("S.calculate_at(31n, ");
        out.append(if n.integer == 21 { "S.Plus{}" } else { "S.Minus{}" });
        out.append(", False{}, S.Exact{}, ");
        if ir.nodes[n.left].ty == I64 { emit_low(ir, ir.nodes[n.left], out); }
        else { expr(c, n.left, work, out); }
        out.append(", ");
        expr(c, n.right, work, out); out.push(')');
    } else if n.kind == N_BINARY && (n.integer == 21 || n.integer == 22) &&
              n.ty == I64 && n.aux == I64 && n.symbol < 0 &&
              (ir.nodes[n.left].ty == I64 || ir.nodes[n.right].ty == I64) &&
              (ir.nodes[n.left].ty == I64 || ir.nodes[n.left].ty == I32 || ir.nodes[n.left].ty == U8) &&
              (ir.nodes[n.right].ty == I64 || ir.nodes[n.right].ty == I32 || ir.nodes[n.right].ty == U8) {
        work.arithmetic = true;
        out.append(if n.integer == 21 { "S.calculate(S.Plus{}, " } else { "S.calculate(S.Minus{}, " });
        out.append("False{}, S.Exact{}, ");
        widened(c, n.left, work, out);
        out.append(", ");
        widened(c, n.right, work, out);
        out.push(')');
    } else if n.kind == N_BINARY && (n.integer == 43 || n.integer == 44) &&
              n.ty >= I64 && n.ty <= U64 && n.aux == n.ty {
        let amount = ir.nodes[n.right];
        let constant = amount.kind == N_INTEGER;
        let left = n.integer == 43;
        let width = if n.ty == I64 { 64 } else { 8 << (n.ty - U8) };
        let byte_left = left && n.ty == U8;
        let widen_count = left && n.ty == I64 && amount.ty == I32;
        let matching = (byte_left && (amount.ty == U8 || amount.ty == I32)) ||
                       (amount.ty == n.ty && (n.ty == I64 || n.ty >= U32));
        if ir.nodes[n.left].ty != n.ty || n.symbol >= 0 || (left && n.ty == U16) ||
           n.first >= 0 || n.third >= 0 ||
           (constant && (amount.ty != I64 || amount.integer < 0 || amount.integer >= width)) ||
           (!constant && !matching && !widen_count && !(n.ty == U64 && amount.ty == I64)) {
            reject(ir, n, "expected an in-range literal or matching word shift");
        }
        if left { out.append(str("S.binary(S.ShiftLeft{", width, "n}, S.Exact{}, ")); }
        else { out.append(if n.ty == I64 { "S.apply(~S.shr_signed, " } else { "S.apply(~S.shr, " }); }
        expr(c, n.left, work, out); out.append(", ");
        if !constant {
            let bits = if byte_left { 3 } else if width == 64 { 6 } else { 5 };
            out.append(str("S.apply(~S.narrow, S.word(", bits, "n), "));
            if amount.ty == I64 { out.append("S.checked_signed(S.Exact{}, 6n, "); }
            if widen_count { out.append("S.widen32("); }
        }
        expr(c, n.right, work, out, false, amount.ty == U64);
        if !constant { out.append(if amount.ty == I64 || widen_count { "))" } else { ")" }); }
        out.push(')');
    } else if n.kind == N_BINARY && (n.integer == 24 || n.integer == 25) &&
              (n.ty == I64 || n.ty == U64) && n.aux == n.ty && n.symbol < 0 &&
              ir.nodes[n.left].ty == n.ty && ir.nodes[n.right].ty == n.ty &&
              ir.nodes[n.left].coerced < 0 && ir.nodes[n.right].coerced < 0 {
        work.arithmetic = true;
        if n.ty == U64 {
            out.append(if n.integer == 24 { "S.binary(S.UnsignedDiv{False{}}, S.Exact{}, " }
                       else { "S.binary(S.UnsignedDiv{True{}}, S.Exact{}, " });
        } else {
            out.append(if n.integer == 24 { "S.binary(S.SignedDiv{False{}}, S.Exact{}, " }
                       else { "S.binary(S.SignedRem{}, S.Exact{}, " });
        }
        expr(c, n.left, work, out); out.append(", ");
        expr(c, n.right, work, out); out.push(')');
    } else if n.kind == N_BINARY && n.integer == 23 && n.ty == I64 && n.aux == I64 && n.symbol < 0 &&
              ir.nodes[n.left].kind == N_NAME && ir.nodes[n.left].ty == I64 && ir.nodes[n.left].coerced < 0 &&
              ir.nodes[n.right].kind == N_INTEGER && ir.nodes[n.right].ty == I64 && ir.nodes[n.right].coerced < 0 &&
              (ir.nodes[n.right].integer == 4 || ir.nodes[n.right].integer == 8) && writer(ir, c.function) {
        // A nonnegative word index must leave room for the stride below the sign bit.
        work.arithmetic = true;
        let bits = if ir.nodes[n.right].integer == 4 { 61 } else { 60 };
        out.append(str("S.binary(S.Multiply{64n}, S.Exact{}, S.checked_signed(S.Exact{}, ", bits, "n, "));
        expr(c, n.left, work, out); out.append("), ");
        expr(c, n.right, work, out); out.push(')');
    } else if n.kind == N_BINARY && n.integer == 23 && n.ty == I64 && n.aux == I64 && n.symbol < 0 &&
              ir.nodes[n.left].kind == N_INTEGER && ir.nodes[n.left].ty == I64 && ir.nodes[n.left].integer == 2 &&
              ir.nodes[n.left].coerced < 0 && ir.nodes[n.right].kind == N_NAME && ir.nodes[n.right].ty == I64 {
        // Doubling a local has exactly the overflow condition of adding it to itself.
        work.arithmetic = true;
        out.append("S.calculate(S.Plus{}, False{}, S.Exact{}, ");
        expr(c, n.right, work, out); out.append(", ");
        expr(c, n.right, work, out); out.push(')');
    } else if n.kind == N_BINARY && n.integer == 23 && (n.ty == I32 || n.ty == I64) && n.aux == n.ty && n.symbol < 0 &&
              ir.nodes[n.left].ty == n.ty && ir.nodes[n.right].ty == n.ty &&
              ir.nodes[n.left].coerced < 0 && ir.nodes[n.right].coerced < 0 {
        work.arithmetic = true;
        out.append(if n.ty == I32 { "S.binary(S.SignedMul32{}, S.Exact{}, " }
                   else { "S.binary(S.SignedMul{False{}}, S.Exact{}, " });
        expr(c, n.left, work, out); out.append(", ");
        expr(c, n.right, work, out); out.push(')');
    } else if n.kind == N_BINARY && (n.integer == 51 || n.integer == 23) &&
              (n.ty >= U8 && n.ty <= U64 || n.ty == I64 && n.integer == 51) && n.aux == n.ty && n.symbol < 0 &&
              ir.nodes[n.left].ty == n.ty && ir.nodes[n.right].ty == n.ty {
        let op = if n.integer == 51 { "BitXor" } else { "Multiply" };
        out.append(str("S.binary(S.", op, "{", if n.ty == I64 { 64 } else { 8 << (n.ty - U8) }, "n}, S.Exact{}, "));
        expr(c, n.left, work, out); out.append(", ");
        expr(c, n.right, work, out); out.push(')');
    } else if n.kind == N_BINARY && n.integer == 50 && !edits(ir, c.function) && gathered(ir, n) > 0 {
        // The low operand is below the shift, so the OR never carries.
        let high = ir.nodes[n.right];
        out.append(str("S.binary(S.Join{", ir.nodes[high.right].integer, "n, True{}}, S.Exact{}, "));
        expr(c, n.left, work, out); out.append(", ");
        expr(c, high.left, work, out); out.push(')');
    } else if upper_first(ir, n) {
        out.append("S.binary(S.Join{32n, False{}}, S.Exact{}, ");
        expr(c, ir.nodes[n.left].left, work, out); out.append(", ");
        expr(c, n.right, work, out); out.push(')');
    } else if n.kind == N_BINARY && (n.integer == 49 || n.integer == 50) && n.symbol < 0 &&
              n.ty == U32 && n.aux == U32 && ir.nodes[n.left].ty == U32 && ir.nodes[n.right].ty == I64 {
        let bit = flag_bit(ir, ir.nodes[n.right]);
        out.append(if n.integer == 49 { "S.binary(S.BitAnd{32n}, S.Exact{}, " }
                   else { "S.binary(S.BitOr{32n}, S.Exact{}, " });
        expr(c, n.left, work, out);
        out.append(str(", S.power(", bit, "n))"));
    } else if n.kind == N_BINARY && n.integer == 50 && n.ty >= I64 && n.ty <= U64 && n.aux == n.ty &&
              ir.nodes[n.left].ty == n.ty && ir.nodes[n.right].ty == n.ty {
        let width = if n.ty == I64 { 64 } else { 8 << (n.ty - U8) };
        out.append(str("S.binary(S.BitOr{", width, "n}, S.Exact{}, "));
        expr(c, n.left, work, out); out.append(", ");
        expr(c, n.right, work, out); out.push(')');
    } else if n.kind == N_BINARY && n.integer == 50 && n.ty >= U16 && n.ty <= U64 && n.aux == n.ty {
        // Only disjoint equal-width halves. Wider or differently shifted
        // operands would require the general bitwise OR operation.
        let low_first = ir.nodes[n.left].ty == n.ty - 1;
        let low = if low_first { n.left } else { n.right };
        let shift = ir.nodes[if low_first { n.right } else { n.left }];
        let width = if n.ty == U16 { 8 } else if n.ty == U32 { 16 } else { 32 };
        if ir.nodes[low].ty != n.ty - 1 || shift.kind != N_BINARY || shift.integer != 43 ||
           shift.ty != n.ty || shift.aux != n.ty || shift.coerced >= 0 {
            reject(ir, n, "expected two disjoint unsigned halves");
        }
        // The join reads below the shift, so it cannot use a saved value.
        for done in work.lifted { if done.node == (if low_first { n.right } else { n.left }) { reject(ir, n, "effect in a joined number"); } }
        let cast = ir.nodes[shift.left];
        let count = ir.nodes[shift.right];
        if count.kind != N_INTEGER || count.integer != width || count.ty != I64 || count.coerced >= 0 ||
           cast.kind != N_CAST || cast.ty != n.ty || cast.coerced >= 0 || (cast.flags & F_WRAPPING_CAST) != 0 ||
           ir.nodes[cast.left].ty != n.ty - 1 {
            reject(ir, n, "expected a widening cast and half-width shift");
        }
        out.append(str("S.binary(S.Join{", width, "n, ", if low_first { "True{}" } else { "False{}" }, "}, S.Exact{}, "));
        expr(c, if low_first { low } else { cast.left }, work, out);
        out.append(", ");
        expr(c, if low_first { cast.left } else { low }, work, out);
        out.push(')');
    } else if n.kind == N_BINARY && n.integer == 49 && (n.ty == I64 || n.ty == U64) &&
              n.aux == n.ty && ir.nodes[n.left].ty == n.ty && ir.nodes[n.right].ty == n.ty &&
              ir.nodes[n.right].kind == N_UNARY && ir.nodes[n.right].integer == 48 {
        let mask = ir.nodes[n.right];
        if mask.coerced >= 0 || mask.symbol >= 0 || mask.left < 0 || ir.nodes[mask.left].ty != n.ty ||
           mask.right >= 0 || mask.third >= 0 || mask.first >= 0 || mask.aux >= 0 {
            reject(ir, mask, "expected a complemented word mask");
        }
        out.append("S.binary(S.AndNot64{}, S.Exact{}, ");
        expr(c, n.left, work, out); out.append(", ");
        expr(c, mask.left, work, out); out.push(')');
    } else if n.kind == N_BINARY && n.integer == 21 && n.ty == U64 && n.aux == U64 &&
              n.symbol < 0 && ir.nodes[n.left].ty == U64 && ir.nodes[n.right].ty == U8 {
        out.append("S.binary(S.WrapAdd{64n}, S.Exact{}, ");
        expr(c, n.left, work, out); out.append(", S.widen_unsigned(");
        expr(c, n.right, work, out); out.append("))");
    } else if n.kind == N_BINARY {
        out.append("S.binary("); out.append(binary_op(ir, n, shift_count)); out.append(", S.Exact{}, ");
        let widen_left = n.aux == I64 && ir.nodes[n.left].ty == I32;
        if ir.nodes[n.left].ty == I16 { out.append("S.widen16("); }
        if widen_left { out.append("S.widen32("); }
        expr(c, n.left, work, out);
        if ir.nodes[n.left].ty == I16 || widen_left { out.push(')'); }
        out.append(", ");
        let widen_right = n.aux == I64 && ir.nodes[n.right].ty == I32;
        if ir.nodes[n.right].ty == I16 { out.append("S.widen16("); }
        if widen_right { out.append("S.widen32("); }
        expr(c, n.right, work, out);
        if ir.nodes[n.right].ty == I16 || widen_right { out.push(')'); }
        out.push(')');
    } else if n.kind == N_CAST && n.symbol < 0 && ((n.ty == F32 && ir.nodes[n.left].ty == F64) ||
              (n.ty == F64 && ir.nodes[n.left].ty == F32 && (n.flags & F_WRAPPING_CAST) == 0)) {
        out.append(if n.ty == F32 { "S.demote(" } else { "S.promote(" });
        expr(c, n.left, work, out); out.push(')');
    } else if n.kind == N_CAST && (n.flags & F_WRAPPING_CAST) == 0 &&
              n.ty == I32 && ir.nodes[n.left].ty == I64 {
        out.append("S.cast32(S.Exact{}, "); expr(c, n.left, work, out); out.push(')');
    } else if n.kind == N_CAST && (n.flags & F_WRAPPING_CAST) == 0 &&
              n.ty == I64 && ir.nodes[n.left].ty == I32 {
        out.append("S.widen32("); expr(c, n.left, work, out); out.push(')');
    } else if n.kind == N_CAST && (n.flags & F_WRAPPING_CAST) == 0 &&
              ((n.ty == I64 && ir.nodes[n.left].ty == U64) ||
               (n.ty == U64 && ir.nodes[n.left].ty == I64 && ir.nodes[n.left].kind != N_CALL)) {
        // Both directions fail exactly when the sign bit is set.
        out.append("S.checked_signed(S.Exact{}, 63n, ");
        expr(c, n.left, work, out); out.push(')');
    } else if n.kind == N_CAST && (n.flags & F_WRAPPING_CAST) == 0 &&
              ir.nodes[n.left].ty >= U8 && ir.nodes[n.left].ty <= U32 &&
              ((n.ty > ir.nodes[n.left].ty && n.ty <= U64) || n.ty == I64) {
        out.append("S.widen_unsigned("); expr(c, n.left, work, out); out.push(')');
    } else if n.kind == N_CAST && n.ty >= U8 && n.ty <= U32 && (n.flags & F_WRAPPING_CAST) == 0 {
        let from = ir.nodes[n.left].ty;
        if from != I64 && !(from == I32 && n.ty < U32) && (from <= n.ty || from > U64) {
            reject(ir, n, "expected a wider integer for checked narrowing");
        }
        out.append(str("S.apply(~S.checked_narrow, S.word(", 8 << (n.ty - U8), "n), "));
        expr(c, n.left, work, out); out.push(')');
    } else if n.kind == N_CAST && n.ty >= U8 && n.ty <= U32 && (n.flags & F_WRAPPING_CAST) != 0 {
        let from = ir.nodes[n.left].ty;
        if from == I64 || (from > n.ty && from <= U64) {
            out.append(str("S.apply(~S.narrow, S.word(", 8 << (n.ty - U8), "n), "));
            expr(c, n.left, work, out); out.push(')');
        } else if from == n.ty - 4 {
            if n.ty != U32 { out.append("S.unsigned("); }
            expr(c, n.left, work, out);
            if n.ty != U32 { out.push(')'); }
        } else { reject(ir, n, "unsupported conversion to unsigned"); }
    } else if n.kind == N_CAST && n.ty == I8 && ir.nodes[n.left].ty == U8 && (n.flags & F_WRAPPING_CAST) != 0 {
        out.append("S.wrap_i8("); expr(c, n.left, work, out); out.push(')');
    } else if n.kind == N_CAST && n.ty == I64 && ir.nodes[n.left].ty == I64 && (n.flags & F_WRAPPING_CAST) != 0 {
        expr(c, n.left, work, out);
    } else if n.kind == N_CAST && n.ty >= I16 && n.ty <= I64 &&
              ir.nodes[n.left].ty == n.ty + 4 && (n.flags & F_WRAPPING_CAST) != 0 {
        if n.ty == I16 { out.append("S.wrap_i16("); }
        expr(c, n.left, work, out);
        if n.ty == I16 { out.push(')'); }
    } else if n.kind == N_CAST && n.ty == U64 && ir.nodes[n.left].ty == I64 {
        // i64 parameters are already represented by their u64 bit patterns.
        // A checked conversion is only total on a slice length.
        // A nonnegative literal needs no conversion.
        let operand = ir.nodes[n.left];
        if (n.flags & F_WRAPPING_CAST) == 0 && !(operand.kind == N_INTEGER && operand.integer >= 0) &&
           (operand.kind != N_CALL || (ir.symbols[operand.symbol].flags & S_BUILTIN) == 0) {
            reject(ir, n, "checked signed cast requires a slice length");
        }
        expr(c, n.left, work, out);
    } else if n.kind == N_INDEX && n.ty == U8 && ir.nodes[n.left].ty >= 0 &&
              !byte_slice(ir.types[ir.nodes[n.left].ty]) && row_type(ir, ir.nodes[n.left].ty) == U8 &&
              ir.nodes[n.right].ty == I64 {
        let slot, pos = table_member(c, ir.nodes[n.left], work);
        work.byte_reads.push(byte_source(ir, ir.nodes[n.left]));
        out.append(str("S.apply(~S.index, S.member(v", slot, ", ", pos, "n), "));
        expr(c, n.right, work, out); out.push(')');
    } else if n.kind == N_INDEX && n.ty == U8 && ir.nodes[n.left].ty >= 0 &&
              byte_slice(ir.types[ir.nodes[n.left].ty]) && ir.nodes[n.right].ty == I64 {
        work.memory = true;
        out.append("S.apply(~S.index, "); expr(c, n.left, work, out); out.append(", ");
        // The index operation itself checks the mathematical sum against
        // this view's length. No intermediate word can escape the check.
        let at = ir.nodes[n.right];
        if at.kind == N_BINARY && at.integer == 21 && at.aux == I64 && at.coerced < 0 &&
           ir.nodes[at.left].ty == I64 && ir.nodes[at.right].ty == I64 &&
           !signed_range(ir, c.function) && !(work.general && general_loop(ir, c.function)) {
            emit_sum(c, at, work, out);
        } else { expr(c, n.right, work, out); }
        out.push(')');
    } else if n.kind == N_SLICE && n.ty >= 0 && integer_slice(ir.types[n.ty]) &&
              n.right < 0 && n.third < 0 && n.left >= 0 {
        // A whole read-only view of an embedded integer array has the
        // same rows. Only its argument representation changes.
        let base = ir.nodes[n.left];
        if base.kind != N_MEMBER || base.ty < 0 || ir.types[base.ty].kind != 5 ||
           row_type(ir, base.ty) != ir.types[n.ty].element || n.first >= 0 || n.symbol >= 0 {
            reject(ir, n, "expected a full embedded integer array view");
        }
        let slot, pos = table_member(c, base, work);
        out.append(str("S.member(v", slot, ", ", pos, "n)"));
    } else if n.kind == N_SLICE && n.third < 0 && text_query(ir, c.function) {
        if n.left < 0 || ir.nodes[n.left].kind != N_NAME || ir.nodes[n.left].ty != n.ty ||
           n.ty != ir.types[ir.nodes[c.function.first].ty].element || n.right < 0 || ir.nodes[n.right].ty != I64 ||
           n.first >= 0 || n.symbol >= 0 || n.integer != 0 {
            reject(ir, n, "expected a signed offset into a borrowed byte view");
        }
        work.memory = true;
        out.append("S.apply(~S.subview, "); expr(c, n.left, work, out);
        out.append(", S.apply(~S.pair, "); expr(c, n.right, work, out);
        out.append(", S.length("); expr(c, n.left, work, out); out.append(")))");
    } else if n.kind == N_SLICE && byte_slice(ir.types[n.ty]) && n.third >= 0 {
        let hi = ir.nodes[n.third];
        let base = ir.nodes[n.left];
        if (hi.ty != I64 && hi.ty != I32) || hi.coerced >= 0 ||
           (n.right >= 0 && ir.nodes[n.right].ty != I64 && ir.nodes[n.right].ty != I32) {
            reject(ir, n, "expected signed slice bounds");
        }
        work.memory = true;
        out.append("S.apply(~S.subview, ");
        if base.ty == BYTES && base.kind != N_MEMBER {
            expr(c, n.left, work, out);
        } else {
            if base.ty != BYTES && row_type(ir, base.ty) != U8 { reject(ir, base, "expected byte storage"); }
            let slot, pos = table_member(c, base, work);
            work.byte_reads.push(byte_source(ir, base));
            out.append(str("S.member(v", slot, ", ", pos, "n)"));
        }
        out.append(", S.apply(~S.pair, ");
        if n.right < 0 { out.append("S.word(0n)"); }
        else if ir.nodes[n.right].ty == I32 {
            out.append("S.widen32("); expr(c, n.right, work, out); out.push(')');
        } else { expr(c, n.right, work, out); }
        out.append(", ");
        // A byte slice returned from a projected record uses the i64
        // sum before the caller sees an offset and a length.
        let f = c.function;
        let returns_view = f.left >= 0 && ir.nodes[f.left].ty == BYTES && ir.nodes[f.left].next < 0 &&
                           f.first >= 0 && projected(ir, ir.nodes[f.first].ty);
        if hi.ty == I32 {
            out.append("S.widen32("); expr(c, n.third, work, out); out.push(')');
        } else if hi.kind == N_BINARY && hi.integer == 21 && hi.aux == I64 &&
           ir.nodes[hi.left].ty == I64 && ir.nodes[hi.right].ty == I64 && !signed_range(ir, c.function) &&
           !returns_view && !(work.general && general_loop(ir, c.function)) {
            // Only here can a successful slice check also bound this sum.
            emit_sum(c, hi, work, out);
        } else {
            expr(c, n.third, work, out);
        }
        out.append("))");
    } else if n.kind == N_CALL {
        if n.symbol < 0 || (n.flags & F_DISPATCH) != 0 {
            reject(ir, n, "unresolved or dispatched call is outside the direct call profile");
        }
        let s = ir.symbols[n.symbol];
        if (s.flags & S_BUILTIN) != 0 {
            if allow_effect && writer(ir, c.function) && s.declaration == -1 && s.name >= 0 &&
                (ir.tokens[s.name].push_name || ir.tokens[s.name].append_name || ir.tokens[s.name].format_name) && n.first >= 0 {
                let base = ir.nodes[n.first];
                let buffer = output_param(ir, c.function);
                if base.kind != N_NAME || base.symbol != buffer.symbol || base.ty != buffer.ty || base.next < 0 ||
                   base.coerced >= 0 {
                    reject(ir, n, "expected a write to the exclusive buffer");
                }
                if ir.tokens[s.name].format_name && n.ty == 0 &&
                   (ir.nodes[base.next].next >= 0 || ir.nodes[base.next].kind != N_NAME) {
                    format_parts(c, base.next, work, out);
                    return;
                }
                if ir.nodes[base.next].next >= 0 { reject(ir, n, "expected a write to the exclusive buffer"); }
                let arg = ir.nodes[base.next];
                if ir.tokens[s.name].format_name {
                    if n.ty != 0 || arg.kind != N_NAME || arg.ty != I64 || arg.next >= 0 {
                        reject(ir, n, "expected an i64 name in signed text");
                    }
                    out.append(str("S.apply(~S.splice, v", c.cell, ", S.signed_text("));
                    expr(c, base.next, work, out); out.append("))");
                    return;
                }
                if ir.tokens[s.name].append_name {
                    if n.ty == 0 && arg.ty >= 0 && byte_slice(ir.types[arg.ty]) && arg.kind == N_SLICE {
                        // The bytes of a part of a record's text.
                        out.append(str("S.apply(~S.splice, v", c.cell, ", S.part("));
                        expr(c, base.next, work, out);
                        out.append("))");
                        return;
                    }
                    if n.ty != 0 || (arg.kind != N_NAME && arg.kind != N_STRING) || arg.coerced >= 0 ||
                       (!fixed_bytes(ir.types[arg.ty]) && !byte_slice(ir.types[arg.ty])) {
                        reject(ir, n, "expected a fixed byte array or whole input slice");
                    }
                    out.append(str("S.apply(~S.splice, v", c.cell, ", "));
                } else {
                    if arg.ty != U8 || ir.types[n.ty].kind != 7 || ir.types[n.ty].element != U8 {
                        reject(ir, n, "expected a byte pushed to the exclusive buffer");
                    }
                    out.append(str("S.apply(~S.push, v", c.cell, ", "));
                }
                expr(c, base.next, work, out); out.push(')');
                return;
            }
            if s.declaration == -1 && s.name >= 0 && ir.tokens[s.name].bytes_name && n.ty == BYTES && n.first >= 0 &&
               ir.nodes[n.first].next < 0 && ir.nodes[n.first].kind == N_NAME && ir.nodes[n.first].coerced < 0 &&
               float_array(ir, ir.nodes[n.first].ty) {
                let declared = ir.symbols[ir.nodes[n.first].symbol].declaration;
                if declared < 0 || (ir.nodes[declared].flags & F_VAR) != 0 || ir.nodes[declared].right < 0 ||
                   ir.nodes[ir.nodes[declared].right].kind != N_ARRAY { reject(ir, n, "expected an array literal that never changes"); }
                // The array ends with the function, so its bytes cannot be the answer.
                let answer = ir.types[c.function.ty].element;
                if answer < 0 || answer > F64 { reject(ir, n, "expected no view as the result beside the bytes of a local"); }
                // The only element of the array is bound under its name.
                let values = latest(c.bindings, ir.nodes[n.first].symbol);
                if values < 0 || c.bindings[values].ty != ir.nodes[n.first].ty { reject(ir, n, "expected a local array"); }
                work.memory = true;
                out.append(str("S.float_bytes(v", values, ")"));
                return;
            }
            if n.ty != I64 || s.declaration != -1 || s.name < 0 || !ir.tokens[s.name].len_name ||
                n.first < 0 || ir.nodes[n.first].next >= 0 {
                reject(ir, n, "unsupported builtin call");
            }
            let input = ir.nodes[n.first].ty;
            if writer(ir, c.function) && ir.nodes[n.first].kind == N_UNARY &&
               input == ir.types[output_param(ir, c.function).ty].element {
                check_buffer(c, ir.nodes[n.first]);
                out.append(str("S.length(v", c.cell, ")"));
            } else if input >= 0 && (byte_slice(ir.types[input]) ||
                       (ir.nodes[n.first].kind == N_NAME && (integer_slice(ir.types[input]) || word_loan(ir.types[input])))) {
                out.append("S.length("); expr(c, n.first, work, out); out.push(')');
            } else {
                let slot, pos = table_member(c, ir.nodes[n.first], work);
                out.append("S.length("); table_name(slot, pos, out); out.push(')');
            }
        } else {
            if (s.flags & S_FUNCTION) == 0 || s.declaration < 0 || n.left < 0 || ir.nodes[n.left].kind != N_NAME ||
                ir.nodes[n.left].symbol != n.symbol { reject(ir, n, "expected a direct call"); }
            let f = ir.nodes[s.declaration];
            if (f.flags & 8) != 0 {
                // Reinterpretation and trailing-zero counts lower to direct Wasm instructions.
                if f.kind != N_FUNCTION || f.integer < 0 || f.right >= 0 || n.first < 0 ||
                   ir.nodes[n.first].next >= 0 || f.left < 0 || f.first < 0 ||
                   ir.nodes[f.left].ty != n.ty || ir.nodes[f.left].next >= 0 ||
                   ir.nodes[f.first].next >= 0 || ir.nodes[f.first].ty != ir.nodes[n.first].ty {
                    reject(ir, n, "unsupported external call");
                }
                let tok = ir.tokens[f.integer];
                let arg = ir.nodes[n.first].ty;
                if tok.ctz && arg == U64 && n.ty == I64 {
                    out.append("S.ctz64(");
                } else if tok.from_bits == n.ty && (n.ty == F32 || n.ty == F64) && arg == n.ty - 2 {
                    out.append(if n.ty == F32 { "S.from32(" } else { "S.from64(" });
                } else if tok.to_bits == arg && (arg == F32 || arg == F64) && n.ty == arg - 2 {
                    out.append(if arg == F32 { "S.to32(" } else { "S.to64(" });
                } else { reject(ir, n, "unsupported external call"); }
                expr(c, n.first, work, out); out.push(')');
                return;
            }
            check_function(ir, f);
            if answer_slot(ir, f) >= 0 {
                if !allow_effect { reject(ir, n, "record publication outside a tail call"); }
                check_answer_call(c, n, f);
            }
            if (output_body(ir, f) || reports(ir, f)) && !allow_effect { reject(ir, n, "output in a scalar expression"); }
            let mutates = stateful(ir, f);
            if !allow_effect && append_field(ir, id) >= 0 {
                reject(ir, n, "table mutation in a scalar expression");
            }
            if mutates && (!allow_effect || (c.cell < 0 && work.lending != id &&
                                              !(work.revising && edit_slot(ir, f) == 0))) {
                reject(ir, n, "effectful call outside tail position");
            }
            if !allow_effect && returns_receiver(ir, f) {
                reject(ir, n, "receiver update outside a binding");
            }
            if text_slice {
                // Appending only reads a helper's result. The resolved
                // signature can freeze its declared mutable byte slice.
                if f.left < 0 || ir.nodes[f.left].next >= 0 { reject(ir, n, "expected one result"); }
                let declared = ir.nodes[f.left].ty;
                let before = ir.types[declared];
                let after = ir.types[n.ty];
                if !byte_slice(before) || !byte_slice(after) || ir.types[f.ty].element != n.ty ||
                   (declared != n.ty && (before.array_kind != 5 || after.array_kind != 5 ||
                                         before.flags != 0 || after.flags != 4)) {
                    reject(ir, n, "expected one byte slice from the appended call");
                }
            } else if (f.left < 0 && n.ty != 0) || (f.left >= 0 && ir.nodes[f.left].next < 0 && ir.nodes[f.left].ty != n.ty) {
                reject(ir, n, "call result conversion");
            }
            if work.tailing && n.symbol == c.function.symbol {
                if work.nested_child >= 0 || work.scans.len != 0 {
                    reject(ir, n, "expected one recursive call before the field search");
                }
                work.nested_child = id;
            }
            let returning = work.back >= 0 && s.declaration == work.back;
            let recursive_edge = ((work.search >= 0 || work.depth >= 0 || work.finding || work.deep || work.nest >= 0 ||
                                   work.nested_child == id || work.framed) && n.symbol == c.function.symbol) || returning;
            if recursive_edge && (work.framed || returning) {
                if !same_receiver(c, n) { reject(ir, n, "expected a child query on the same receiver"); }
            } else if recursive_edge && work.nested_child == id {
                if !same_receiver(c, n) { reject(ir, n, "expected direct recursion on the same receiver"); }
            } else if recursive_edge && (work.depth >= 0 || work.finding) {
                if id != work.indexed_child { direct_scan(c, n, work); }
            } else if work.deep && recursive_edge {
                if !same_receiver(c, n) { reject(ir, n, "expected direct recursion on the original receiver"); }
                work.edges++;
            } else if recursive_edge && work.nest >= 0 {
                if !same_receiver(c, n) { reject(ir, n, "expected a nested call on the same receiver"); }
                work.edges++;
            } else if recursive_edge {
                if !same_receiver(c, n) || ir.nodes[n.first].next < 0 ||
                   ir.nodes[ir.nodes[n.first].next].kind != N_MEMBER || work.edges >= 2 {
                    reject(ir, n, "expected a child query on a row key");
                }
                var origin = ir.nodes[ir.nodes[n.first].next].left;
                if origin >= 0 && ir.nodes[origin].kind == N_UNARY && ir.nodes[origin].integer == 23 {
                    origin = ir.nodes[origin].left;
                }
                if origin < 0 || ir.nodes[origin].kind != N_NAME || ir.nodes[origin].symbol != work.child_row {
                    reject(ir, n, "expected the child key from the current row");
                }
                work.edges++;
            } else if work.framed && s.declaration == work.helper {
                // Extracted next to this query, with its child as an argument.
            } else {
                var seen = false;
                for k in work.pending { if k == s.declaration { seen = true; } }
                if !seen { work.pending.push(s.declaration); }
            }
            // For f(slice, pos + k), guard the call before binding its
            // arguments. This keeps the successful offset available
            // to every load in the callee. Only duplicate a pure sum.
            var guarded = -1;
            if n.first >= 0 && ir.nodes[n.first].kind == N_NAME && ir.nodes[n.first].ty == BYTES &&
               c.function.first >= 0 && ir.nodes[c.function.first].ty == BYTES &&
               ir.nodes[n.first].symbol == ir.nodes[c.function.first].symbol && ir.nodes[n.first].next >= 0 {
                let next = ir.nodes[n.first].next;
                let at = ir.nodes[next];
                if at.next < 0 && at.kind == N_BINARY && at.integer == 21 && at.aux == I64 &&
                   at.ty == I64 && at.coerced < 0 && ir.nodes[at.left].ty == I64 &&
                   ir.nodes[at.right].ty == I64 && ir.nodes[at.left].kind == N_NAME && ir.nodes[at.right].kind == N_INTEGER {
                    guarded = next;
                    work.memory = true;
                    out.append("S.choose(S.binary(S.Le{}, S.Exact{}, ");
                    emit_sum(c, at, work, out);
                    out.append(", S.length(v0)), ");
                }
            }
            if recursive_edge && work.nested_child == id && !work.tailing { out.append(str("query", work.ordinal, "(n, ")); }
            else if recursive_edge && work.deep {
                out.append(str("deep", work.ordinal, "(n, "));
                out.push(DEEP_ENTRY);
            }
            else if recursive_edge && work.nest >= 0 { out.append(str("nested", work.ordinal, "(sub, ")); }
            else if recursive_edge { out.append("child("); }
            else if work.framed && s.declaration == work.helper { out.append(str("part", work.ordinal, "(")); }
            else { out.append(str("fn", s.declaration, "(")); }
            var arg_id = n.first;
            var param_id = f.first;
            let shared_cell = word_cell(ir, f);
            let buffer = if writer(ir, f) { output_slot(ir, f) } else { 0 };
            if writer(ir, f) && !writer(ir, c.function) { reject(ir, n, "buffer write outside a writer"); }
            var position: i64 = 0;
            while arg_id >= 0 && param_id >= 0 {
                let formal = ir.types[ir.nodes[param_id].ty];
                let actual = ir.types[ir.nodes[arg_id].ty];
                let widen = ir.nodes[param_id].ty == I64 && widens_argument(ir.nodes[arg_id].ty);
                if ir.nodes[arg_id].ty != ir.nodes[param_id].ty && !widen &&
                   !(formal.kind == 7 && formal.flags == 4 && actual.kind == 7 && actual.flags == 0 &&
                     formal.element == actual.element && projected(ir, ir.nodes[param_id].ty)) &&
                   !(formal.flags == 4 && formal.array_kind == 5 && byte_slice(formal) &&
                     byte_slice(ir.types[ir.nodes[arg_id].ty])) { reject(ir, n, "argument conversion"); }
                if arg_id != n.first { out.append(", "); }
                if shared_cell == position {
                    let lent = lent_local(c, arg_id);
                    if lent < 0 && !cell_name(c, arg_id) { reject(ir, n, "expected reborrow of the i64 cursor"); }
                    out.append(str("v", if lent >= 0 { lent } else { c.cell }));
                } else if arg_id == work.answered {
                    if widen || ir.nodes[arg_id].coerced >= 0 { reject(ir, n, "argument conversion"); }
                    out.append(str("S.first(v", work.answer, ")"));
                } else if mutates && shared_cell < 0 && !edits(ir, f) && position == buffer {
                    let owner = if writer(ir, f) { output_param(ir, c.function) } else { ir.nodes[c.function.first] };
                    if ir.nodes[arg_id].kind != N_NAME || ir.nodes[arg_id].symbol != owner.symbol {
                        reject(ir, n, "expected reborrow of the exclusive reference");
                    }
                    out.append(str("v", c.cell));
                } else if mutates && edits(ir, f) && embedded(ir, ir.nodes[arg_id]) {
                    let slot, key = embedded_record(c, ir.nodes[arg_id], work);
                    out.append(str("S.member(v", slot, ", ", key, "n)"));
                } else if projected(ir, ir.nodes[param_id].ty) || read_value(ir, f, ir.nodes[param_id]) {
                    out.append(str("v", record_local(c, ir.nodes[arg_id])));
                } else if arg_id == guarded {
                    emit_sum(c, ir.nodes[arg_id], work, out);
                } else if work.lifting && ir.nodes[arg_id].kind == N_INTEGER && ir.nodes[arg_id].ty == U32 &&
                          ir.nodes[arg_id].coerced < 0 && ir.nodes[arg_id].integer >= 0 && ir.nodes[arg_id].integer <= 8191 {
                    // Keep small unsigned call arguments symbolic while checking
                    // the recursive body. Supply their actual values at entry,
                    // so a mask need not expand at every use of the setter.
                    let value = ir.nodes[arg_id].integer;
                    var at = 0;
                    while at < work.constants.len && work.constants[at] != value { at++; }
                    if at == work.constants.len { work.constants.push(value); }
                    out.append(str("S.word(c", at, ")"));
                } else {
                    // Convert the signed argument before binding its bit
                    // pattern at a bounded loop entry. A widened i32 is
                    // already a bit pattern, and an index within a record
                    // loop is a word already. A callee with its own proof has
                    // no loop here, and its question names the number itself.
                    let bits = !widen && !(recursive_edge && work.deep) && (ir.nodes[param_id].ty == I64 || ir.nodes[param_id].ty == U64) && has_loop(ir, f) && work.extent < 0 &&
                               known_reading(ir, s.declaration) < 0;
                    if bits { out.append("S.apply(~S.narrow, S.word(64n), "); }
                    let compact = !bits && !widen && ir.nodes[arg_id].kind == N_INTEGER &&
                                  wrapped_input(ir, f, ir.nodes[param_id]);
                    if widen { emit_promoted(c, arg_id, I64, work, out); }
                    else { expr(c, arg_id, work, out, false, false, -1, compact); }
                    if bits { out.push(')'); }
                }
                arg_id = ir.nodes[arg_id].next;
                param_id = ir.nodes[param_id].next;
                position++;
            }
            if arg_id >= 0 || param_id >= 0 { reject(ir, n, "wrong argument count"); }
            flag_args(work.shared, n.first >= 0, false, out);
            if recursive_edge && work.nest >= 0 {
                for i in work.locals { out.append(", S.Fault{}"); }
            }
            if work.framed && !recursive_edge && s.declaration == work.helper { out.append(", child"); }
            out.push(')');
            if guarded >= 0 { out.append(", S.Fault{})"); }
        }
    } else if n.kind == N_IF && (n.ty == BOOL || (n.ty >= I32 && n.ty <= U64)) &&
              n.left >= 0 && n.right >= 0 && n.third >= 0 && ir.nodes[n.left].ty == BOOL &&
              ir.nodes[n.right].ty == n.ty && ir.nodes[n.third].ty == n.ty {
        out.append("S.choose("); expr(c, n.left, work, out);
        out.append(", "); expr(c, n.right, work, out);
        out.append(", "); expr(c, n.third, work, out); out.push(')');
    } else if n.kind == N_BLOCK && n.first >= 0 && ir.nodes[n.first].next == -1 && ir.nodes[n.first].ty == n.ty {
        expr(c, n.first, work, out);
    } else if n.kind == N_BLOCK && n.first >= 0 && ir.nodes[n.first].next == -1 && ir.nodes[n.first].ty == I32 && n.ty == I64 {
        // An arm with an i32 beside one with an i64. Goose widens it without a node of its own.
        out.append("S.widen32("); expr(c, n.first, work, out); out.push(')');
    } else {
        reject(ir, n, "unsupported expression");
    }
}

// Each query produces (answer, latest receiver). Only the selected branch
// may run, even when the ignored operand would fault or write another row.
fn open_answer(bs: Binding[>..]&, owner: Node, out: u8[>..]&) -> i64 {
    let tmp = bs.len;
    out.append(str(", +v", tmp, " => S.bind(S.second(v", tmp, "), +v", tmp + 1, " => "));
    bs.push(Binding { -1, -1 });
    bs.push(Binding { owner.symbol, owner.ty });
    return tmp;
}

fn same_receiver(c: Context, n: Node) -> bool {
    return n.kind == N_CALL && n.first >= 0 && n.symbol >= 0 && c.ir.nodes[n.first].kind == N_NAME &&
           c.ir.nodes[n.first].symbol == c.ir.nodes[c.function.first].symbol;
}

fn emit_query(c: Context, id: i64, work: Work&, out: u8[>..]&) {
    var bs: Binding[>..] = [];
    for b in c.bindings { bs.push(b); }
    query_body(c.ir, c.function, c.cell, bs, id, work, out);
}

recursive fn query_body(ir: IR, f: Node, cell: i64, bs: Binding[>..]&, id: i64, work: Work&, out: u8[>..]&) {
    let c = Context { ir, bs, f, cell };
    let owner = ir.nodes[f.first];
    let n = ir.nodes[id];
    let live = latest(c.bindings, owner.symbol);
    if !updating_query(ir, f, id) {
        out.append("S.apply(~S.pair, "); expr(c, id, work, out); out.append(str(", v", live, ")"));
        return;
    }
    if n.kind == N_CALL && same_receiver(c, n) && (n.ty == BOOL || n.ty == I64) && revised_call(ir, id) {
        let arg = query_argument(ir, f, id);
        if arg < 0 {
            expr(c, id, work, out, true);
            return;
        }
        // Finish the argument before the call, then pass its receiver.
        let first = bs.len;
        out.append("S.chain(");
        query_body(ir, f, cell, bs, arg, work, out);
        let answer = open_answer(bs, owner, out);
        work.answered = arg;
        work.answer = answer;
        expr(Context { ir, bs, f, cell }, id, work, out, true);
        work.answered = -1;
        while bs.len > first { bs.pop(); out.push(')'); }
        return;
    }
    let sum = work.framed && n.kind == N_BINARY && n.ty == I64 && (n.integer == 21 || n.integer == 22);
    if (n.ty != BOOL && !sum) || n.coerced >= 0 || n.symbol >= 0 || n.left < 0 ||
       (n.kind != N_BINARY && n.kind != N_UNARY) ||
       (n.kind == N_BINARY && (n.right < 0 || n.third >= 0 || n.first >= 0 ||
        ir.nodes[n.left].ty != ir.nodes[n.right].ty || (ir.nodes[n.left].ty != BOOL && ir.nodes[n.left].ty != I64))) {
        reject(ir, n, "expected a Boolean receiver query");
    }
    let saved = bs.len;
    let short = n.kind == N_BINARY && (n.integer == 52 || n.integer == 53);
    let bind_left = !short || updating_query(ir, f, n.left);
    var left = -1;
    if bind_left {
        out.append("S.chain(");
        query_body(ir, f, cell, bs, n.left, work, out);
        left = open_answer(bs, owner, out);
    }
    if short {
        if ir.nodes[n.left].ty != BOOL { reject(ir, n, "expected Boolean operands"); }
        out.append("S.choose(");
        if bind_left { out.append(str("S.first(v", left, ")")); } else { expr(Context { ir, bs, f, cell }, n.left, work, out); }
        let current = latest(bs, owner.symbol);
        out.append(", ");
        if n.integer == 53 { out.append(str("S.apply(~S.pair, S.bit(True{}), v", current, "), ")); }
        query_body(ir, f, cell, bs, n.right, work, out);
        if n.integer == 52 { out.append(str(", S.apply(~S.pair, S.bit(False{}), v", current, ")")); }
        out.push(')');
    } else if n.kind == N_UNARY {
        if n.integer != 47 || ir.nodes[n.left].ty != BOOL { reject(ir, n, "expected Boolean negation"); }
        out.append(str("S.apply(~S.pair, S.invert(S.first(v", left, ")), v", latest(bs, owner.symbol), ")"));
    } else {
        if !sum && (n.integer < 37 || n.integer > 42) { reject(ir, n, "expected query comparison"); }
        if sum && ir.nodes[n.left].ty != I64 { reject(ir, n, "expected a signed sum"); }
        var right = -1;
        if updating_query(ir, f, n.right) {
            out.append("S.chain(");
            query_body(ir, f, cell, bs, n.right, work, out);
            right = open_answer(bs, owner, out);
        }
        if sum {
            work.arithmetic = true;
            out.append(str("S.apply(~S.pair, S.calculate(", if n.integer == 21 { "S.Plus{}" } else { "S.Minus{}" },
                           ", False{}, S.Exact{}, S.first(v", left, "), "));
        } else { out.append(str("S.apply(~S.pair, S.binary(", binary_op(ir, n), ", S.Exact{}, S.first(v", left, "), ")); }
        if right >= 0 { out.append(str("S.first(v", right, ")")); }
        else { expr(Context { ir, bs, f, cell }, n.right, work, out); }
        out.append(str("), v", latest(bs, owner.symbol), ")"));
    }
    while bs.len > saved { bs.pop(); out.push(')'); }
}

// The callee publishes into the caller's receiver. No other argument
// may borrow the same record, or a read could observe a partial update.
fn check_answer_call(c: Context, n: Node, f: Node) {
    let ir = c.ir;
    let owner = answer_slot(ir, c.function);
    let output = answer_slot(ir, f);
    if owner < 0 { reject(ir, n, "expected a caller that returns the same record"); }
    var param = c.function.first;
    for i in owner { param = ir.nodes[param].next; }
    var arg = n.first;
    var position = 0;
    while arg >= 0 {
        if projected(ir, ir.nodes[arg].ty) &&
           (ir.nodes[arg].symbol == ir.nodes[param].symbol) != (position == output) {
            reject(ir, n, "publication must reborrow only the returned record");
        }
        arg = ir.nodes[arg].next;
        position++;
    }
    if position <= output { reject(ir, n, "missing reborrowed argument"); }
}

fn answer_call(ir: IR, id: i64) -> bool {
    if id < 0 || ir.nodes[id].kind != N_CALL || ir.nodes[id].symbol < 0 { return false; }
    let at = ir.symbols[ir.nodes[id].symbol].declaration;
    return at >= 0 && answer_slot(ir, ir.nodes[at]) >= 0;
}

struct Resume { id: i64, next: i64 }

fn returns_last(ir: IR, first: i64) -> bool {
    var id = first;
    while id >= 0 && ir.nodes[id].next >= 0 { id = ir.nodes[id].next; }
    return id >= 0 && ir.nodes[id].kind == N_RETURN;
}

// Return (answer, receiver) on every path. A guard that falls off its
// block continues after the guard, with the receiver version it reached.
// Emit that continuation in each arm, so no path can skip a statement.
recursive fn emit_answer(ir: IR, f: Node, owner: Node, bs: Binding[>..]&, id: i64, rest: Resume[>..]&,
                         at: i64, fuel: i64, work: Work&, out: u8[>..]&) {
    if fuel <= 0 { reject(ir, f, "cyclic statements in a Boolean query"); }
    if id < 0 {
        if at < 0 { reject(ir, f, "missing return"); }
        emit_answer(ir, f, owner, bs, rest[at].id, rest, rest[at].next, fuel - 1, work, out);
        return;
    }
    let n = ir.nodes[id];
    let c = Context { ir, bs, f, -1 };
    let saved = bs.len;
    if n.kind == N_RETURN {
        if n.next >= 0 || n.symbol != f.symbol || n.first < 0 || ir.nodes[n.first].next >= 0 ||
           ir.nodes[n.first].ty != ir.nodes[f.left].ty { reject(ir, n, "expected one final result"); }
        if answer_call(ir, n.first) { expr(c, n.first, work, out, true); return; }
        out.append("S.apply(~S.pair, ");
        expr(c, n.first, work, out);
        out.append(str(", v", latest(bs, owner.symbol), ")"));
        return;
    }
    if n.ty != 0 && n.kind != N_VARIABLE || n.coerced >= 0 { reject(ir, n, "expected a plain statement"); }
    if n.kind == N_VARIABLE {
        if n.symbol < 0 || n.right < 0 || (n.flags & (F_VAR | F_MULTI)) != 0 ||
           n.ty != ir.nodes[n.right].ty || n.ty < BOOL || n.ty > U64 {
            reject(ir, n, "expected an immutable scalar without conversion");
        }
        out.append("S.bind(");
        expr(c, n.right, work, out);
        out.append(str(", +v", bs.len, " => "));
        bs.push(Binding { n.symbol, n.ty });
        emit_answer(ir, f, owner, bs, n.next, rest, at, fuel - 1, work, out);
        out.push(')');
    } else if n.kind == N_CALL || n.kind == N_ASSIGN && n.left >= 0 && ir.nodes[n.left].kind == N_MEMBER &&
              ir.nodes[ir.nodes[n.left].left].kind != N_INDEX &&
              (n.integer != 36 || ir.nodes[n.left].ty == I32 && n.right >= 0 && ir.nodes[n.right].ty == I64) {
        out.append("S.bind(");
        edit_action(Context { ir, bs, f, latest(bs, owner.symbol) }, id, work, out);
        out.append(str(", +v", bs.len, " =>\n    "));
        bs.push(Binding { owner.symbol, owner.ty });
        emit_answer(ir, f, owner, bs, n.next, rest, at, fuel - 1, work, out);
        out.push(')');
    } else if n.kind == N_ASSIGN {
        if n.left < 0 || n.right < 0 || n.integer != 36 || ir.nodes[n.left].kind != N_MEMBER ||
           n.symbol >= 0 { reject(ir, n, "expected a plain field assignment"); }
        let field = ir.nodes[n.left].ty;
        let widen = field == I64 && ir.nodes[n.right].ty == I32;
        if !widen && ir.nodes[n.right].ty != field { reject(ir, n, "expected a field assignment without conversion"); }
        let slot, key = member(c, ir.nodes[n.left], work);
        if slot != latest(bs, owner.symbol) { reject(ir, n, "write outside the returned record"); }
        out.append("S.bind(S.update(");
        if widen { out.append("S.widen32("); }
        expr(c, n.right, work, out);
        if widen { out.push(')'); }
        out.append(str(", v", slot, ", ", key, "n), +v", bs.len, " =>\n    "));
        bs.push(Binding { owner.symbol, owner.ty });
        emit_answer(ir, f, owner, bs, n.next, rest, at, fuel - 1, work, out);
        out.push(')');
    } else if n.kind == N_IF {
        if n.left < 0 || ir.nodes[n.left].ty != BOOL || n.third >= 0 || n.right < 0 ||
           ir.nodes[n.right].kind != N_BLOCK { reject(ir, n, "expected a guard without an alternative"); }
        out.append("S.choose(");
        expr(c, n.left, work, out);
        out.append(",\n    ");
        rest.push(Resume { n.next, at });
        emit_answer(ir, f, owner, bs, ir.nodes[n.right].first, rest, rest.len - 1, fuel - 1, work, out);
        while bs.len > saved { bs.pop(); }
        out.append(",\n    ");
        let tail = out.len;
        emit_answer(ir, f, owner, bs, n.next, rest, at, fuel - 1, work, out);
        // Only a guard that can fall off its block repeats the tail.
        if out.len - tail > 16384 && !returns_last(ir, ir.nodes[n.right].first) {
            reject(ir, n, "too many paths in a Boolean query");
        }
        out.push(')');
    } else { reject(ir, n, "unsupported statement in a Boolean query"); }
    while bs.len > saved { bs.pop(); }
}

fn setter_arm(ir: IR, id: i64) -> bool {
    if id < 0 || ir.nodes[id].kind != N_BLOCK || ir.nodes[id].first < 0 { return false; }
    let item = ir.nodes[ir.nodes[id].first];
    return item.kind == N_CALL && item.next < 0;
}

fn emit_setter(c: Context, id: i64, work: Work&, out: u8[>..]&) {
    let n = c.ir.nodes[id];
    if !same_receiver(c, n) || n.ty != 0 || !effect_call(c.ir, id) {
        reject(c.ir, n, "expected a setter on the same receiver");
    }
    expr(c, id, work, out, true);
}

// The only result is a plain record of numbers and Booleans.
fn built_record(ir: IR, f: Node, ty: i64) -> bool {
    return f.left >= 0 && ir.nodes[f.left].next < 0 && ir.nodes[f.left].ty == ty && number_record(ir, ty, false);
}

// A local copy can keep a u16 column, such as Token.source.
recursive fn number_record(ir: IR, ty: i64, local: bool) -> bool {
    if !value_record(ir, ty) || cursor_value(ir, ty) { return false; }
    var field = ir.types[ty].first;
    while field >= 0 {
        let kind = ir.nodes[field].ty;
        if !scalar_element(kind) && kind != BOOL && kind != U8 && !(local && kind == U16) {
            // A final record of plain fields can be stored in a row as a unit.
            return local && ir.nodes[field].next < 0 && number_record(ir, kind, false);
        }
        field = ir.nodes[field].next;
    }
    return ir.types[ty].first >= 0;
}

// A statement procedure can keep such a record in a local.
fn kept_record(ir: IR, ty: i64) -> bool { return ir.steps && number_record(ir, ty, true); }

// Whether a local holds a record of its own: a new one or a changeable copy.
fn keeps_record(ir: IR, n: Node) -> bool {
    if !ir.steps || n.kind != N_VARIABLE || n.right < 0 || (n.flags & F_MULTI) != 0 || !value_record(ir, n.ty) { return false; }
    let kind = ir.nodes[n.right].kind;
    return kind == N_PRODUCT || (n.flags & F_VAR) != 0 && (kind == N_NAME || kind == N_INDEX);
}

// Copy a checked row to a record, decoding every Boolean field.
fn row_fields(ir: IR, ty: i64, row: i64, out: u8[>..]&) {
    var field = ir.types[ty].first;
    var count = 0;
    while field >= 0 {
        out.append(str("S.put(", count, "n, "));
        if ir.nodes[field].ty == BOOL { out.append(str("S.binary(S.Ne{}, S.Exact{}, S.member(v", row, ", ", count, "n), S.word(0n))")); }
        else { out.append(str("S.member(v", row, ", ", count, "n)")); }
        out.append(", ");
        field = ir.nodes[field].next;
        count++;
    }
    out.append("S.blank()");
    for i in count { out.push(')'); }
}

// Bind such a local. The caller closes what is returned.
fn keep_record(ir: IR, f: Node, bindings: Binding[>..]&, n: Node, work: Work&, out: u8[>..]&) -> i64 {
    let value = ir.nodes[n.right];
    if value.ty != n.ty || value.coerced >= 0 || !kept_record(ir, n.ty) { reject(ir, n, "conversion of a local record"); }
    if value.kind != N_PRODUCT || (n.flags & F_VAR) != 0 {
        var field = ir.types[n.ty].first;
        while field >= 0 {
            if value_record(ir, ir.nodes[field].ty) { reject(ir, n, "expected a fixed record literal"); }
            field = ir.nodes[field].next;
        }
    }
    let c = Context { ir, bindings, f, -1 };
    var close = 1;
    out.append("S.chain(");
    if value.kind == N_INDEX {
        // The columns of the row become the fields of the record.
        check_row(ir, value);
        expr(c, n.right, work, out);
        let row = bindings.len;
        out.append(str(", +v", row, " => S.chain("));
        bindings.push(Binding { -1, -1 });
        close++;
        row_fields(ir, n.ty, row, out);
    } else { expr(c, n.right, work, out); }
    out.append(str(", +v", bindings.len, " => "));
    bindings.push(Binding { n.symbol, n.ty });
    return close;
}

// Whether an assignment changes a field of such a local.
fn sets_field(ir: IR, n: Node) -> bool {
    if !ir.steps || n.kind != N_ASSIGN || n.left < 0 || ir.nodes[n.left].kind != N_MEMBER || ir.nodes[n.left].left < 0 { return false; }
    let name = ir.nodes[ir.nodes[n.left].left];
    return name.kind == N_NAME && value_record(ir, name.ty);
}

// A negated literal in the i32 range keeps its i64 type.
fn field_value(c: Context, id: i64, ty: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let value = ir.nodes[id];
    if ty == I32 && value.ty == I64 { emit_low(ir, value, out); return; }
    if value.ty != ty { reject(ir, value, "conversion in a field of a returned record"); }
    expr(c, id, work, out);
}

// A copy of a complete record, from a local or a parameter. It reads every field.
fn whole_record(c: Context, n: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    if n.coerced >= 0 || (n.kind == N_UNARY && n.left < 0) { reject(ir, n, "expected a complete record"); }
    let name = if n.kind == N_NAME { n } else { ir.nodes[n.left] };
    if n.kind == N_UNARY && (!projected(ir, name.ty) || ir.types[name.ty].element != n.ty) {
        reject(ir, n, "expected a record of the returned type");
    }
    let slot = record_local(c, name);
    var field = ir.types[n.ty].first;
    while field >= 0 && name.symbol >= 0 && ir.nodes[ir.symbols[name.symbol].declaration].kind == N_PARAM {
        work.fields.push(field);
        field = ir.nodes[field].next;
    }
    work.memory = true;
    out.append(str("v", slot));
}

fn draft_binding(ir: IR, f: Node, n: Node) -> bool {
    n.kind == N_VARIABLE && (n.flags & (F_VAR | F_MULTI)) == F_VAR && built_record(ir, f, n.ty)
}

// The body changes a local record and returns it.
fn drafts(ir: IR, f: Node, id: i64) -> bool {
    var item = id;
    while item >= 0 {
        if draft_binding(ir, f, ir.nodes[item]) { return true; }
        item = ir.nodes[item].next;
    }
    return false;
}

// Early returns, then one local record. Each statement behind it makes
// the next version of that record.
fn draft_body(ir: IR, f: Node, bs: Binding[>..]&, first: i64, work: Work&, out: u8[>..]&) {
    var cell: i64 = -1;
    var id = first;
    var close = 0;
    while id >= 0 && ir.nodes[id].kind != N_RETURN {
        let n = ir.nodes[id];
        let body = if n.kind == N_IF && n.right >= 0 { ir.nodes[n.right] } else { n };
        if cell < 0 && n.kind == N_IF {
            if n.ty != 0 || n.coerced >= 0 || n.third >= 0 || n.left < 0 || ir.nodes[n.left].ty != BOOL ||
               body.kind != N_BLOCK || body.first < 0 { reject(ir, n, "expected an early return"); }
            out.append("S.choose(");
            expr(Context { ir, bs, f, -1 }, n.left, work, out);
            out.append(", ");
            emit_result(Context { ir, bs, f, -1 }, body.first, work, out);
            out.append(", ");
        } else if draft_binding(ir, f, n) {
            if cell >= 0 || n.right < 0 || ir.nodes[n.right].ty != n.ty { reject(ir, n, "expected one local record"); }
            out.append("S.bind(");
            expr(Context { ir, bs, f, -1 }, n.right, work, out);
            out.append(str(", +v", bs.len, " => "));
            cell = bs.len;
            bs.push(Binding { n.symbol, n.ty });
        } else { cell = draft_step(ir, f, cell, bs, id, true, work, out); }
        close++;
        id = n.next;
    }
    if id < 0 || cell < 0 { reject(ir, f, "missing return of the local record"); }
    let ret = ir.nodes[id];
    let last = if ret.first >= 0 { ir.nodes[ret.first] } else { ret };
    if last.kind != N_NAME || last.symbol != bs[cell].symbol { reject(ir, ret, "expected the local record as the result"); }
    emit_result(Context { ir, bs, f, -1 }, id, work, out);
    for i in close { out.push(')'); }
}

// Bind a scalar or the next version of the record. The caller closes it.
recursive fn draft_step(ir: IR, f: Node, cell: i64, bs: Binding[>..]&, id: i64, shared: bool, work: Work&, out: u8[>..]&) -> i64 {
    let n = ir.nodes[id];
    if n.kind == N_VARIABLE {
        if n.symbol < 0 || n.right < 0 || n.ty != ir.nodes[n.right].ty || (n.flags & (F_VAR | F_MULTI)) != 0 ||
           n.ty < BOOL || n.ty > U64 { reject(ir, n, "expected an immutable scalar beside a local record"); }
        out.append("S.bind(");
        expr(Context { ir, bs, f, -1 }, n.right, work, out);
        out.append(str(", +v", bs.len, " => "));
        bs.push(Binding { n.symbol, n.ty });
        return cell;
    }
    if cell < 0 { reject(ir, n, "expected a local record"); }
    // A branch decides between its versions first. Only the next version
    // behind the whole statement is shared.
    out.append(if shared { "S.chain(" } else { "S.bind(" });
    draft_change(ir, f, cell, bs, id, work, out);
    out.append(str(", +v", bs.len, " => "));
    let next = bs[cell];
    bs.push(next);
    return bs.len - 1;
}

recursive fn draft_change(ir: IR, f: Node, cell: i64, bs: Binding[>..]&, id: i64, work: Work&, out: u8[>..]&) {
    let n = ir.nodes[id];
    if n.ty != 0 || n.coerced >= 0 { reject(ir, n, "expected a change of a local record"); }
    if n.kind == N_BLOCK && n.first >= 0 {
        // The statements of one block, which ends with the latest version.
        let saved = bs.len;
        var latest_cell = cell;
        var item = n.first;
        var close = 0;
        while item >= 0 {
            latest_cell = draft_step(ir, f, latest_cell, bs, item, false, work, out);
            close++;
            item = ir.nodes[item].next;
        }
        out.append(str("v", latest_cell));
        for i in close { out.push(')'); }
        while bs.len > saved { bs.pop(); }
        return;
    }
    if n.kind == N_IF && n.left >= 0 && ir.nodes[n.left].ty == BOOL && n.right >= 0 {
        out.append("S.choose(");
        expr(Context { ir, bs, f, -1 }, n.left, work, out);
        out.append(", ");
        draft_change(ir, f, cell, bs, n.right, work, out);
        out.append(", ");
        if n.third < 0 { out.append(str("v", cell)); } else { draft_change(ir, f, cell, bs, n.third, work, out); }
        out.push(')');
        return;
    }
    if n.kind != N_ASSIGN || n.left < 0 || n.right < 0 || n.symbol >= 0 || ir.nodes[n.left].kind != N_MEMBER {
        reject(ir, n, "expected a change of a local record");
    }
    let target = ir.nodes[n.left];
    let slot, key = member(Context { ir, bs, f, -1 }, target, work);
    if slot != cell { reject(ir, target, "expected a field of the local record"); }
    out.append("S.update(");
    if n.integer != 36 {
        if n.integer == 26 && target.ty == I32 { out.append("S.calculate_at(31n, S.Plus{}, False{}, S.Exact{}, "); }
        else if n.integer == 26 && target.ty == I64 { out.append("S.calculate(S.Plus{}, False{}, S.Exact{}, "); }
        else if n.integer == 32 && (target.ty == U8 || target.ty == U32 || target.ty == U64) {
            out.append(str("S.binary(S.BitOr{", integer_width(target.ty), "n}, S.Exact{}, "));
        } else { reject(ir, n, "unsupported change of a field"); }
        if n.integer == 26 { work.arithmetic = true; }
        out.append(str("S.member(v", slot, ", ", key, "n), "));
    }
    field_value(Context { ir, bs, f, -1 }, n.right, target.ty, work, out);
    if n.integer != 36 { out.push(')'); }
    out.append(str(", v", slot, ", ", key, "n)"));
}

// Every field has one initializer, in declaration order.
fn record_literal(c: Context, n: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    var part = n.first;
    var field = ir.types[n.ty].first;
    var count = 0;
    while part >= 0 && field >= 0 {
        let p = ir.nodes[part];
        let f = ir.nodes[field];
        if p.kind != N_BINDING || p.symbol != field || p.ty != f.ty || p.right < 0 { reject(ir, n, "expected every field in declaration order"); }
        out.append(str("S.put(", count, "n, "));
        field_value(c, p.right, f.ty, work, out);
        out.append(", ");
        part = p.next;
        field = f.next;
        count++;
    }
    if part >= 0 || field >= 0 { reject(ir, n, "expected every field in declaration order"); }
    out.append("S.blank()");
    for i in count { out.push(')'); }
}

fn emit_result(c: Context, id: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    if id < 0 { reject(ir, c.function, "missing return"); }
    if ir.nodes[id].kind == N_ASSIGN && c.function.first >= 0 &&
       projected(ir, ir.nodes[c.function.first].ty) {
        reject(ir, ir.nodes[id], "write to a read-only record projection");
    }
    let ret = ir.nodes[id];
    let expected = ir.nodes[c.function.left];
    if ret.kind != N_RETURN || ret.symbol != c.function.symbol || ret.next >= 0 || ret.first < 0 ||
        (ir.nodes[ret.first].ty != expected.ty &&
         !(expected.ty == I32 && expected.next < 0 && ir.nodes[ret.first].ty == I64 &&
           ir.nodes[ret.first].kind == N_UNARY) &&
         !(expected.next < 0 && byte_slice(ir.types[expected.ty]) &&
           (ir.nodes[ret.first].kind == N_STRING ||
            (expected.ty == BYTES && byte_slice(ir.types[ir.nodes[ret.first].ty])))) &&
         !(expected.ty == I64 && expected.next < 0 && (ir.nodes[ret.first].ty == U8 ||
           ((ir.nodes[ret.first].ty == I16 || ir.nodes[ret.first].ty == I32) && c.cell < 0)))) {
        reject(ir, ret, "expected a final return without conversion");
    }
    if ir.types[expected.ty].kind == 7 {
        // The result is the value of a row, since nothing here changes a table.
        let value = ir.nodes[ret.first];
        if work.ordinal == 0 || !const_row(ir, expected.ty) || expected.next >= 0 || c.cell >= 0 ||
           (value.kind != N_CALL && row_value(ir, value) < 0) {
            reject(ir, ret, "expected a query that returns one row of a table");
        }
    }
    let second = ir.nodes[ret.first].next;
    if (expected.next >= 0) != (second >= 0) { reject(ir, ret, "result count differs"); }
    if work.general && ir.nodes[ret.first].kind == N_INDEX && built_record(ir, c.function, expected.ty) {
        out.append("S.bind(");
        expr(c, ret.first, work, out);
        out.append(str(", +v", c.bindings.len, " => "));
        row_fields(ir, expected.ty, c.bindings.len, out);
        out.push(')');
        return;
    }
    if expected.ty == BYTES { work.memory = true; }
    if work.revising && returns_receiver(ir, c.function, ret.first) &&
       (ir.nodes[ret.first].kind != N_CALL || query_argument(ir, c.function, ret.first) >= 0) {
        if second >= 0 || ir.nodes[ret.first].ty != expected.ty { reject(ir, ret, "expected query result"); }
        emit_query(c, ret.first, work, out);
        return;
    }
    let tail = work.revising && revised_return(c, id);
    let effect = effect_call(ir, if second < 0 { ret.first } else { second }) ||
                 (second < 0 && append_field(ir, ret.first) >= 0) ||
                 tail;
    // Both exits of a terminal walk go through this path. A tail call
    // already returns the pair. Every other exit keeps the live receiver.
    if work.revising && !tail { out.append("S.apply(~S.pair, "); }
    if c.cell >= 0 && !effect { out.append("S.apply(~S.pair, "); }
    if second >= 0 {
        if ir.nodes[second].ty != ir.nodes[expected.next].ty || ir.nodes[second].next >= 0 {
            reject(ir, ret, "expected two matching results");
        }
        if ir.nodes[second].ty == BYTES { work.memory = true; }
        out.append(if effect { "S.finish(" } else { "S.apply(~S.pair, " });
    }
    let narrow = ir.nodes[ret.first].ty;
    let widen = (narrow == I16 || narrow == I32) && expected.ty == I64;
    if widen { out.append("S.widen32("); }
    if widen && narrow == I16 { out.append("S.widen16("); }
    if expected.ty == I32 && narrow == I64 { emit_low(ir, ir.nodes[ret.first], out); }
    else { expr(c, ret.first, work, out, effect && second < 0); }
    if widen && narrow == I16 { out.push(')'); }
    if widen { out.push(')'); }
    if second >= 0 {
        out.append(", "); expr(c, second, work, out, effect); out.push(')');
    }
    if c.cell >= 0 && !effect { out.append(str(", v", c.cell, ")")); }
    if work.revising && !tail {
        out.append(str(", v", latest(c.bindings, ir.nodes[c.function.first].symbol), ")"));
    }
}

fn counter(n: Node, symbol: i64, ty: i64 = I64) -> bool {
    n.kind == N_NAME && n.symbol == symbol && n.ty == ty && n.coerced < 0
}

// Only the counter can change. Both input slices are local names,
// so the limit and the view remain constant throughout the scan.
fn emit_scan(c: Context, decl: Node, scan: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    if decl.ty != I64 || decl.symbol < 0 || (decl.flags & (F_VAR | F_MULTI)) != F_VAR ||
        decl.right < 0 || scan.kind != N_WHILE || scan.left < 0 || scan.right < 0 || scan.third >= 0 {
        reject(ir, decl, "expected a bounded byte scan");
    }
    let start = ir.nodes[decl.right];
    let cond = ir.nodes[scan.left];
    let body = ir.nodes[scan.right];
    if start.kind != N_INTEGER || start.ty != I64 || start.integer != 0 ||
        cond.kind != N_BINARY || cond.integer != 52 || cond.ty != BOOL || body.kind != N_BLOCK || body.first < 0 {
        reject(ir, scan, "expected a zero-based scan with a short-circuit test");
    }
    let step = ir.nodes[body.first];
    let bound = ir.nodes[cond.left];
    let test = ir.nodes[cond.right];
    if step.kind != N_ASSIGN || step.integer != 34 || step.right >= 0 || step.next >= 0 ||
        !counter(ir.nodes[step.left], decl.symbol) ||
        bound.kind != N_BINARY || bound.integer != 39 || bound.aux != I64 ||
        !counter(ir.nodes[bound.left], decl.symbol) || test.kind != N_BINARY || test.ty != BOOL {
        reject(ir, scan, "expected i < view.len and a single i++");
    }
    let length = ir.nodes[bound.right];
    let read = ir.nodes[test.left];
    let byte = ir.nodes[test.right];
    if length.kind != N_CALL || length.symbol < 0 || (ir.symbols[length.symbol].flags & S_BUILTIN) == 0 ||
        length.first < 0 || ir.nodes[length.first].kind != N_NAME || read.kind != N_INDEX || read.ty != U8 ||
        ir.nodes[read.left].kind != N_NAME || ir.nodes[read.left].ty != BYTES ||
        !counter(ir.nodes[read.right], decl.symbol) ||
        byte.kind != N_INTEGER || byte.ty != U8 || byte.integer < 0 || byte.integer > 255 {
        reject(ir, scan, "expected a byte comparison at the counter");
    }
    work.memory = true;
    out.append(str("S.bind(S.scan(", binary_op(ir, test), ", ", byte.integer, "n, "));
    expr(c, bound.right, work, out);
    out.append(", ");
    expr(c, read.left, work, out);
    out.append(str("), +v", c.bindings.len, " => "));
}

// An integer or byte table has no columns. Its element is the entire row.
fn element_assignment(ir: IR, n: Node) -> bool {
    return n.kind == N_ASSIGN && n.left >= 0 && ir.nodes[n.left].kind == N_INDEX &&
           (ir.nodes[n.left].ty == U8 || ir.nodes[n.left].ty == BOOL || scalar_element(ir.nodes[n.left].ty));
}

fn column_assignment(ir: IR, n: Node) -> bool {
    if n.kind != N_ASSIGN || n.left < 0 { return false; }
    if element_assignment(ir, n) { return true; }
    let target = ir.nodes[n.left];
    return target.kind == N_MEMBER && target.left >= 0 && ir.nodes[target.left].kind == N_INDEX;
}

// Rows hold integers. A Boolean is stored as the byte 1 or 0.
fn stored_value(c: Context, id: i64, work: Work&, out: u8[>..]&) {
    if c.ir.nodes[id].ty != BOOL { expr(c, id, work, out); return; }
    out.append("S.choose(");
    expr(c, id, work, out);
    out.append(", S.word(1n), S.word(0n))");
}

// An element of an embedded integer table. Compound assignments read
// the current element at the same index before replacing it.
fn edit_cell(c: Context, n: Node, work: Work&, out: u8[>..]&, receiver: i64 = -1) {
    let ir = c.ir;
    let row = ir.nodes[n.left];
    let base = ir.nodes[row.left];
    let compound = (n.integer == 32 || n.integer == 31) && (row.ty == I64 || row.ty == U64);
    if n.symbol >= 0 || n.right < 0 || ir.nodes[n.right].ty != row.ty || (n.integer != 36 && !compound) ||
       row.coerced >= 0 || row.third >= 0 || base.kind != N_MEMBER || row_type(ir, base.ty) != row.ty ||
       (ir.nodes[row.right].ty != I64 && ir.nodes[row.right].ty != I32) {
        reject(ir, n, "expected an existing scalar element assignment");
    }
    let slot, key = table_member(c, base, work);
    let owner = if receiver >= 0 { receiver } else { c.cell };
    if slot != owner || ir.types[base.ty].flags != 0 { reject(ir, base, "write outside exclusive table"); }
    out.append(str("S.update(S.apply(~S.revise, S.member(v", slot, ", ", key, "n), S.apply(~S.pair, "));
    if ir.nodes[row.right].ty == I32 { out.append("S.widen32("); }
    expr(c, row.right, work, out);
    if ir.nodes[row.right].ty == I32 { out.push(')'); }
    out.append(", S.apply(~S.pair, S.word(0n), ");
    if compound {
        let value = ir.nodes[n.right];
        let clear = n.integer == 31 && value.kind == N_UNARY && value.integer == 48 && value.left >= 0;
        out.append(if n.integer == 32 { "S.binary(S.BitOr{64n}, S.Exact{}, " }
                   else if clear { "S.binary(S.AndNot64{}, S.Exact{}, " }
                   else { "S.binary(S.BitAnd{64n}, S.Exact{}, " });
        expr(c, n.left, work, out);
        out.append(", ");
        expr(c, if clear { value.left } else { n.right }, work, out);
        out.push(')');
    } else { stored_value(c, n.right, work, out); }
    out.append(str("))), v", slot, ", ", key, "n)"));
}

// The assignment of a constructed row to a table element.
fn row_store(ir: IR, n: Node) -> bool {
    return n.kind == N_ASSIGN && n.left >= 0 && n.right >= 0 && ir.nodes[n.left].kind == N_INDEX &&
           (ir.nodes[n.right].kind == N_PRODUCT || ir.nodes[n.right].kind == N_INDEX ||
            ir.steps && ir.nodes[n.right].kind == N_NAME) && ir.nodes[n.left].ty >= 0 && ir.types[ir.nodes[n.left].ty].kind == 8;
}

// An array stored inline in the record has its own update path.
fn embedded_element(ir: IR, n: Node) -> bool {
    if !element_assignment(ir, n) { return false; }
    let base = ir.nodes[n.left].left;
    return base >= 0 && ir.nodes[base].kind == N_MEMBER && ir.types[ir.nodes[base].ty].kind == 5;
}

fn clear_builtin(ir: IR, n: Node) -> bool {
    if n.kind != N_CALL || n.symbol < 0 { return false; }
    let s = ir.symbols[n.symbol];
    return s.flags == (S_FUNCTION | S_BUILTIN) && s.declaration < 0 &&
           s.name >= 0 && ir.tokens[s.name].clear_name;
}

// Whether an array call names an array that is a field of this parameter.
fn changes_field(ir: IR, n: Node, receiver: i64) -> bool {
    var base = n.first;
    if base < 0 || ir.nodes[base].kind != N_MEMBER { return false; }
    while base >= 0 {
        let b = ir.nodes[base];
        if b.kind == N_NAME { return b.symbol == receiver; }
        if b.kind != N_MEMBER && !(b.kind == N_UNARY && b.integer == 23) { return false; }
        base = b.left;
    }
    return false;
}

fn resize_builtin(ir: IR, n: Node) -> bool {
    if n.kind != N_CALL || n.symbol < 0 { return false; }
    let s = ir.symbols[n.symbol];
    return s.flags == (S_FUNCTION | S_BUILTIN) && s.declaration < 0 &&
           s.name >= 0 && ir.tokens[s.name].resize_name;
}

fn exclusive_array(ir: IR, ty: i64) -> bool {
    return ty >= 0 && ir.types[ty].kind == 7 && ir.types[ty].flags == 0 && row_type(ir, ty) == I32;
}

// A pair of exclusive array headers followed by scalar arguments. Both
// updates use slot zero, after packing the headers as fields 1 and 2.
fn array_pair(ir: IR, f: Node) -> bool {
    if f.left >= 0 || f.first < 0 || ir.steps { return false; }
    var id = f.first;
    for _ in 2 {
        if id < 0 || !exclusive_array(ir, ir.nodes[id].ty) || ir.nodes[id].right >= 0 { return false; }
        id = ir.nodes[id].next;
    }
    while id >= 0 {
        let p = ir.nodes[id];
        if p.right >= 0 || p.ty < BOOL || p.ty > U64 { return false; }
        id = p.next;
    }
    return true;
}

// A void helper whose leading parameters are exclusive i32 arrays. Its
// body is part of the caller, so no array reference reaches the model.
fn array_call(ir: IR, n: Node) -> bool {
    if n.kind != N_CALL || n.symbol < 0 || ir.symbols[n.symbol].declaration < 0 { return false; }
    let f = ir.nodes[ir.symbols[n.symbol].declaration];
    return f.kind == N_FUNCTION && f.first >= 0 && exclusive_array(ir, ir.nodes[f.first].ty);
}

// Any table update needs a checked successor for the following action.
fn table_update(ir: IR, id: i64) -> bool {
    let n = ir.nodes[id];
    return column_assignment(ir, n) || row_store(ir, n) || resize_builtin(ir, n) || refreshes(ir, id);
}

// An i32 array stored inline in the borrowed record. Its header and
// elements have no other live reference during the update.
fn owned_array(c: Context, header: Node, work: Work&, grow: bool = false) -> i64, i64 {
    let ir = c.ir;
    let base = if header.kind == N_UNARY && header.integer == 23 && header.left >= 0 { ir.nodes[header.left] } else { header };
    let view = base.kind == N_NAME && exclusive_array(ir, base.ty);
    if header.coerced >= 0 || (!view && (header.kind != N_MEMBER || row_type(ir, header.ty) != I32 ||
       ir.types[header.ty].kind != 5 || ir.types[header.ty].flags != 0)) {
        reject(ir, header, "expected an embedded i32 array");
    }
    let slot, key = table_member(c, header, work);
    if slot != c.cell { reject(ir, header, "write outside the exclusive record"); }
    if view {
        if key == 1 { work.pair_first = true; }
        if key == 2 { work.pair_second = true; }
        if grow { work.pair_growth = true; }
    }
    return slot, key;
}

// Remove every row of a table, or fill a cleared table with copies of one
// constructed row. Both leave the other fields of the record alone.
fn reset_table(c: Context, n: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    if work.origin < 0 || n.first < 0 || n.right >= 0 || n.third >= 0 { reject(ir, n, "expected a table reset"); }
    let header = ir.nodes[n.first];
    let element = row_type(ir, header.ty);
    if element < 0 || ir.types[element].kind != 8 || header.kind != N_MEMBER || header.coerced >= 0 ||
       ir.types[header.ty].flags != 0 { reject(ir, header, "expected a mutable table of records"); }
    let slot, key = member(c, header, work, true);
    if slot != c.cell { reject(ir, header, "write outside the exclusive record"); }
    if clear_builtin(ir, n) {
        if header.next >= 0 { reject(ir, n, "unexpected clear argument"); }
        out.append(str("S.update(S.clear(S.member(v", slot, ", ", key, "n)), v", slot, ", ", key, "n)"));
        return;
    }
    if header.next < 0 { reject(ir, n, "expected an array length"); }
    let target = ir.nodes[header.next];
    if target.next < 0 || target.ty != I64 || target.coerced >= 0 { reject(ir, target, "expected an i64 array length"); }
    work.row_push = true;
    out.append(str("S.update(S.apply(~S.resize, S.member(v", slot, ", ", key, "n), S.apply(~S.pair, "));
    expr(c, header.next, work, out);
    out.append(", ");
    push_item(c, target.next, element, work, out);
    out.append(str(")), v", slot, ", ", key, "n)"));
}

// The new elements are all minus one. Only a longer array is accepted.
fn resize_table(c: Context, n: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    if n.first < 0 || n.right >= 0 || n.third >= 0 { reject(ir, n, "expected an array resize"); }
    let header = ir.nodes[n.first];
    if header.next < 0 { reject(ir, n, "expected an array length"); }
    let target = ir.nodes[header.next];
    if target.next < 0 || target.ty != I64 || target.coerced >= 0 { reject(ir, target, "expected an i64 array length"); }
    let fill = ir.nodes[target.next];
    if fill.next >= 0 || fill.kind != N_UNARY || fill.integer != 22 || fill.ty != I64 || fill.coerced >= 0 ||
       fill.left < 0 || ir.nodes[fill.left].kind != N_INTEGER || ir.nodes[fill.left].integer != 1 ||
       ir.nodes[fill.left].ty != I64 || ir.nodes[fill.left].coerced >= 0 {
        reject(ir, fill, "expected a fill value of minus one");
    }
    let slot, key = owned_array(c, header, work, true);
    out.append(str("S.update(S.apply(~S.resize, S.member(v", slot, ", ", key, "n), S.apply(~S.pair, "));
    expr(c, header.next, work, out);
    out.append(str(", S.apply(~S.row_cell, S.boundary(False{}, 32n), S.Good{S.PendingRow{Nil{}}}))), v",
                   slot, ", ", key, "n)"));
}

// The checked program can leave a constant fill value as i64. Zero and minus
// one are the same number in every width. Gives 0 for zero, 1 for minus one
// and -1 for every other value.
fn constant_fill(ir: IR, id: i64, element: i64) -> i64 {
    let n = ir.nodes[id];
    if n.ty != I64 || n.coerced >= 0 || element == BOOL { return -1; }
    if n.kind == N_INTEGER { return if n.integer == 0 { 0 } else { -1 }; }
    if n.kind != N_UNARY || n.integer != 22 || n.left < 0 || (element != I32 && element != I64) { return -1; }
    let one = ir.nodes[n.left];
    return if one.kind == N_INTEGER && one.integer == 1 && one.ty == I64 && one.coerced < 0 { 1 } else { -1 };
}

// A constant row uses the same checked initializers as a pushed row.
// In particular, omitted fields have been expanded from the declaration.
fn fill_row(c: Context, id: i64, element: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let item = ir.nodes[id];
    if item.kind != N_PRODUCT { reject(ir, item, "expected a record initializer for resize"); }
    var at = item.first;
    while at >= 0 {
        let part = ir.nodes[at];
        if part.right < 0 { reject(ir, part, "missing a field of the fill row"); }
        let value = ir.nodes[part.right];
        if value.kind != N_INTEGER && value.kind != N_BOOL && value.kind != N_UNARY {
            reject(ir, value, "expected a constant record field for resize");
        }
        at = part.next;
    }
    push_item(c, id, element, work, out);
}

// Give an array of the record any new length. New elements hold the fill
// value. Without one the array can only become shorter.
fn fit_table(c: Context, n: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let array = if n.first >= 0 { ir.nodes[n.first] } else { n };
    if n.ty != 0 || n.coerced >= 0 || n.right >= 0 || n.third >= 0 || array.kind != N_MEMBER || array.next < 0 ||
       ir.types[array.ty].kind != 5 || ir.types[array.ty].flags != 0 {
        reject(ir, n, "expected an exclusive growing array");
    }
    let target = ir.nodes[array.next];
    if target.ty != I64 || target.coerced >= 0 { reject(ir, target, "expected an i64 array length"); }
    choose_record(ir, c.bindings, n.first, work);
    let slot, key = member(c, array, work, true);
    if slot != work.edited { reject(ir, n, "expected a table of the record"); }
    let element = row_type(ir, array.ty);
    if element == U8 { work.cleared_bytes.push(array.symbol); }
    work.row_push = true;
    out.append(str("S.update(S.apply(~S.fit, S.member(v", slot, ", ", key, "n), S.apply(~S.pair, "));
    expr(c, array.next, work, out);
    out.append(", ");
    if target.next >= 0 && value_record(ir, element) {
        fill_row(c, target.next, element, work, out);
    } else if target.next >= 0 {
        let fill = ir.nodes[target.next];
        let constant = constant_fill(ir, target.next, element);
        if fill.next >= 0 || (fill.ty != element && constant < 0) || fill.coerced >= 0 || emits_inside(ir, target.next, 32, true) ||
           (element != BOOL && element != I32 && element != I64 && element != U8 && element != U32 && element != U64) {
            reject(ir, fill, "expected a fill value");
        }
        out.append("R.cons(");
        if constant == 0 { out.append("S.word(0n)"); }
        else if constant == 1 { out.append(if element == I32 { "S.boundary(False{}, 32n)" } else { "S.boundary(False{}, 64n)" }); }
        else { stored_value(c, target.next, work, out); }
        out.append(", R.empty())");
    } else { out.append("R.empty()"); }
    out.append(str(")), v", slot, ", ", key, "n)"));
}

fn edit_element(c: Context, n: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let item = ir.nodes[n.left];
    if n.symbol >= 0 || n.integer != 36 || n.right < 0 || ir.nodes[n.right].ty != I32 || item.ty != I32 ||
       item.coerced >= 0 || item.integer != 0 || item.symbol >= 0 || item.third >= 0 || item.left < 0 ||
       item.right < 0 || (ir.nodes[item.right].ty != I64 && ir.nodes[item.right].ty != I32) {
        reject(ir, n, "expected an i32 element assignment");
    }
    let slot, key = owned_array(c, ir.nodes[item.left], work);
    out.append(str("S.update(S.apply(~S.revise, S.member(v", slot, ", ", key, "n), S.apply(~S.pair, "));
    if ir.nodes[item.right].ty == I32 { out.append("S.widen32("); }
    expr(c, item.right, work, out);
    if ir.nodes[item.right].ty == I32 { out.push(')'); }
    out.append(", S.apply(~S.pair, S.word(0n), ");
    expr(c, n.right, work, out);
    out.append(str("))), v", slot, ", ", key, "n)"));
}

// The checked sum or difference that += or -= stores in a signed field.
fn open_step(sum: bool, ty: i64, work: Work&, out: u8[>..]&) {
    let op = if sum { "S.Plus{}" } else { "S.Minus{}" };
    if ty == I32 { out.append(str("S.calculate_at(31n, ", op, ", False{}, S.Exact{}, ")); }
    else {
        work.arithmetic = true;
        out.append(str("S.calculate(", op, ", False{}, S.Exact{}, "));
    }
}

// One row of a table replaces another row of the same table. Every column
// comes from the table as it was before the store.
fn copy_row(c: Context, n: Node, work: Work&, out: u8[>..]&, receiver: i64) {
    let ir = c.ir;
    let row = ir.nodes[n.left];
    let item = ir.nodes[n.right];
    check_row(ir, row);
    check_row(ir, item);
    let base = ir.nodes[row.left];
    let slot, key = table_member(c, base, work);
    let from, other = table_member(c, ir.nodes[item.left], work);
    let header = if base.kind == N_UNARY { ir.nodes[base.left] } else { base };
    let owner = if receiver >= 0 { receiver } else { c.cell };
    // Other functions copy rows only in loops of their own. They keep the record in this slot.
    if !ir.steps && work.written < 0 || slot != owner || from != slot || other != key || item.ty != row.ty || n.integer != 36 || n.symbol >= 0 ||
       ir.types[header.ty].flags != 0 {
        reject(ir, n, "expected a row of the same exclusive table");
    }
    out.append("S.update(");
    var count = 0;
    var at = ir.types[row.ty].first;
    while at >= 0 { out.append("S.apply(~S.revise, "); count++; at = ir.nodes[at].next; }
    out.append(str("S.member(v", slot, ", ", key, "n)"));
    for i in count {
        out.append(", S.apply(~S.pair, ");
        row_index(c, row, work, out);
        out.append(str(", S.apply(~S.pair, S.word(", i, "n), S.apply(~S.column, S.member(v", slot, ", ", key, "n), S.apply(~S.pair, "));
        row_index(c, item, work, out);
        out.append(str(", S.word(", i, "n))))))"));
    }
    out.append(str(", v", slot, ", ", key, "n)"));
}

// The index of a row as an i64.
fn row_index(c: Context, row: Node, work: Work&, out: u8[>..]&) {
    let narrow = c.ir.nodes[row.right].ty == I32;
    if narrow { out.append("S.widen32("); }
    expr(c, row.right, work, out);
    if narrow { out.push(')'); }
}

// A constructed row replaces an existing row of a slice. Change one
// column at a time.
fn edit_row(c: Context, n: Node, work: Work&, out: u8[>..]&, receiver: i64 = -1) {
    let ir = c.ir;
    let row = ir.nodes[n.left];
    if ir.nodes[n.right].kind == N_INDEX { copy_row(c, n, work, out, receiver); return; }
    check_row(ir, row);
    let given = receiver >= 0 && ir.nodes[n.right].kind == N_NAME;
    let item = if given { ir.nodes[n.right] } else { scan_node(ir, n.right, N_PRODUCT) };
    let base = ir.nodes[row.left];
    let slot, key = table_member(c, base, work);
    let header = if base.kind == N_UNARY { ir.nodes[base.left] } else { base };
    let plain = if receiver >= 0 { slot == receiver } else {
        mixed_record(ir, c.function) && work.ordinal == 0 && slot == c.cell && ir.types[header.ty].kind == 6
    };
    if !plain || n.integer != 36 || n.symbol >= 0 || ir.types[header.ty].flags != 0 || item.ty != row.ty ||
       !given && (item.left < 0 || ir.nodes[item.left].ty != row.ty) {
        reject(ir, n, "expected a constructed row for an exclusive slice");
    }
    out.append("S.update(");
    var count = 0;
    if given {
        if item.coerced >= 0 || !value_record(ir, item.ty) { reject(ir, item, "expected a record passed by value"); }
        let copied = work.copied_item >= 0 && item.symbol == work.copied_item;
        let from = if copied { latest(c.bindings, item.symbol) } else { record_local(c, item) };
        if copied && (from < 0 || c.bindings[from].ty != row.ty) { reject(ir, item, "expected a row of this type"); }
        var cells: GivenCell[>..] = [];
        given_columns(ir, item, cells);
        for i in cells.len { out.append("S.apply(~S.revise, "); }
        out.append(str("S.member(v", slot, ", ", key, "n)"));
        for i in cells.len {
            out.append(", S.apply(~S.pair, ");
            if ir.nodes[row.right].ty == I32 { out.append("S.widen32("); }
            expr(c, row.right, work, out);
            if ir.nodes[row.right].ty == I32 { out.push(')'); }
            out.append(str(", S.apply(~S.pair, S.word(", i, "n), "));
            given_cell(c, from, cells[i], work, out);
            out.append(")))");
        }
        out.append(str(", v", slot, ", ", key, "n)"));
        return;
    }
    var part = item.first;
    while part >= 0 { out.append("S.apply(~S.revise, "); count++; part = ir.nodes[part].next; }
    out.append(str("S.member(v", slot, ", ", key, "n)"));
    var field = ir.types[row.ty].first;
    part = item.first;
    for i in count {
        let b = ir.nodes[part];
        if field < 0 || b.kind != N_BINDING || b.symbol != field || b.right < 0 || b.coerced >= 0 ||
           ir.nodes[field].kind != N_FIELD || ir.nodes[field].ty != b.ty {
            reject(ir, b, "expected one initializer per column");
        }
        out.append(", S.apply(~S.pair, ");
        if ir.nodes[row.right].ty == I32 { out.append("S.widen32("); }
        expr(c, row.right, work, out);
        if ir.nodes[row.right].ty == I32 { out.push(')'); }
        out.append(str(", S.apply(~S.pair, S.word(", i, "n), "));
        let value = ir.nodes[b.right];
        if receiver >= 0 { initial_cell(c, b, work, out); }
        else if b.ty == BOOL { flag_cell(c, b.right, work, out); }
        else {
            if value.ty != b.ty || value.coerced >= 0 ||
               !(value.kind == N_NAME && b.ty == I32 || value.kind == N_NAME && b.ty == I64 || value.kind == N_NAME && b.ty == U32 ||
                 value.kind == N_INTEGER && value.integer == 0) {
                reject(ir, value, "expected a local or zero in the row");
            }
            expr(c, b.right, work, out);
        }
        out.append(")))");
        field = ir.nodes[field].next;
        part = b.next;
    }
    if field >= 0 { reject(ir, item, "expected a complete row"); }
    out.append(str(", v", slot, ", ", key, "n)"));
}

// The record and table stay at the same address. An update to an
// existing row must see all the earlier writes in this branch.
// A stored i64 of -1 has a rule of its own.
fn compact_constant(value: const u8[:]) -> bool {
    if value == "S.boundary(True{}, 0n)" { return false; }
    for name in ["S.boundary(", "S.literal32("] {
        if value.len > name.len && value[0..name.len] == name { return true; }
    }
    return false;
}

// The bits of a signed byte, which a row holds.
fn byte_bits(c: Context, id: i64, work: Work&, out: u8[>..]&) {
    let value = c.ir.nodes[id];
    if value.kind == N_MEMBER {
        work.raw_cell = true;
        expr(c, id, work, out);
        work.raw_cell = false;
    } else if value.kind == N_NAME {
        out.append("S.unsigned(");
        expr(c, id, work, out);
        out.push(')');
    } else { reject(c.ir, value, "expected a signed byte from a local or a column"); }
}

fn edit_column(c: Context, n: Node, work: Work&, out: u8[>..]&, receiver: i64 = -1) {
    let ir = c.ir;
    let field = ir.nodes[n.left];
    let element = element_assignment(ir, n);
    // A name for a row stands for the index that its declaration checked.
    let origin = named_row(ir, n);
    let named = if origin >= 0 { latest(c.bindings, ir.nodes[ir.nodes[field.left].left].symbol) } else { -1 };
    if origin >= 0 && named < 0 { reject(ir, n, "expected a row in scope"); }
    let row = if element { field } else if origin >= 0 { ir.nodes[origin] } else { ir.nodes[field.left] };
    if !element { check_row(ir, row); }
    else if row.left < 0 || row.right < 0 || row.integer != 0 || row.symbol >= 0 || row.first >= 0 || row.aux >= 0 ||
            row_type(ir, ir.nodes[row.left].ty) != row.ty ||
            (ir.nodes[row.right].ty != I64 && ir.nodes[row.right].ty != I32) {
        reject(ir, row, "expected an integer table and signed index");
    }
    let mixed = work.ordinal == 0 && mixed_record(ir, c.function);
    let mark = n.integer == 32 && field.ty == U32 && ir.nodes[row.right].kind == N_NAME;
    let step = (n.integer == 26 || n.integer == 27) && (field.ty == I64 || field.ty == I32);
    let join = n.integer == 32 && field.ty == U8;
    let mask = mark && mixed && n.right >= 0 && ir.nodes[n.right].ty == U32;
    let total = mixed && n.integer == 26 && field.ty == I32 && ir.nodes[row.right].kind == N_NAME && n.right >= 0 && ir.nodes[n.right].ty == I32;
    let union = n.integer == 32 && field.ty == I64 && ir.nodes[row.right].kind == N_NAME &&
                n.right >= 0 && ir.nodes[n.right].ty == I64;
    let clear = n.integer == 31 && field.ty == I64 && ir.nodes[row.right].kind == N_NAME && n.right >= 0 &&
                ir.nodes[n.right].kind == N_UNARY && ir.nodes[n.right].integer == 48 && ir.nodes[n.right].ty == I64;
    let widen = n.integer == 36 && field.ty == I64 && n.right >= 0 && ir.nodes[n.right].ty == I32;
    let narrow = n.integer == 36 && field.ty == I32 && n.right >= 0 && ir.nodes[n.right].ty == I64;
    if n.symbol >= 0 || n.right < 0 ||
       (!mark && !clear && !widen && !total && !narrow && ((n.integer != 36 && !step && !join && !union) || ir.nodes[n.right].ty != field.ty)) ||
       (field.ty != BOOL && field.ty != I32 && field.ty != U32 && field.ty != I64 && field.ty != U8 && !(field.ty == I8 && n.integer == 36 && ir.steps)) || field.coerced >= 0 || row.third >= 0 {
        reject(ir, n, "expected an integer or Boolean column assignment");
    }
    let base = ir.nodes[row.left];
    let slot, key = table_member(c, base, work);
    let header = if base.kind == N_UNARY { ir.nodes[base.left] } else { base };
    let owner = if receiver >= 0 { receiver } else { c.cell };
    if slot != owner || ir.types[header.ty].flags != 0 { reject(ir, base, "write outside exclusive table"); }
    let col = if element { 0 } else { column_key(ir, row, field) };
    if element && field.ty == U8 {
        // Every stored byte is one row, so the table cannot also be a view.
        if work.stored_bytes >= 0 && work.stored_bytes != header.symbol { reject(ir, base, "stores to different byte tables"); }
        work.stored_bytes = header.symbol;
    }
    out.append(str("S.update(S.apply(~S.revise, S.member(v", slot, ", ", key, "n), S.apply(~S.pair, "));
    if named >= 0 {
        out.append(str("v", named));
    } else {
        if ir.nodes[row.right].ty == I32 { out.append("S.widen32("); }
        expr(c, row.right, work, out);
        if ir.nodes[row.right].ty == I32 { out.push(')'); }
    }
    out.append(str(", S.apply(~S.pair, S.word(", col, "n), "));
    if mask || total {
        out.append(if total { "S.calculate_at(31n, S.Plus{}, False{}, S.Exact{}, " } else { "S.binary(S.BitOr{32n}, S.Exact{}, " });
        expr(c, n.left, work, out);
        out.append(", ");
        expr(c, n.right, work, out);
        out.push(')');
        if total { work.arithmetic = true; }
    } else if mark {
        let bit = flag_bit(ir, ir.nodes[n.right]);
        out.append("S.binary(S.BitOr{32n}, S.Exact{}, ");
        expr(c, n.left, work, out);
        out.append(str(", S.power(", bit, "n))"));
    } else if join {
        out.append("S.binary(S.BitOr{8n}, S.Exact{}, ");
        expr(c, n.left, work, out);
        out.append(", ");
        expr(c, n.right, work, out);
        out.push(')');
    } else if narrow {
        out.append("S.apply(~S.pair, ");
        emit_low(ir, ir.nodes[n.right], out);
        out.append(", S.word(0n))");
    } else if step {
        open_step(n.integer == 26, field.ty, work, out);
        expr(c, n.left, work, out);
        out.append(", ");
        expr(c, n.right, work, out);
        out.push(')');
    } else if field.ty == I8 {
        byte_bits(c, n.right, work, out);
    } else if field.ty == BOOL {
        out.append("S.choose(");
        expr(c, n.right, work, out);
        out.append(", S.word(1n), S.word(0n))");
    } else if union {
        out.append("S.binary(S.BitOr{64n}, S.Exact{}, ");
        expr(c, n.left, work, out);
        out.append(", ");
        expr(c, n.right, work, out);
        out.push(')');
    } else if clear {
        let mask = ir.nodes[n.right];
        if mask.coerced >= 0 || mask.symbol >= 0 || mask.left < 0 || ir.nodes[mask.left].ty != I64 ||
           mask.right >= 0 || mask.third >= 0 || mask.first >= 0 || mask.aux >= 0 {
            reject(ir, mask, "expected a complemented word mask");
        }
        out.append("S.binary(S.AndNot64{}, S.Exact{}, ");
        expr(c, n.left, work, out);
        out.append(", ");
        expr(c, mask.left, work, out);
        out.push(')');
    } else if widen {
        out.append("S.widen32(");
        expr(c, n.right, work, out);
        out.push(')');
    } else {
        // The number behind a constant such as -1 is too large for a proof
        // to compare. A pair with zero keeps its compact form.
        var value: u8[>..] = [];
        expr(c, n.right, work, value);
        let constant = compact_constant(value);
        if constant { out.append("S.apply(~S.pair, "); }
        out.append(value);
        if constant { out.append(", S.word(0n))"); }
    }
    out.append(str("))), v", slot, ", ", key, "n)"));
}

// A row that a local built before the update. A by-value parameter has
// its own rule.
fn new_row(c: Context, id: i64) -> i64 {
    let ir = c.ir;
    if id < 0 || c.function.first < 0 { return -1; }
    let n = ir.nodes[id];
    if n.kind != N_NAME || n.ty < 0 || ir.types[n.ty].kind != 8 || n.coerced >= 0 || n.next >= 0 { return -1; }
    var param = c.function.first;
    while param >= 0 {
        if ir.nodes[param].symbol == n.symbol { return -1; }
        param = ir.nodes[param].next;
    }
    let slot = latest(c.bindings, n.symbol);
    return if slot >= 0 && c.bindings[slot].ty == n.ty { slot } else { -1 };
}

fn row_assignment(ir: IR, n: Node) -> bool {
    return n.kind == N_ASSIGN && n.integer == 36 && n.left >= 0 && n.right >= 0 &&
           ir.nodes[n.left].kind == N_INDEX && ir.nodes[n.left].ty >= 0 && ir.types[ir.nodes[n.left].ty].kind == 8 && !row_store(ir, n);
}

// Append a new row or put it over an existing one. Every other row and
// field keeps its current value.
fn place_row(c: Context, table: i64, item: i64, index: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let header = ir.nodes[table];
    let row = new_row(c, item);
    let field = if header.kind == N_UNARY && header.left >= 0 { ir.nodes[header.left] } else { header };
    if row < 0 || row_type(ir, field.ty) != ir.nodes[item].ty || ir.types[field.ty].flags != 0 {
        reject(ir, header, "expected a new row and its exclusive table");
    }
    let slot, key = if header.kind == N_MEMBER { member(c, header, work, true) } else { table_member(c, header, work) };
    if slot != c.cell { reject(ir, header, "write outside the exclusive record"); }
    work.row_push = true;
    if index < 0 {
        out.append(str("S.update(S.apply(~S.push_row, S.member(v", slot, ", ", key, "n), v", row));
    } else {
        out.append(str("S.update(S.apply(~S.revise, S.member(v", slot, ", ", key, "n), S.apply(~S.pair, "));
        expr(c, index, work, out);
        out.append(str(", v", row, ")"));
    }
    out.append(str("), v", slot, ", ", key, "n)"));
}

// Append one row to a dynamic table of the record being updated. The
// other fields, including a fixed slice, keep their current values.
fn edit_push(c: Context, call: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let element = push_element(ir, call);
    let receiver = ir.nodes[call.first];
    let slot, key = member(c, receiver, work, true);
    if slot != c.cell { reject(ir, receiver, "push to a different record"); }
    work.row_push = true;
    out.append(str("S.update(S.apply(~S.push_row, S.member(v", slot, ", ", key, "n), "));
    push_item(c, receiver.next, element, work, out);
    out.append(str("), v", slot, ", ", key, "n)"));
}

// The events of one stream helper fill an extra field after the declared
// fields of the record. It starts as the empty trace. A second call could
// discard earlier events, so the body can contain only one.
fn edit_trace(c: Context, id: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let call = ir.nodes[id];
    if work.trace >= 0 || work.ordinal != 0 || call.first < 0 || ir.nodes[call.first].ty != BYTES {
        reject(ir, call, "expected one output call with a byte view in the entry");
    }
    var param = ir.nodes[c.function.first];
    while !projected(ir, param.ty) {
        if param.next < 0 { reject(ir, call, "expected a traced record"); }
        param = ir.nodes[param.next];
    }
    if record_parameters(ir, c.function) > 1 { reject(ir, call, "expected one traced record"); }
    var field = ir.types[ir.types[param.ty].element].first;
    var ordinal = 0;
    while field >= 0 { ordinal++; field = ir.nodes[field].next; }
    work.trace = ordinal;
    out.append("S.update(");
    expr(c, id, work, out, true);
    out.append(str(", v", c.cell, ", ", ordinal, "n)"));
}

// A generic helper that stores at the count or appends, and then counts.
// It borrows the table and the count as two fields of one record. Only
// recognize the shape here. The checker compares its whole body.
fn slot_helper(ir: IR, n: Node) -> bool {
    if n.kind != N_CALL || n.symbol < 0 || n.first < 0 { return false; }
    let decl = ir.symbols[n.symbol].declaration;
    if decl < 0 || ir.nodes[n.first].kind != N_MEMBER || ir.nodes[n.first].next < 0 { return false; }
    let count = ir.nodes[ir.nodes[n.first].next];
    if count.kind != N_UNARY || count.integer != 49 || count.left < 0 || count.next < 0 { return false; }
    let f = ir.nodes[decl];
    if f.kind != N_FUNCTION || f.left >= 0 || f.right < 0 || ir.nodes[f.right].first < 0 { return false; }
    let choice = ir.nodes[ir.nodes[f.right].first];
    if choice.kind != N_IF || choice.third < 0 || choice.next < 0 { return false; }
    let step = ir.nodes[choice.next];
    let arm = ir.nodes[choice.third];
    return step.kind == N_ASSIGN && step.integer == 34 && step.next < 0 &&
           arm.kind == N_BLOCK && arm.first >= 0 && push_builtin(ir, ir.nodes[arm.first]);
}

fn slot_write(c: Context, n: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let data = ir.nodes[n.first];
    let count = ir.nodes[ir.nodes[data.next].left];
    let item = ir.nodes[ir.nodes[data.next].next];
    let element = row_type(ir, data.ty);
    let whole = item.kind == N_PRODUCT && element >= 0 && ir.types[element].kind == 8;
    if element < 0 || ir.types[data.ty].flags != 0 || item.next >= 0 || item.ty != element || item.coerced >= 0 ||
       (!whole && (item.kind != N_NAME || item.ty != I64)) || count.ty != I64 {
        reject(ir, n, "expected an exclusive table, its count and a local item or a new row");
    }
    let slot, table = member(c, data, work, true);
    let owner, key = member(c, count, work);
    if slot != c.cell || owner != c.cell { reject(ir, n, "slot write to a different record"); }
    work.row_push = true;
    work.arithmetic = true;
    let at = str("S.member(v", slot, ", ", key, "n)");
    let rows = str("S.member(v", slot, ", ", table, "n)");
    out.append(str("S.chain(S.update(S.choose(S.binary(S.SignedLt{}, S.Exact{}, ", at, ", S.length(", rows, ")), "));
    if whole {
        // The store replaces the whole row. Change one column at a time.
        var values: i64[>..] = [];
        var part = item.first;
        while part >= 0 { values.push(ir.nodes[part].right); part = ir.nodes[part].next; }
        for i in values.len { out.append("S.apply(~S.revise, "); }
        out.append(rows);
        for value, i in values {
            if value < 0 { reject(ir, item, "expected a complete row"); }
            out.append(str(", S.apply(~S.pair, ", at, ", S.apply(~S.pair, S.word(", i, "n), "));
            if ir.nodes[value].ty == BOOL { flag_cell(c, value, work, out); }
            else { expr(c, value, work, out); }
            out.append(")))");
        }
    } else {
        out.append(str("S.apply(~S.revise, ", rows, ", S.apply(~S.pair, ", at, ", S.apply(~S.pair, S.word(0n), "));
        expr(c, ir.nodes[data.next].next, work, out);
        out.append(")))");
    }
    out.append(str(", S.apply(~S.push_row, ", rows, ", "));
    push_item(c, ir.nodes[data.next].next, element, work, out);
    out.append(str(")), v", slot, ", ", table, "n), +v", slot, " => "));
    out.append(str("S.update(S.calculate(S.Plus{}, False{}, S.Exact{}, ", at, ", S.word(1n)), v", slot, ", ", key, "n))"));
}

// Append one constructed row to a table stored inline in the borrowed
// record. The reference to the new row is discarded.
fn push_table(c: Context, n: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    if n.first < 0 || n.right >= 0 || n.third >= 0 || n.ty < 0 || n.coerced >= 0 || (n.flags & F_DISPATCH) != 0 {
        reject(ir, n, "expected a table push");
    }
    let header = ir.nodes[n.first];
    let element = row_type(ir, header.ty);
    let result = ir.types[n.ty];
    if header.kind != N_MEMBER || header.coerced >= 0 || header.next < 0 || element < 0 ||
       ir.types[header.ty].kind != 5 || ir.types[header.ty].flags != 0 || ir.types[element].kind != 8 ||
       result.kind != 7 || result.element != element || result.flags != 0 {
        reject(ir, header, "expected an embedded record table");
    }
    let slot, key = table_member(c, header, work);
    if slot != c.cell { reject(ir, header, "write outside the exclusive record"); }
    let item = ir.nodes[header.next];
    if item.kind != N_PRODUCT || item.ty != element || item.coerced >= 0 || item.next >= 0 || item.first < 0 {
        reject(ir, item, "expected a record initializer");
    }
    out.append(str("S.update(S.apply(~S.push_row, S.member(v", slot, ", ", key, "n), "));
    var field = ir.types[element].first;
    var at = item.first;
    var count = 0;
    while at >= 0 {
        let part = ir.nodes[at];
        if field < 0 || part.kind != N_BINDING || part.symbol != field || part.right < 0 || part.coerced >= 0 ||
           part.ty != ir.nodes[field].ty || (part.ty != I32 && part.ty != I64) || ir.nodes[part.right].ty != part.ty {
            reject(ir, part, "expected one initializer per table column");
        }
        out.append("S.apply(~S.row_cell, ");
        expr(c, part.right, work, out);
        out.append(", ");
        count++;
        field = ir.nodes[field].next;
        at = part.next;
    }
    if field >= 0 { reject(ir, item, "incomplete table initializer"); }
    out.append("S.Good{S.PendingRow{Nil{}}}");
    for i in count { out.push(')'); }
    out.append(str("), v", slot, ", ", key, "n)"));
}

// A list is threaded through an i32 column of one table. The loop returns
// at the first row whose columns have the given values. Its body has no
// other effect, so its outcome is whether there is such a row.
fn list_search(c: Context, n: Node, work: Work&, out: u8[>..]&) -> i64 {
    let ir = c.ir;
    if n.left < 0 || n.right < 0 || n.third >= 0 || n.ty != 0 || n.coerced >= 0 { reject(ir, n, "expected a list search"); }
    let test = ir.nodes[n.left];
    let body = ir.nodes[n.right];
    if test.kind != N_BINARY || test.integer != 42 || test.symbol >= 0 || test.aux != I64 || test.left < 0 || test.right < 0 ||
       ir.nodes[test.right].kind != N_INTEGER || ir.nodes[test.right].integer != 0 || ir.nodes[test.right].ty != I64 {
        reject(ir, test, "expected a nonnegative cursor test");
    }
    let cursor = ir.nodes[test.left];
    if cursor.kind != N_NAME || cursor.ty != I64 || cursor.coerced >= 0 || body.kind != N_BLOCK || body.first < 0 {
        reject(ir, n, "expected an i64 cursor");
    }
    let view = ir.nodes[body.first];
    if view.kind != N_VARIABLE || view.symbol < 0 || view.right < 0 || view.next < 0 || (view.flags & (F_VAR | F_MULTI)) != 0 {
        reject(ir, view, "expected the row at the cursor");
    }
    let index = row_value(ir, ir.nodes[view.right]);
    if index < 0 { reject(ir, view, "expected a borrowed row"); }
    let row = ir.nodes[index];
    check_row(ir, row);
    if ir.nodes[row.right].kind != N_NAME || ir.nodes[row.right].symbol != cursor.symbol {
        reject(ir, row, "expected the row at the cursor");
    }
    let slot, key = table_member(c, ir.nodes[row.left], work);
    if slot != c.cell { reject(ir, row, "expected a list in the exclusive record"); }
    let found = ir.nodes[view.next];
    if found.kind != N_IF || found.left < 0 || found.right < 0 || found.third >= 0 || found.next < 0 || found.ty != 0 {
        reject(ir, found, "expected one early return");
    }
    let done = ir.nodes[found.right];
    if done.kind != N_BLOCK || done.ty != -1 || done.first < 0 { reject(ir, done, "expected a return"); }
    let ret = ir.nodes[done.first];
    if ret.kind != N_RETURN || ret.symbol != c.function.symbol || ret.next >= 0 || ret.first >= 0 { reject(ir, ret, "expected a bare return"); }
    let step = ir.nodes[found.next];
    if step.kind != N_ASSIGN || step.integer != 36 || step.symbol >= 0 || step.next >= 0 || step.left < 0 || step.right < 0 ||
       ir.nodes[step.left].kind != N_NAME || ir.nodes[step.left].symbol != cursor.symbol || ir.nodes[step.right].ty != I64 ||
       ir.nodes[step.right].kind != N_CAST || ir.nodes[step.right].left < 0 {
        reject(ir, step, "expected the next row of the list");
    }
    let link = list_column(ir, row, view.symbol, ir.nodes[ir.nodes[step.right].left]);
    out.append(str("S.apply(~S.listed, S.member(v", slot, ", ", key, "n), S.apply(~S.pair, S.apply(~S.pair, S.word(", link, "n), "));
    expr(c, test.left, work, out);
    out.append("), ");
    list_probe(c, found.left, row, view.symbol, work, out);
    out.append("S.bit(True{})");
    for i in list_tests(ir, found.left) { out.push(')'); }
    out.append("))");
    return cursor.symbol;
}

// A range over the rows of the updated record that returns at the first
// match. Its body has no other effect, so its outcome is whether there is
// one. The recursive helper goes in front of the current definition.
fn range_search(c: Context, loop_id: i64, work: Work&, helper: u8[>..]&, out: u8[>..]&) {
    let ir = c.ir;
    let n = ir.nodes[loop_id];
    let range = scan_node(ir, n.left, N_RANGE);
    let name = scan_node(ir, n.first, N_BINDING);
    let body = scan_node(ir, n.right, N_BLOCK);
    let zero = scan_node(ir, range.left, N_INTEGER);
    let end = scan_node(ir, range.right, N_MEMBER);
    let view = scan_node(ir, body.first, N_VARIABLE);
    if n.third >= 0 || n.ty != 0 || n.coerced >= 0 || work.ordinal != 0 || work.shared.len != 0 || work.revising ||
       name.symbol < 0 || name.next >= 0 || name.ty != I64 || range.ty != I64 || range.integer != 17 ||
       zero.integer != 0 || zero.ty != I64 || end.ty != I64 || view.symbol < 0 || view.right < 0 ||
       (view.flags & (F_VAR | F_MULTI)) != 0 {
        reject(ir, n, "expected a search from zero to a field");
    }
    let index = row_value(ir, ir.nodes[view.right]);
    if index < 0 { reject(ir, view, "expected a borrowed row"); }
    let row = ir.nodes[index];
    check_row(ir, row);
    if !counter(ir.nodes[row.right], name.symbol) { reject(ir, row, "expected the row at the cursor"); }
    let slot, key = table_member(c, ir.nodes[row.left], work);
    if slot != c.cell { reject(ir, row, "expected rows of the exclusive record"); }
    // A guard may pass over a row. It comes before the match and has the
    // same effect as a first test that fails.
    var test = view.next;
    var passed = -1;
    if test >= 0 && ir.nodes[test].next >= 0 {
        let over = scan_node(ir, test, N_IF);
        let jump = scan_node(ir, scan_node(ir, over.right, N_BLOCK).first, N_CONTINUE);
        if over.left < 0 || ir.nodes[over.left].ty != BOOL || over.third >= 0 || over.ty != 0 ||
           jump.symbol != loop_id || jump.next >= 0 || jump.left >= 0 || jump.first >= 0 {
            reject(ir, over, "expected a row to be passed over");
        }
        passed = over.left;
        test = over.next;
    }
    let found = scan_node(ir, test, N_IF);
    let done = scan_node(ir, found.right, N_BLOCK);
    let ret = scan_node(ir, done.first, N_RETURN);
    if found.left < 0 || ir.nodes[found.left].ty != BOOL || found.third >= 0 || found.next >= 0 || found.ty != 0 ||
       ret.symbol != c.function.symbol || ret.next >= 0 || ret.first >= 0 {
        reject(ir, found, "expected a bare return at the first match");
    }
    work.arithmetic = true;
    let pos = c.bindings.len;
    out.append(str("search(S.visits(S.member(v", slot, ", ", key, "n))"));
    for i in pos { out.append(str(", v", i)); }
    out.append(", S.word(0n))");
    helper.append("def search(fuel: Nat");
    loop_signature(work.shared, pos + 1, helper, true);
    helper.append(str("  match fuel:\n    case 0n: S.Fault{}\n    case 1n+n:\n      S.choose(S.binary(S.SignedLt{}, S.Exact{}, v", pos, ", "));
    expr(c, range.right, work, helper);
    helper.append(str("), S.bind(S.apply(~S.index, S.member(v", slot, ", ", key, "n), v", pos, "), +v", pos + 1, " => S.choose("));
    var bindings: Binding[>..] = [];
    bindings.append(c.bindings);
    bindings.push(Binding { name.symbol, I64 });
    bindings.push(Binding { view.symbol, view.ty });
    let visited = Context { ir, bindings, c.function, c.cell };
    if passed >= 0 {
        helper.append("S.binary(S.And{}, S.Exact{}, S.invert(");
        expr(visited, passed, work, helper);
        helper.append("), ");
    }
    expr(visited, found.left, work, helper);
    if passed >= 0 { helper.push(')'); }
    helper.append(str(", S.bit(True{}), S.bind(S.calculate(S.Plus{}, False{}, S.Exact{}, v", pos, ", S.word(1n)), +next => search(n"));
    for i in pos { helper.append(str(", v", i)); }
    helper.append(", next)))), S.bit(False{}))\n\n");
}

// Whether a loop goes over the elements of a borrowed array.
fn searches_elements(ir: IR, n: Node) -> bool {
    let source = ir.nodes[n.left];
    if source.kind == N_NAME { return array_reference(ir, source.ty); }
    if source.kind != N_RANGE || source.right < 0 { return false; }
    let end = ir.nodes[source.right];
    if end.kind != N_CALL || !ir.tokens[end.token].len_name || end.first < 0 { return false; }
    let array = ir.nodes[end.first];
    return array.kind == N_UNARY && array.integer == 23 && array.left >= 0 &&
           ir.nodes[array.left].kind == N_NAME && array_reference(ir, ir.nodes[array.left].ty);
}

// Return at the first element of the borrowed array that passes a test. The
// body has no effect, so its outcome is whether there is such an element.
fn element_search(c: Context, n: Node, work: Work&, helper: u8[>..]&, out: u8[>..]&) {
    let ir = c.ir;
    let source = ir.nodes[n.left];
    let each = source.kind == N_NAME;
    let name = scan_node(ir, n.first, N_BINDING);
    let body = scan_node(ir, n.right, N_BLOCK);
    let found = scan_node(ir, body.first, N_IF);
    let done = scan_node(ir, found.right, N_BLOCK);
    let ret = scan_node(ir, done.first, N_RETURN);
    let array = if each { source } else { ir.nodes[ir.nodes[ir.nodes[source.right].first].left] };
    let element = row_type(ir, array.ty);
    if n.third >= 0 || n.ty != 0 || n.coerced >= 0 || work.ordinal != 0 || work.shared.len != 0 || work.revising ||
       name.symbol < 0 || name.next >= 0 || name.ty != (if each { element } else { I64 }) ||
       record_local(c, array) != c.cell || source.coerced >= 0 {
        reject(ir, n, "expected a search of the written array");
    }
    if !each && (source.ty != I64 || source.integer != 17 || source.left < 0 || ir.nodes[source.left].ty != I64 ||
                 (ir.nodes[source.left].kind != N_NAME && ir.nodes[source.left].kind != N_INTEGER)) {
        reject(ir, source, "expected a range up to the length");
    }
    if found.left < 0 || ir.nodes[found.left].ty != BOOL || found.third >= 0 || found.next >= 0 || found.ty != 0 ||
       ret.symbol != c.function.symbol || ret.next >= 0 || ret.first >= 0 {
        reject(ir, found, "expected a bare return at the first match");
    }
    work.arithmetic = true;
    work.memory = true;
    let pos = c.bindings.len;
    let rows = str("S.member(v", c.cell, ", 0n)");
    out.append(str("search(S.visits(", rows, ")"));
    for i in pos { out.append(str(", v", i)); }
    out.append(", ");
    if each { out.append("S.word(0n)"); } else { expr(c, source.left, work, out); }
    out.push(')');
    helper.append("def search(fuel: Nat");
    loop_signature(work.shared, pos + 1, helper, true);
    helper.append("  match fuel:\n    case 0n: S.Fault{}\n    case 1n+n:\n      S.choose(S.binary(");
    helper.append(if each { "S.Lt{}" } else { "S.SignedLt{}" });
    helper.append(str(", S.Exact{}, v", pos, ", S.length(", rows, ")), "));
    var bindings: Binding[>..] = [];
    bindings.append(c.bindings);
    bindings.push(Binding { if each { -1 } else { name.symbol }, I64 });
    if each {
        if ir.types[element].kind == 8 {
            helper.append(str("S.bind(S.apply(~S.index, ", rows, ", v", pos, ")"));
        } else {
            helper.append(str("S.bind(S.apply(~S.column, ", rows, ", S.apply(~S.pair, v", pos, ", S.word(0n)))"));
        }
        helper.append(str(", +v", pos + 1, " => "));
        bindings.push(Binding { name.symbol, name.ty });
    }
    let visited = Context { ir, bindings, c.function, c.cell };
    helper.append("S.choose(");
    expr(visited, found.left, work, helper);
    helper.append(str(", S.bit(True{}), S.bind(S.calculate(S.Plus{}, False{}, S.Exact{}, v", pos, ", S.word(1n)), +next => search(n"));
    for i in pos { helper.append(str(", v", i)); }
    helper.append(if each { ", next))))" } else { ", next)))" });
    helper.append(", S.bit(False{}))\n\n");
}

// Whether the loop returns at a row in place of updating the record.
fn searches_list(ir: IR, n: Node) -> bool {
    if n.right < 0 || ir.nodes[n.right].first < 0 { return false; }
    var last = ir.nodes[ir.nodes[n.right].first];
    while last.next >= 0 { last = ir.nodes[last.next]; }
    return last.kind == N_ASSIGN;
}

// Whether a loop stops at a negative cursor, as a list walk does.
fn follows_list(ir: IR, n: Node) -> bool {
    if n.left < 0 { return false; }
    var test = ir.nodes[n.left];
    if test.kind == N_BINARY && test.integer == 52 && test.left >= 0 { test = ir.nodes[test.left]; }
    return test.kind == N_BINARY && test.integer == 42;
}

// Move the definitions of the list walks in front of the function that uses them.
fn place_helpers(start: i64, work: Work&, out: u8[>..]&) {
    if work.helpers.len == 0 { return; }
    var entry: u8[>..] = [];
    entry.append(out[start..]);
    out.resize(start, 0);
    out.append(work.helpers);
    out.append(entry);
    work.helpers.resize(0, 0);
}

// A list walk with one update of the record at every row. The row and the
// link are read first, so the update may append to the table of the list.
// The rows linked before the first visit bound the walk.
// Returns the symbol of the cursor, which the walk does not hand back.
fn list_relay(c: Context, n: Node, work: Work&, out: u8[>..]&) -> i64 {
    let ir = c.ir;
    if n.left < 0 || n.right < 0 || n.third >= 0 || n.ty != 0 || n.coerced >= 0 { reject(ir, n, "expected a list walk"); }
    let body = ir.nodes[n.right];
    var test = ir.nodes[n.left];
    if test.kind == N_BINARY && test.integer == 52 && test.left >= 0 { test = ir.nodes[test.left]; }
    if test.kind != N_BINARY || test.integer != 42 || test.symbol >= 0 || test.aux != I64 || test.left < 0 || test.right < 0 ||
       ir.nodes[test.right].kind != N_INTEGER || ir.nodes[test.right].integer != 0 || ir.nodes[test.right].ty != I64 {
        reject(ir, test, "expected a nonnegative cursor test");
    }
    let cursor = ir.nodes[test.left];
    if cursor.kind != N_NAME || cursor.ty != I64 || cursor.coerced >= 0 || body.kind != N_BLOCK || body.first < 0 {
        reject(ir, n, "expected an i64 cursor");
    }
    var bs: Binding[>..] = [];
    bs.append(c.bindings);
    let outer = bs.len;
    let name = str("relay", c.function.symbol, "_", outer);
    var step: u8[>..] = [];
    var id = body.first;
    var close: i64 = 0;
    while ir.nodes[id].kind == N_VARIABLE {
        let local = ir.nodes[id];
        if local.symbol < 0 || local.right < 0 || local.next < 0 || (local.flags & (F_VAR | F_MULTI)) != 0 ||
           local.ty < BOOL || ir.nodes[local.right].ty != local.ty ||
           (local.ty > U64 && (ir.types[local.ty].kind != 8 || ir.nodes[local.right].kind != N_INDEX)) {
            reject(ir, local, "expected a scalar or a row before the update");
        }
        step.append("S.bind(");
        expr(Context { ir, bs, c.function, c.cell }, local.right, work, step);
        step.append(str(", +v", bs.len, " => "));
        bs.push(Binding { local.symbol, local.ty });
        close++;
        id = local.next;
    }
    // The update can only come first if it leaves the list alone.
    let ahead = ir.nodes[id].next >= 0 && ir.nodes[ir.nodes[id].next].kind == N_ASSIGN;
    let action_id = if ahead { id } else { ir.nodes[id].next };
    if ahead { id = ir.nodes[id].next; }
    let move = ir.nodes[id];
    if move.kind != N_ASSIGN || move.integer != 36 || move.symbol >= 0 || (move.next < 0) != ahead || move.left < 0 || move.right < 0 ||
       ir.nodes[move.left].kind != N_NAME || ir.nodes[move.left].symbol != cursor.symbol {
        reject(ir, move, "expected the next row of the list");
    }
    var link = ir.nodes[move.right];
    if link.kind == N_CAST && link.ty == I64 && link.left >= 0 { link = ir.nodes[link.left]; }
    if link.kind != N_MEMBER || link.ty != I32 || link.coerced >= 0 || link.left < 0 { reject(ir, move, "expected an i32 link"); }
    var row = ir.nodes[link.left];
    if row.kind == N_NAME {
        let copied = local_row(Context { ir, bs, c.function, c.cell }, link);
        if copied < 0 { reject(ir, row, "expected a copied row"); }
        row = ir.nodes[ir.nodes[ir.symbols[bs[copied].symbol].declaration].right];
    }
    check_row(ir, row);
    if ir.nodes[row.right].kind != N_NAME || ir.nodes[row.right].symbol != cursor.symbol {
        reject(ir, row, "expected the row at the cursor");
    }
    let slot, key = table_member(c, ir.nodes[row.left], work);
    if (slot != c.cell) != ahead { reject(ir, row, "expected a list in the exclusive record"); }
    let action = ir.nodes[action_id];
    if !ahead && action.next >= 0 { reject(ir, action, "expected one update for each row"); }
    let at = latest(c.bindings, cursor.symbol);
    var moved: Binding[>..] = [];
    moved.append(bs);
    // An update that runs after the cursor moved must not read it.
    if !ahead { moved[at].symbol = -1; }
    step.append("S.apply(~S.pair, ");
    let update = Context { ir, moved, c.function, c.cell };
    id = action_id;
    var guards: i64 = 0;
    while ir.nodes[id].kind == N_IF {
        let branch = ir.nodes[id];
        if branch.left < 0 || ir.nodes[branch.left].ty != BOOL || branch.right < 0 || branch.third >= 0 || branch.next >= 0 ||
           branch.ty != 0 || branch.coerced >= 0 || ir.nodes[branch.right].kind != N_BLOCK || ir.nodes[branch.right].first < 0 {
            reject(ir, branch, "expected a guarded update");
        }
        step.append("S.choose(");
        expr(update, branch.left, work, step);
        step.append(", ");
        guards++;
        id = ir.nodes[branch.right].first;
        if ir.nodes[id].next >= 0 { reject(ir, branch, "expected one guarded update"); }
    }
    edit_action(update, id, work, step);
    for i in guards { step.append(str(", v", c.cell, ")")); }
    step.append(", ");
    let wide = ir.nodes[move.right].ty == I64;
    if !wide { step.append("S.widen32("); }
    expr(Context { ir, bs, c.function, c.cell }, move.right, work, step);
    if !wide { step.push(')'); }
    step.push(')');
    for i in close { step.push(')'); }

    var text: u8[>..] = [];
    text.append(str("def ", name, "(fuel: Nat"));
    for i in outer { text.append(str(", +v", i, ": S.Value")); }
    flag_args(work.shared, true, true, text);
    text.append(str(") -> S.Value:\n  match fuel:\n    case 0n:\n      S.Fault{}\n    case 1n+n:\n      S.choose("));
    expr(c, n.left, work, text);
    text.append(", S.bind(");
    text.append(step);
    text.append(str(", +v", bs.len, " => S.bind(S.second(v", bs.len, "), +v", bs.len + 1, " => S.bind(S.first(v", bs.len, "), +v", c.cell, " => ",
                    name, "(n"));
    for i in outer { text.append(str(", v", if i == at { bs.len + 1 } else { i })); }
    flag_args(work.shared, true, false, text);
    text.append(str(")))), v", c.cell, ")\n\n"));
    work.helpers.append(text);

    out.append(str(name, "(S.visits(S.member(v", slot, ", ", key, "n))"));
    for i in outer { out.append(str(", v", i)); }
    flag_args(work.shared, true, false, out);
    out.push(')');
    return cursor.symbol;
}

fn list_column(ir: IR, row: Node, view: i64, access: Node) -> i64 {
    if access.kind != N_MEMBER || access.ty != I32 || access.coerced >= 0 || access.left < 0 { reject(ir, access, "expected an i32 column"); }
    let base = ir.nodes[access.left];
    if base.kind != N_UNARY || base.integer != 23 || base.left < 0 || ir.nodes[base.left].kind != N_NAME ||
       ir.nodes[base.left].symbol != view { reject(ir, access, "expected a column of the current row"); }
    return column_key(ir, row, access);
}

recursive fn list_tests(ir: IR, id: i64) -> i64 {
    let n = ir.nodes[id];
    if n.integer == 52 { return list_tests(ir, n.left) + list_tests(ir, n.right); }
    return 1;
}

// The equalities have no effect and cannot fail after the row is bound.
recursive fn list_probe(c: Context, id: i64, row: Node, view: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let n = ir.nodes[id];
    if n.kind != N_BINARY || n.ty != BOOL || n.symbol >= 0 || n.coerced >= 0 || n.left < 0 || n.right < 0 {
        reject(ir, n, "expected column equalities");
    }
    if n.integer == 52 {
        list_probe(c, n.left, row, view, work, out);
        list_probe(c, n.right, row, view, work, out);
        return;
    }
    let value = ir.nodes[n.right];
    if n.integer != 37 || n.aux != I32 || value.kind != N_NAME || value.ty != I32 || value.coerced >= 0 {
        reject(ir, n, "expected an i32 column equality");
    }
    out.append(str("S.apply(~S.pair, S.apply(~S.pair, S.word(", list_column(ir, row, view, ir.nodes[n.left]), "n), "));
    expr(c, n.right, work, out);
    out.append("), ");
}

// Statements after a branch are repeated on both of its sides, so an
// assignment inside the branch simply shadows the earlier local. The next
// statement is the last item of todo. Both stacks are restored on return.
recursive fn array_actions(ir: IR, f: Node, cell: i64, bs: Binding[>..]&, todo: i64[>..]&, work: Work&, out: u8[>..]&) {
    if todo.len == 0 { out.append(str("v", cell)); return; }
    let id = todo[todo.len - 1];
    let n = ir.nodes[id];
    todo.pop();
    let base = todo.len;
    if n.kind == N_BLOCK {
        var item = n.first;
        while item >= 0 { todo.push(item); item = ir.nodes[item].next; }
        var low = base;
        var high = todo.len - 1;
        while low < high {
            let swap = todo[low];
            todo[low] = todo[high];
            todo[high] = swap;
            low++;
            high--;
        }
        array_actions(ir, f, cell, bs, todo, work, out);
    } else if n.kind == N_IF {
        if n.left < 0 || n.right < 0 || ir.nodes[n.left].ty != BOOL || n.ty != 0 || n.coerced >= 0 {
            reject(ir, n, "expected a void branch in an array update");
        }
        out.append("S.choose(");
        expr(Context { ir, bs, f, cell }, n.left, work, out);
        out.append(", ");
        todo.push(n.right);
        array_actions(ir, f, cell, bs, todo, work, out);
        todo.pop();
        out.append(", ");
        if n.third >= 0 { todo.push(n.third); }
        array_actions(ir, f, cell, bs, todo, work, out);
        out.push(')');
    } else if n.kind == N_VARIABLE || (n.kind == N_ASSIGN && n.left >= 0 && ir.nodes[n.left].kind == N_NAME) {
        let assign = n.kind == N_ASSIGN;
        let symbol = if assign { ir.nodes[n.left].symbol } else { n.symbol };
        let ty = if assign { ir.nodes[n.left].ty } else { n.ty };
        if n.right < 0 || symbol < 0 || ir.nodes[n.right].ty != ty || ty < BOOL || ty > U64 ||
           (assign && (n.integer != 36 || n.symbol >= 0 || latest(bs, symbol) < 0)) ||
           (!assign && (n.flags & F_MULTI) != 0) {
            reject(ir, n, "expected a scalar local in an array update");
        }
        out.append("S.bind(");
        expr(Context { ir, bs, f, cell }, n.right, work, out);
        out.append(str(", +v", bs.len, " => "));
        bs.push(Binding { symbol, ty });
        array_actions(ir, f, cell, bs, todo, work, out);
        bs.pop();
        out.push(')');
    } else {
        let grow = resize_builtin(ir, n);
        if !grow && !element_assignment(ir, n) { reject(ir, n, "expected an array update"); }
        if base > 0 { out.append("S.chain("); }
        if grow { resize_table(Context { ir, bs, f, cell }, n, work, out); }
        else { edit_element(Context { ir, bs, f, cell }, n, work, out); }
        if base > 0 {
            out.append(str(", +v", cell, " => "));
            array_actions(ir, f, cell, bs, todo, work, out);
            out.push(')');
        }
    }
    while todo.len > base { todo.pop(); }
    todo.push(id);
}

// Each leading argument borrows a different array of the record. Scalar
// arguments are evaluated once, in order, before the body.
fn inline_arrays(c: Context, n: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let f = ir.nodes[ir.symbols[n.symbol].declaration];
    if work.views.len > 0 || f.left >= 0 || f.right < 0 || (f.flags & (16 | 8)) != 0 ||
       n.left < 0 || ir.nodes[n.left].kind != N_NAME || ir.nodes[n.left].symbol != n.symbol {
        reject(ir, n, "expected one direct array update");
    }
    var bs: Binding[>..] = [];
    bs.append(c.bindings);
    var views: ArrayView[>..] = [];
    var arg = n.first;
    var param = f.first;
    while arg >= 0 && param >= 0 && exclusive_array(ir, ir.nodes[param].ty) {
        let a = ir.nodes[arg];
        if a.kind != N_UNARY || a.integer != 49 || a.coerced >= 0 || a.left < 0 || a.ty != ir.nodes[param].ty {
            reject(ir, a, "expected an embedded array argument");
        }
        let slot, field = owned_array(c, ir.nodes[a.left], work);
        for view in views {
            if view.field == field { reject(ir, a, "expected distinct arrays"); }
        }
        views.push(ArrayView { ir.nodes[param].symbol, a.ty, field });
        arg = a.next;
        param = ir.nodes[param].next;
    }
    var close = 0;
    while arg >= 0 && param >= 0 {
        let p = ir.nodes[param];
        if p.right >= 0 || p.ty != ir.nodes[arg].ty || p.ty < BOOL || p.ty > U64 {
            reject(ir, p, "expected a scalar parameter");
        }
        // Later arguments still use the caller's bindings by symbol.
        out.append("S.bind(");
        expr(Context { ir, bs, c.function, c.cell }, arg, work, out);
        out.append(str(", +v", bs.len, " => "));
        bs.push(Binding { p.symbol, p.ty });
        close++;
        arg = ir.nodes[arg].next;
        param = p.next;
    }
    if arg >= 0 || param >= 0 { reject(ir, n, "argument count mismatch"); }
    work.views.append(views);
    var todo: i64[>..] = [f.right];
    array_actions(ir, c.function, c.cell, &bs, &todo, work, out);
    while work.views.len > 0 { work.views.pop(); }
    for i in close { out.push(')'); }
}

// One integer for an embedded array of the record.
fn push_integer(c: Context, n: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let dest = ir.nodes[n.first];
    let element = row_type(ir, dest.ty);
    if n.coerced >= 0 || !scalar_element(element) || dest.kind != N_MEMBER || dest.next < 0 ||
       ir.nodes[dest.next].next >= 0 || ir.nodes[dest.next].ty != element || ir.nodes[dest.next].coerced >= 0 {
        reject(ir, n, "expected a push of one integer to an embedded array");
    }
    let slot, key = member(c, dest, work, true);
    if slot != c.cell { reject(ir, dest, "push to a different record"); }
    work.row_push = true;
    out.append(str("S.update(S.apply(~S.push_row, S.member(v", c.cell, ", ", key, "n), R.cons("));
    expr(c, dest.next, work, out);
    out.append(str(", R.empty())), v", c.cell, ", ", key, "n)"));
}

// Append one element to a borrowed array. An i32 is widened as in an
// assignment to an i64.
fn collect_row(c: Context, n: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let receiver = ir.nodes[n.first];
    if n.third >= 0 || n.right >= 0 || n.coerced >= 0 || receiver.coerced >= 0 || receiver.next < 0 ||
       ir.types[receiver.ty].flags != 0 || record_local(c, receiver) != c.cell {
        reject(ir, n, "expected a push to the collected array");
    }
    let element = ir.types[ir.types[receiver.ty].element].element;
    let item = ir.nodes[receiver.next];
    work.memory = true;
    out.append(str("S.update(S.apply(~S.push_row, S.member(v", c.cell, ", 0n), "));
    if ir.types[element].kind == 8 {
        work.row_push = true;
        push_item(c, receiver.next, element, work, out);
    } else {
        if item.next >= 0 || item.coerced >= 0 || (element != I64 && element != I32) ||
           (item.ty != element && item.ty != I32) { reject(ir, item, "expected a signed number"); }
        out.append("S.apply(~S.row_cell, ");
        if item.ty != element { out.append("S.widen32("); }
        expr(c, receiver.next, work, out);
        if item.ty != element { out.push(')'); }
        out.append(", S.Good{S.PendingRow{Nil{}}})");
    }
    out.append(str("), v", c.cell, ", 0n)"));
}

// One call or assignment on the current version of the record.
fn edit_action(c: Context, id: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let n = ir.nodes[id];
    if n.kind == N_ASSIGN && n.left >= 0 && ir.nodes[n.left].kind == N_INDEX && ir.nodes[n.left].left >= 0 {
        let index = ir.nodes[n.left];
        let base = ir.nodes[index.left];
        if base.kind == N_NAME && base.ty >= 0 && word_loan(ir.types[base.ty]) {
            if !writes_loan(ir, c.function) || c.cell != 1 || latest(c.bindings, base.symbol) != 1 ||
               base.ty != c.bindings[1].ty || base.coerced >= 0 || n.integer != 36 || n.symbol >= 0 ||
               index.ty != I64 || index.coerced >= 0 || index.third >= 0 || index.right < 0 ||
               ir.nodes[index.right].ty != I64 || n.right < 0 || ir.nodes[n.right].ty != I64 {
                reject(ir, n, "expected an assignment to an exclusive i64 slice");
            }
            out.append("S.apply(~S.revise, v1, S.apply(~S.pair, ");
            expr(c, index.right, work, out);
            out.append(", S.apply(~S.pair, S.word(0n), ");
            expr(c, n.right, work, out);
            out.append(")))");
            return;
        }
    }
    // A loop of the statement rule changes rows in the way of that rule.
    let stepped = if ir.steps && work.written >= 0 { work.written } else { -1 };
    if push_builtin(ir, n) && n.first >= 0 && new_row(c, ir.nodes[n.first].next) >= 0 {
        place_row(c, n.first, ir.nodes[n.first].next, -1, work, out);
        return;
    }
    if row_assignment(ir, n) {
        let at = ir.nodes[n.left];
        if n.symbol >= 0 || at.coerced >= 0 || at.symbol >= 0 || at.third >= 0 || at.first >= 0 ||
           at.right < 0 || ir.nodes[at.right].ty != I64 { reject(ir, n, "expected a plain row store"); }
        place_row(c, at.left, n.right, at.right, work, out);
        return;
    }
    if push_builtin(ir, n) {
        let embedded = n.first >= 0 && ir.types[ir.nodes[n.first].ty].kind == 5;
        if n.first >= 0 && ir.nodes[n.first].kind == N_NAME && array_reference(ir, ir.nodes[n.first].ty) {
            collect_row(c, n, work, out);
        } else if embedded && scalar_element(row_type(ir, ir.nodes[n.first].ty)) { push_integer(c, n, work, out); }
        else if embedded { push_table(c, n, work, out); }
        else { edit_push(c, n, work, out); }
        return;
    }
    if array_call(ir, n) { inline_arrays(c, n, work, out); return; }
    if output_call(ir, n) {
        edit_trace(c, id, work, out);
    } else if slot_helper(ir, n) {
        slot_write(c, n, work, out);
    } else if n.kind == N_CALL && effect_call(ir, id) {
        let callee = ir.nodes[ir.symbols[n.symbol].declaration];
        let output = edit_slot(ir, callee);
        if output < 0 { reject(ir, n, "expected a record update call"); }
        var arg = n.first;
        var position = 0;
        var inner = -1;
        while arg >= 0 {
            if projected(ir, ir.nodes[arg].ty) {
                var owner = -1;
                if position == output && embedded(ir, ir.nodes[arg]) {
                    owner, inner = embedded_record(c, ir.nodes[arg], work);
                } else { owner = record_local(c, ir.nodes[arg]); }
                if (owner == c.cell) != (position == output) {
                    reject(ir, n, "update must reborrow only the selected receiver");
                }
            }
            arg = ir.nodes[arg].next;
            position++;
        }
        if position <= output { reject(ir, n, "missing reborrowed argument"); }
        if inner >= 0 { out.append("S.update("); }
        expr(c, id, work, out, true);
        if inner >= 0 { out.append(str(", v", c.cell, ", ", inner, "n)")); }
    } else if clear_builtin(ir, n) || (resize_builtin(ir, n) && work.origin >= 0) {
        reset_table(c, n, work, out);
    } else if resize_builtin(ir, n) {
        resize_table(c, n, work, out);
    } else if embedded_element(ir, n) {
        if ir.nodes[n.left].ty == I32 && n.integer == 36 { edit_element(c, n, work, out); }
        else { edit_cell(c, n, work, out, stepped); }
    } else if row_store(ir, n) {
        edit_row(c, n, work, out, stepped);
    } else if column_assignment(ir, n) {
        edit_column(c, n, work, out, stepped);
    } else if n.kind == N_ASSIGN && n.left >= 0 && scalar_output(ir, ir.nodes[n.left].ty) {
        // Only an ordinary store of a value with the number's own type.
        let target = ir.nodes[n.left];
        let read = Context { ir, c.bindings, c.function, -1 };
        if record_local(read, target) != c.cell { reject(ir, target, "store to a different output"); }
        if n.integer != 36 || n.right < 0 || n.symbol >= 0 || ir.nodes[n.right].ty != ir.types[target.ty].element {
            reject(ir, n, "expected a store of a number with the same type");
        }
        work.memory = true;
        out.append("S.update(");
        expr(read, n.right, work, out);
        out.append(str(", v", c.cell, ", 0n)"));
    } else if n.kind == N_ASSIGN && n.left >= 0 && ir.nodes[n.left].kind == N_MEMBER {
        let target = ir.nodes[n.left];
        // A procedure reads every record that it holds, as in its other steps.
        let read = Context { ir, c.bindings, c.function, if work.procedure { -1 } else { c.cell } };
        let slot, key = member(read, target, work);
        if slot != c.cell { reject(ir, target, "update to a different record"); }
        out.append("S.update(");
        if n.integer == 36 && n.right >= 0 && ir.nodes[n.right].ty == target.ty {
            expr(read, n.right, work, out);
        } else if n.integer == 36 && n.right >= 0 && target.ty == I32 && ir.nodes[n.right].ty == I64 {
            emit_low(ir, ir.nodes[n.right], out);
        } else if (n.integer == 26 || n.integer == 27) && n.symbol < 0 && target.ty == I32 && n.right >= 0 &&
                  ir.nodes[n.right].ty == I32 {
            open_step(n.integer == 26, I32, work, out);
            out.append(str("S.member(v", c.cell, ", ", key, "n), "));
            expr(read, n.right, work, out);
            out.push(')');
        } else if target.ty == U64 && n.symbol < 0 && (n.integer == 26 || n.integer == 33) &&
                  n.right >= 0 && ir.nodes[n.right].ty == U64 {
            let op = if n.integer == 26 { "WrapAdd" } else { "BitXor" };
            out.append(str("S.binary(S.", op, "{64n}, S.Exact{}, S.member(v", c.cell, ", ", key, "n), "));
            expr(read, n.right, work, out);
            out.push(')');
        } else if n.symbol < 0 && target.ty == I64 &&
                  ((n.integer == 26 && n.right >= 0 && ir.nodes[n.right].ty == I64) || (n.integer == 34 && n.right < 0)) {
            work.arithmetic = true;
            out.append(str("S.calculate(S.Plus{}, False{}, S.Exact{}, S.member(v", c.cell, ", ", key, "n), "));
            if n.right < 0 { out.append("S.word(1n)"); }
            else { expr(read, n.right, work, out); }
            out.push(')');
        } else if (target.ty == I64 || target.ty == U64) &&
                  ((n.integer == 27 && n.right >= 0 && ir.nodes[n.right].ty == target.ty) ||
                   (n.integer == 35 && n.right < 0)) {
            if target.ty == I64 && work.general {
                // The rounds of a loop bound the difference, which can be negative.
                work.arithmetic = true;
                out.append("S.calculate(S.Minus{}, False{}, ");
            } else { out.append(if target.ty == I64 { "S.binary(S.SignedSub{}, " } else { "S.binary(S.Sub{}, " }); }
            out.append(str("S.Exact{}, S.member(v", c.cell, ", ", key, "n), "));
            if n.right < 0 { out.append("S.word(1n)"); }
            else { expr(read, n.right, work, out); }
            out.push(')');
        } else { reject(ir, n, "unsupported record assignment"); }
        out.append(str(", v", c.cell, ", ", key, "n)"));
    } else { reject(ir, n, "expected a field update or record reborrow"); }
}

// The rows of one table at entry bound every loop over the record. The
// loop test compares against the current length, possibly doubled.
fn loop_extent(c: Context, limit: Node, work: Work&) {
    let ir = c.ir;
    var size = limit;
    if size.kind == N_BINARY && size.integer == 23 && size.left >= 0 && size.right >= 0 &&
       ir.nodes[size.left].kind == N_INTEGER && ir.nodes[size.left].integer == 2 { size = ir.nodes[size.right]; }
    if size.kind != N_CALL || size.symbol < 0 || size.first < 0 || ir.symbols[size.symbol].name < 0 ||
       !ir.tokens[ir.symbols[size.symbol].name].len_name || (ir.symbols[size.symbol].flags & S_BUILTIN) == 0 {
        reject(ir, limit, "expected a table length as the loop bound");
    }
    let slot, field = table_member(c, ir.nodes[size.first], work);
    if slot != c.cell || work.origin < 0 || (work.extent >= 0 && work.extent != field) {
        reject(ir, limit, "expected one table to bound every loop");
    }
    work.extent = field;
}

fn loop_test(ir: IR, n: Node) -> Node {
    if n.left < 0 || n.right < 0 || n.third >= 0 || n.first >= 0 || n.symbol >= 0 || n.ty != 0 || n.coerced >= 0 ||
       ir.nodes[n.right].kind != N_BLOCK || ir.nodes[n.right].first < 0 { reject(ir, n, "expected an ordinary loop"); }
    let test = ir.nodes[n.left];
    if test.kind != N_BINARY || test.ty != BOOL || test.integer != 39 || test.aux != I64 || test.left < 0 ||
       test.right < 0 || test.symbol >= 0 || test.coerced >= 0 { reject(ir, test, "expected a signed loop test"); }
    return test;
}

// A callee with loops keeps them apart from the ones of its caller.
fn loop_name(id: i64, work: Work&, text: u8[>..]&) {
    text.append(str("repeat", id));
    if work.ordinal != 0 { text.append(str("in", work.ordinal)); }
}

// Each loop is a recursive definition over a budget. It receives every
// binding in scope, so its body can read them all.
fn loop_header(count: i64, work: Work&, text: u8[>..]&) -> i64 {
    let id = work.repeats;
    work.repeats++;
    text.append("def ");
    loop_name(id, work, text);
    text.append("(n: Nat");
    for i in count { text.append(str(", +v", i, ": S.Value")); }
    flag_args(work.shared, true, true, text);
    text.append(") -> S.Value:\n  match n:\n    case 0n: S.Fault{}\n    case 1n+n:\n      S.choose(");
    return id;
}

fn loop_call(id: i64, count: i64, work: Work&, text: u8[>..]&) {
    loop_name(id, work, text);
    text.append("(n");
    for i in count { text.append(str(", v", i)); }
    flag_args(work.shared, true, false, text);
    text.push(')');
}

fn loop_start(id: i64, count: i64, work: Work&, out: u8[>..]&) {
    loop_name(id, work, out);
    out.append(str("(S.visits(S.member(v", work.origin, ", ", work.extent, "n))"));
    for i in count { out.append(str(", v", i)); }
    flag_args(work.shared, true, false, out);
    out.push(')');
}

fn doubles(ir: IR, n: Node) -> bool {
    if n.kind != N_WHILE || n.right < 0 || ir.nodes[n.right].first < 0 { return false; }
    let step = ir.nodes[ir.nodes[n.right].first];
    return step.next < 0 && step.kind == N_ASSIGN && step.left >= 0 && ir.nodes[step.left].kind == N_NAME;
}

// Double one local until it reaches a multiple of the table length.
fn doubling(c: Context, n: Node, work: Work&, out: u8[>..]&) -> Binding {
    let ir = c.ir;
    let test = loop_test(ir, n);
    loop_extent(c, ir.nodes[test.right], work);
    let step = ir.nodes[ir.nodes[n.right].first];
    let name = ir.nodes[step.left];
    let size = latest(c.bindings, name.symbol);
    if size < 0 || step.integer != 45 || step.right < 0 || ir.nodes[step.right].kind != N_INTEGER ||
       ir.nodes[step.right].integer != 1 || ir.nodes[step.right].ty != I64 || step.symbol >= 0 ||
       step.coerced >= 0 || !counter(ir.nodes[test.left], name.symbol, I64) {
        reject(ir, step, "expected the size to double");
    }
    var text: u8[>..] = [];
    let id = loop_header(c.bindings.len, work, text);
    expr(c, n.left, work, text);
    text.append(", S.chain(");
    let next = local_assignment(c, step, -1, work, text);
    text.append(str(", +v", size, " => "));
    loop_call(id, c.bindings.len, work, text);
    text.append(str("), v", size, ")\n\n"));
    work.helpers.append(text);
    loop_start(id, c.bindings.len, work, out);
    return next;
}

// Repeat a record update while the test holds or over a range of indices.
recursive fn record_loop(ir: IR, f: Node, cell: i64, bs: Binding[>..]&, n: Node, work: Work&, out: u8[>..]&) {
    if work.origin < 0 { reject(ir, n, "expected a final record loop"); }
    let saved = bs.len;
    let c = Context { ir, bs, f, cell };
    var mark = out.len;
    var id: i64 = -1;
    var at: i64 = -1;
    if n.kind == N_WHILE {
        let test = loop_test(ir, n);
        loop_extent(c, ir.nodes[test.right], work);
        id = loop_header(bs.len, work, out);
        expr(c, n.left, work, out);
    } else {
        if n.left < 0 || n.right < 0 || n.first < 0 || n.third >= 0 || n.symbol >= 0 || n.ty != 0 ||
           n.coerced >= 0 || work.extent < 0 { reject(ir, n, "expected an index loop after a bounded loop"); }
        let span = ir.nodes[n.left];
        let item = ir.nodes[n.first];
        if span.kind != N_RANGE || span.integer != 17 || span.ty != I64 || span.left < 0 || span.right < 0 ||
           ir.nodes[span.left].ty != I64 || ir.nodes[span.right].ty != I64 || item.kind != N_BINDING ||
           item.ty != I64 || item.symbol < 0 || item.next >= 0 || item.right >= 0 {
            reject(ir, span, "expected a half-open i64 range");
        }
        at = bs.len;
        out.append("S.bind(");
        expr(c, span.left, work, out);
        out.append(str(", +v", at, " => S.bind("));
        expr(c, span.right, work, out);
        out.append(str(", +v", at + 1, " => "));
        bs.push(Binding { item.symbol, I64 });
        bs.push(Binding { -1, -1 });
        mark = out.len;
        id = loop_header(bs.len, work, out);
        out.append(str("S.binary(S.SignedLt{}, S.Exact{}, v", at, ", v", at + 1, ")"));
    }
    out.append(", S.chain(");
    edit(ir, f, cell, bs, n.right, work, out);
    out.append(str(", +v", cell, " => "));
    if at >= 0 {
        work.arithmetic = true;
        out.append(str("S.bind(S.calculate(S.Plus{}, False{}, S.Exact{}, v", at, ", S.word(1n)), +v", at, " => "));
    }
    loop_call(id, bs.len, work, out);
    if at >= 0 { out.push(')'); }
    out.append(str("), v", cell, ")\n\n"));
    // Definitions cannot nest, so move this one before the function.
    work.helpers.append(out[mark..]);
    out.resize(mark, 0);
    loop_start(id, bs.len, work, out);
    if at >= 0 { out.append("))"); }
    while bs.len > saved { bs.pop(); }
}

// A loop that only pushes to arrays.
fn idle_growth(ir: IR, n: Node) -> bool {
    if n.left < 0 || ir.nodes[n.left].ty != BOOL || n.right < 0 || ir.nodes[n.right].kind != N_BLOCK { return false; }
    var id = ir.nodes[n.right].first;
    if id < 0 { return false; }
    while id >= 0 {
        let push = ir.nodes[id];
        if push.kind != N_CALL || push.first < 0 || !ir.tokens[push.token].push_name { return false; }
        id = push.next;
    }
    return true;
}

// Actions of a branch, up to stop. Each edit names the record's next
// version. A local lasts until the end of the branch.
recursive fn edit_sequence(ir: IR, f: Node, cell: i64, bs: Binding[>..]&, first: i64, stop: i64,
                           work: Work&, out: u8[>..]&) {
    let saved = bs.len;
    var item = first;
    var close = 0;
    while item != stop {
        let action = ir.nodes[item];
        if action.next == stop { edit(ir, f, cell, bs, item, work, out); }
        else if action.kind == N_VARIABLE {
            let value = if action.right >= 0 { ir.nodes[action.right] } else { action };
            // Only a size that the next loop doubles and the cursor of a list walk can be mutable.
            let walked = ir.nodes[action.next].kind == N_WHILE && follows_list(ir, ir.nodes[action.next]);
            if action.right < 0 || action.symbol < 0 || action.ty != value.ty || (action.flags & F_MULTI) != 0 ||
               ((action.flags & F_VAR) != 0 && work.origin < 0 && !walked) ||
               (row_value(ir, value) < 0 && (action.ty < BOOL || action.ty > U64)) {
                reject(ir, action, "expected an immutable local in an update");
            }
            out.append("S.bind(");
            expr(Context { ir, bs, f, cell }, action.right, work, out);
            out.append(str(", +v", bs.len, " => "));
            bs.push(Binding { action.symbol, action.ty });
            close++;
        } else if doubles(ir, action) {
            // An outer local would keep its old value after this block.
            let step = ir.nodes[ir.nodes[action.right].first];
            if latest(bs, ir.nodes[step.left].symbol) < saved { reject(ir, action, "expected a size declared in the same block"); }
            out.append("S.bind(");
            let next = doubling(Context { ir, bs, f, cell }, action, work, out);
            out.append(str(", +v", bs.len, " => "));
            bs.push(next);
            close++;
        } else {
            let refresh = work.origin >= 0 || table_update(ir, item) || output_call(ir, action);
            out.append(if refresh { "S.chain(" } else { "S.bind(" });
            edit(ir, f, cell, bs, item, work, out);
            out.append(str(", +v", cell, " => "));
            close++;
        }
        item = action.next;
    }
    while bs.len > saved { bs.pop(); }
    for i in close { out.push(')'); }
}

// Each action consumes one version and returns its successor. Guarded
// branches that skip a write return the incoming version unchanged.
recursive fn edit(ir: IR, f: Node, cell: i64, bs: Binding[>..]&, id: i64, work: Work&, out: u8[>..]&) {
    let n = ir.nodes[id];
    if push_builtin(ir, n) { edit_action(Context { ir, bs, f, cell }, id, work, out); return; }
    if n.ty != 0 || n.coerced >= 0 { reject(ir, n, "expected a void record action"); }
    if n.kind == N_WHILE && follows_list(ir, n) {
        let cursor = list_relay(Context { ir, bs, f, cell }, n, work, out);
        for i in bs.len { if bs[i].symbol == cursor { bs[i].symbol = -1; } }
    } else if n.kind == N_IF && n.left >= 0 && ir.nodes[n.left].ty == BOOL && n.right >= 0 {
        out.append("S.choose(");
        expr(Context { ir, bs, f, cell }, n.left, work, out);
        out.append(", ");
        edit(ir, f, cell, bs, n.right, work, out);
        out.append(", ");
        if n.third < 0 { out.append(str("v", cell)); }
        else { edit(ir, f, cell, bs, n.third, work, out); }
        out.push(')');
    } else if n.kind == N_BLOCK && n.first >= 0 {
        edit_sequence(ir, f, cell, bs, n.first, -1, work, out);
    } else if n.kind == N_WHILE && idle_growth(ir, n) {
        // The entry condition has to rule out any growth.
        out.append("S.choose(");
        expr(Context { ir, bs, f, cell }, n.left, work, out);
        out.append(str(", S.Fault{}, v", cell, ")"));
    } else if n.kind == N_WHILE || n.kind == N_FOR {
        record_loop(ir, f, cell, bs, n, work, out);
    } else { edit_action(Context { ir, bs, f, cell }, id, work, out); }
}

// Collect the written records in parameter order, for the final result.
fn stored_records(ir: IR, f: Node) -> u8[>..] {
    var slots: i64[>..] = [];
    var id = f.first;
    var slot: i64 = 0;
    while id >= 0 {
        let t = ir.types[ir.nodes[id].ty];
        if (projected(ir, ir.nodes[id].ty) || word_loan(t)) && t.flags == 0 && writes_parameter(ir, f, ir.nodes[id].symbol) {
            slots.push(slot);
        }
        id = ir.nodes[id].next;
        slot++;
    }
    var out: u8[>..] = [];
    for i in slots.len {
        out.append(if i + 1 < slots.len { str("S.apply(~S.pair, v", slots[i], ", ") } else { str("v", slots[i]) });
    }
    for i in slots.len - 1 { out.push(')'); }
    return out;
}

// Find the only record an action writes. An action that can write several
// records, bind a local, or leave the function carries its continuation.
recursive fn action_record(c: Context, id: i64) -> i64 {
    let ir = c.ir;
    if id < 0 { return -1; }
    let n = ir.nodes[id];
    if n.kind == N_RETURN || n.kind == N_VARIABLE { return SEVERAL; }
    if n.kind == N_IF {
        if updating_query(ir, c.function, n.left) { return SEVERAL; }
        let yes = action_record(c, n.right);
        let no = action_record(c, n.third);
        if yes == -1 || yes == no { return no; }
        return if no == -1 { yes } else { SEVERAL };
    }
    if n.kind == N_BLOCK {
        var only: i64 = -1;
        var item = n.first;
        while item >= 0 {
            let next = action_record(c, item);
            if only == -1 { only = next; }
            else if next != -1 && next != only { return SEVERAL; }
            item = ir.nodes[item].next;
        }
        return only;
    }
    if n.kind == N_ASSIGN {
        var base = n.left;
        while base >= 0 {
            let b = ir.nodes[base];
            if b.kind == N_NAME && projected(ir, b.ty) { return record_local(c, b); }
            if b.kind == N_NAME && b.ty >= 0 && word_loan(ir.types[b.ty]) && writes_loan(ir, c.function) &&
               ir.nodes[ir.nodes[c.function.first].next].symbol == b.symbol { return 1; }
            if b.kind != N_MEMBER && b.kind != N_INDEX && !(b.kind == N_UNARY && b.integer == 23) { break; }
            base = b.left;
        }
    } else if n.kind == N_CALL && effect_call(ir, id) {
        let output = edit_slot(ir, ir.nodes[ir.symbols[n.symbol].declaration]);
        if output < 0 { reject(ir, n, "expected a record update call"); }
        var arg = n.first;
        for i in output { if arg >= 0 { arg = ir.nodes[arg].next; } }
        if arg >= 0 { return record_local(c, ir.nodes[arg]); }
    }
    reject(ir, n, "expected an update of one of several records");
    return -1;
}

// Each written record keeps its own name, which every update shadows.
// A branch over several records receives the text of what follows it,
// so both outcomes finish with the versions current on that path. The
// text sits in code[from..to]. code[..done] is the final result.
recursive fn store_actions(ir: IR, f: Node, bs: Binding[>..]&, id: i64, code: u8[>..]&, from: i64, to: i64,
                           done: i64, work: Work&, helper: u8[>..]&, spare: u8[>..]&, out: u8[>..]&) {
    if id < 0 { out.append(code[from..to]); return; }
    let n = ir.nodes[id];
    if n.kind == N_VARIABLE && (n.flags & F_VAR) != 0 && n.next >= 0 && ir.nodes[n.next].kind == N_WHILE {
        store_probe(ir, f, bs, id, code, from, to, done, work, helper, spare, out);
        return;
    }
    if n.kind == N_RETURN {
        if n.symbol != f.symbol || n.next >= 0 || n.coerced >= 0 || n.left >= 0 || n.right >= 0 ||
           n.third >= 0 || n.aux >= 0 || (n.first >= 0 && ir.nodes[n.first].next >= 0) {
            reject(ir, n, "expected a final action");
        }
        // Discard the continuation of the enclosing branch.
        store_actions(ir, f, bs, n.first, code, 0, done, done, work, helper, spare, out);
        return;
    }
    if n.kind == N_VARIABLE {
        if n.right < 0 || n.symbol < 0 || n.ty != ir.nodes[n.right].ty ||
           (n.flags & (F_MULTI | F_VAR)) != 0 || n.ty < BOOL || n.ty > U64 {
            reject(ir, n, "expected an immutable scalar initializer");
        }
        out.append("S.bind(");
        expr(Context { ir, bs, f, 0 }, n.right, work, out);
        out.append(str(", +v", bs.len, " => "));
        bs.push(Binding { n.symbol, n.ty });
        store_actions(ir, f, bs, n.next, code, from, to, done, work, helper, spare, out);
        bs.pop();
        out.push(')');
        return;
    }
    let owner = action_record(Context { ir, bs, f, 0 }, id);
    if owner >= 0 {
        out.append(if table_update(ir, id) { "S.chain(" } else { "S.bind(" });
        edit(ir, f, owner, bs, id, work, out);
        out.append(str(", +v", owner, " => "));
        store_actions(ir, f, bs, n.next, code, from, to, done, work, helper, spare, out);
        out.push(')');
        return;
    }
    if n.ty != 0 || n.coerced >= 0 || n.kind != N_IF || n.left < 0 || n.right < 0 || ir.nodes[n.left].ty != BOOL ||
       ir.nodes[n.right].kind != N_BLOCK || (n.third >= 0 && ir.nodes[n.third].kind != N_BLOCK && ir.nodes[n.third].kind != N_IF) {
        reject(ir, n, "expected a branch over several records");
    }
    // Bind the answer and the updated record before either branch.
    let guarded = updating_query(ir, f, n.left);
    if guarded {
        out.append("S.chain(");
        emit_query(Context { ir, bs, f, 0 }, n.left, work, out);
        let answer = bs.len;
        bs.push(Binding { -1, -1 });
        out.append(str(", +v", answer, " => S.bind(S.second(v", answer, "), +v0 => S.choose(S.first(v", answer, ")"));
    } else {
        out.append("S.choose(");
        expr(Context { ir, bs, f, 0 }, n.left, work, out);
    }
    let saved = code.len;
    var start = from;
    var end = to;
    if n.next >= 0 {
        let at = out.len;
        store_actions(ir, f, bs, n.next, code, from, to, done, work, helper, spare, out);
        if out.len - at > 16384 { reject(ir, n, "too many paths over several records"); }
        start = saved;
        code.append(out[at..]);
        end = code.len;
        out.resize(at, 0);
    }
    out.append(", ");
    store_actions(ir, f, bs, ir.nodes[n.right].first, code, start, end, done, work, helper, spare, out);
    out.append(", ");
    store_actions(ir, f, bs, if n.third >= 0 && ir.nodes[n.third].kind == N_BLOCK { ir.nodes[n.third].first } else { n.third }, code, start, end, done, work, helper, spare, out);
    code.resize(saved, 0);
    out.push(')');
    if guarded { bs.pop(); out.append("))"); }
}

// Search a table with an i64 cursor. The body of the loop writes only on
// the first match, which updates the record and returns. The rest of the function runs where the
// test of the loop fails, with the cursor of that visit.
recursive fn store_probe(ir: IR, f: Node, bs: Binding[>..]&, id: i64, code: u8[>..]&, from: i64, to: i64,
                         done: i64, work: Work&, helper: u8[>..]&, spare: u8[>..]&, out: u8[>..]&) {
    let seed = ir.nodes[id];
    let loop_node = scan_node(ir, seed.next, N_WHILE);
    let body = scan_node(ir, loop_node.right, N_BLOCK);
    let test = scan_node(ir, loop_node.left, N_BINARY);
    let read = scan_node(ir, test.left, N_INDEX);
    if work.ordinal != 0 || work.probing || bs.len == 0 || seed.ty != I64 || seed.symbol < 0 || seed.right < 0 ||
       seed.coerced >= 0 || (seed.flags & (F_VAR | F_MULTI)) != F_VAR || ir.nodes[seed.right].ty != I64 || test.ty != BOOL ||
       loop_node.ty != 0 || loop_node.coerced >= 0 || loop_node.third >= 0 || loop_node.first >= 0 || body.next >= 0 ||
       !counter(ir.nodes[read.right], seed.symbol) || (bs.len > 1 && projected(ir, bs[1].ty)) {
        reject(ir, loop_node, "expected one probe of the record");
    }
    work.probing = true;
    let c = Context { ir, bs, f, 0 };
    let slot, key = table_member(c, ir.nodes[read.left], work);
    if slot != 0 { reject(ir, read, "expected rows of the written record"); }
    let pos = bs.len;
    out.append(str("probe(S.visits(S.member(v0, ", key, "n))"));
    for i in pos { out.append(str(", v", i)); }
    out.append(", ");
    expr(c, seed.right, work, out);
    out.push(')');

    helper.append("def probe(fuel: Nat");
    loop_signature(work.shared, pos + 1, helper, true);
    helper.append("  match fuel:\n    case 0n: S.Fault{}\n    case 1n+n:\n      S.choose(");
    bs.push(Binding { seed.symbol, I64 });
    expr(Context { ir, bs, f, 0 }, loop_node.left, work, helper);
    helper.append(", ");
    var at = body.first;
    while at >= 0 && ir.nodes[at].kind == N_VARIABLE {
        let name = ir.nodes[at];
        if name.right < 0 || name.symbol < 0 || name.ty != ir.nodes[name.right].ty || name.coerced >= 0 ||
           (name.flags & (F_MULTI | F_VAR)) != 0 || name.ty < BOOL || name.ty > U64 {
            reject(ir, name, "expected an immutable scalar initializer");
        }
        helper.append("S.bind(");
        expr(Context { ir, bs, f, 0 }, name.right, work, helper);
        helper.append(str(", +v", bs.len, " => "));
        bs.push(Binding { name.symbol, name.ty });
        at = name.next;
    }
    let found = scan_node(ir, at, N_IF);
    let hit = scan_node(ir, found.right, N_BLOCK);
    let move = scan_node(ir, found.next, N_ASSIGN);
    var last = hit.first;
    while last >= 0 && ir.nodes[last].next >= 0 { last = ir.nodes[last].next; }
    if found.left < 0 || ir.nodes[found.left].ty != BOOL || found.third >= 0 || found.ty != 0 || last < 0 || ir.nodes[last].kind != N_RETURN ||
       move.next >= 0 || move.integer != 36 || move.symbol >= 0 || move.left < 0 || move.right < 0 ||
       !counter(ir.nodes[move.left], seed.symbol) || ir.nodes[move.right].ty != I64 {
        reject(ir, found, "expected a returning match and one move of the cursor");
    }
    helper.append("S.choose(");
    expr(Context { ir, bs, f, 0 }, found.left, work, helper);
    helper.append(", ");
    // The match returns, so nothing follows it. Neither text can hold a
    // second probe, so the last buffer stays unused.
    store_actions(ir, f, bs, hit.first, code, 0, done, done, work, spare, out, helper);
    helper.append(", S.bind(");
    expr(Context { ir, bs, f, 0 }, move.right, work, helper);
    helper.append(str(", +next => probe(n"));
    for i in pos { helper.append(str(", v", i)); }
    helper.append(", next)))");
    while bs.len > pos + 1 { bs.pop(); helper.push(')'); }
    helper.append(", ");
    store_actions(ir, f, bs, loop_node.next, code, from, to, done, work, spare, out, helper);
    helper.append(")\n\n");
    bs.pop();
}

// Locals are immutable Bend values. Each assignment introduces
// a fresh version and a fall-through edge passes the latest versions.
fn latest(bs: const Binding[:], sym: i64) -> i64 {
    var i = bs.len;
    while i > 0 {
        i -= 1;
        if bs[i].symbol == sym { return i; }
    }
    return -1;
}

// Bind each read once at the top of its guard, after all enclosing
// conditions. The answer and the next link use the original cursor scope.
fn emit_walk_exit(c: Context, first: i64, outer: i64, work: Work&, out: u8[>..]&) -> i64 {
    let ir = c.ir;
    var locals: Binding[>..] = [];
    locals.append(c.bindings);
    var at = first;
    var depth = 0;
    var answer = -1;
    var closers: u8[>..] = [];
    while at >= 0 {
        if depth >= ir.nodes.len { reject(ir, c.function, "cyclic walk exit"); }
        depth += 1;
        let item = ir.nodes[at];
        let inner = Context { ir, locals, c.function, -1 };
        if item.kind == N_VARIABLE {
            if item.right < 0 || item.symbol < 0 || item.next < 0 || (item.flags & (F_VAR | F_MULTI)) != 0 ||
               item.ty != ir.nodes[item.right].ty { reject(ir, item, "expected one immutable exit binding"); }
            out.append("S.bind(");
            expr(inner, item.right, work, out);
            out.append(str(", +v", locals.len, " => "));
            locals.push(Binding { item.symbol, item.ty });
            closers.push(0);
            at = item.next;
        } else {
            if item.kind != N_IF || item.left < 0 || ir.nodes[item.left].ty != BOOL ||
               item.right < 0 || ir.nodes[item.right].kind != N_BLOCK || item.third >= 0 ||
               (at != outer && item.next >= 0) {
                reject(ir, item, "expected a walk exit test");
            }
            at = ir.nodes[item.right].first;
            if at >= 0 && (ir.nodes[at].kind == N_RETURN || ir.nodes[at].kind == N_BREAK) {
                expr(inner, item.left, work, out);
                answer = at;
                break;
            }
            out.append("S.choose(");
            expr(inner, item.left, work, out);
            out.append(", ");
            closers.push(1);
        }
    }
    if answer < 0 { reject(ir, c.function, "missing walk exit return"); }
    var end = closers.len;
    while end > 0 {
        end -= 1;
        if closers[end] == 1 { out.append(", S.bit(False{})"); }
        out.push(')');
    }
    return answer;
}

// A branching walk can leave from several guards. Pass the code for
// fallthrough to both branches, keeping their names local. Only a
// terminal cursor update or an explicit continue spends another visit.
// A free loop over integers can assign any of its `states` locals. In a
// range the index advances by itself. In a nested walk a return gives
// true and the enclosing walk runs its own return.
struct WalkTail { loop_id: i64, pos: i64, helper: i64, finish: i64,
                  states: i64 = 1, free: bool = false, range: bool = false, nested: bool = false }

// The version of each local of the loop at this point of the visit.
fn emit_recur(c: Context, tail: WalkTail, code: const u8[:], work: Work&, out: u8[>..]&) {
    if tail.range {
        work.arithmetic = true;
        out.append(str("S.bind(S.calculate(S.Plus{}, False{}, S.Exact{}, v", tail.pos, ", S.word(1n)), +next => "));
    }
    out.append(code[..tail.helper]);
    out.append("(n");
    for i in tail.pos { out.append(str(", v", i)); }
    for i in tail.states {
        if tail.range && i == 0 { out.append(", next"); }
        else if c.bindings[tail.pos + i].symbol < 0 { out.append(str(", v", tail.pos + i)); }
        else { out.append(str(", v", latest(c.bindings, c.bindings[tail.pos + i].symbol))); }
    }
    flag_args(work.shared, true, false, out);
    out.push(')');
    if tail.range { out.push(')'); }
}

// Saved code uses the versions that were current when it was emitted.
fn walk_moved(bs: const Binding[:], tail: WalkTail, size: i64) -> bool {
    for i in tail.states {
        let sym = bs[tail.pos + i].symbol;
        if sym >= 0 && latest(bs, sym) >= size { return true; }
    }
    return false;
}

fn walk_return(ir: IR, first: i64) -> i64 {
    var id = first;
    var fuel = ir.nodes.len;
    while id >= 0 && fuel > 0 {
        let n = ir.nodes[id];
        if n.kind == N_RETURN { return id; }
        if n.kind == N_IF && n.right >= 0 {
            let at = ir.nodes[n.right].first;
            if at >= 0 && ir.nodes[at].kind == N_RETURN { return at; }
        }
        id = n.next;
        fuel -= 1;
    }
    return -1;
}

// Call the helper of a nested walk. Its definition is written after the
// enclosing walk is complete, from the locals saved here.
fn inner_name(work: Work&, out: u8[>..]&) {
    out.append("inner");
    if work.ordinal != 0 { out.append(str(work.ordinal)); }
}

fn emit_inner_call(c: Context, id: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let decl = ir.nodes[id];
    let test = ir.nodes[decl.next];
    if work.inner_walk >= 0 || (decl.flags & F_MULTI) != 0 || decl.symbol < 0 || (decl.ty != I64 && decl.ty != I32) ||
       decl.right < 0 || ir.nodes[decl.right].ty != decl.ty || test.ty != 0 || test.third >= 0 || test.left < 0 ||
       ir.nodes[test.left].ty != BOOL || test.right < 0 || ir.nodes[test.right].kind != N_BLOCK {
        reject(ir, decl, "expected one nested table walk");
    }
    let body = ir.nodes[test.right].first;
    let found = cursor_row(ir, body, decl.symbol, ir.nodes.len);
    if found < 0 { reject(ir, test, "expected a row at the nested cursor"); }
    let row = ir.nodes[found];
    check_row(ir, row);
    let record, field = table_member(c, ir.nodes[row.left], work);
    work.inner_return = walk_return(ir, body);
    if work.inner_return < 0 { reject(ir, test, "expected one return in a nested walk"); }
    work.inner_walk = id;
    work.inner.append(c.bindings);
    inner_name(work, out);
    out.append(str("(S.visits(S.member(v", record, ", ", field, "n))"));
    for i in c.bindings.len { out.append(str(", v", i)); }
    out.append(", ");
    expr(c, decl.right, work, out);
    flag_args(work.shared, true, false, out);
    out.push(')');
}

recursive fn emit_walk_actions(ir: IR, f: Node, bs: Binding[>..]&, id: i64, tail: WalkTail,
                               code: u8[>..]&, after: i64, fuel: i64, work: Work&, out: u8[>..]&, size: i64 = 0) {
    let c = Context { ir, bs, f, -1 };
    let moved = walk_moved(bs, tail, tail.pos + tail.states);
    if id < 0 {
        if after >= 0 {
            if walk_moved(bs, tail, size) { reject(ir, c.function, "assignment before a shared continuation"); }
            out.append(code[after..]);
        } else if tail.free || moved { emit_recur(c, tail, code, work, out); }
        else { reject(ir, c.function, "walk does not advance"); }
        return;
    }
    let item = ir.nodes[id];
    if fuel == 0 { reject(ir, item, "cyclic walk statements"); }
    if item.kind == N_VARIABLE && (item.flags & F_VAR) != 0 && item.next >= 0 && ir.nodes[item.next].kind == N_WHILE {
        if tail.free || tail.nested { reject(ir, item, "loop nested too deeply"); }
        out.append("S.choose(");
        emit_inner_call(c, id, work, out);
        out.append(", ");
        emit_result(c, work.inner_return, work, out);
        out.append(", ");
        emit_walk_actions(ir, f, bs, ir.nodes[item.next].next, tail, code, after, fuel - 1, work, out, size);
        out.push(')');
    } else if item.kind == N_VARIABLE {
        if item.right < 0 || item.symbol < 0 || (item.flags & (F_VAR | F_MULTI)) != 0 ||
           item.ty != ir.nodes[item.right].ty { reject(ir, item, "expected an immutable walk local"); }
        out.append("S.bind(");
        expr(c, item.right, work, out);
        out.append(str(", +v", c.bindings.len, " => "));
        bs.push(Binding { item.symbol, item.ty });
        emit_walk_actions(ir, f, bs, item.next, tail, code, after, fuel - 1, work, out, size);
        bs.pop();
        out.push(')');
    } else if item.kind == N_IF {
        if item.left < 0 || ir.nodes[item.left].ty != BOOL || item.ty != 0 ||
           item.right < 0 || ir.nodes[item.right].kind != N_BLOCK {
            reject(ir, item, "expected a walk branch");
        }
        out.append("S.choose(");
        expr(c, item.left, work, out);
        let saved = code.len;
        var rest = after;
        var width = size;
        if item.next >= 0 {
            let start = out.len;
            emit_walk_actions(ir, f, bs, item.next, tail, code, after, fuel - 1, work, out, size);
            rest = saved;
            width = bs.len;
            code.append(out[start..]);
            out.resize(start, 0);
        }
        out.append(", ");
        emit_walk_actions(ir, f, bs, ir.nodes[item.right].first, tail, code, rest, fuel - 1, work, out, width);
        out.append(", ");
        if item.third >= 0 {
            let other = ir.nodes[item.third];
            if other.kind != N_BLOCK { reject(ir, other, "expected a walk else block"); }
            emit_walk_actions(ir, f, bs, other.first, tail, code, rest, fuel - 1, work, out, width);
        } else { emit_walk_actions(ir, f, bs, -1, tail, code, rest, fuel - 1, work, out, width); }
        code.resize(saved, 0);
        out.push(')');
    } else if item.kind == N_RETURN {
        if tail.nested {
            if item.next >= 0 || work.inner_return != id { reject(ir, item, "expected one return in a nested walk"); }
            out.append("S.bit(True{})");
        } else { emit_result(c, id, work, out); }
    } else if item.kind == N_BREAK {
        if item.next >= 0 || item.symbol != tail.loop_id { reject(ir, item, "invalid break target"); }
        out.append(code[tail.helper..tail.finish]);
    } else if item.kind == N_CONTINUE {
        if item.next >= 0 || item.symbol != tail.loop_id || !(tail.free || moved) {
            reject(ir, item, "expected a continue to the current walk");
        }
        emit_recur(c, tail, code, work, out);
    } else {
        let jumps = item.next >= 0 && ir.nodes[item.next].kind == N_CONTINUE;
        let last = jumps || (item.next < 0 && after < 0);
        if item.kind != N_ASSIGN || (!tail.free && (moved || (item.integer != 36 && (last || item.integer != 27)))) {
            reject(ir, item, "expected a cursor update");
        }
        out.append("S.bind(");
        let update = local_assignment(c, item, -1, work, out);
        if last && !tail.free {
            if jumps {
                let jump = ir.nodes[item.next];
                if jump.symbol != tail.loop_id || jump.next >= 0 {
                    reject(ir, jump, "expected a continue to the current walk");
                }
            }
            if update.symbol != c.bindings[tail.pos].symbol { reject(ir, item, "unexpected cursor update"); }
            out.append(str(", +next => ", code[..tail.helper], "(n"));
            for i in tail.pos { out.append(str(", v", i)); }
            out.append(", next");
            flag_args(work.shared, true, false, out);
            out.append("))");
            return;
        }
        var known = false;
        for i in tail.states { if update.symbol == c.bindings[tail.pos + i].symbol { known = true; } }
        if !known || tail.range { reject(ir, item, "unexpected loop update"); }
        out.append(str(", +v", c.bindings.len, " => "));
        bs.push(update);
        emit_walk_actions(ir, f, bs, item.next, tail, code, after, fuel - 1, work, out, size);
        bs.pop();
        out.push(')');
    }
}

// Find the first row read at the cursor. It names the table that bounds
// the walk.
recursive fn cursor_row(ir: IR, first: i64, symbol: i64, fuel: i64) -> i64 {
    var id = first;
    var left = fuel;
    while id >= 0 && left > 0 {
        let n = ir.nodes[id];
        if n.kind == N_INDEX && n.right >= 0 && ir.nodes[n.right].kind == N_NAME && ir.nodes[n.right].symbol == symbol {
            return id;
        }
        for part in [n.first, n.left, n.right, n.third] {
            if part >= 0 {
                let found = cursor_row(ir, part, symbol, left - 1);
                if found >= 0 { return found; }
            }
        }
        id = n.next;
        left -= 1;
    }
    return -1;
}

// Write a loop as a function of its remaining visits and all locals in
// scope. The caller supplies the budget and the initial values.
fn emit_visits(c: Context, helper: const u8[:], test: i64, body: i64, finish: i64, tail: WalkTail, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    var bindings: Binding[>..] = [];
    bindings.append(c.bindings);
    out.append(str("def ", helper, "(fuel: Nat"));
    loop_signature(work.shared, bindings.len, out, true);
    out.append("  match fuel:\n    case 0n:\n      S.Fault{}\n    case 1n++n:\n      S.choose(");
    if tail.range { out.append(str("S.binary(S.SignedLt{}, S.Exact{}, v", tail.pos, ", v", tail.pos + 1, ")")); }
    else { expr(c, test, work, out); }
    out.append(", ");
    var code: u8[>..] = [];
    code.append(helper);
    if tail.nested { code.append("S.bit(False{})"); } else { emit_walk_finish(c, finish, work, code); }
    let end = WalkTail { tail.loop_id, tail.pos, helper.len, code.len, tail.states, tail.free, tail.range, tail.nested };
    emit_walk_actions(ir, c.function, bindings, body, end, code, -1, ir.nodes.len, work, out);
    out.append(", ");
    out.append(code[end.helper..end.finish]);
    out.append(")\n\n");
}

fn emit_inner_walk(c: Context, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let decl = ir.nodes[work.inner_walk];
    let test = ir.nodes[decl.next];
    var bindings: Binding[>..] = [];
    bindings.append(work.inner);
    bindings.push(Binding { decl.symbol, decl.ty });
    var helper: u8[>..] = [];
    inner_name(work, helper);
    emit_visits(Context { ir, bindings, c.function, -1 }, helper, test.left, ir.nodes[test.right].first, -1,
                WalkTail { decl.next, bindings.len - 1, 0, 0, 1, false, false, true }, work, out);
}

// A loop over integers, either a half-open range or a while loop with
// two mutable locals. It has 65 rounds, enough to halve any i64 range.
// S.held returns the limit and keeps a proof from opening every round.
fn emit_rounds(c: Context, first: i64, start: i64, close: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let item = ir.nodes[first];
    let range = item.kind == N_FOR;
    let loop_node = if range { item } else { ir.nodes[ir.nodes[item.next].next] };
    let loop_id = if range { first } else { ir.nodes[item.next].next };
    if c.cell >= 0 || work.revising || c.function.left < 0 || ir.nodes[c.function.left].next >= 0 ||
       loop_node.ty != 0 || loop_node.third >= 0 || loop_node.next < 0 || loop_node.right < 0 ||
       ir.nodes[loop_node.right].kind != N_BLOCK { reject(ir, loop_node, "expected a read-only loop over integers"); }
    var bindings: Binding[>..] = [];
    bindings.append(c.bindings);
    let pos = bindings.len;
    var seeds: u8[>..] = [];
    if range {
        let name = ir.nodes[next_required(ir, loop_node.first, N_BINDING, loop_node)];
        let source = ir.nodes[next_required(ir, loop_node.left, N_RANGE, loop_node)];
        if name.ty != I64 || name.symbol < 0 || name.next >= 0 || name.left >= 0 || name.right >= 0 ||
           source.ty != I64 || source.integer != 17 || source.left < 0 || source.right < 0 ||
           ir.nodes[source.left].ty != I64 || ir.nodes[source.right].ty != I64 {
            reject(ir, loop_node, "expected a half-open i64 range");
        }
        for part in [source.left, source.right] { seeds.append(", "); expr(c, part, work, seeds); }
        bindings.push(Binding { name.symbol, I64 });
        bindings.push(Binding { -1, I64 });
    } else {
        for decl in [item, ir.nodes[item.next]] {
            if decl.ty != I64 || decl.symbol < 0 || (decl.flags & (F_VAR | F_MULTI)) != F_VAR || decl.right < 0 ||
               ir.nodes[decl.right].ty != I64 { reject(ir, decl, "expected a mutable i64 local"); }
            seeds.append(", ");
            expr(c, decl.right, work, seeds);
        }
        bindings.push(Binding { item.symbol, I64 });
        bindings.push(Binding { ir.nodes[item.next].symbol, I64 });
        if loop_node.left < 0 || ir.nodes[loop_node.left].ty != BOOL { reject(ir, loop_node, "expected a loop test"); }
    }
    work.arithmetic = true;
    var helper: u8[>..] = [];
    helper.append(str("rounds", work.ordinal, "_", work.rounds));
    work.rounds += 1;
    out.append(str(helper, "("));
    for i in pos { out.append(str("S.held(v", i, ",")); }
    out.append("65n");
    for i in pos { out.push(')'); }
    for i in pos { out.append(str(", v", i)); }
    out.append(seeds);
    flag_args(work.shared, true, false, out);
    for i in close + 1 { out.push(')'); }
    var entry: u8[>..] = [];
    entry.append(out[start..]);
    out.resize(start, 0);
    emit_visits(Context { ir, bindings, c.function, -1 }, helper, loop_node.left, ir.nodes[loop_node.right].first,
                loop_node.next, WalkTail { loop_id, pos, 0, 0, 2, true, range, false }, work, out);
    out.append(entry);
}

// Preserve the first (possibly masked) word separately from the reload
// at the end of each trip. The cursor and current word are both live on
// the backedge. Neither the reload nor the increment runs on a hit.
fn emit_word_scan(c: Context, decl: Node, start: i64, close: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let loop_node = scan_node(ir, decl.next, N_LOOP);
    let body = scan_node(ir, loop_node.right, N_BLOCK);
    let hit = scan_node(ir, body.first, N_IF);
    let advance = scan_node(ir, hit.next, N_ASSIGN);
    let done = scan_node(ir, advance.next, N_IF);
    let reload = scan_node(ir, done.next, N_ASSIGN);
    let group = scan_node(ir, advance.left, N_NAME);
    let increase = scan_node(ir, advance.right, N_INTEGER);
    let words = scan_node(ir, reload.left, N_NAME);
    let row = scan_node(ir, reload.right, N_INDEX);
    let selected = scan_node(ir, hit.right, N_BLOCK);
    let found = scan_node(ir, selected.first, N_VARIABLE);
    let exhausted = scan_node(ir, done.right, N_BLOCK);
    if c.cell >= 0 || work.ordinal != 0 || work.walks > 0 || work.revising ||
       ir.nodes[c.function.left].ty != I64 || ir.nodes[c.function.left].next >= 0 ||
       decl.ty != U64 || decl.symbol < 0 || (decl.flags & (F_VAR | F_MULTI)) != F_VAR ||
       decl.right < 0 || ir.nodes[decl.right].ty != U64 || loop_node.ty != 0 ||
       loop_node.left >= 0 || loop_node.first >= 0 || loop_node.third >= 0 || loop_node.next >= 0 ||
       hit.left < 0 || hit.third >= 0 || hit.ty != 0 || ir.nodes[hit.left].ty != BOOL ||
       done.left < 0 || done.third >= 0 || done.ty != 0 || ir.nodes[done.left].ty != BOOL ||
       group.ty != I64 || group.symbol < 0 || advance.integer != 26 || increase.integer != 1 ||
       reload.next >= 0 || reload.integer != 36 || !counter(words, decl.symbol, U64) ||
       row.left < 0 || row.right < 0 || !counter(ir.nodes[row.right], group.symbol) ||
       found.symbol < 0 || found.ty != I64 || found.right < 0 || ir.nodes[found.right].ty != I64 ||
       (found.flags & (F_VAR | F_MULTI)) != 0 { reject(ir, loop_node, "expected a terminal table word scan"); }
    let record, field = table_member(c, ir.nodes[row.left], work);
    let cursor = latest(c.bindings, group.symbol);
    if record != 0 || cursor < 0 || ir.nodes[c.function.first].next < 0 ||
       ir.nodes[ir.nodes[c.function.first].next].ty != I64 ||
       ir.nodes[ir.nodes[c.function.first].next].next >= 0 {
        reject(ir, group, "expected a single table owner, an i64 input and a local cursor");
    }
    // Resolve every operand again in the scope of the three live values.
    var bs: Binding[>..] = [];
    bs.push(c.bindings[record]);
    bs.push(c.bindings[cursor]);
    bs.push(Binding { decl.symbol, decl.ty });
    out.append("S.bind(");
    expr(c, decl.right, work, out);
    out.append(str(", +word => walk(S.visits(S.member(v0, ", field, "n)), v0, v", cursor, ", word"));
    flag_args(work.shared, true, false, out);
    for i in close + 2 { out.push(')'); }
    var entry: u8[>..] = [];
    entry.append(out[start..]);
    out.resize(start, 0);
    out.append("def walk(fuel: Nat");
    loop_signature(work.shared, bs.len, out, true);
    out.append("  match fuel:\n    case 0n: S.Fault{}\n    case 1n+n:\n      S.choose(");
    let active = Context { ir, bs, c.function, -1 };
    expr(active, hit.left, work, out);
    out.append(", S.bind(");
    expr(active, found.right, work, out);
    out.append(str(", +v", bs.len, " => "));
    bs.push(Binding { found.symbol, found.ty });
    emit_result(Context { ir, bs, c.function, -1 }, found.next, work, out);
    bs.pop();
    out.append("), S.bind(");
    let next = local_assignment(Context { ir, bs, c.function, -1 }, advance, -1, work, out);
    out.append(str(", +v", bs.len, " => S.choose("));
    bs.push(next);
    let updated = Context { ir, bs, c.function, -1 };
    expr(updated, done.left, work, out);
    out.append(", ");
    emit_result(updated, exhausted.first, work, out);
    out.append(", S.bind(");
    let change = local_assignment(updated, reload, -1, work, out);
    if change.symbol != decl.symbol { reject(ir, reload, "wrong word assignment"); }
    out.append(", +word => walk(n, v0, v3, word");
    flag_args(work.shared, true, false, out);
    out.append(")))))\n\n");
    out.append(entry);
    out.append("\n\n");
}

// A terminal while follows a table link. A terminal loop may instead
// load an integer at the cursor and use that local in its exit test.
// In either form the table length is only an unrolling budget.
// The answer or the guarded returns after a walk see the cursor at its
// exit. Bind each local once, on the path that reaches it.
// Each write sees the receiver left by the one before it. The last one
// is the result, so a single write is not bound to a name.
fn emit_writes(c: Context, first: i64, receiver: i64, work: Work&, out: u8[>..]&, single: bool = false) {
    let ir = c.ir;
    let owner = ir.nodes[c.function.first];
    var locals: Binding[>..] = [];
    locals.append(c.bindings);
    var live = receiver;
    var closers = 0;
    var at = first;
    while at >= 0 {
        let item = ir.nodes[at];
        let last = single || item.next < 0;
        if item.ty != 0 || item.coerced >= 0 { reject(ir, item, "expected a void table write"); }
        if !last { out.append("S.chain("); }
        edit_column(Context { ir, locals, c.function, -1 }, item, work, out, live);
        if last { break; }
        live = locals.len;
        out.append(str(", +v", live, " => "));
        locals.push(Binding { owner.symbol, owner.ty });
        closers += 1;
        at = item.next;
    }
    for i in closers { out.push(')'); }
}

// A walk in a block can also fall off the end of that block. A mark for
// `resume` then stands for the statements that follow. `fill_walk`
// replaces it, because those statements can hold another walk.
fn emit_walk_finish(c: Context, first: i64, work: Work&, out: u8[>..]&, resume: i64 = -1) {
    let ir = c.ir;
    var locals: Binding[>..] = [];
    locals.append(c.bindings);
    var at = first;
    var closers = 0;
    var fuel = ir.nodes.len;
    while at >= 0 && ir.nodes[at].kind != N_RETURN && fuel > 0 {
        let item = ir.nodes[at];
        let inner = Context { ir, locals, c.function, -1 };
        let owner = ir.nodes[c.function.first];
        if finish_write(ir, item, owner.symbol) {
            if !work.revising { reject(ir, item, "expected a write to the exclusive receiver after a walk"); }
            let live = latest(locals, owner.symbol);
            out.append("S.chain(");
            if item.kind == N_IF {
                if item.ty != 0 || item.coerced >= 0 || item.left < 0 || ir.nodes[item.left].ty != BOOL {
                    reject(ir, item, "expected a boolean guard on a table write");
                }
                out.append("S.choose(");
                expr(inner, item.left, work, out);
                out.append(", ");
                emit_writes(inner, ir.nodes[item.right].first, live, work, out);
                out.append(str(", v", live, ")"));
            } else { emit_writes(inner, at, live, work, out, true); }
            out.append(str(", +v", locals.len, " => "));
            locals.push(Binding { owner.symbol, owner.ty });
        } else if item.kind == N_VARIABLE {
            if item.right < 0 || item.symbol < 0 || (item.flags & (F_VAR | F_MULTI)) != 0 ||
               item.ty != ir.nodes[item.right].ty { reject(ir, item, "expected an immutable local after a walk"); }
            out.append("S.bind(");
            expr(inner, item.right, work, out);
            out.append(str(", +v", locals.len, " => "));
            locals.push(Binding { item.symbol, item.ty });
        } else {
            if item.kind != N_IF || item.ty != 0 || item.left < 0 || ir.nodes[item.left].ty != BOOL ||
               item.third >= 0 || item.right < 0 || ir.nodes[item.right].kind != N_BLOCK {
                reject(ir, item, "expected a returning guard after a walk");
            }
            let answer = ir.nodes[item.right].first;
            if answer < 0 || ir.nodes[answer].kind != N_RETURN || ir.nodes[answer].next >= 0 {
                reject(ir, item, "expected a single return in a guard after a walk");
            }
            out.append("S.choose(");
            expr(inner, item.left, work, out);
            out.append(", ");
            emit_result(inner, answer, work, out);
            out.append(", ");
        }
        closers += 1;
        fuel -= 1;
        at = item.next;
    }
    if at < 0 && resume >= 0 {
        out.append(str("@", resume, ";"));
        for i in closers { out.push(')'); }
        return;
    }
    if at < 0 || ir.nodes[at].kind != N_RETURN || ir.nodes[at].next >= 0 {
        reject(ir, c.function, "missing return after a walk");
    }
    emit_result(Context { ir, locals, c.function, -1 }, at, work, out);
    for i in closers { out.push(')'); }
}

//
// With `inside`, the walk ends a block of a function that is not
// complete yet. The caller goes on with the text after the helper.
fn emit_walk(c: Context, decl: Node, start: i64, close: i64, work: Work&, out: u8[>..]&, inside: bool = false, resume: i64 = -1) {
    let ir = c.ir;
    let test = ir.nodes[decl.next];
    let probe = test.kind == N_LOOP;
    let widen = !probe && decl.ty == I64 && decl.left >= 0 && ir.nodes[decl.left].ty == I64 &&
                decl.right >= 0 && ir.nodes[decl.right].ty == I32;
    if c.cell >= 0 || ir.nodes[c.function.left].next >= 0 || (decl.ty != I64 && (probe || decl.ty != I32)) ||
       decl.right < 0 || (decl.flags & F_MULTI) != 0 || decl.symbol < 0 || (!widen && ir.nodes[decl.right].ty != decl.ty) ||
       test.right < 0 || test.third >= 0 || ir.nodes[test.right].kind != N_BLOCK ||
       ir.nodes[test.right].first < 0 { reject(ir, decl, "expected a terminal table walk"); }
    let item = ir.nodes[ir.nodes[test.right].first];
    if probe {
        if test.left >= 0 || test.next >= 0 || item.kind != N_VARIABLE ||
           (item.flags & (F_VAR | F_MULTI)) != 0 || item.symbol < 0 || item.right < 0 ||
           item.next < 0 || !scalar_element(item.ty) || item.ty != ir.nodes[item.right].ty {
            reject(ir, test, "expected a terminal probe with an integer load");
        }
    } else if test.kind != N_WHILE || test.left < 0 || ir.nodes[test.left].ty != BOOL || (test.next < 0 && resume < 0) {
        reject(ir, test, "expected a terminal while and final return");
    }
    let borrow = !probe && item.kind == N_VARIABLE && item.right >= 0 &&
                 row_value(ir, ir.nodes[item.right]) >= 0;
    if borrow && (item.next < 0 || item.symbol < 0 || item.right < 0 || (item.flags & (F_VAR | F_MULTI)) != 0 ||
                  item.ty != ir.nodes[item.right].ty || row_value(ir, ir.nodes[item.right]) < 0) {
        reject(ir, item, "expected a const row borrow at the cursor");
    }
    var test_at = if probe || borrow { item.next } else { ir.nodes[test.right].first };
    let scoped = !probe && !borrow && item.kind == N_VARIABLE;
    if scoped {
        var fuel = ir.nodes.len;
        while test_at >= 0 && ir.nodes[test_at].kind == N_VARIABLE && fuel > 0 {
            test_at = ir.nodes[test_at].next;
            fuel -= 1;
        }
    }
    if test_at < 0 { reject(ir, item, "missing walk exit test"); }
    let first = ir.nodes[test_at];
    let guarded = first.kind == N_IF;
    // The cursor can also move before the tests, and a statement can
    // contain another walk.
    let staged = !probe && (advances(ir, item, decl.symbol) || nested_walk(ir, ir.nodes[test.right].first));
    if !staged && (((probe || borrow || scoped) && !guarded) || (guarded && (first.right < 0 || first.left < 0 || ir.nodes[first.left].ty != BOOL ||
        first.next < 0 || (!(scoped || borrow) && first.third >= 0) || ir.nodes[first.right].kind != N_BLOCK))) {
        reject(ir, first, "expected a test and an early return");
    }
    let choice = if guarded && first.next >= 0 { ir.nodes[first.next] } else { first };
    let body = ir.nodes[test.right].first;
    let child = if guarded && first.right >= 0 { ir.nodes[first.right].first } else { -1 };
    let copied = scoped && item.right >= 0 && ir.nodes[item.right].kind == N_INDEX &&
                 item.ty >= 0 && ir.types[item.ty].kind == 8;
    let branching = staged || (scoped || borrow) && guarded &&
        ((choice.kind != N_ASSIGN && choice.third < 0) || first.third >= 0 ||
         (child >= 0 && (ir.nodes[child].kind == N_BREAK ||
          (ir.nodes[child].kind == N_IF && ir.nodes[child].third >= 0))) ||
         (choice.kind == N_ASSIGN && (borrow || copied)));
    var row = Node { .. };
    var change = Node { .. };
    var link = Node { .. };
    let descending = !probe && !scoped && !borrow && guarded &&
                     choice.kind == N_ASSIGN && (choice.integer == 35 || choice.integer == 27);
    if descending {
        let gate = scan_node(ir, test.left, N_BINARY);
        let compare = scan_node(ir, first.left, N_BINARY);
        let zero = scan_node(ir, gate.right, N_INTEGER);
        if decl.ty != I64 || (decl.flags & F_VAR) == 0 || choice.ty != 0 ||
           choice.left < 0 || !counter(ir.nodes[choice.left], decl.symbol) ||
           (choice.integer == 35 && choice.right >= 0) || choice.first >= 0 || choice.third >= 0 || choice.next >= 0 ||
           gate.integer != 42 || gate.left < 0 || !counter(ir.nodes[gate.left], decl.symbol) ||
           zero.ty != I64 || zero.integer != 0 {
            reject(ir, choice, "expected a nonnegative cursor and one decrement after the read");
        }
        if choice.integer == 27 {
            let amount = scan_node(ir, choice.right, N_INTEGER);
            if amount.ty != I64 || amount.integer != 1 { reject(ir, amount, "expected a unit decrement"); }
        }
        var access = compare.left;
        if access >= 0 && ir.nodes[access].kind == N_CAST { access = ir.nodes[access].left; }
        if access >= 0 && ir.nodes[access].kind == N_MEMBER {
            row = scan_node(ir, ir.nodes[access].left, N_INDEX);
            check_row(ir, row);
        } else {
            row = scan_node(ir, access, N_INDEX);
            if !scalar_element(row.ty) { reject(ir, row, "expected a scalar table read"); }
        }
    } else if branching {
        if item.right < 0 || work.revising { reject(ir, item, "expected a read-only cursor load"); }
        let load = ir.nodes[item.right];
        if load.kind == N_INDEX { row = load; }
        else if (load.kind == N_MEMBER || load.kind == N_UNARY) && load.left >= 0 {
            row = ir.nodes[load.left];
        } else { reject(ir, item, "expected a row at the cursor"); }
    } else {
        if borrow && (choice.kind != N_IF || choice.next >= 0 || choice.left < 0 || ir.nodes[choice.left].ty != BOOL ||
                      choice.right < 0 || choice.third < 0 || ir.nodes[choice.right].kind != N_BLOCK ||
                      ir.nodes[choice.third].kind != N_BLOCK || ir.nodes[choice.right].first < 0) {
            reject(ir, choice, "expected a conditional link or return");
        }
        change = if borrow { ir.nodes[ir.nodes[choice.right].first] } else { choice };
        if change.kind != N_ASSIGN || change.integer != 36 || change.next >= 0 ||
           change.left < 0 || !counter(ir.nodes[change.left], decl.symbol, decl.ty) || change.right < 0 {
            reject(ir, change, "expected a cursor assignment");
        }
        link = ir.nodes[change.right];
        if !probe && (link.kind != N_MEMBER || link.left < 0) { reject(ir, link, "expected a table link"); }
        row = if probe { ir.nodes[item.right] } else if borrow {
            ir.nodes[ir.nodes[item.right].left]
        } else { ir.nodes[link.left] };
    }
    if !probe && !descending { check_row(ir, row); }
    // A receiver query between the test and the link may write back a
    // memo. Resume with the receiver it returns, before loading the link.
    let querying = work.revising && guarded && !scoped && !borrow && !probe && !descending &&
                   returns_receiver(ir, c.function, first.left);
    var at = row;
    if querying && row.kind == N_INDEX && row.right >= 0 && ir.nodes[row.right].kind == N_MEMBER {
        // cursor -> row -> link -> cursor. The link table bounds the
        // number of steps because each link leads to a single cursor.
        at = scan_node(ir, ir.nodes[row.right].left, N_INDEX);
        check_row(ir, at);
    }
    if at.kind != N_INDEX || at.right < 0 || row.left < 0 || !counter(ir.nodes[at.right], decl.symbol, decl.ty) {
        reject(ir, row, "expected cursor index");
    }
    let record, field = table_member(c, ir.nodes[row.left], work);
    var bindings: Binding[>..] = [];
    bindings.append(c.bindings);
    let pos = bindings.len;
    bindings.push(Binding { decl.symbol, decl.ty });
    let active = Context { ir, bindings, c.function, -1 };

    out.append("S.bind(");
    if widen { out.append("S.widen32("); }
    expr(c, decl.right, work, out);
    if widen { out.push(')'); }
    var helper: u8[>..] = [];
    helper.append("walk");
    if work.ordinal != 0 { helper.append(str(work.ordinal)); }
    // Walks on different paths need different names.
    // The helper of an inner walk is only written for one of them.
    if work.walks > 0 && work.inner_walk >= 0 { reject(ir, item, "expected no walk after a nested walk"); }
    if work.walks > 0 { helper.append(str("_", work.walks)); }
    work.walks++;
    out.append(str(", +v", pos, " => ", helper, "(S.visits("));
    table_name(record, field, out); out.push(')');
    for i in bindings.len { out.append(str(", v", i)); }
    flag_args(work.shared, true, false, out);
    for i in close + 2 { out.push(')'); }
    var entry: u8[>..] = [];
    entry.append(out[start..]);
    out.resize(start, 0);
    out.append(str("def ", helper, "(fuel: Nat"));
    loop_signature(work.shared, bindings.len, out, true);
    // Several branches can use the remaining fuel, but a single
    // execution takes only one of those edges.
    out.append("  match fuel:\n    case 0n:\n      S.Fault{}\n    case 1n+");
    if branching { out.push('+'); }
    out.append("n:\n      S.choose(");
    if probe { out.append("S.bit(True{})"); } else { expr(active, test.left, work, out); }
    out.append(", ");
    if branching {
        // The helper name and final answer are fixed. Save the fallthrough
        // text for each pending branch after them, then pop on return.
        var code: u8[>..] = [];
        code.append(helper);
        emit_walk_finish(active, test.next, work, code, resume);
        let tail = WalkTail { decl.next, pos, helper.len, code.len };
        emit_walk_actions(ir, c.function, bindings, body, tail, code, -1, ir.nodes.len, work, out);
        out.append(", ");
        out.append(code[tail.helper..tail.finish]);
        out.append(")\n\n");
        if work.inner_walk >= 0 {
            var outer: u8[>..] = [];
            outer.append(out[start..]);
            out.resize(start, 0);
            emit_inner_walk(c, work, out);
            out.append(outer);
        }
        out.append(entry);
        if !inside { out.append("\n\n"); }
        return;
    }
    if borrow {
        // Factor the two exits into one stop test and one result. These
        // repeated reads are of the same const row at the original cursor.
        var inner: Binding[>..] = [];
        inner.append(bindings);
        inner.push(Binding { item.symbol, item.ty });
        let nested = Context { ir, inner, c.function, -1 };
        if local_row(nested, link) != bindings.len { reject(ir, link, "expected link in the current row"); }
        var bind_row: u8[>..] = [];
        bind_row.append("S.bind(");
        expr(active, item.right, work, bind_row);
        bind_row.append(str(", +v", bindings.len, " => "));
        out.append("S.choose(");
        out.append(bind_row);
        out.append("S.choose(");
        expr(nested, first.left, work, out);
        out.append(", S.bit(True{}), S.invert(");
        expr(nested, choice.left, work, out);
        out.append("))), ");
        out.append(bind_row);
        out.append("S.choose(");
        expr(nested, first.left, work, out);
        out.append(", ");
        emit_result(nested, ir.nodes[first.right].first, work, out);
        out.append(", ");
        emit_result(nested, ir.nodes[choice.third].first, work, out);
        out.append(")), S.bind(");
        out.append(bind_row);
        let next = local_assignment(nested, change, -1, work, out);
        if next.symbol != decl.symbol { reject(ir, change, "unexpected loop update"); }
        out.push(')');
    } else {
        if querying {
            var inner: Binding[>..] = [];
            inner.append(bindings);
            out.append("S.chain(");
            emit_query(active, first.left, work, out);
            let test_slot = open_answer(inner, ir.nodes[c.function.first], out);
            let revised = Context { ir, inner, c.function, -1 };
            out.append(str("S.choose(S.first(v", test_slot, "), "));
            emit_result(revised, ir.nodes[first.right].first, work, out);
            out.append(", S.bind(");
            let next = local_assignment(revised, change, -1, work, out);
            if next.symbol != decl.symbol { reject(ir, change, "unexpected loop update"); }
            out.append(str(", +next => ", helper, "(n"));
            // A query before the loop leaves a second binding of the
            // receiver. No slot may keep the table from an earlier visit.
            let receiver = ir.nodes[c.function.first].symbol;
            let owner = latest(inner, receiver);
            for i in pos { out.append(str(", v", if inner[i].symbol == receiver { owner } else { i })); }
            out.append(", next");
            flag_args(work.shared, true, false, out);
            out.append("))))), ");
            emit_result(active, test.next, work, out);
            out.append(")\n\n");
            out.append(entry);
            out.append("\n\n");
            return;
        }
        if guarded {
            out.append("S.choose(");
            var answer = ir.nodes[first.right].first;
            if scoped {
                answer = emit_walk_exit(active, ir.nodes[test.right].first, test_at, work, out);
            } else if probe {
                var inner: Binding[>..] = [];
                inner.append(bindings);
                inner.push(Binding { item.symbol, item.ty });
                out.append("S.bind(");
                expr(active, item.right, work, out);
                out.append(str(", +v", bindings.len, " => "));
                expr(Context { ir, inner, c.function, -1 }, first.left, work, out);
                out.push(')');
            } else { expr(active, first.left, work, out); }
            out.append(", ");
            if answer >= 0 && ir.nodes[answer].kind == N_BREAK {
                // A break continues with the statements after the loop.
                if ir.nodes[answer].symbol != decl.next || ir.nodes[answer].next >= 0 || probe {
                    reject(ir, ir.nodes[answer], "expected a break from the current walk");
                }
                emit_walk_finish(active, test.next, work, out, resume);
            } else { emit_result(active, answer, work, out); }
            out.append(", ");
        }
        out.append("S.bind(");
        if descending {
            work.arithmetic = true;
            out.append(str("S.calculate(S.Minus{}, False{}, S.Exact{}, v", pos, ", S.word(1n))"));
        } else {
            let next = local_assignment(active, change, -1, work, out);
            if next.symbol != decl.symbol { reject(ir, change, "unexpected loop update"); }
        }
    }
    out.append(str(", +next => ", helper, "(n"));
    for i in pos { out.append(str(", v", i)); }
    out.append(", next");
    flag_args(work.shared, true, false, out);
    out.append("))");
    if guarded { out.push(')'); }
    out.append(", ");
    if probe { out.append("S.Fault{}"); } else { emit_walk_finish(active, test.next, work, out, resume); }
    out.append(")\n\n");
    out.append(entry);
    if !inside { out.append("\n\n"); }
}

// Replace each mark for `resume` by the text behind the last `\x01`.
fn fill_walk(resume: i64, start: i64, out: u8[>..]&) {
    var cut = out.len - 1;
    while out[cut] != 1 { cut--; }
    var tail: u8[>..] = [];
    tail.append(out[cut + 1..]);
    out.resize(cut, 0);
    var mark: u8[>..] = [];
    mark.append(str("@", resume, ";"));
    var text: u8[>..] = [];
    var i = start;
    while i < out.len {
        var same = 0;
        while same < mark.len && i + same < out.len && out[i + same] == mark[same] { same++; }
        if same == mark.len {
            text.append(tail);
            i += mark.len;
        } else {
            text.push(out[i]);
            i += 1;
        }
    }
    out.resize(start, 0);
    out.append(text);
}

// A type query may either follow a direct child or scan a field list.
// Each recursive call decreases the type budget. Each new field list
// starts with the original node budget and decrements it only on a link.
fn emit_search(c: Context, loop_node: Node, start: i64, close: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let f = c.function;
    let first = ir.nodes[ir.nodes[f.right].first];
    let row = ir.nodes[row_value(ir, ir.nodes[first.right])];
    check_row(ir, row);
    if !counter(ir.nodes[row.right], c.bindings[1].symbol) || work.edges != 1 ||
       work.shared.len != 0 || loop_node.left < 0 || ir.nodes[loop_node.left].ty != BOOL ||
       loop_node.third >= 0 || loop_node.ty != 0 || loop_node.coerced >= 0 || loop_node.next < 0 {
        reject(ir, loop_node, "expected a child query followed by a guarded field search");
    }
    let type_owner, types = table_member(c, ir.nodes[row.left], work);
    let loop_body = ir.nodes[next_required(ir, loop_node.right, N_BLOCK, loop_node)];
    let item = ir.nodes[next_required(ir, loop_body.first, N_VARIABLE, loop_node)];
    let condition = ir.nodes[next_required(ir, item.next, N_IF, loop_node)];
    let change = ir.nodes[next_required(ir, condition.next, N_ASSIGN, loop_node)];
    let yes = ir.nodes[next_required(ir, condition.right, N_BLOCK, condition)];
    if item.symbol < 0 || item.right < 0 || item.ty != ir.nodes[item.right].ty ||
       (item.flags & (F_VAR | F_MULTI)) != 0 || row_value(ir, ir.nodes[item.right]) < 0 ||
       condition.left < 0 || ir.nodes[condition.left].ty != BOOL || condition.third >= 0 || condition.ty != 0 ||
       change.next >= 0 || change.integer != 36 || change.left < 0 || change.right < 0 {
        reject(ir, loop_node, "expected a checked row, an early return and a next link");
    }
    let index = ir.nodes[row_value(ir, ir.nodes[item.right])];
    check_row(ir, index);
    let owner, field = table_member(c, ir.nodes[index.left], work);
    let lhs = ir.nodes[change.left];
    let cursor = latest(c.bindings, lhs.symbol);
    let link = ir.nodes[change.right];
    if type_owner != 0 || owner != type_owner || types == field || cursor < 2 ||
       !counter(ir.nodes[index.right], lhs.symbol, lhs.ty) || (lhs.ty != I32 && lhs.ty != I64) ||
       link.kind != N_MEMBER || link.left < 0 || ir.nodes[link.left].kind != N_UNARY ||
       ir.nodes[link.left].left < 0 || ir.nodes[ir.nodes[link.left].left].symbol != item.symbol {
        reject(ir, change, "expected next link from the borrowed field row");
    }

    var prefix: u8[>..] = [];
    prefix.append(out[work.search..]);
    var heading: u8[>..] = [];
    heading.append(out[start..work.search]);
    out.resize(start, 0);
    var bs: Binding[>..] = [];
    // The scan's closure captures just the owner and the cursor.
    bs.push(c.bindings[0]);
    bs.push(c.bindings[cursor]);
    let slot = bs.len;
    bs.push(Binding { item.symbol, item.ty });
    let active = Context { ir, bs[..slot], f, -1 };
    let inner = Context { ir, bs, f, -1 };
    let child = "child: @+r: S.Value -> @+key: S.Value -> S.Value";
    let k = work.ordinal;
    out.append(str("def fields", k, "(+v0: S.Value, +v1: S.Value, ", child,
                   ", more: @+i: S.Value -> S.Value) -> S.Value:\n  S.choose("));
    expr(active, loop_node.left, work, out);
    var read: u8[>..] = [];
    read.append("S.bind(");
    expr(active, item.right, work, read);
    read.append(str(", +v", slot, " => "));
    out.append(",\n        S.choose(");
    out.append(read);
    work.child_row = item.symbol;
    expr(inner, condition.left, work, out);
    if work.edges != 2 { reject(ir, condition, "expected the second child query at the cursor"); }
    out.append("),\n          ");
    out.append(read);
    emit_result(inner, yes.first, work, out);
    out.append("),\n          S.bind(");
    out.append(read);
    let updated = local_assignment(inner, change, -1, work, out);
    if updated.symbol != lhs.symbol { reject(ir, change, "wrong field cursor"); }
    out.append("), more)),\n        ");
    emit_result(active, loop_node.next, work, out);
    out.append(str(")\n\ndef begin", k, "(+v0: S.Value, +v1: S.Value, ", child,
                   ", scan: @+i: S.Value -> S.Value) -> S.Value:\n"));
    out.append(prefix);
    out.append(str("scan(v", cursor, ")"));
    for i in close { out.push(')'); }
    // The first Visit holds the direct child and the entire field list.
    // Only a field backedge consumes a visit from the latter.
    out.append(str("\n\ndef search", k, "(plan: S.Schedule, +v0: S.Value, +v1: S.Value) -> S.Value:\n",
                   "  match plan:\n    case S.NoChild{}: S.seq(v0,S.seq(v1,S.Fault{}))\n",
                   "    case S.Query{S.Visit{sub,fields}}:\n      begin", k,
                   "(v0,v1,+r => +key => search", k, "(sub,r,key),+i => search", k, "(fields,v0,i))\n",
                   "    case S.Visit{sub,rest}:\n      fields", k,
                   "(v0,v1,+r => +key => search", k, "(sub,r,key),+i => search", k, "(rest,v0,i))\n",
                   "    case _: S.Fault{}\n\n"));
    out.append(heading);
    out.append(str("  search", k, "(S.schedule(S.visits(S.member(v0, ", types, "n)), 1n+S.visits(S.member(v0, ",
                   field, "n))), v0,v1)"));
}

// The first statement returns once the last parameter passes a literal.
// That literal fixes how many calls can nest, whatever the table holds.
fn depth_limit(ir: IR, id: i64, param: i64) -> i64 {
    if id >= 0 && ir.nodes[id].kind == N_IF && ir.nodes[id].third < 0 {
        var tests: i64[>..] = [ir.nodes[id].left];
        while tests.len > 0 {
            let at = tests.pop();
            if at < 0 || ir.nodes[at].kind != N_BINARY { continue; }
            let n = ir.nodes[at];
            if n.integer == 53 {
                tests.push(n.left);
                tests.push(n.right);
            } else if n.integer == 40 && counter(ir.nodes[n.left], param) && ir.nodes[n.right].kind == N_INTEGER &&
                      ir.nodes[n.right].ty == I64 && ir.nodes[n.right].integer >= 0 && ir.nodes[n.right].integer <= 1024 {
                return ir.nodes[n.right].integer + 2;
            }
        }
    }
    return -1;
}

// Name every binding in [from, to), with types or as plain arguments.
fn nested_values(from: i64, to: i64, typed: bool, out: u8[>..]&) {
    var i = from;
    while i < to {
        out.append(if typed { str(", +v", i, ": S.Value") } else { str(", v", i) });
        i += 1;
    }
}

// The locals of one call: every binding up to the walk, and its cursor.
fn walk_locals(ir: IR, first: i64) -> i64 {
    var id = first;
    var count = 0;
    while id >= 0 && ir.nodes[id].kind != N_WHILE {
        if ir.nodes[id].kind == N_VARIABLE { count += 1; }
        id = ir.nodes[id].next;
    }
    return count;
}

// Calls nest inside a table walk and in the statements around it.
// Every call restarts the walk, so the schedule holds one full list of
// links for each depth. Query runs the statements before the walk. Visit
// runs one iteration, and keeps the locals of its own call.
fn emit_nested(c: Context, decl: Node, start: i64, close: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let f = c.function;
    let test = ir.nodes[decl.next];
    if work.shared.len != 0 || (decl.flags & F_MULTI) != 0 || decl.symbol < 0 || decl.right < 0 ||
       (decl.ty != I32 && decl.ty != I64) || ir.nodes[decl.right].ty != decl.ty ||
       test.left < 0 || ir.nodes[test.left].ty != BOOL || test.third >= 0 || test.next < 0 {
        reject(ir, decl, "expected a table walk before the final return");
    }
    let loop_body = ir.nodes[next_required(ir, test.right, N_BLOCK, test)];
    var prefix: u8[>..] = [];
    prefix.append(out[work.nest..]);
    var heading: u8[>..] = [];
    heading.append(out[start..work.nest]);
    out.resize(start, 0);
    var params = 0;
    var param = f.first;
    while param >= 0 { params += 1; param = ir.nodes[param].next; }
    let pos = c.bindings.len;
    var bs: Binding[>..] = [];
    bs.append(c.bindings);
    bs.push(Binding { decl.symbol, decl.ty });
    let active = Context { ir, bs, f, -1 };
    let k = work.ordinal;
    if work.locals != pos + 1 - params { reject(ir, decl, "expected plain locals before the walk"); }
    // A call before the walk shares the schedule of the calls below it.
    let before = work.edges;
    let shared = if before > 0 { "+" } else { "" };
    out.append(str("def nested", k, "(plan: S.Schedule, +v0: S.Value"));
    nested_values(1, pos + 1, true, out);
    out.append(str(") -> S.Value:\n  match plan:\n    case S.Query{S.Visit{", shared, "sub,rest}}:\n    "));
    for b in prefix {
        out.push(b);
        if b == 10 { out.append("    "); }
    }
    out.append("S.bind(");
    expr(c, decl.right, work, out);
    if work.edges != before { reject(ir, decl, "nested call in the first link of the walk"); }
    out.append(str(", +v", pos, " => nested", k, "(rest, v0"));
    nested_values(1, pos + 1, false, out);
    out.append("))");
    for i in close { out.push(')'); }
    out.append("\n    case S.Visit{+sub,rest}:\n      S.choose(");
    expr(active, test.left, work, out);
    out.append(", ");
    var at = loop_body.first;
    var guards = 0;
    while at >= 0 && ir.nodes[at].kind == N_IF {
        let early = ir.nodes[at];
        if early.left < 0 || ir.nodes[early.left].ty != BOOL || early.third >= 0 || early.ty != 0 {
            reject(ir, early, "expected an early return from the walk");
        }
        let answer = ir.nodes[next_required(ir, early.right, N_BLOCK, early)].first;
        out.append("S.choose(");
        expr(active, early.left, work, out);
        out.append(", ");
        emit_result(active, answer, work, out);
        out.append(",\n    ");
        guards += 1;
        at = early.next;
    }
    let change = ir.nodes[next_required(ir, at, N_ASSIGN, test)];
    if change.integer != 36 || change.next >= 0 || change.right < 0 || ir.nodes[change.right].kind != N_MEMBER ||
       ir.nodes[change.right].left < 0 {
        reject(ir, change, "expected the next cursor from a table column");
    }
    let row = ir.nodes[ir.nodes[change.right].left];
    check_row(ir, row);
    if !counter(ir.nodes[row.right], decl.symbol, decl.ty) { reject(ir, row, "expected a link at the cursor"); }
    let owner, field = table_member(c, ir.nodes[row.left], work);
    if owner != 0 { reject(ir, row, "expected a link table of the receiver"); }
    out.append("S.bind(");
    let updated = local_assignment(active, change, -1, work, out);
    if updated.symbol != decl.symbol { reject(ir, change, "wrong walk cursor"); }
    out.append(str(", +i => nested", k, "(rest, v0"));
    nested_values(1, pos, false, out);
    out.append(", i))");
    for i in guards { out.push(')'); }
    out.append(",\n    ");
    let inside = work.edges - before;
    emit_result(active, test.next, work, out);
    if inside == 0 || work.edges == inside { reject(ir, test, "expected nested calls in the walk and outside it"); }
    out.append(")\n    case _: S.Fault{}\n\n");
    out.append(heading);
    out.append(str("  nested", k, "(S.schedule(S.paced(S.visits(S.member(v0, ", field, "n)), ", work.limit,
                   "n), 1n+S.visits(S.member(v0, ", field, "n))), v0"));
    nested_values(1, params, false, out);
    for i in work.locals { out.append(", S.Fault{}"); }
    out.push(')');
}

// A bounded query with walks takes a stage and the visits left before
// its own parameters. The entry has the highest stage and each walk a
// lower one than the code that starts it, so a call goes down in calls,
// then in stages, then in visits. The number of walks and the locals that
// they keep are known at the end, so the code marks the places first.
let DEEP_ENTRY: u8 = 1;
let DEEP_WALK: u8 = 2;
let DEEP_PADS: u8 = 3;
let DEEP_BEGIN: u8 = 4;
let DEEP_END: u8 = 5;

// Close the statements of a query. The code after each open walk ends its
// section, and then come the statements before it.
fn close_statements(close: i64, opened: i64, marks: const i64[:], out: u8[>..]&) {
    var left = close;
    var i = opened;
    while i > 0 {
        i -= 1;
        for j in left - marks[i] { out.push(')'); }
        left = marks[i];
        out.append(")\n");
        out.push(DEEP_END);
    }
    for j in left { out.push(')'); }
}

// Copy the code outside the sections, or the section of one walk without
// the walks inside it.
fn walk_section(code: const u8[:], walk: i64, out: u8[>..]&) {
    var level: i64 = 0;
    var wanted: i64 = if walk < 0 { 0 } else { -1 };
    var i: i64 = 0;
    while i < code.len {
        let b = code[i];
        i++;
        if b == DEEP_BEGIN {
            level++;
            if walk >= 0 && code[i] as i64 == walk { wanted = level; }
            i++;
        } else if b == DEEP_END {
            if wanted == level && walk >= 0 { return; }
            level--;
        } else {
            if wanted == level { out.push(b); }
            // The operands of a mark are not marks.
            if (b == DEEP_WALK || b == DEEP_PADS) && i < code.len {
                if wanted == level { out.push(code[i]); }
                i++;
            }
        }
    }
}

fn fill_walks(work: const Work&, code: const u8[:], out: u8[>..]&) {
    var i: i64 = 0;
    while i < code.len {
        let b = code[i];
        i++;
        if b == DEEP_ENTRY {
            if work.child_walks > 0 {
                out.append(str(work.child_walks, "n, 0n, "));
                for j in work.walk_locals { out.append("S.Fault{}, "); }
            }
        } else if b == DEEP_WALK {
            out.append(str(work.child_walks - 1 - code[i], "n"));
            i++;
        } else if b == DEEP_PADS {
            for j in work.walk_locals - code[i] { out.append("S.Fault{}, "); }
            i++;
        } else { out.push(b); }
    }
}

// Call the walk with this index. The last local is the cursor.
fn deep_walk(work: Work&, walk: i64, fuel: const u8[:], params: i64, locals: i64, cursor: const u8[:], out: u8[>..]&) {
    out.append(str("deep", work.ordinal, "(1n+n, "));
    out.push(DEEP_WALK);
    out.push(walk as u8);
    out.append(", ");
    out.append(fuel);
    out.append(", ");
    for i in locals - 1 { out.append(str("v", params + i, ", ")); }
    out.append(cursor);
    out.append(", ");
    out.push(DEEP_PADS);
    out.push(locals as u8);
    for i in params {
        if i > 0 { out.append(", "); }
        out.append(str("v", i));
    }
    out.push(')');
}

// A guarded assignment can replace the initial cursor before the walk.
fn deep_loop(ir: IR, decl: Node) -> i64 {
    if decl.kind != N_VARIABLE || (decl.flags & F_VAR) == 0 || decl.next < 0 { return -1; }
    let next = ir.nodes[decl.next];
    if next.kind == N_WHILE { return decl.next; }
    if next.kind == N_IF && next.next >= 0 && ir.nodes[next.next].kind == N_WHILE { return next.next; }
    return -1;
}

// A walk over linked rows whose tests can call the query itself. The
// body binds locals, tests returning guards and follows a link. The
// statements after the walk belong to its last visit. Their code follows
// in the same section, which the caller closes.
fn emit_deep_walk(c: Context, decl: Node, loop_id: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let f = c.function;
    let test = ir.nodes[loop_id];
    if (decl.flags & F_MULTI) != 0 || decl.symbol < 0 || decl.right < 0 || (decl.ty != I32 && decl.ty != I64) ||
       ir.nodes[decl.right].ty != decl.ty || test.left < 0 || ir.nodes[test.left].ty != BOOL || test.third >= 0 ||
       test.right < 0 || ir.nodes[test.right].kind != N_BLOCK || c.cell >= 0 || work.child_walks >= 16 {
        reject(ir, decl, "expected a walk with a signed cursor in a recursive query");
    }
    var params: i64 = 0;
    var param = f.first;
    while param >= 0 { params += 1; param = ir.nodes[param].next; }
    let walk = work.child_walks;
    work.child_walks += 1;
    let pos = c.bindings.len;
    let locals = pos + 1 - params;
    if locals > work.walk_locals { work.walk_locals = locals; }
    var bs: Binding[>..] = [];
    bs.append(c.bindings);
    bs.push(Binding { decl.symbol, decl.ty });
    let active = Context { ir, bs, f, -1 };
    let edges = work.edges;
    if decl.next != loop_id { out.append("S.bind("); }
    out.append("S.bind(");
    expr(c, decl.right, work, out);
    out.append(str(", +v", pos, " => "));
    if decl.next != loop_id {
        var choices = 0;
        var at = decl.next;
        while at >= 0 {
            let choice = ir.nodes[at];
            if choices >= ir.nodes.len || choice.kind != N_IF || (choices > 0 && choice.next >= 0) ||
               choice.ty != 0 || choice.left < 0 || ir.nodes[choice.left].ty != BOOL ||
               choice.first >= 0 || choice.coerced >= 0 || choice.captures >= 0 || choice.right < 0 {
                reject(ir, choice, "expected a guard on the initial cursor");
            }
            let arm = ir.nodes[choice.right];
            if arm.kind != N_BLOCK || arm.ty != 0 || arm.first < 0 || arm.left >= 0 || arm.right >= 0 || arm.third >= 0 || arm.next >= 0 {
                reject(ir, arm, "expected the block of a cursor guard");
            }
            let change = ir.nodes[arm.first];
            if change.first >= 0 || change.third >= 0 || change.next >= 0 || change.integer != 36 {
                reject(ir, change, "expected one cursor assignment");
            }
            out.append("S.choose(");
            expr(active, choice.left, work, out);
            out.append(", ");
            let assigned = local_assignment(active, change, -1, work, out);
            if assigned.symbol != decl.symbol { reject(ir, change, "expected the initial cursor"); }
            out.append(", ");
            choices++;
            at = choice.third;
        }
        out.append(str("v", pos));
        for _ in choices { out.push(')'); }
        out.append(str("), +v", pos, " => "));
    }

    var code: u8[>..] = [];
    code.append("    case 1n+ +n ");
    code.push(DEEP_WALK);
    code.push(walk as u8);
    code.append(" 0n: S.Fault{}\n    case 1n+ +n ");
    code.push(DEEP_WALK);
    code.push(walk as u8);
    code.append(" 1n+fuel:\n      S.choose(");
    expr(active, test.left, work, code);
    if work.edges != edges { reject(ir, test, "recursive call outside the tests of a walk"); }
    var inner: Binding[>..] = [];
    inner.append(bs);
    var lets: u8[>..] = [];
    var closers: i64 = 0;
    var at = ir.nodes[test.right].first;
    let first = at;
    while at >= 0 && ir.nodes[at].kind == N_VARIABLE {
        let item = ir.nodes[at];
        if item.right < 0 || item.symbol < 0 || (item.flags & (F_VAR | F_MULTI)) != 0 || item.ty != ir.nodes[item.right].ty {
            reject(ir, item, "expected an immutable walk binding");
        }
        lets.append("S.bind(");
        expr(Context { ir, inner, f, -1 }, item.right, work, lets);
        lets.append(str(", +v", inner.len, " => "));
        inner.push(Binding { item.symbol, item.ty });
        closers++;
        at = item.next;
    }
    if work.edges != edges { reject(ir, test, "recursive call outside the tests of a walk"); }
    let visit = Context { ir, inner, f, -1 };
    code.append(", S.choose(");
    code.append(lets);
    var guards: i64 = 0;
    var answer: u8[>..] = [];
    while at >= 0 && ir.nodes[at].kind == N_IF {
        let early = ir.nodes[at];
        if early.left < 0 || ir.nodes[early.left].ty != BOOL || early.third >= 0 || early.ty != 0 || early.right < 0 ||
           ir.nodes[early.right].kind != N_BLOCK || early.next < 0 { reject(ir, early, "expected a returning guard in a walk"); }
        // The answer cannot depend on the locals of the visit.
        var result: u8[>..] = [];
        let calls = work.edges;
        emit_result(active, ir.nodes[early.right].first, work, result);
        if work.edges != calls { reject(ir, early, "recursive call in the answer of a walk"); }
        if guards > 0 && !same_code(result, answer) { reject(ir, early, "expected the same answer from every guard"); }
        answer.resize(0, 0);
        answer.append(result);
        let last = ir.nodes[early.next].kind != N_IF;
        if !last { code.append("S.choose("); }
        expr(visit, early.left, work, code);
        if !last { code.append(", S.bit(True{}), "); }
        guards++;
        at = early.next;
    }
    if guards == 0 || at < 0 { reject(ir, test, "expected a returning guard and the next cursor"); }
    for i in guards - 1 { code.push(')'); }
    for i in closers { code.push(')'); }
    code.append(", ");
    code.append(answer);
    code.append(",\n      S.bind(");
    code.append(lets);
    let change = ir.nodes[at];
    let calls = work.edges;
    if change.kind != N_ASSIGN || change.integer != 36 || change.next >= 0 { reject(ir, change, "expected the next cursor"); }
    let next = local_assignment(visit, change, -1, work, code);
    if next.symbol != decl.symbol || work.edges != calls { reject(ir, change, "expected the next cursor"); }
    for i in closers { code.push(')'); }
    code.append(", +next => ");
    deep_walk(work, walk, "fuel", params, locals, "next", code);
    code.append(")),\n      ");

    let owner, field = table_member(active, ir.nodes[ir.nodes[walk_index(ir, first, decl.symbol, decl.ty)].left], work);
    if owner != 0 { reject(ir, test, "expected a table of the receiver"); }
    deep_walk(work, walk, str("S.visits(S.member(v0, ", field, "n))"), params, locals, str("v", pos), out);
    out.push(')');

    out.push(DEEP_BEGIN);
    out.push(walk as u8);
    out.append(code);
}

// A query that marks the rows it has used in its last parameter. It tries
// each row up to a count of its record, and a call for one row sets the
// bit of that row. The rows bound the calls. Return the loop.
fn marked_rows(ir: IR, f: Node, first: i64) -> i64 {
    if (f.flags & 16) == 0 || f.first < 0 || f.left < 0 || ir.nodes[f.left].ty != BOOL || ir.nodes[f.left].next >= 0 ||
       !projected(ir, ir.nodes[f.first].ty) || ir.nodes[f.first].next < 0 { return -1; }
    var last = ir.nodes[f.first].next;
    var numbers: i64 = 1;
    while true {
        if ir.nodes[last].ty != I64 || numbers > 5 { return -1; }
        if ir.nodes[last].next < 0 { break; }
        last = ir.nodes[last].next;
        numbers += 1;
    }
    var id = first;
    while id >= 0 && ir.nodes[id].kind == N_IF { id = ir.nodes[id].next; }
    if id < 0 { return -1; }
    let rows = ir.nodes[id];
    if rows.kind != N_FOR || rows.left < 0 || ir.nodes[rows.left].kind != N_RANGE || rows.first < 0 || rows.right < 0 ||
       rows.next < 0 || ir.nodes[rows.next].kind != N_RETURN { return -1; }
    let bit = ir.nodes[ir.nodes[rows.right].first];
    if bit.kind != N_VARIABLE || bit.right < 0 || bit.next < 0 || ir.nodes[bit.next].kind != N_IF { return -1; }
    let skip = ir.nodes[bit.next];
    if skip.left < 0 || !continues(ir, skip) { return -1; }
    // (seen & bit) != 0
    let test = ir.nodes[skip.left];
    if test.kind != N_BINARY || test.integer != 38 || test.left < 0 { return -1; }
    let both = ir.nodes[test.left];
    if both.kind != N_BINARY || both.integer != 49 || !counter(ir.nodes[both.left], ir.nodes[last].symbol, I64) ||
       !counter(ir.nodes[both.right], bit.symbol, I64) { return -1; }
    return id;
}

fn continues(ir: IR, n: Node) -> bool {
    if n.kind != N_IF || n.third >= 0 || n.right < 0 || ir.nodes[n.right].kind != N_BLOCK { return false; }
    let first = ir.nodes[n.right].first;
    return first >= 0 && ir.nodes[first].kind == N_CONTINUE && ir.nodes[first].next < 0;
}

fn emit_marked_rows(c: Context, rows: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let f = c.function;
    let range = ir.nodes[rows.left];
    let name = ir.nodes[rows.first];
    if rows.ty != 0 || rows.third >= 0 || range.kind != N_RANGE || range.integer != 17 || range.left < 0 || range.right < 0 ||
       ir.nodes[range.left].kind != N_INTEGER || ir.nodes[range.left].integer != 0 || ir.nodes[range.right].kind != N_MEMBER ||
       ir.nodes[range.right].ty != I64 || name.next >= 0 || name.ty != I64 || name.symbol < 0 ||
       ir.nodes[rows.right].kind != N_BLOCK || c.cell >= 0 || work.child_walks >= 16 {
        reject(ir, rows, "expected rows from zero to a count in a recursive query");
    }
    var params: i64 = 0;
    var param = f.first;
    while param >= 0 { params += 1; param = ir.nodes[param].next; }
    let walk = work.child_walks;
    work.child_walks += 1;
    work.arithmetic = true;
    let pos = c.bindings.len;
    let locals = pos + 1 - params;
    if locals > work.walk_locals { work.walk_locals = locals; }
    var bs: Binding[>..] = [];
    bs.append(c.bindings);
    bs.push(Binding { name.symbol, I64 });
    let active = Context { ir, bs, f, -1 };
    let edges = work.edges;
    out.append(str("S.bind(S.word(0n), +v", pos, " => "));

    var code: u8[>..] = [];
    code.append("    case 1n+ +n ");
    code.push(DEEP_WALK);
    code.push(walk as u8);
    code.append(" 0n: S.Fault{}\n    case 1n+ +n ");
    code.push(DEEP_WALK);
    code.push(walk as u8);
    code.append(str(" 1n+fuel:\n      S.choose(S.binary(S.SignedLt{}, S.Exact{}, v", pos, ", "));
    expr(active, range.right, work, code);
    code.append("), S.choose(");
    // Locals, rows that are skipped, and guards that return one answer.
    var inner: Binding[>..] = [];
    inner.append(bs);
    var closers: i64 = 0;
    let first = ir.nodes[rows.right].first;
    var at = first;
    var guards: i64 = 0;
    var answer: u8[>..] = [];
    while at >= 0 {
        let item = ir.nodes[at];
        let visit = Context { ir, inner, f, -1 };
        if item.kind == N_VARIABLE && guards == 0 {
            if item.right < 0 || item.symbol < 0 || (item.flags & (F_VAR | F_MULTI)) != 0 || item.ty != ir.nodes[item.right].ty {
                reject(ir, item, "expected an immutable binding for a row");
            }
            code.append("S.bind(");
            expr(visit, item.right, work, code);
            code.append(str(", +v", inner.len, " => "));
            inner.push(Binding { item.symbol, item.ty });
            closers++;
        } else if guards == 0 && continues(ir, item) && item.ty == 0 && item.next >= 0 && ir.nodes[item.left].ty == BOOL {
            code.append("S.choose(");
            expr(visit, item.left, work, code);
            code.append(", S.bit(False{}), ");
            closers++;
        } else {
            if item.kind != N_IF || item.left < 0 || ir.nodes[item.left].ty != BOOL || item.third >= 0 || item.ty != 0 ||
               item.right < 0 || ir.nodes[item.right].kind != N_BLOCK { reject(ir, item, "expected a returning guard for a row"); }
            if guards == 0 && work.edges != edges { reject(ir, item, "recursive call outside the tests of a row"); }
            let calls = work.edges;
            var result: u8[>..] = [];
            emit_result(active, ir.nodes[item.right].first, work, result);
            if work.edges != calls { reject(ir, item, "recursive call in the answer for a row"); }
            if guards > 0 && !same_code(result, answer) { reject(ir, item, "expected the same answer from every guard"); }
            answer.resize(0, 0);
            answer.append(result);
            if item.next >= 0 { code.append("S.choose("); }
            expr(visit, item.left, work, code);
            if item.next >= 0 {
                code.append(", S.bit(True{}), ");
                closers++;
            }
            guards++;
        }
        at = item.next;
    }
    if guards == 0 { reject(ir, rows, "expected a returning guard for a row"); }
    for i in closers { code.push(')'); }
    code.append(", ");
    code.append(answer);
    code.append(str(",\n      S.bind(S.calculate(S.Plus{}, False{}, S.Exact{}, v", pos, ", S.word(1n)), +next => "));
    deep_walk(work, walk, "fuel", params, locals, "next", code);
    code.append(")),\n      ");
    let owner, field = table_member(active, ir.nodes[ir.nodes[walk_index(ir, first, name.symbol, I64)].left], work);
    if owner != 0 { reject(ir, rows, "expected a table of the receiver"); }
    deep_walk(work, walk, str("S.visits(S.member(v0, ", field, "n))"), params, locals, str("v", pos), out);
    out.push(')');
    out.push(DEEP_BEGIN);
    out.push(walk as u8);
    out.append(code);
}

fn same_code(a: const u8[:], b: const u8[:]) -> bool {
    if a.len != b.len { return false; }
    for i in a.len { if a[i] != b[i] { return false; } }
    return true;
}

// The first row read at the cursor, in the order of the source.
fn walk_index(ir: IR, first: i64, symbol: i64, ty: i64) -> i64 {
    var pending: i64[>..] = [];
    var at = first;
    while at >= 0 { pending.push(at); at = ir.nodes[at].next; }
    var i: i64 = 0;
    while i < pending.len / 2 {
        let other = pending[pending.len - 1 - i];
        pending[pending.len - 1 - i] = pending[i];
        pending[i] = other;
        i++;
    }
    var fuel = ir.nodes.len;
    while pending.len > 0 && fuel > 0 {
        let id = pending.pop();
        let n = ir.nodes[id];
        fuel--;
        if n.kind == N_INDEX && n.right >= 0 && counter(ir.nodes[n.right], symbol, ty) && !scalar_element(n.ty) { return id; }
        if n.first >= 0 { pending.push(n.first); }
        if n.third >= 0 { pending.push(n.third); }
        if n.right >= 0 { pending.push(n.right); }
        if n.left >= 0 { pending.push(n.left); }
    }
    reject(ir, ir.nodes[first], "expected a row at the cursor");
    return -1;
}

// An interval search starts each round by naming its midpoint.
fn searching(ir: IR, n: Node) -> bool {
    if !counted(ir, n) { return false; }
    let loop_node = ir.nodes[ir.nodes[n.next].next];
    if loop_node.right < 0 || ir.nodes[loop_node.right].first < 0 { return false; }
    return ir.nodes[ir.nodes[loop_node.right].first].kind == N_VARIABLE;
}

// The cursor moves right after the row at it is loaded.
fn advances(ir: IR, item: Node, symbol: i64) -> bool {
    if item.kind != N_VARIABLE || item.next < 0 { return false; }
    let change = ir.nodes[item.next];
    return change.kind == N_ASSIGN && change.next >= 0 && change.left >= 0 && ir.nodes[change.left].symbol == symbol;
}

fn nested_walk(ir: IR, first: i64) -> bool {
    var id = first;
    var fuel = ir.nodes.len;
    while id >= 0 && fuel > 0 {
        let n = ir.nodes[id];
        if n.kind == N_WHILE { return true; }
        if n.kind == N_IF && n.right >= 0 {
            var at = ir.nodes[n.right].first;
            while at >= 0 && fuel > 0 {
                if ir.nodes[at].kind == N_WHILE { return true; }
                at = ir.nodes[at].next;
                fuel -= 1;
            }
        }
        id = n.next;
        fuel -= 1;
    }
    return false;
}

// Two local integers survive the back edge. The first is a small
// counter, the second is reassigned by a constant right shift.
fn counted(ir: IR, n: Node) -> bool {
    if n.kind != N_VARIABLE || (n.flags & F_VAR) == 0 || n.next < 0 { return false; }
    let second = ir.nodes[n.next];
    return second.kind == N_VARIABLE && (second.flags & F_VAR) != 0 &&
           second.next >= 0 && ir.nodes[second.next].kind == N_WHILE;
}

fn emit_counted(c: Context, index: i64, decl: Node, start: i64, close: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let state = ir.nodes[decl.next];
    let loop_node = ir.nodes[state.next];
    if c.cell >= 0 || ir.nodes[c.function.left].ty != I64 || ir.nodes[c.function.left].next >= 0 ||
       decl.ty != I64 || (decl.flags & F_MULTI) != 0 || decl.right < 0 || decl.symbol < 0 ||
       ir.nodes[decl.right].kind != N_INTEGER || ir.nodes[decl.right].ty != I64 ||
       ir.nodes[decl.right].integer < 0 || ir.nodes[decl.right].integer > 255 ||
       (state.ty != U64 && state.ty != I64) || (state.flags & F_MULTI) != 0 ||
       state.symbol < 0 || state.right < 0 || ir.nodes[state.right].ty != state.ty ||
       loop_node.left < 0 || ir.nodes[loop_node.left].ty != BOOL || loop_node.third >= 0 ||
       loop_node.right < 0 || ir.nodes[loop_node.right].kind != N_BLOCK ||
       ir.nodes[loop_node.right].first < 0 || loop_node.next < 0 {
        reject(ir, decl, "expected two integer locals followed by a counting loop");
    }
    let inc = ir.nodes[ir.nodes[loop_node.right].first];
    let ret = ir.nodes[loop_node.next];
    if inc.kind != N_ASSIGN || inc.integer != 34 || inc.left < 0 || inc.right >= 0 ||
       !counter(ir.nodes[inc.left], decl.symbol) || inc.next < 0 ||
       ret.kind != N_RETURN || ret.symbol != c.function.symbol || ret.next >= 0 ||
       ret.first < 0 || ir.nodes[ret.first].next >= 0 || !counter(ir.nodes[ret.first], decl.symbol) {
        reject(ir, inc, "expected increment and final return of the counter");
    }
    let shift = ir.nodes[inc.next];
    if shift.kind != N_ASSIGN || shift.integer != 46 || shift.next >= 0 || shift.left < 0 ||
       ir.nodes[shift.left].kind != N_NAME || ir.nodes[shift.left].symbol != state.symbol ||
       ir.nodes[shift.left].ty != state.ty || ir.nodes[shift.left].coerced >= 0 ||
       shift.right < 0 || ir.nodes[shift.right].kind != N_INTEGER || ir.nodes[shift.right].ty != I64 ||
       ir.nodes[shift.right].integer < 0 || ir.nodes[shift.right].integer >= 64 {
        reject(ir, shift, "expected a constant right shift of the other local");
    }

    var bindings: Binding[>..] = [];
    bindings.append(c.bindings);
    let pos = bindings.len;
    out.append("S.bind(");
    expr(c, decl.right, work, out);
    out.append(str(", +v", pos, " => S.bind("));
    bindings.push(Binding { decl.symbol, decl.ty });
    expr(Context { ir, bindings, c.function, -1 }, state.right, work, out);
    bindings.push(Binding { state.symbol, state.ty });
    out.append(str(", +v", pos + 1, " => round", index, "(10n"));
    for i in bindings.len { out.append(str(", v", i)); }
    flag_args(work.shared, true, false, out);
    for i in close + 3 { out.push(')'); }
    // Bend needs the recursion before its first use. Move only this
    // declaration, preserving earlier functions in the same buffer.
    var entry: u8[>..] = [];
    entry.append(out[start..]);
    out.resize(start, 0);
    out.append(str("def round", index, "(fuel: Nat"));
    loop_signature(work.shared, bindings.len, out, true);
    out.append("  match fuel:\n    case 0n:\n      S.Fault{}\n    case 1n+n:\n      S.resume(S.choose(");
    let active = Context { ir, bindings, c.function, -1 };
    expr(active, loop_node.left, work, out);
    // Initial value at most 255 and at most ten increments. Thus the
    // mathematical sum agrees with signed addition even in debug mode.
    out.append(str(", S.apply(~S.pair, S.apply(~S.endpoint, S.word(1n), v", pos, "), S.apply(~S.",
                   if state.ty == I64 { "shr_signed" } else { "shr" }, ", v", pos + 1, ", "));
    expr(active, shift.right, work, out);
    out.append(str(")), v", pos, "), +a => +b => round", index, "(n"));
    for i in pos { out.append(str(", v", i)); }
    out.append(", a, b");
    flag_args(work.shared, true, false, out);
    out.append("))\n\n");
    out.append(entry);
    out.append("\n\n");
}

fn has_loop(ir: IR, f: Node) -> bool {
    // Two consecutive variables before a while may also be the
    // cursor and cached successor, not a counted arithmetic loop.
    if link_mode(ir, f) == 3 { return false; }
    var id = ir.nodes[f.right].first;
    while id >= 0 {
        if ir.nodes[id].kind == N_LOOP || counted(ir, ir.nodes[id]) { return true; }
        id = ir.nodes[id].next;
    }
    return false;
}

fn loop_signature(shared: const i64[:], count: i64, out: u8[>..]&, step: bool, absent: i64 = -1) {
    for i in count {
        if i == absent { continue; }
        if i > 0 || step { out.append(", "); }
        out.append(str("+v", i, ": S.Value"));
    }
    flag_args(shared, count > 0 || step, true, out);
    out.append(") -> S.Value:\n");
}

fn writer_edge(shared: const i64[:], index: i64, bindings: const Binding[:], width: i64, state: i64, out: u8[>..]&) {
    out.append(str("round", index, if state >= 0 { "(n" } else { "(10n" }));
    for i in width {
        if state >= 0 && bindings[i].symbol == bindings[0].symbol {
            out.append(", buffer");
        } else if state >= 0 && bindings[i].symbol == state {
            out.append(", next");
        } else {
            out.append(str(", v", latest(bindings, bindings[i].symbol)));
        }
    }
    flag_args(shared, true, false, out);
    out.push(')');
}

fn check_buffer(c: Context, base: Node) {
    let ref = output_param(c.ir, c.function);
    if base.kind != N_UNARY || base.integer != 23 || base.left < 0 || base.coerced >= 0 ||
       base.ty != c.ir.types[ref.ty].element { reject(c.ir, base, "expected a byte buffer"); }
    let name = c.ir.nodes[base.left];
    if name.kind != N_NAME || name.symbol != ref.symbol || name.ty != ref.ty || name.coerced >= 0 {
        reject(c.ir, name, "expected the output buffer");
    }
}

fn writer_action(c: Context, id: i64, work: Work&, out: u8[>..]&) {
    let n = c.ir.nodes[id];
    if n.kind == N_ASSIGN && n.ty == 0 && n.integer == 36 && n.left >= 0 && n.right >= 0 {
        let target = c.ir.nodes[n.left];
        if target.kind != N_INDEX || target.ty != U8 || target.coerced >= 0 ||
           target.left < 0 || target.right < 0 || c.ir.nodes[target.right].ty != I64 ||
           c.ir.nodes[n.right].ty != U8 { reject(c.ir, target, "expected indexed byte store"); }
        check_buffer(c, c.ir.nodes[target.left]);
        out.append(str("S.apply(~S.store_byte, v", c.cell, ", S.apply(~S.pair, "));
        expr(c, target.right, work, out);
        out.append(", ");
        expr(c, n.right, work, out);
        out.append("))");
        return;
    }
    if n.kind != N_CALL || n.symbol < 0 ||
       ((c.ir.symbols[n.symbol].flags & S_BUILTIN) == 0 && n.ty != 0) {
        reject(c.ir, n, "expected a byte write or void writer call");
    }
    expr(c, id, work, out, true);
}

fn writer_return(c: Context, id: i64, work: Work&, out: u8[>..]&) {
    var ret = id;
    if c.ir.nodes[id].kind == N_CALL {
        var cell = c.cell;
        var count = 0;
        while c.ir.nodes[ret].next >= 0 && c.ir.nodes[c.ir.nodes[ret].next].kind == N_CALL {
            let call = c.ir.nodes[ret];
            let builtin = call.symbol >= 0 && (c.ir.symbols[call.symbol].flags & S_BUILTIN) != 0;
            out.append(if builtin { "S.bind(" } else { "S.chain(" });
            writer_action(Context { c.ir, c.bindings, c.function, cell }, ret, work, out);
            cell = c.bindings.len + count;
            out.append(str(", +v", cell, " => "));
            count++;
            ret = call.next;
        }
        writer_action(Context { c.ir, c.bindings, c.function, cell }, ret, work, out);
        for i in count { out.push(')'); }
        ret = c.ir.nodes[ret].next;
    } else {
        out.append(str("v", c.cell));
    }
    if ret < 0 || c.ir.nodes[ret].kind != N_RETURN || c.ir.nodes[ret].symbol != c.function.symbol ||
       c.ir.nodes[ret].first >= 0 || c.ir.nodes[ret].next >= 0 {
        reject(c.ir, c.ir.nodes[id], "expected an early void return");
    }
}

// A fresh fixed array, a local offset borrowed by the slice writer, and a
// final append. Neither local escapes and the array has just one alias.
fn scratch_prefix(c: Context, bytes: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    if reads_records(ir, c.function) { reject(ir, bytes, "unsupported scratch array beside a record"); }
    if bytes.ty < 0 || bytes.flags != 257 || bytes.symbol < 0 || bytes.coerced >= 0 ||
       !fixed_bytes(ir.types[bytes.ty]) || ir.types[bytes.ty].count != 11 {
        reject(ir, bytes, "expected an eleven-byte scratch array");
    }
    let init = group_node(ir, bytes.right, N_ARRAY_REPEAT, bytes.ty);
    group_node(ir, init.first, N_INTEGER, U8);
    group_node(ir, init.right, N_INTEGER, I64, 11);
    let store = group_node(ir, bytes.next, N_ASSIGN, 0, 36);
    let place = group_node(ir, store.left, N_INDEX, U8);
    group_operand(ir, place.left, bytes);
    group_node(ir, place.right, N_INTEGER, I64);
    if store.right < 0 || ir.nodes[store.right].ty != U8 || store.next < 0 {
        reject(ir, store, "expected an initial opcode");
    }
    let at = ir.nodes[store.next];
    if at.kind != N_VARIABLE || at.flags != 257 || at.symbol < 0 || at.ty != I64 ||
       at.coerced >= 0 || at.next < 0 { reject(ir, at, "expected a local cursor"); }
    group_node(ir, at.right, N_INTEGER, I64, 1);
    let call = ir.nodes[at.next];
    if call.kind != N_CALL || call.ty != 0 || call.symbol < 0 || call.coerced >= 0 ||
       (call.flags & F_DISPATCH) != 0 || call.next < 0 { reject(ir, call, "expected a slice writer"); }
    let target = ir.symbols[call.symbol].declaration;
    if target < 0 || !slice_groups(ir, ir.nodes[target]) { reject(ir, call, "wrong slice writer"); }
    group_operand(ir, call.first, bytes);
    let params = ir.nodes[ir.nodes[target].first];
    let borrow = group_node(ir, ir.nodes[call.first].next, N_UNARY, ir.nodes[params.next].ty, 49);
    group_operand(ir, borrow.left, at);
    if borrow.next < 0 || ir.nodes[borrow.next].ty != I64 || ir.nodes[borrow.next].next >= 0 {
        reject(ir, borrow, "expected a single i64 input");
    }
    let append = ir.nodes[call.next];
    if append.kind != N_CALL || append.ty != 0 || append.symbol < 0 || append.coerced >= 0 ||
       (append.flags & F_DISPATCH) != 0 || append.next >= 0 { reject(ir, append, "expected a final append"); }
    let builtin = ir.symbols[append.symbol];
    if (builtin.flags & S_BUILTIN) == 0 || builtin.declaration >= 0 ||
       builtin.name < 0 || !ir.tokens[builtin.name].append_name { reject(ir, append, "wrong builtin"); }
    group_operand(ir, append.first, ir.nodes[c.function.first]);
    let index = ir.nodes[append.first].next;
    if index < 0 { reject(ir, append, "missing prefix"); }
    let part = ir.nodes[index];
    if part.kind != N_SLICE || relative_bound(part) || part.ty < 0 || !byte_slice(ir.types[part.ty]) ||
       part.coerced >= 0 || part.right >= 0 || part.next >= 0 { reject(ir, part, "expected a prefix"); }
    group_operand(ir, part.left, bytes);
    group_operand(ir, part.third, at);
    var seen = false;
    for k in work.pending { if k == target { seen = true; } }
    if !seen { work.pending.push(target); }
    out.append(str("S.bind(fn", target, "(S.scratch_byte("));
    expr(c, store.right, work, out);
    out.append(", 10n), S.word(1n), ");
    expr(c, borrow.next, work, out);
    out.append(str("), +after => S.apply(~S.splice, v", c.cell, ", S.cursor_prefix(after)))"));
}

// Fill a fresh zeroed array downward and append its written suffix. The
// array, signed position and remaining word are carried by one round.
// The budget allows one final test after every element has been stored.
fn scratch_suffix(ir: IR, index: i64, id: i64, cell: i64, bs: Binding[>..]&, work: Work&,
                  out: u8[>..]&, result: u8[>..]&) -> i64 {
    let f = ir.nodes[index];
    let bytes = ir.nodes[id];
    let saved = bs.len;
    if reads_records(ir, f) { reject(ir, bytes, "unsupported scratch array beside a record"); }
    if bytes.ty < 0 || bytes.flags != 257 || bytes.symbol < 0 || bytes.coerced >= 0 || bytes.next < 0 ||
       !fixed_bytes(ir.types[bytes.ty]) || ir.types[bytes.ty].count <= 0 || ir.types[bytes.ty].count > 127 {
        reject(ir, bytes, "expected a scratch byte array");
    }
    let size = ir.types[bytes.ty].count;
    let init = group_node(ir, bytes.right, N_ARRAY_REPEAT, bytes.ty);
    group_node(ir, init.first, N_INTEGER, U8);
    group_node(ir, init.right, N_INTEGER, I64, size);
    let at = ir.nodes[bytes.next];
    if at.kind != N_VARIABLE || at.flags != 257 || at.symbol < 0 || at.ty != I64 || at.coerced >= 0 ||
       at.right < 0 || at.next < 0 { reject(ir, at, "expected a scratch position"); }
    let length = ir.nodes[at.right];
    if length.kind != N_CALL || length.ty != I64 || length.symbol < 0 || length.coerced >= 0 || length.first < 0 ||
       ir.symbols[length.symbol].declaration >= 0 || ir.symbols[length.symbol].name < 0 ||
       (ir.symbols[length.symbol].flags & S_BUILTIN) == 0 || !ir.tokens[ir.symbols[length.symbol].name].len_name ||
       ir.nodes[length.first].next >= 0 { reject(ir, length, "expected the scratch length"); }
    group_operand(ir, length.first, bytes);
    let word = ir.nodes[at.next];
    if word.kind != N_VARIABLE || word.flags != 257 || word.symbol < 0 || word.ty != U64 || word.coerced >= 0 ||
       word.right < 0 || ir.nodes[word.right].ty != U64 || word.next < 0 { reject(ir, word, "expected a remaining word"); }
    out.append(str("S.bind(S.buffer(S.zero_rows(", size, "n)), +v", saved, " => S.bind(S.length(v", saved,
                   "), +v", saved + 1, " => S.bind("));
    expr(Context { ir, bs, f, cell }, word.right, work, out);
    out.append(str(", +v", saved + 2, " => S.bind(S.apply(~S.pair, v", saved + 1, ", v", saved + 2, "), +v", saved + 3,
                   " => round", index, "(", size + 1, "n"));
    bs.push(Binding { bytes.symbol, bytes.ty });
    bs.push(Binding { at.symbol, I64 });
    bs.push(Binding { word.symbol, U64 });
    // The packed position and word have no source symbol.
    bs.push(Binding { -2, -2 });
    let width = bs.len;
    for i in width { out.append(str(", v", i)); }
    flag_args(work.shared, true, false, out);
    out.append(")))))");

    let scan = group_node(ir, word.next, N_WHILE, 0);
    let body = group_node(ir, scan.right, N_BLOCK, 0);
    if scan.left < 0 || ir.nodes[scan.left].ty != BOOL || scan.next < 0 { reject(ir, scan, "expected a scratch loop"); }
    var step: u8[>..] = [];
    step.append(str("def round", index, "(fuel: Nat"));
    loop_signature(work.shared, width, step, true);
    step.append(str("  match fuel:\n    case 0n:\n      S.Fault{}\n    case 1n+n:\n      S.resume(",
                    "S.bind(S.first(v", saved + 3, "), +v", width, " => S.bind(S.second(v", saved + 3, "), +v", width + 1,
                    " => S.choose("));
    bs.push(Binding { at.symbol, I64 });
    bs.push(Binding { word.symbol, U64 });
    expr(Context { ir, bs, f, cell }, scan.left, work, step);
    step.append(", ");
    var item = body.first;
    var closes = 0;
    while item >= 0 {
        let n = ir.nodes[item];
        if n.kind != N_ASSIGN || n.left < 0 { reject(ir, n, "expected a scratch loop update"); }
        step.append("S.bind(");
        if ir.nodes[n.left].kind == N_INDEX {
            let store = group_node(ir, item, N_ASSIGN, 0, 36);
            let place = group_node(ir, store.left, N_INDEX, U8);
            group_operand(ir, place.left, bytes);
            if place.right < 0 || ir.nodes[place.right].ty != I64 || store.right < 0 || ir.nodes[store.right].ty != U8 {
                reject(ir, store, "expected a scratch byte store");
            }
            step.append(str("S.apply(~S.store_byte, v", latest(bs, bytes.symbol), ", S.apply(~S.pair, "));
            expr(Context { ir, bs, f, cell }, place.right, work, step);
            step.append(", ");
            expr(Context { ir, bs, f, cell }, store.right, work, step);
            step.append("))");
            bs.push(Binding { bytes.symbol, bytes.ty });
        } else {
            let next = local_assignment(Context { ir, bs, f, cell }, n, -1, work, step);
            if next.symbol != at.symbol && next.symbol != word.symbol { reject(ir, n, "expected a carried scratch local"); }
            bs.push(next);
        }
        step.append(str(", +v", bs.len - 1, " => "));
        closes++;
        item = n.next;
    }
    step.append(str("S.apply(~S.pair, v", latest(bs, bytes.symbol), ", S.apply(~S.pair, v", latest(bs, at.symbol),
                    ", v", latest(bs, word.symbol), "))"));
    for i in closes { step.push(')'); }

    let append = ir.nodes[scan.next];
    if append.kind != N_CALL || append.ty != 0 || append.symbol < 0 || append.coerced >= 0 ||
       (append.flags & F_DISPATCH) != 0 || append.first < 0 { reject(ir, append, "expected a final append"); }
    let builtin = ir.symbols[append.symbol];
    if (builtin.flags & S_BUILTIN) == 0 || builtin.declaration >= 0 ||
       builtin.name < 0 || !ir.tokens[builtin.name].append_name { reject(ir, append, "wrong builtin"); }
    group_operand(ir, append.first, ir.nodes[f.first]);
    let place = ir.nodes[append.first].next;
    if place < 0 { reject(ir, append, "missing suffix"); }
    let part = ir.nodes[place];
    if part.kind != N_SLICE || relative_bound(part) || part.ty < 0 || !byte_slice(ir.types[part.ty]) ||
       part.coerced >= 0 || part.third >= 0 || part.next >= 0 { reject(ir, part, "expected a suffix"); }
    group_operand(ir, part.left, bytes);
    group_operand(ir, part.right, at);
    step.append(str(", S.apply(~S.splice, v", cell, ", S.apply(~S.suffix, v", saved, ", v", width, "))))), +a => +b => round",
                    index, "(n"));
    for i in width {
        step.append(if i == saved { str(", a") } else if i == saved + 3 { str(", b") } else { str(", v", i) });
    }
    flag_args(work.shared, true, false, step);
    step.append("))\n\n");
    result.append(step);
    while bs.len > saved { bs.pop(); }
    return append.next;
}

// The slots of two counters that both arms of a loop's only choice update.
fn counters(c: Context, arms: Node, work: Work&) -> i64, i64 {
    let ir = c.ir;
    var low: i64 = -1;
    var high: i64 = -1;
    let blocks = [arms.right, arms.third];
    for arm in blocks {
        if arm < 0 || ir.nodes[arm].kind != N_BLOCK || ir.nodes[arm].first < 0 {
            reject(ir, arms, "expected one choice in a counter loop");
        }
        var id = ir.nodes[arm].first;
        while id >= 0 {
            let update = ir.nodes[id];
            if update.kind != N_ASSIGN || update.left < 0 { reject(ir, update, "expected a counter update"); }
            let slot = latest(c.bindings, ir.nodes[update.left].symbol);
            if slot < 0 || c.bindings[slot].ty != I64 { reject(ir, update, "expected an integer counter"); }
            if slot != low && slot != high {
                if high >= 0 { reject(ir, update, "expected two integer counters"); }
                if low < 0 { low = slot; } else { high = slot; }
            }
            id = update.next;
        }
    }
    if high < 0 { reject(ir, arms, "expected two integer counters"); }
    if low < high { return low, high; }
    return high, low;
}

// Two counters over a range of byte positions. The text bounds the turns.
// Leaves the four parentheses that close it to the caller.
fn counter_loop(ir: IR, f: Node, cell: i64, bs: Binding[>..]&, n: Node, work: Work&, out: u8[>..]&) -> i64 {
    if n.left < 0 || n.right < 0 || n.first < 0 || n.third >= 0 || n.symbol >= 0 || n.ty != 0 ||
       n.coerced >= 0 { reject(ir, n, "expected an index loop"); }
    let span = ir.nodes[n.left];
    let item = ir.nodes[n.first];
    let body = ir.nodes[n.right];
    if span.kind != N_RANGE || span.integer != 17 || span.ty != I64 || span.left < 0 || span.right < 0 ||
       (ir.nodes[span.left].ty != I64 && ir.nodes[span.left].ty != I32) ||
       (ir.nodes[span.right].ty != I64 && ir.nodes[span.right].ty != I32) || item.kind != N_BINDING ||
       item.ty != I64 || item.symbol < 0 || item.next >= 0 || item.right >= 0 ||
       body.kind != N_BLOCK || body.first < 0 || ir.nodes[body.first].next >= 0 {
        reject(ir, span, "expected a half-open i64 range");
    }
    let choice = ir.nodes[body.first];
    if choice.kind != N_IF || choice.ty != 0 || choice.left < 0 || choice.coerced >= 0 {
        reject(ir, choice, "expected one choice in a counter loop");
    }
    let test = ir.nodes[choice.left];
    if test.kind != N_BINARY || test.integer != 37 || test.left < 0 || test.right < 0 ||
       ir.nodes[test.left].kind != N_INDEX || ir.nodes[test.left].ty != U8 || ir.nodes[test.left].left < 0 ||
       ir.nodes[test.left].right < 0 || ir.nodes[ir.nodes[test.left].right].symbol != item.symbol ||
       ir.nodes[test.right].kind != N_INTEGER {
        reject(ir, test, "expected a test of the byte at the loop index");
    }
    let base = bs.len;
    let low, high = counters(Context { ir, bs, f, cell }, choice, work);
    let text, field = table_member(Context { ir, bs, f, cell }, ir.nodes[ir.nodes[test.left].left], work);
    out.append("S.bind(");
    widened(Context { ir, bs, f, cell }, span.left, work, out);
    out.append(str(", +v", base, " => S.bind("));
    widened(Context { ir, bs, f, cell }, span.right, work, out);
    out.append(str(", +v", base + 1, " => S.bind(S.apply(~S.pair, v", low, ", v", high, "), +v", base + 2, " => S.chain("));
    bs.push(Binding { item.symbol, I64 });
    bs.push(Binding { -1, -1 });
    bs.push(Binding { -1, -1 });
    let first = bs[low];
    let second = bs[high];

    var turn: u8[>..] = [];
    let id = loop_header(bs.len, work, turn);
    turn.append(str("S.binary(S.SignedLt{}, S.Exact{}, v", base, ", v", base + 1, "), S.chain(S.bind(S.first(v", base + 2,
                    "), +v", base + 3, " => S.bind(S.second(v", base + 2, "), +v", base + 4, " => S.choose("));
    bs.push(first);
    bs.push(second);
    expr(Context { ir, bs, f, cell }, choice.left, work, turn);
    let blocks = [choice.right, choice.third];
    for arm in blocks {
        turn.append(", ");
        let saved = bs.len;
        var update = ir.nodes[arm].first;
        while update >= 0 {
            turn.append("S.bind(");
            let next = local_assignment(Context { ir, bs, f, cell }, ir.nodes[update], -1, work, turn);
            turn.append(str(", +v", bs.len, " => "));
            bs.push(next);
            update = ir.nodes[update].next;
        }
        turn.append(str("S.apply(~S.pair, v", latest(bs, first.symbol), ", v", latest(bs, second.symbol), ")"));
        while bs.len > saved { turn.push(')'); bs.pop(); }
    }
    bs.pop();
    bs.pop();
    work.arithmetic = true;
    turn.append(str("))), +v", base + 2, " => S.bind(S.calculate(S.Plus{}, False{}, S.Exact{}, v", base,
                    ", S.word(1n)), +v", base, " => "));
    loop_call(id, bs.len, work, turn);
    turn.append(str(")), v", base + 2, ")\n\n"));
    work.helpers.append(turn);

    out.append(str("repeat", id, "(S.visits(S.member(v", text, ", ", field, "n))"));
    for i in bs.len { out.append(str(", v", i)); }
    flag_args(work.shared, true, false, out);
    out.append(str("), +v", base + 2, " => S.bind(S.first(v", base + 2, "), +v", base + 3, " => S.bind(S.second(v", base + 2,
                   "), +v", base + 4, " => "));
    bs.push(first);
    bs.push(second);
    return 6;
}

// A terminal if expression in a void writer is an implicit return.
// Only the chosen block runs. Pass each call its predecessor's buffer.
recursive fn writer_choice(ir: IR, f: Node, start: i64, bs: Binding[>..]&, id: i64, work: Work&, out: u8[>..]&) {
    let n = ir.nodes[id];
    if n.kind == N_IF {
        if n.ty != 0 || n.left < 0 || ir.nodes[n.left].ty != BOOL ||
           n.right < 0 || ir.nodes[n.right].kind != N_BLOCK {
            reject(ir, n, "expected a writer condition");
        }
        out.append("S.choose(");
        expr(Context { ir, bs, f, start }, n.left, work, out);
        out.append(", ");
        writer_choice(ir, f, start, bs, n.right, work, out);
        out.append(", ");
        if n.third < 0 { out.append(str("v", start)); }
        else { writer_choice(ir, f, start, bs, n.third, work, out); }
        out.push(')');
        return;
    }
    if n.kind != N_BLOCK || n.ty != 0 { reject(ir, n, "expected a writer block"); }
    var op = n.first;
    if op >= 0 && ir.nodes[op].kind == N_VARIABLE && ir.nodes[op].right >= 0 &&
       ir.nodes[ir.nodes[op].right].kind == N_ARRAY_REPEAT {
        scratch_prefix(Context { ir, bs, f, start }, ir.nodes[op], work, out);
        return;
    }
    let beside = reads_records(ir, f);
    let buffer = output_param(ir, f);
    let saved = bs.len;
    var cell = start;
    var count = 0;
    while op >= 0 {
        let call = ir.nodes[op];
        if beside && call.kind == N_VARIABLE {
            if call.symbol < 0 || (call.flags & F_MULTI) != 0 || call.right < 0 ||
               call.ty != ir.nodes[call.right].ty || call.coerced >= 0 { reject(ir, call, "expected a single writer local"); }
            out.append("S.bind(");
            expr(Context { ir, bs, f, cell }, call.right, work, out);
            out.append(str(", +v", bs.len, " => "));
            bs.push(Binding { call.symbol, call.ty });
            count++;
            op = call.next;
            continue;
        }
        if beside && call.kind == N_FOR {
            count += counter_loop(ir, f, cell, bs, call, work, out);
            op = call.next;
            continue;
        }
        if call.kind != N_ASSIGN && (call.kind != N_CALL || call.symbol < 0) && !writes_through(ir, op) {
            reject(ir, call, "expected a writer action");
        }
        if call.kind == N_IF {
            // A nested block names its own steps. It only refers to the
            // buffer it starts with before its first step.
            out.append("S.bind(");
            writer_choice(ir, f, cell, bs, op, work, out);
        } else {
            let builtin = call.kind == N_ASSIGN || (ir.symbols[call.symbol].flags & S_BUILTIN) != 0;
            out.append(if builtin { "S.bind(" } else { "S.chain(" });
            writer_action(Context { ir, bs, f, cell }, op, work, out);
        }
        cell = bs.len;
        bs.push(Binding { buffer.symbol, buffer.ty });
        out.append(str(", +v", cell, " => "));
        count++;
        op = call.next;
    }
    out.append(str("v", cell));
    for i in count { out.push(')'); }
    while bs.len > saved { bs.pop(); }
}

// The byte slice whose length bounds every trip: the first test reached by
// the loop must be cursor < bytes.len, for a direct slice parameter.
fn cursor_bound(c: Context, loop_node: Node) -> i64 {
    let ir = c.ir;
    var id = loop_node.left;
    while id >= 0 && ir.nodes[id].kind == N_BINARY && ir.nodes[id].integer == 52 { id = ir.nodes[id].left; }
    if id < 0 { reject(ir, loop_node, "expected a cursor bound"); }
    let test = ir.nodes[id];
    if test.kind != N_BINARY || test.integer != 39 || test.left < 0 || test.right < 0 ||
       ir.nodes[test.left].kind != N_UNARY || ir.nodes[test.left].integer != 23 ||
       !cell_name(c, ir.nodes[test.left].left) || ir.nodes[test.right].kind != N_CALL ||
       ir.nodes[test.right].first < 0 {
        reject(ir, test, "expected a cursor below a slice length");
    }
    let bytes = ir.nodes[ir.nodes[test.right].first];
    if bytes.kind == N_NAME && bytes.ty == BYTES && bytes.next < 0 {
        var id = c.function.first;
        var at = 0;
        while id >= 0 {
            if ir.nodes[id].symbol == bytes.symbol { return at; }
            id = ir.nodes[id].next;
            at += 1;
        }
    }
    reject(ir, bytes, "expected a direct slice parameter");
}

// Plain early returns followed by a final one, with no new locals.
fn emit_exits(c: Context, first: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    var id = first;
    var guards = 0;
    while id >= 0 && ir.nodes[id].kind == N_IF {
        let n = ir.nodes[id];
        if n.third >= 0 || n.ty != 0 || n.left < 0 || ir.nodes[n.left].ty != BOOL ||
           n.right < 0 || ir.nodes[n.right].kind != N_BLOCK {
            reject(ir, n, "expected an early return");
        }
        out.append("S.choose(");
        expr(c, n.left, work, out);
        out.append(", ");
        emit_result(c, ir.nodes[n.right].first, work, out);
        out.append(",\n    ");
        guards += 1;
        id = n.next;
    }
    emit_result(c, id, work, out);
    for i in guards { out.push(')'); }
}

// A while loop over a shared cursor. Its locals and the cursor go through
// a recursive helper together. Each assignment binds the next version, and
// the backedge passes the last version of every value live at the header.
fn emit_cursor_loop(c: Context, n: Node, start: i64, close: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let width = c.bindings.len;
    let source = cursor_bound(c, n);
    if work.revising || n.ty != 0 || n.left < 0 || ir.nodes[n.left].ty != BOOL || n.next < 0 ||
       n.third >= 0 || n.right < 0 || ir.nodes[n.right].kind != N_BLOCK {
        reject(ir, n, "expected a cursor loop followed by a return");
    }
    work.memory = true;
    var helper: u8[>..] = [];
    helper.append("trip");
    if work.ordinal != 0 { helper.append(str(work.ordinal)); }
    out.append(str(helper, "(S.visits(v", source, ")"));
    for i in width { out.append(str(", v", i)); }
    flag_args(work.shared, true, false, out);
    for i in close + 1 { out.push(')'); }
    var entry: u8[>..] = [];
    entry.append(out[start..]);
    out.resize(start, 0);
    out.append(str("def ", helper, "(fuel: Nat"));
    loop_signature(work.shared, width, out, true);
    out.append("  match fuel:\n    case 0n:\n      S.Fault{}\n    case 1n+n:\n      S.choose(");
    expr(c, n.left, work, out);
    out.append(",\n    ");
    var inner: Binding[>..] = [];
    inner.append(c.bindings);
    var cell = c.cell;
    var closers = 0;
    var id = ir.nodes[n.right].first;
    while id >= 0 {
        let item = ir.nodes[id];
        let here = Context { ir, inner, c.function, cell };
        if item.kind == N_IF {
            if item.third >= 0 || item.ty != 0 || item.left < 0 || ir.nodes[item.left].ty != BOOL ||
               item.right < 0 || ir.nodes[item.right].kind != N_BLOCK {
                reject(ir, item, "expected an early return in a cursor loop");
            }
            out.append("S.choose(");
            expr(here, item.left, work, out);
            out.append(", ");
            emit_exits(here, ir.nodes[item.right].first, work, out);
            out.append(",\n    ");
        } else {
            out.append("S.bind(");
            var next = Binding { -1, -1 };
            if item.kind == N_VARIABLE {
                if item.right < 0 || item.symbol < 0 || (item.flags & (F_VAR | F_MULTI)) != 0 ||
                   item.ty != ir.nodes[item.right].ty { reject(ir, item, "expected an immutable loop local"); }
                expr(here, item.right, work, out);
                next = Binding { item.symbol, item.ty };
            } else if item.kind == N_ASSIGN && cell_name(here, item.left) {
                cell_update(here, item, work, out);
                cell = inner.len;
                next = Binding { -1, ir.nodes[item.left].ty };
            } else { next = local_assignment(here, item, -1, work, out); }
            out.append(str(", +v", inner.len, " => "));
            inner.push(next);
        }
        closers += 1;
        id = item.next;
    }
    out.append(str(helper, "(n"));
    for binding, i in c.bindings {
        var slot = if i == c.cell { cell } else { i };
        if binding.symbol >= 0 && latest(c.bindings, binding.symbol) == i && i != c.cell { slot = latest(inner, binding.symbol); }
        out.append(str(", v", slot));
    }
    flag_args(work.shared, true, false, out);
    out.push(')');
    for i in closers { out.push(')'); }
    out.append(",\n    ");
    emit_exits(c, n.next, work, out);
    out.append(")\n\n");
    out.append(entry);
    out.append("\n\n");
}

fn local_assignment(c: Context, n: Node, condition: i64, work: Work&, out: u8[>..]&,
                    paired: bool = false, test: i64 = -1) -> Binding {
    let ir = c.ir;
    let step = n.kind == N_ASSIGN && (n.integer == 34 || n.integer == 35) && n.right < 0 && !paired && condition < 0;
    if n.kind != N_ASSIGN || n.left < 0 || (n.right < 0 && !step) || n.ty != 0 { reject(ir, n, "expected assignment"); }
    let lhs = ir.nodes[n.left];
    let prev = latest(c.bindings, lhs.symbol);
    if step {
        if prev < 0 || !counter(lhs, lhs.symbol) || c.bindings[prev].ty != I64 { reject(ir, n, "expected a step of a mutable i64 local"); }
        let local = ir.symbols[lhs.symbol].declaration;
        if local < 0 || ir.nodes[local].kind != N_VARIABLE || (ir.nodes[local].flags & F_VAR) == 0 {
            reject(ir, n, "expected mutable local");
        }
        work.arithmetic = true;
        out.append(str("S.calculate(S.", if n.integer == 34 { "Plus" } else { "Minus" }, "{}, False{}, S.Exact{}, v", prev, ", S.word(1n))"));
        return Binding { lhs.symbol, lhs.ty };
    }
    let widen = n.integer == 36 && lhs.ty == I64 && ir.nodes[n.right].ty == I32;
    if lhs.kind != N_NAME || lhs.symbol < 0 || lhs.coerced >= 0 || prev < 0 ||
       c.bindings[prev].ty != lhs.ty || (!widen && ir.nodes[n.right].ty != lhs.ty) { reject(ir, n, "expected local update"); }
    let decl = ir.symbols[lhs.symbol].declaration;
    if decl < 0 || ir.nodes[decl].kind != N_VARIABLE || (ir.nodes[decl].flags & F_VAR) == 0 {
        reject(ir, n, "expected mutable local");
    }
    if paired {
        if work.framed && n.integer == 26 && lhs.ty == I64 && condition < 0 {
            // The query cannot change a local of its caller, so the old sum
            // may be read after it.
            work.arithmetic = true;
            let owner = ir.nodes[c.function.first];
            var bs: Binding[>..] = [];
            for b in c.bindings { bs.push(b); }
            out.append("S.chain(");
            emit_query(c, n.right, work, out);
            let tmp = open_answer(bs, owner, out);
            out.append(str("S.apply(~S.pair, S.calculate(S.Plus{}, False{}, S.Exact{}, v", prev, ", S.first(v", tmp,
                           ")), v", tmp + 1, ")))"));
            return Binding { lhs.symbol, lhs.ty };
        }
        if n.integer != 36 || widen || condition >= 0 { reject(ir, n, "expected an ordinary query assignment"); }
        emit_query(c, n.right, work, out);
        return Binding { lhs.symbol, lhs.ty };
    }
    if condition >= 0 {
        out.append("S.choose(");
        if test >= 0 { out.append(str("S.first(v", test, ")")); } else { expr(c, condition, work, out); }
        out.append(", ");
    }
    if n.integer == 36 {
        if widen { out.append("S.widen32("); }
        expr(c, n.right, work, out, false, false, lhs.symbol);
        if widen { out.push(')'); }
    } else if lhs.ty == I64 && (n.integer == 26 || n.integer == 27) {
        work.arithmetic = true;
        out.append(if n.integer == 26 { "S.calculate(S.Plus{}, " } else { "S.calculate(S.Minus{}, " });
        out.append(str("False{}, S.Exact{}, v", prev, ", "));
        expr(c, n.right, work, out);
        out.push(')');
    } else {
        if lhs.ty == I64 && n.integer == 45 && ir.nodes[n.right].kind == N_INTEGER &&
           ir.nodes[n.right].integer >= 0 && ir.nodes[n.right].integer < 64 {
            out.append(str("S.binary(S.ShiftLeft{64n}, S.Exact{}, v", prev, ", "));
        } else if lhs.ty == U64 && n.integer == 29 {
            work.arithmetic = true;
            out.append(str("S.binary(S.UnsignedDiv{False{}}, S.Exact{}, v", prev, ", "));
        } else if lhs.ty == I64 && n.integer == 32 {
            out.append(str("S.binary(S.BitOr{64n}, S.Exact{}, v", prev, ", "));
        } else if lhs.ty == U64 && n.integer == 26 {
            out.append(str("S.binary(S.WrapAdd{64n}, S.Exact{}, v", prev, ", "));
        } else if lhs.ty < U8 || lhs.ty > U64 || (n.integer != 33 && n.integer != 28 && n.integer != 32) {
            reject(ir, n, "unsupported compound assignment");
        } else {
            let op = if n.integer == 33 { "BitXor" } else if n.integer == 28 { "Multiply" } else { "BitOr" };
            out.append(str("S.binary(S.", op, "{", 8 << (lhs.ty - U8), "n}, S.Exact{}, v", prev, ", "));
        }
        expr(c, n.right, work, out);
        out.push(')');
    }
    if condition >= 0 { out.append(str(", v", prev, ")")); }
    return Binding { lhs.symbol, lhs.ty };
}

// Generate a recursive function on the budget. The independent capture
// keeps a loop node and the interpreter expands only its continuing paths.
fn growth_node(ir: IR, id: i64, kind: i64) -> Node {
    if id < 0 || ir.nodes[id].kind != kind || ir.nodes[id].coerced >= 0 {
        fail("unexpected expression in array growth");
    }
    return ir.nodes[id];
}

// Materialize a packed constructor in declaration order. The independent
// capture checks copied defaults against their source declarations.
recursive fn growth_bytes(ir: IR, id: i64, ty: i64, data: u8[>..]&) {
    let v = ir.nodes[id];
    let t = ir.types[ty];
    let start = data.len;
    if t.size <= 0 || t.size > 127 || v.coerced >= 0 { reject(ir, v, "unsupported growth field"); }
    if v.kind == N_PRODUCT && t.kind == 8 && v.ty == ty {
        var next = t.first;
        var binding = v.first;
        while binding >= 0 {
            let item = growth_node(ir, binding, N_BINDING);
            let field = growth_node(ir, next, N_FIELD);
            if item.symbol != next || field.ty != item.ty || item.right < 0 ||
               field.integer != data.len - start {
                reject(ir, item, "expected packed field order");
            }
            growth_bytes(ir, item.right, field.ty, data);
            next = field.next;
            binding = item.next;
        }
        if next >= 0 { reject(ir, v, "missing growth field"); }
    } else if v.kind == N_ARRAY && v.ty == ty && t.kind == 5 && t.array_kind == 0 {
        var next = v.first;
        for i in t.count {
            if next < 0 { reject(ir, v, "missing array element"); }
            growth_bytes(ir, next, t.element, data);
            next = ir.nodes[next].next;
        }
        if next >= 0 { reject(ir, v, "extra array element"); }
    } else if v.kind == N_NAME && ty == U8 && v.ty == ty && v.symbol >= 0 {
        let decl = growth_node(ir, ir.symbols[v.symbol].declaration, N_VARIABLE);
        if decl.symbol != v.symbol || decl.right < 0 || ir.nodes[decl.right].kind != N_INTEGER {
            reject(ir, v, "expected literal byte constant");
        }
        growth_bytes(ir, decl.right, ty, data);
    } else if v.kind == N_UNARY && v.integer == 22 && (ty == I32 || ty == I64) && v.ty == I64 &&
              v.left >= 0 && ir.nodes[v.left].kind == N_INTEGER && ir.nodes[v.left].integer == 1 {
        for i in t.size { data.push(255); }
    } else if v.ty == ty && ((v.kind == N_BOOL && ty == BOOL) ||
              (v.kind == N_INTEGER && ty >= I8 && ty <= U64)) && v.integer >= 0 && v.integer <= 1 {
        data.push(v.integer as u8);
        for i in t.size - 1 { data.push(0); }
    } else {
        reject(ir, v, "unexpected constant growth field");
    }
    if data.len - start != t.size { reject(ir, v, "wrong packed field size"); }
}

fn growth_address(ir: IR, id: i64, array: Node, member: i64) -> Node {
    var name = id;
    if member >= 0 {
        let field = growth_node(ir, id, N_MEMBER);
        let base = growth_node(ir, field.left, N_UNARY);
        if field.symbol != ir.nodes[member].symbol || field.ty != ir.nodes[member].ty ||
           base.integer != 23 || base.ty != ir.types[array.ty].element ||
           field_ordinal(ir, base.ty, field.symbol) < 0 || ir.nodes[field.symbol].ty != field.ty {
            reject(ir, field, "expected the same array field");
        }
        name = base.left;
    }
    let owner = growth_node(ir, name, N_NAME);
    if owner.symbol != array.symbol || owner.ty != array.ty { reject(ir, owner, "wrong growth argument"); }
    return ir.nodes[id];
}

fn emit_growth(ir: IR, index: i64, out: u8[>..]&) {
    let f = ir.nodes[index];
    let array = growth_node(ir, f.first, N_PARAM);
    let target = growth_node(ir, array.next, N_PARAM);
    let ret = growth_node(ir, ir.nodes[f.right].first, N_RETURN);
    let loop_node = growth_node(ir, ret.first, N_WHILE);
    let test = growth_node(ir, loop_node.left, N_BINARY);
    let length = growth_node(ir, test.left, N_CALL);
    let deref = growth_node(ir, length.first, N_UNARY);
    let member = growth_member(ir, f);
    let source = growth_address(ir, deref.left, array, member);
    let relation = if member >= 0 { 41 } else { 39 };
    let bound = growth_node(ir, test.right, N_NAME);
    if target.ty != I64 || target.next >= 0 || ret.next >= 0 || loop_node.next >= 0 ||
       loop_node.third >= 0 || test.integer != relation || test.aux != I64 || test.ty != BOOL ||
       length.ty != I64 || bound.ty != I64 || !ir.tokens[length.token].len_name ||
       deref.integer != 23 || deref.next >= 0 || source.next >= 0 || bound.symbol != target.symbol {
        reject(ir, test, "wrong signed growth guard");
    }
    let body = growth_node(ir, loop_node.right, N_BLOCK);
    let call = growth_node(ir, body.first, N_CALL);
    let dest = growth_address(ir, call.first, array, member);
    let elem = ir.types[ir.types[dest.ty].element].element;
    if call.next >= 0 || !ir.tokens[call.token].push_name ||
       dest.next < 0 || ir.nodes[dest.next].ty != elem || ir.nodes[dest.next].next >= 0 {
        reject(ir, call, "expected one typed push");
    }
    out.append(str("def fn", index, "(v0: S.Value, v1: S.Value) -> S.Value:\n  "));
    if ir.types[elem].kind == 8 {
        var data: u8[>..] = [];
        growth_bytes(ir, dest.next, elem, &data);
        if member >= 0 { out.append("S.grow_through(v0,v1,["); }
        else { out.append("S.grow_record(v0,v1,["); }
        for byte, i in data {
            if i != 0 { out.append(","); }
            out.append(str(byte as i64, "n"));
        }
        out.append("])\n\n");
    } else {
        let item = growth_node(ir, dest.next, N_INTEGER);
        if item.integer != 0 { reject(ir, item, "expected scalar zero"); }
        out.append("S.grow_scalar(v0,v1)\n\n");
    }
}

// Join a conditional by returning its live scalar. Every arm starts with
// the same bindings. Locals declared in a block cannot escape that block.
// The value leaving a conditional with a child traversal is a pair.
// Follow the latest owner and the outer scalar through both arms.
recursive fn choice_loop(ir: IR, id: i64) -> bool {
    if id < 0 { return false; }
    let n = ir.nodes[id];
    if n.kind == N_WHILE { return true; }
    if n.kind == N_IF { return choice_loop(ir, n.right) || choice_loop(ir, n.third); }
    if n.kind == N_BLOCK {
        var item = n.first;
        while item >= 0 {
            if choice_loop(ir, item) { return true; }
            item = ir.nodes[item].next;
        }
    }
    return false;
}

fn save_query(bs: Binding[>..]&, owner: Node, out: u8[>..]&) {
    let tmp = open_answer(bs, owner, out);
    out.append(str("S.bind(S.first(v", tmp, "), +v", tmp + 2, " => "));
}

fn next_required(ir: IR, item: i64, kind: i64, parent: Node) -> i64 {
    if item < 0 || ir.nodes[item].kind != kind { reject(ir, parent, "unexpected recursive iteration shape"); }
    return item;
}

// Direct indexed folds can appear in different arms of a query. Unlike
// the single borrowed-row fold, each one has its own cursor type, test,
// child key and update. The rank tables must agree across those arms.
fn indexed_table(c: Context, field: Node, cursor: Binding, work: Work&) -> i64 {
    let ir = c.ir;
    let row = ir.nodes[next_required(ir, field.left, N_INDEX, field)];
    check_row(ir, row);
    let at = ir.nodes[row.right];
    let slot, table = table_member(c, ir.nodes[row.left], work);
    if at.kind != N_NAME || at.symbol != cursor.symbol || at.ty != cursor.ty ||
       slot != latest(c.bindings, ir.nodes[c.function.first].symbol) {
        reject(ir, field, "expected a link column at the current cursor");
    }
    return table;
}

fn indexed_slots(ir: IR, f: Node, bs: const Binding[:], id: i64, work: Work&, out: u8[>..]&) -> Binding {
    let owner = ir.nodes[f.first];
    let loop_node = ir.nodes[id];
    let body = ir.nodes[loop_node.right];
    let first = ir.nodes[body.first];
    if owner.next < 0 || ir.nodes[owner.next].ty != I64 || ir.nodes[owner.next].next >= 0 ||
       ir.nodes[f.left].ty != I64 || loop_node.next >= 0 || loop_node.ty != 0 || loop_node.coerced >= 0 ||
       first.coerced >= 0 || body.ty != 0 || body.coerced >= 0 {
        reject(ir, loop_node, "expected a terminal field loop in a signed receiver query");
    }
    var action = body.first;
    var condition = -1;
    var child = -1;
    var advance = first.next;
    var target = action;
    if first.kind == N_VARIABLE {
        // Bind the child answer before a guarded accumulator replacement.
        if first.symbol < 0 || first.ty != I64 || (first.flags & (F_VAR | F_MULTI)) != 0 {
            reject(ir, first, "expected an immutable child result");
        }
        child = first.right;
        action = next_required(ir, first.next, N_IF, first);
        let change = ir.nodes[action];
        let yes = ir.nodes[next_required(ir, change.right, N_BLOCK, change)];
        target = next_required(ir, yes.first, N_ASSIGN, change);
        if change.third >= 0 || ir.nodes[target].next >= 0 || ir.nodes[target].integer != 36 {
            reject(ir, change, "expected a single guarded assignment");
        }
        advance = change.next;
    } else {
        // The sum may be guarded, e.g. to exclude padding fields.
        if first.kind == N_IF {
            let yes = ir.nodes[next_required(ir, first.right, N_BLOCK, first)];
            if first.ty != 0 || first.left < 0 || ir.nodes[first.left].ty != BOOL ||
               first.third >= 0 || yes.ty != 0 || yes.coerced >= 0 ||
               yes.first < 0 || ir.nodes[yes.first].next >= 0 {
                reject(ir, first, "expected a single guarded sum");
            }
            condition = first.left;
            action = yes.first;
        }
        target = next_required(ir, action, N_ASSIGN, first);
        let add = ir.nodes[target];
        if add.integer != 26 || add.ty != 0 || add.coerced >= 0 || add.symbol >= 0 {
            reject(ir, add, "expected a signed sum of child results");
        }
        child = add.right;
    }
    let step = ir.nodes[next_required(ir, advance, N_ASSIGN, loop_node)];
    let current = ir.nodes[next_required(ir, step.left, N_NAME, step)];
    let acc = ir.nodes[next_required(ir, ir.nodes[target].left, N_NAME, first)];
    let pos = latest(bs, current.symbol);
    let value = latest(bs, acc.symbol);
    if pos < 0 || value < 0 || current.symbol < 0 || acc.symbol < 0 || pos == value ||
       (current.ty != I32 && current.ty != I64) || bs[pos].ty != current.ty ||
       acc.ty != I64 || bs[value].ty != I64 || acc.coerced >= 0 ||
       step.next >= 0 || step.coerced >= 0 || step.integer != 36 {
        reject(ir, step, "expected signed cursor advance and independent accumulator");
    }
    let decl = ir.symbols[acc.symbol].declaration;
    if decl < 0 || ir.nodes[decl].kind != N_VARIABLE || (ir.nodes[decl].flags & F_VAR) == 0 {
        reject(ir, acc, "expected a mutable accumulator");
    }
    let call = ir.nodes[next_required(ir, child, N_CALL, first)];
    let c = Context { ir, bs, f, -1 };
    if !same_receiver(c, call) || call.symbol != f.symbol || call.ty != I64 ||
       call.coerced >= 0 || ir.nodes[call.first].ty != owner.ty ||
       ir.nodes[call.first].coerced >= 0 || call.next >= 0 {
        reject(ir, call, "expected direct recursion on the same receiver");
    }
    let arg = ir.nodes[next_required(ir, ir.nodes[call.first].next, N_MEMBER, call)];
    let next = ir.nodes[next_required(ir, step.right, N_MEMBER, step)];
    let links = indexed_table(c, arg, bs[pos], work);
    if arg.next >= 0 || (arg.ty != I32 && arg.ty != I64) ||
       indexed_table(c, next, bs[pos], work) != links {
        reject(ir, call, "expected a child key and successor from the same table");
    }
    var keys = -1;
    for b in bs {
        if b.symbol < 0 { continue; }
        let local = ir.symbols[b.symbol].declaration;
        if local < 0 || ir.nodes[local].kind != N_VARIABLE || ir.nodes[local].right < 0 { continue; }
        let ref = row_value(ir, ir.nodes[ir.nodes[local].right]);
        if ref < 0 { continue; }
        let row = ir.nodes[ref];
        let slot, table = table_member(c, ir.nodes[row.left], work);
        if keys >= 0 || slot != latest(bs, owner.symbol) || ir.nodes[row.right].kind != N_NAME ||
           ir.nodes[row.right].symbol != ir.nodes[owner.next].symbol {
            reject(ir, row, "expected one row borrowed at the query key");
        }
        keys = table;
    }
    if keys < 0 || keys == links || (work.keys >= 0 && (work.keys != keys || work.links != links)) {
        reject(ir, loop_node, "expected common, distinct key and link tables");
    }
    work.keys = keys;
    work.links = links;
    out.append(str("visit", work.indexed.len, "(v", latest(bs, owner.symbol), ",v", pos, ",v", value, ")"));
    work.indexed.push(IndexedFold { id, condition, child, action, advance, bs[pos], bs[value] });
    return bs[value];
}

// A Boolean fold may terminate on the first successful child. Its carried
// bit is initially false and only the assignment before break can set it.
// The separate integer argument increases on both direct and indexed calls.
fn scan_child(ir: IR, f: Node, call: Node, depth: i64) -> Node {
    let owner = ir.nodes[f.first];
    if call.kind != N_CALL || call.symbol != f.symbol || call.ty != BOOL || call.coerced >= 0 ||
       call.first < 0 || !counter(ir.nodes[call.first], owner.symbol, owner.ty) {
        reject(ir, call, "expected recursion on the same receiver");
    }
    let child = ir.nodes[next_required(ir, ir.nodes[call.first].next, N_MEMBER, call)];
    if depth < 0 {
        // A cached search hands its Boolean mode to every child unchanged.
        let param = ir.nodes[owner.next].next;
        if (child.ty != I32 && child.ty != I64) || child.coerced >= 0 || (param < 0) != (child.next < 0) ||
           (param >= 0 && (!counter(ir.nodes[child.next], ir.nodes[param].symbol, BOOL) ||
                           ir.nodes[child.next].next >= 0)) {
            reject(ir, call, "expected a child key and the same search mode");
        }
        return child;
    }
    let add = ir.nodes[next_required(ir, child.next, N_BINARY, call)];
    let one = ir.nodes[next_required(ir, add.right, N_INTEGER, add)];
    if (child.ty != I32 && child.ty != I64) || child.coerced >= 0 ||
       add.integer != 21 || add.ty != I64 || add.aux != I64 || add.next >= 0 || add.left < 0 ||
       !counter(ir.nodes[add.left], depth) || one.ty != I64 || one.integer != 1 {
        reject(ir, call, "expected a child key and unit depth increment");
    }
    return child;
}

fn direct_scan(c: Context, call: Node, work: Work&) {
    let ir = c.ir;
    let arg = scan_child(ir, c.function, call, work.depth);
    let local = local_row(c, arg);
    if local < 0 || work.keys >= 0 { reject(ir, call, "expected one direct child of the borrowed row"); }
    let decl = ir.nodes[ir.symbols[c.bindings[local].symbol].declaration];
    let index = if decl.kind == N_VARIABLE && decl.right >= 0 { row_value(ir, ir.nodes[decl.right]) } else { -1 };
    if index < 0 { reject(ir, call, "expected a borrowed row at the query key"); }
    let row = ir.nodes[index];
    let owner = ir.nodes[c.function.first];
    let slot, table = table_member(c, ir.nodes[row.left], work);
    if slot != latest(c.bindings, owner.symbol) || !counter(ir.nodes[row.right], ir.nodes[owner.next].symbol) {
        reject(ir, call, "expected the current query row");
    }
    work.keys = table;
}

fn scan_table(c: Context, field: Node, cursor: Binding, work: Work&) -> i64 {
    let ir = c.ir;
    let row = ir.nodes[next_required(ir, field.left, N_INDEX, field)];
    check_row(ir, row);
    let slot, key = table_member(c, ir.nodes[row.left], work);
    if !counter(ir.nodes[row.right], cursor.symbol, cursor.ty) ||
       slot != latest(c.bindings, ir.nodes[c.function.first].symbol) {
        reject(ir, field, "expected a field of the current cursor");
    }
    return key;
}

fn scan_slots(ir: IR, f: Node, bs: const Binding[:], id: i64, work: Work&, out: u8[>..]&) -> Binding {
    let loop_node = ir.nodes[id];
    let body = ir.nodes[next_required(ir, loop_node.right, N_BLOCK, loop_node)];
    let branch = ir.nodes[next_required(ir, body.first, N_IF, body)];
    let yes = ir.nodes[next_required(ir, branch.right, N_BLOCK, branch)];
    let set = ir.nodes[next_required(ir, yes.first, N_ASSIGN, yes)];
    let stop = ir.nodes[next_required(ir, set.next, N_BREAK, set)];
    let bit = ir.nodes[next_required(ir, set.right, N_BOOL, set)];
    let acc = ir.nodes[next_required(ir, set.left, N_NAME, set)];
    let advance = ir.nodes[next_required(ir, branch.next, N_ASSIGN, branch)];
    let current = ir.nodes[next_required(ir, advance.left, N_NAME, advance)];
    let pos = latest(bs, current.symbol);
    let value = latest(bs, acc.symbol);
    if loop_node.next >= 0 || loop_node.ty != 0 || loop_node.coerced >= 0 ||
       branch.left < 0 || branch.ty != 0 || branch.third >= 0 || branch.coerced >= 0 ||
       set.integer != 36 || set.ty != 0 || set.coerced >= 0 || bit.ty != BOOL || bit.integer != 1 ||
       bit.coerced >= 0 || stop.next >= 0 || stop.symbol != id || stop.ty != 0 ||
       advance.next >= 0 || advance.integer != 36 || advance.coerced >= 0 ||
       pos < 0 || value < 0 || current.symbol < 0 || acc.symbol < 0 || pos == value ||
       (current.ty != I32 && current.ty != I64) || bs[pos].ty != current.ty ||
       !counter(acc, bs[value].symbol, BOOL) || bs[value].ty != BOOL || latest(bs[..value], acc.symbol) >= 0 {
        reject(ir, loop_node, "expected a cursor and one successful break");
    }
    let result = ir.nodes[next_required(ir, ir.symbols[acc.symbol].declaration, N_VARIABLE, acc)];
    let initial = ir.nodes[next_required(ir, result.right, N_BOOL, result)];
    if (result.flags & (F_VAR | F_MULTI)) != F_VAR || initial.ty != BOOL || initial.integer != 0 {
        reject(ir, result, "expected an initially false local result");
    }
    let cond = ir.nodes[branch.left];
    let gated = cond.kind == N_BINARY && cond.integer == 52;
    if gated && (cond.left < 0 || returns_receiver(ir, f, cond.left)) {
        reject(ir, cond, "expected a read-only filter");
    }
    let child = next_required(ir, if gated { cond.right } else { branch.left }, N_CALL, cond);
    let arg = scan_child(ir, f, ir.nodes[child], work.depth);
    let next = ir.nodes[next_required(ir, advance.right, N_MEMBER, advance)];
    let c = Context { ir, bs, f, -1 };
    let links = scan_table(c, arg, bs[pos], work);
    if links == work.keys || (work.links >= 0 && work.links != links) || scan_table(c, next, bs[pos], work) != links {
        reject(ir, branch, "expected the same distinct link table for all cursors");
    }
    work.links = links;
    out.append(str("visit", work.scans.len, "(v", latest(bs, ir.nodes[f.first].symbol), ",v", pos, ",v", value, ")"));
    work.scans.push(BreakScan { id, branch.left, child, branch.next, bs[pos], bs[value] });
    return bs[value];
}

// Resolve each child in the current receiver. Only the false path reads
// the next link, and it reads it through the receiver returned by the child.
// A successful child breaks immediately, even on the last visit.
fn emit_break_scans(ir: IR, index: i64, start: i64, body_start: i64, work: Work&, out: u8[>..]&) {
    let f = ir.nodes[index];
    let owner = ir.nodes[f.first];
    if work.shared.len != 0 || work.keys < 0 || work.links < 0 || work.keys == work.links ||
       work.scans.len == 0 || work.fold >= 0 {
        reject(ir, f, "expected a direct child and indexed recursive scans");
    }
    var entry: u8[>..] = [];
    entry.append(out[body_start..]);
    out.resize(start, 0);
    let k = work.ordinal;
    let callback = "@+r: S.Value -> @+i: S.Value -> @+x: S.Value -> S.Value";
    let args = "(+mode: Nat, +v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value";
    for part in 2 {
        out.append(str("def ", if part == 0 { "test" } else { "adjust" }, k, args));
        if part == 1 { out.append(str(", child: ", callback)); }
        out.append(") -> S.Value:\n  match mode:\n");
        for scan, mode in work.scans {
            var bs: Binding[>..] = [Binding { owner.symbol, owner.ty }, scan.cursor, Binding { work.depth, I64 }, scan.acc];
            out.append(str("    case ", mode, "n: "));
            if part == 0 {
                expr(Context { ir, bs, f, -1 }, ir.nodes[scan.loop_id].left, work, out);
            } else {
                out.append("S.chain(");
                work.indexed_child = scan.child;
                emit_query(Context { ir, bs, f, -1 }, scan.test, work, out);
                work.indexed_child = -1;
                out.append(", +pair => S.bind(S.second(pair), +v4 => S.apply(~S.pair, pair, S.choose(S.first(pair), v1, ");
                bs.push(Binding { owner.symbol, owner.ty });
                let next = local_assignment(Context { ir, bs, f, -1 }, ir.nodes[scan.advance], -1, work, out);
                if next.symbol != scan.cursor.symbol { reject(ir, ir.nodes[scan.advance], "unexpected cursor"); }
                out.append("))))");
            }
            out.push(10);
        }
        out.append("    case _: S.Fault{}\n\n");
    }
    let name = str("query", k);
    out.append(str("def start", k, "(+v0: S.Value, +v1: S.Value, +v2: S.Value"));
    for i in work.constants.len { out.append(str(", +c", i, ": Nat")); }
    out.append(str(", child: ", callback));
    for mode in work.scans.len { out.append(str(", visit", mode, ": ", callback)); }
    out.append(") -> S.Value:\n");
    out.append(entry);
    // Specialize the complete traversal once. All descendants receive
    // exactly the same literal arguments, independently of the branch.
    var vars: u8[>..] = [];
    out.append(str("\n\ndef ", name, "(plan: S.Schedule, +mode: Nat, +v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value"));
    for i in work.constants.len {
        out.append(str(", +c", i, ": Nat"));
        vars.append(str(",c", i));
    }
    out.append(str(") -> S.Value:\n",
                   "  match plan:\n    case S.Exhausted{}: S.Fault{}\n    case S.NoChild{}: S.Fault{}\n",
                   "    case S.Query{S.Visit{+sub,+tail}}:\n",
                   "      start", k, "(v0,v1,v2", vars, ",+r => +i => +d => ", name, "(sub,1n,r,i,d,S.bit(False{})", vars, ")"));
    for mode in work.scans.len {
        out.append(str(",+r => +i => +a => ", name, "(S.Visit{sub,tail},", mode, "n,r,i,v2,a", vars, ")"));
    }
    out.append(str(")\n    case S.Visit{sub,rest}:\n",
                   "      S.choose(test", k, "(mode,v0,v1,v2,v3),\n",
                   "        S.chain(adjust", k, "(mode,v0,v1,v2,v3,+r => +i => +d => ", name, "(sub,1n,r,i,d,S.bit(False{})", vars, ")), +step =>\n",
                   "          S.choose(S.first(S.first(step)), S.first(step),\n",
                   "            S.bind(S.second(step), +next => S.bind(S.second(S.first(step)), +r =>\n",
                   "              ", name, "(rest,mode,r,next,v2,v3", vars, "))))),\n",
                   "        S.apply(~S.pair, v3, v0))\n    case _: S.Fault{}\n\n",
                   "def fn", index, "(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:\n  ", name,
                   "(S.schedule(S.clone_budget(Nat.sub(S.visits(S.member(v0, ", work.keys, "n)),1n)), S.visits(S.member(v0, ",
                   work.links, "n))), 1n, v0, v1, v2, S.bit(False{})"));
    for value in work.constants { out.append(str(",", value, "n")); }
    out.push(')');
}

recursive fn mentions(ir: IR, id: i64, symbol: i64) -> bool {
    if id < 0 { return false; }
    let n = ir.nodes[id];
    return (n.kind == N_NAME && n.symbol == symbol) || mentions(ir, n.left, symbol) || mentions(ir, n.right, symbol) ||
           mentions(ir, n.third, symbol) || mentions(ir, n.first, symbol) || mentions(ir, n.next, symbol);
}

// Without an array child, the row borrowed at the query key is the only
// place that names the key table.
fn searched_table(c: Context, work: Work&) -> i64 {
    let ir = c.ir;
    let owner = ir.nodes[c.function.first];
    var keys = -1;
    for b in c.bindings {
        if b.symbol < 0 { continue; }
        let local = ir.symbols[b.symbol].declaration;
        if local < 0 || ir.nodes[local].kind != N_VARIABLE || ir.nodes[local].right < 0 { continue; }
        let ref = row_value(ir, ir.nodes[ir.nodes[local].right]);
        if ref < 0 { continue; }
        let row = ir.nodes[ref];
        let slot, table = table_member(c, ir.nodes[row.left], work);
        if keys >= 0 || slot != latest(c.bindings, owner.symbol) ||
           !counter(ir.nodes[row.right], ir.nodes[owner.next].symbol) {
            reject(ir, row, "expected one row borrowed at the query key");
        }
        keys = table;
    }
    if keys < 0 { reject(ir, c.function, "expected a row borrowed at the query key"); }
    return keys;
}

// A fold returns only its accumulator and receiver. Its cursor has to live
// in the block of the loop, unused by the rest of that block, or a later
// read would see the value from before the loop.
fn loop_cursor(ir: IR, id: i64, symbol: i64) {
    let scan = ir.nodes[id];
    var item = if symbol >= 0 { ir.symbols[symbol].declaration } else { -1 };
    if item >= 0 && ir.nodes[item].kind != N_VARIABLE { item = -1; }
    while item >= 0 && item != id { item = ir.nodes[item].next; }
    if item != id || mentions(ir, scan.next, symbol) { reject(ir, scan, "loop cursor outlives its loop"); }
}

// One loop over a borrowed link row. A hit assigns a literal and breaks.
// The traversal only reports whether it stopped, and the assignment is
// applied once, to the flag as it was before the loop.
fn search_slots(ir: IR, f: Node, bs: const Binding[:], id: i64, work: Work&, out: u8[>..]&) -> Binding {
    let scan = ir.nodes[id];
    let body = ir.nodes[next_required(ir, scan.right, N_BLOCK, scan)];
    let row = ir.nodes[next_required(ir, body.first, N_VARIABLE, body)];
    let branch = ir.nodes[next_required(ir, row.next, N_IF, row)];
    // A tail query tests the padding bit in a guard of its own.
    let arm = ir.nodes[next_required(ir, branch.right, N_BLOCK, branch)];
    let gate = if work.tailing { ir.nodes[next_required(ir, arm.first, N_IF, arm)] } else { branch };
    let yes = ir.nodes[next_required(ir, gate.right, N_BLOCK, gate)];
    if work.tailing && (gate.next >= 0 || gate.left < 0 || ir.nodes[gate.left].ty != BOOL || gate.ty != 0 ||
                        gate.third >= 0 || gate.coerced >= 0 || work.nested_child < 0) {
        reject(ir, gate, "expected one query guard in a field search");
    }
    let set = ir.nodes[next_required(ir, yes.first, N_ASSIGN, yes)];
    let stop = ir.nodes[next_required(ir, set.next, N_BREAK, set)];
    let bit = ir.nodes[next_required(ir, set.right, N_BOOL, set)];
    let acc = ir.nodes[next_required(ir, set.left, N_NAME, set)];
    let advance = ir.nodes[next_required(ir, branch.next, N_ASSIGN, branch)];
    let current = ir.nodes[next_required(ir, advance.left, N_NAME, advance)];
    let link = ir.nodes[next_required(ir, advance.right, N_MEMBER, advance)];
    let pos = latest(bs, current.symbol);
    let value = latest(bs, acc.symbol);
    if work.tailing {
        if work.keys >= 0 { reject(ir, body, "expected one field search in a tail query"); }
    } else if work.keys < 0 { work.keys = searched_table(Context { ir, bs, f, -1 }, work); }
    else { work.querying = true; }
    if work.scans.len != 0 || (!work.tailing && scan.next >= 0) || scan.ty != 0 || scan.coerced >= 0 ||
       body.coerced >= 0 || branch.left < 0 || branch.ty != 0 || branch.third >= 0 || branch.coerced >= 0 ||
       set.integer != 36 || set.ty != 0 || set.coerced >= 0 || bit.ty != BOOL || bit.coerced >= 0 ||
       stop.next >= 0 || stop.symbol != id || stop.ty != 0 ||
       advance.next >= 0 || advance.integer != 36 || advance.coerced >= 0 ||
       pos < 0 || value < 0 || pos == value || (current.ty != I32 && current.ty != I64) ||
       !counter(current, bs[pos].symbol, bs[pos].ty) || !counter(acc, bs[value].symbol, BOOL) {
        reject(ir, scan, "expected a cursor and one break after a recursive hit");
    }
    loop_cursor(ir, id, current.symbol);
    let result = ir.nodes[next_required(ir, ir.symbols[acc.symbol].declaration, N_VARIABLE, acc)];
    if (result.flags & (F_VAR | F_MULTI)) != F_VAR || row.symbol < 0 || row.right < 0 || row.coerced >= 0 ||
       (row.flags & (F_VAR | F_MULTI)) != 0 || row.ty != ir.nodes[row.right].ty || row_value(ir, ir.nodes[row.right]) < 0 {
        reject(ir, row, "expected a mutable result and a borrowed link row");
    }
    let at = ir.nodes[row_value(ir, ir.nodes[row.right])];
    let slot, links = table_member(Context { ir, bs, f, -1 }, ir.nodes[at.left], work);
    if slot != latest(bs, ir.nodes[f.first].symbol) || links == work.keys ||
       !counter(ir.nodes[at.right], current.symbol, current.ty) {
        reject(ir, row, "expected the row at the cursor in a separate link table");
    }
    work.links = links;
    // Find the child under an optional filter and an optional negation.
    // Other queries on the same receiver can decide the search before it.
    var child: i64 = -1;
    if work.tailing {
        if returns_receiver(ir, f, branch.left) { reject(ir, branch, "expected a read-only filter before the field queries"); }
    } else {
        let cond = ir.nodes[branch.left];
        if cond.kind != N_BINARY || cond.integer != 52 || cond.right < 0 || returns_receiver(ir, f, cond.left) {
            reject(ir, cond, "expected a read-only filter before the child query");
        }
        var last = cond.right;
        if ir.nodes[last].kind == N_BINARY && ir.nodes[last].integer == 53 && ir.nodes[last].right >= 0 {
            last = ir.nodes[last].right;
        }
        let hit = ir.nodes[last];
        child = next_required(ir, if hit.kind == N_UNARY && hit.integer == 47 { hit.left } else { last }, N_CALL, cond);
    }
    for part in 2 {
        if part == 0 && child < 0 { continue; }
        let column = if part == 0 { scan_child(ir, f, ir.nodes[child], -1) } else { link };
        let base = ir.nodes[next_required(ir, column.left, N_UNARY, column)];
        if base.integer != 23 || base.left < 0 || !counter(ir.nodes[base.left], row.symbol, row.ty) {
            reject(ir, column, "expected a column of the borrowed row");
        }
    }
    // The only other local a step may read is the borrowed type row.
    for b in bs {
        if b.symbol < 0 || b.symbol == current.symbol ||
           (!mentions(ir, scan.right, b.symbol) && !mentions(ir, scan.left, b.symbol)) { continue; }
        let decl = ir.nodes[ir.symbols[b.symbol].declaration];
        if decl.kind != N_VARIABLE || decl.right < 0 || row_value(ir, ir.nodes[decl.right]) < 0 { continue; }
        work.outer = b;
    }
    if work.tailing {
        // The descent has one level for each row of the borrowed type's table.
        if work.outer.symbol < 0 { reject(ir, scan, "expected a field search under a borrowed row"); }
        let decl = ir.nodes[ir.symbols[work.outer.symbol].declaration];
        let from, keys = table_member(Context { ir, bs, f, -1 }, ir.nodes[ir.nodes[row_value(ir, ir.nodes[decl.right])].left], work);
        if from != slot || keys == links { reject(ir, decl, "expected the queried row in a table of its own"); }
        work.keys = keys;
    }
    let k = work.ordinal;
    let tmp = bs.len;
    out.append(str("S.chain(visit", k, "(v", latest(bs, ir.nodes[f.first].symbol), ", v", pos));
    if work.outer.symbol >= 0 { out.append(str(", v", latest(bs, work.outer.symbol))); }
    out.append(str("), +v", tmp, " => S.bind(S.second(v", tmp, "), +v", tmp + 1, " => S.apply(~S.pair, S.choose(S.first(v", tmp,
                   "), S.bit(", if bit.integer == 0 { "False" } else { "True" }, "{}), v", value, "), v", tmp + 1, ")))"));
    work.scans.push(BreakScan { id, gate.left, child, branch.next, bs[pos], bs[value] });
    return bs[value];
}

// Query and scan share one definition and one schedule. The array child
// has the rank of any field child. Only a miss reads the next link, and
// it reads it through the receiver that the child returned.
fn emit_search(ir: IR, index: i64, start: i64, body_start: i64, work: Work&, out: u8[>..]&) {
    let f = ir.nodes[index];
    let owner = ir.nodes[f.first];
    if work.shared.len != 0 || work.scans.len != 1 || work.keys < 0 || work.links < 0 || work.fold >= 0 {
        reject(ir, f, "expected one field search after any array query");
    }
    let scan = work.scans[0];
    let param = ir.nodes[owner.next].next;
    var entry: u8[>..] = [];
    entry.append(out[body_start..]);
    out.resize(start, 0);
    let k = work.ordinal;
    // The key or cursor is v1. A Boolean mode, then the outer row, follow.
    var bs: Binding[>..] = [Binding { owner.symbol, owner.ty }, scan.cursor];
    var mode: u8[>..] = [];
    var more: u8[>..] = [];
    var signature: u8[>..] = [];
    var closure: u8[>..] = [];
    if param >= 0 {
        bs.push(Binding { ir.nodes[param].symbol, BOOL });
        mode.append(",v2");
        more.append(", +v2: S.Value");
    }
    if work.outer.symbol >= 0 {
        signature.append(str(", +v", bs.len, ": S.Value"));
        closure.append(str(",v", bs.len));
        bs.push(work.outer);
    }
    let args = str("(+v0: S.Value, +v1: S.Value", more, signature);
    let calls = str("(v0,v1", mode, closure);
    let size = bs.len;
    let row = ir.nodes[ir.nodes[ir.nodes[scan.loop_id].right].first];
    // The recursive call passes its own mode argument to the child.
    let direct = str("child: @+r: S.Value -> @+i: S.Value -> ", if param >= 0 { "@+b: S.Value -> " } else { "" }, "S.Value");
    let into = if param >= 0 { ",+r => +i => +b => " } else { ",+r => +i => " };
    let given = if param >= 0 { ",b" } else { "" };
    out.append(str("def test", k, args, ") -> S.Value:\n  "));
    expr(Context { ir, bs, f, -1 }, ir.nodes[scan.loop_id].left, work, out);
    out.append(str("\n\ndef read", k, args, ") -> S.Value:\n  "));
    expr(Context { ir, bs, f, -1 }, row.right, work, out);
    out.append(str("\n\ndef adjust", k, args, ", ", direct, ") -> S.Value:\n  S.bind(read", k, calls, "), +v", size, " =>\n    S.chain("));
    bs.push(Binding { row.symbol, row.ty });
    work.indexed_child = scan.child;
    emit_query(Context { ir, bs, f, -1 }, scan.test, work, out);
    work.indexed_child = -1;
    out.append(str(", +pair => S.bind(S.second(pair), +v", size + 1, " => S.apply(~S.pair, pair, S.choose(S.first(pair), v1, "));
    bs.push(Binding { owner.symbol, owner.ty });
    let next = local_assignment(Context { ir, bs, f, -1 }, ir.nodes[scan.advance], -1, work, out);
    if next.symbol != scan.cursor.symbol { reject(ir, ir.nodes[scan.advance], "unexpected cursor"); }
    out.append(")))))\n\n");
    out.append(str("def start", k, "(+v0: S.Value, +v1: S.Value", more));
    if work.querying { out.append(str(", ", direct)); }
    out.append(str(", visit", k,
                   ": @+r: S.Value -> @+i: S.Value -> ", if closure.len > 0 { "@+t: S.Value -> " } else { "" }, "S.Value) -> S.Value:\n"));
    out.append(entry);
    let rest = if closure.len > 0 { ",S.Fault{}" } else { "" };
    let name = str("query", k);
    out.append(str("\n\ndef ", name, "(plan: S.Schedule, +v0: S.Value, +v1: S.Value", more, signature, ") -> S.Value:\n",
                   "  match plan:\n    case S.Exhausted{}: S.Fault{}\n    case S.NoChild{}: S.Fault{}\n",
                   "    case S.Query{S.Visit{+sub,+tail}}:\n",
                   "      start", k, "(v0,v1", mode));
    if work.querying { out.append(str(into, name, "(sub,r,i", given, rest, ")")); }
    out.append(",");
    out.append(str(if closure.len > 0 { "+r => +i => +t => " } else { "+r => +i => " }, name, "(S.Visit{sub,tail},r,i", mode,
                   if closure.len > 0 { ",t" } else { "" }, "))\n",
                   "    case S.Visit{sub,rest}:\n",
                   "      S.choose(test", k, calls, "),\n",
                   "        S.chain(adjust", k, calls, into, name, "(sub,r,i", given, rest, ")), +step =>\n",
                   "          S.choose(S.first(S.first(step)), S.first(step),\n",
                   "            S.bind(S.second(step), +next => S.bind(S.second(S.first(step)), +r => ",
                   name, "(rest,r,next", mode, closure, "))))),\n",
                   "        S.apply(~S.pair, S.bit(False{}), v0))\n    case _: S.Fault{}\n\n",
                   "def fn", index, "(+v0: S.Value, +v1: S.Value", more, ") -> S.Value:\n  ", name,
                   "(S.schedule(S.visits(S.member(v0, ", work.keys, "n)), S.visits(S.member(v0, ", work.links, "n))), v0, v1", mode, rest, ")"));
}

recursive fn calls_symbol(ir: IR, id: i64, symbol: i64) -> bool {
    if id < 0 { return false; }
    let n = ir.nodes[id];
    return (n.kind == N_CALL && n.symbol == symbol) || calls_symbol(ir, n.left, symbol) || calls_symbol(ir, n.right, symbol) ||
           calls_symbol(ir, n.third, symbol) || calls_symbol(ir, n.first, symbol) || calls_symbol(ir, n.next, symbol);
}

// A guarded block that ends in a conditional update after a field search.
// A search that calls its own function for each field has another shape.
fn tail_branch(ir: IR, f: Node, id: i64) -> bool {
    let n = ir.nodes[id];
    if n.kind != N_IF || n.third >= 0 || n.right < 0 || ir.nodes[n.right].kind != N_BLOCK { return false; }
    var last = ir.nodes[n.right].first;
    while last >= 0 && ir.nodes[last].next >= 0 { last = ir.nodes[last].next; }
    return last >= 0 && ir.nodes[last].kind == N_IF && ir.nodes[last].third < 0 && choice_loop(ir, last) &&
           !calls_symbol(ir, last, f.symbol);
}

// Every level asks for one tail type, so the row count of the type table
// bounds the descent. The field search has the budget of the link table.
fn emit_tail(ir: IR, index: i64, start: i64, body_start: i64, work: Work&, out: u8[>..]&) {
    let f = ir.nodes[index];
    let owner = ir.nodes[f.first];
    if work.shared.len != 0 || work.scans.len != 1 || work.keys < 0 || work.links < 0 || work.keys == work.links ||
       work.fold >= 0 || work.nested_child < 0 || work.indexed.len != 0 {
        reject(ir, f, "expected one tail query and one field search");
    }
    work.lifting = false;
    let scan = work.scans[0];
    var entry: u8[>..] = [];
    entry.append(out[body_start..]);
    out.resize(start, 0);
    let k = work.ordinal;
    var bs: Binding[>..] = [Binding { owner.symbol, owner.ty }, scan.cursor];
    var signature: u8[>..] = [];
    var closure: u8[>..] = [];
    if work.outer.symbol >= 0 {
        signature.append(", +v2: S.Value");
        closure.append(",v2");
        bs.push(work.outer);
    }
    let args = str("(+v0: S.Value, +v1: S.Value", signature);
    let calls = str("(v0,v1", closure);
    let size = bs.len;
    let body = ir.nodes[ir.nodes[scan.loop_id].right];
    let row = ir.nodes[body.first];
    out.append(str("def test", k, args, ") -> S.Value:\n  "));
    expr(Context { ir, bs, f, -1 }, ir.nodes[scan.loop_id].left, work, out);
    out.append(str("\n\ndef read", k, args, ") -> S.Value:\n  "));
    expr(Context { ir, bs, f, -1 }, row.right, work, out);
    bs.push(Binding { row.symbol, row.ty });
    // The filter is pure. A field that it rejects keeps the receiver.
    out.append(str("\n\ndef hit", k, args, ", +v", size, ": S.Value) -> S.Value:\n  S.choose("));
    expr(Context { ir, bs, f, -1 }, ir.nodes[row.next].left, work, out);
    out.append(", ");
    emit_query(Context { ir, bs, f, -1 }, scan.test, work, out);
    out.append(", S.apply(~S.pair, S.bit(False{}), v0))");
    out.append(str("\n\ndef adjust", k, args, ") -> S.Value:\n  S.bind(read", k, calls, "), +v", size, " =>\n    S.chain(hit", k, calls,
                   ",v", size, "), +pair => S.bind(S.second(pair), +v", size + 1, " => S.apply(~S.pair, pair, S.choose(S.first(pair), v1, "));
    bs.push(Binding { owner.symbol, owner.ty });
    let next = local_assignment(Context { ir, bs, f, -1 }, ir.nodes[scan.advance], -1, work, out);
    if next.symbol != scan.cursor.symbol { reject(ir, ir.nodes[scan.advance], "unexpected cursor"); }
    out.append(str(")))))\n\ndef scan", k, "(visits: Nat, +v0: S.Value, +v1: S.Value", signature, ") -> S.Value:\n",
                   "  match visits:\n    case 0n: S.Fault{}\n    case 1n+n:\n",
                   "      S.choose(test", k, calls, "),\n",
                   "        S.chain(adjust", k, calls, "), +step =>\n",
                   "          S.choose(S.first(S.first(step)), S.first(step),\n",
                   "            S.bind(S.second(step), +next => S.bind(S.second(S.first(step)), +r => ",
                   "scan", k, "(n,r,next", closure, "))))),\n",
                   "        S.apply(~S.pair, S.bit(False{}), v0))\n\n",
                   "def visit", k, args, ") -> S.Value:\n  scan", k, "(S.visits(S.member(v0, ", work.links, "n)),v0,v1", closure, ")\n\n",
                   "def level", k, "("));
    var pass: u8[>..] = [];
    var formal: u8[>..] = [];
    for i in work.constants.len {
        formal.append(str("+c", i, ": Nat, "));
        pass.append(str("c", i, ","));
    }
    out.append(formal);
    out.append(str("+v0: S.Value, +v1: S.Value, child: @+r: S.Value -> @+i: S.Value -> S.Value) -> S.Value:\n  "));
    out.append(entry);
    // The last level may not descend. Counting the levels below the first
    // keeps the budget a plain row count, so a proof can compare the
    // entry without unfolding the body.
    out.append(str("\n\ndef query", k, "(depth: Nat, ", formal, "+v0: S.Value, +v1: S.Value) -> S.Value:\n",
                   "  match depth:\n    case 0n: level", k, "(", pass, "v0,v1,+r => +i => S.Fault{})\n",
                   "    case 1n+n: level", k, "(", pass, "v0,v1,+r => +i => query", k, "(n,", pass, "r,i))\n\n",
                   "def fn", index, "(+v0: S.Value, +v1: S.Value) -> S.Value:\n  query", k,
                   "(Nat.sub(S.visits(S.member(v0, ", work.keys, "n)),1n), "));
    for value in work.constants { out.append(str(value, "n, ")); }
    out.append("v0, v1)");
}

// The first local is the signed cursor. Each remaining loop-carried
// local is a Boolean. A break clears the resume bit, preserving every
// assignment before it. Continue and fallthrough retain a live cursor.
fn field_state(bs: const Binding[:], size: i64, again: bool, carry: bool, out: u8[>..]&) {
    out.append(if again { "S.apply(~S.pair, S.bit(True{}), " } else { "S.apply(~S.pair, S.bit(False{}), " });
    if carry { out.append(str("S.apply(~S.pair, v", latest(bs, bs[0].symbol), ", ")); }
    for i in 2..size {
        if i+1 < size { out.append("S.apply(~S.pair, "); }
        out.append(str("v", latest(bs, bs[i].symbol)));
        if i+1 < size { out.append(", "); }
    }
    for i in 2..size { out.push(')'); }
    if carry { out.push(')'); }
}

// Compile a path using SSA versions of the scan locals. A branch with a
// following statement may exit only through an explicit control transfer.
// Read-only row borrows stay scoped to their branch, after any skip test.
recursive fn field_path(ir: IR, f: Node, bs: Binding[>..]&, size: i64, scan: i64, id: i64,
                        carry: bool, work: Work&, out: u8[>..]&) {
    if id < 0 { field_state(bs, size, true, carry, out); return; }
    let n = ir.nodes[id];
    if n.coerced >= 0 { reject(ir, n, "unexpected scan conversion"); }
    if n.kind == N_BREAK || n.kind == N_CONTINUE {
        if n.symbol != scan || n.ty != 0 || n.next >= 0 || n.left >= 0 || n.right >= 0 ||
           n.first >= 0 || n.third >= 0 { reject(ir, n, "expected a transfer to the current scan"); }
        field_state(bs, size, n.kind == N_CONTINUE, carry, out);
        return;
    }
    if n.kind == N_IF {
        let yes = ir.nodes[next_required(ir, n.right, N_BLOCK, n)];
        if n.ty != 0 || n.left < 0 || ir.nodes[n.left].ty != BOOL || yes.coerced >= 0 ||
           yes.next >= 0 || yes.first < 0 || (n.third >= 0 && (n.next >= 0 || ir.nodes[n.third].kind != N_IF)) {
            reject(ir, n, "expected a terminal scan branch");
        }
        if n.next >= 0 {
            var exit = ir.nodes[yes.first];
            if carry && exit.kind == N_ASSIGN && exit.next >= 0 { exit = ir.nodes[exit.next]; }
            if exit.kind != N_CONTINUE && exit.kind != N_BREAK { reject(ir, n, "expected a scan exit"); }
        }
        let saved = bs.len;
        if carry && updating_query(ir, f, n.left) {
            // Both the exiting and continuing paths see this answer's receiver.
            out.append("S.chain(");
            emit_query(Context { ir, bs, f, -1 }, n.left, work, out);
            let answer = open_answer(bs, ir.nodes[f.first], out);
            out.append(str("S.choose(S.first(v", answer, ")"));
        } else {
            out.append("S.choose(");
            expr(Context { ir, bs, f, -1 }, n.left, work, out);
        }
        out.append(", ");
        field_path(ir, f, bs, size, scan, yes.first, carry, work, out);
        out.append(", ");
        field_path(ir, f, bs, size, scan, if n.third >= 0 { n.third } else { n.next }, carry, work, out);
        out.push(')');
        while bs.len > saved { bs.pop(); out.push(')'); }
        return;
    }
    var local = Binding { -1, -1 };
    out.append("S.bind(");
    if n.kind == N_VARIABLE && n.right >= 0 && n.symbol >= 0 && latest(bs, n.symbol) < 0 &&
       (n.flags & (F_VAR | F_MULTI)) == 0 && n.ty == ir.nodes[n.right].ty &&
       row_value(ir, ir.nodes[n.right]) >= 0 {
        expr(Context { ir, bs, f, -1 }, n.right, work, out);
        local = Binding { n.symbol, n.ty };
    } else if n.kind == N_ASSIGN && n.integer == 36 {
        local = local_assignment(Context { ir, bs, f, -1 }, n, -1, work, out);
        if latest(bs[2..size], local.symbol) < 0 { reject(ir, n, "expected an update to a scan local"); }
    } else { reject(ir, n, "expected a read-only field scan"); }
    out.append(str(", +v", bs.len, " => "));
    bs.push(local);
    field_path(ir, f, bs, size, scan, n.next, carry, work, out);
    bs.pop();
    out.push(')');
}

fn field_scan(c: Context, branch: Node, test: i64, start: i64, carry: bool, work: Work&, out: u8[>..]&) -> Binding {
    let ir = c.ir;
    let f = c.function;
    let owner = ir.nodes[f.first];
    if owner.next < 0 || ir.nodes[owner.next].ty != I64 || ir.nodes[owner.next].next >= 0 ||
       branch.ty != 0 || branch.coerced >= 0 || work.shared.len != 0 || work.guarded_scan ||
       work.fold >= 0 || (carry && work.ordinal != 0) || c.cell >= 0 || latest(c.bindings, ir.nodes[owner.next].symbol) != 1 {
        reject(ir, branch, "expected one guarded scan in a receiver query");
    }
    work.guarded_scan = true;
    let k = work.ordinal;
    var bs: Binding[>..] = [c.bindings[0], c.bindings[1]];
    var item = branch.first;
    while item >= 0 && ir.nodes[item].kind == N_VARIABLE {
        let n = ir.nodes[item];
        if n.symbol < 0 || latest(c.bindings, n.symbol) >= 0 || latest(bs, n.symbol) >= 0 ||
           n.right < 0 || n.coerced >= 0 || n.ty != ir.nodes[n.right].ty ||
           (n.flags & (F_VAR | F_MULTI)) != F_VAR ||
           (bs.len == 2 && n.ty != I32 && n.ty != I64) || (bs.len > 2 && n.ty != BOOL) {
            reject(ir, n, "expected a signed cursor and Boolean locals");
        }
        bs.push(Binding { n.symbol, n.ty });
        item = n.next;
    }
    let scan = ir.nodes[next_required(ir, item, N_WHILE, branch)];
    let body = ir.nodes[next_required(ir, scan.right, N_BLOCK, scan)];
    let row = ir.nodes[next_required(ir, body.first, N_VARIABLE, body)];
    let finish = ir.nodes[next_required(ir, scan.next, N_ASSIGN, branch)];
    let lhs = ir.nodes[next_required(ir, finish.left, N_NAME, finish)];
    let result = latest(c.bindings, lhs.symbol);
    if bs.len < 4 || scan.ty != 0 || scan.coerced >= 0 || scan.third >= 0 || scan.left < 0 ||
       ir.nodes[scan.left].ty != BOOL || body.ty != 0 || body.coerced >= 0 || row.right < 0 ||
       row_value(ir, ir.nodes[row.right]) < 0 || finish.next >= 0 || finish.ty != 0 ||
       finish.integer != 36 || finish.coerced >= 0 || finish.right < 0 || ir.nodes[finish.right].ty != BOOL ||
       result < 0 || lhs.symbol < 0 || lhs.ty != BOOL || lhs.coerced >= 0 || c.bindings[result].ty != BOOL {
        reject(ir, branch, "expected a guarded field scan and one Boolean result");
    }
    let decl = ir.nodes[next_required(ir, ir.symbols[lhs.symbol].declaration, N_VARIABLE, lhs)];
    if (decl.flags & F_VAR) == 0 { reject(ir, lhs, "expected a mutable scan result"); }
    let at = ir.nodes[row_value(ir, ir.nodes[row.right])];
    check_row(ir, at);
    let key = ir.nodes[next_required(ir, at.right, N_NAME, row)];
    let slot, table = table_member(c, ir.nodes[at.left], work);
    if key.symbol != bs[2].symbol || key.ty != bs[2].ty || slot != latest(c.bindings, owner.symbol) {
        reject(ir, row, "expected the first row at the scan cursor in the receiver");
    }

    var prefix: u8[>..] = [];
    prefix.append(out[start..]);
    out.resize(start, 0);
    let size = bs.len;
    out.append(str("def move", k, "("));
    for i in size {
        if i > 0 { out.append(", "); }
        out.append(str("+v", i, ": S.Value"));
    }
    out.append(") -> S.Value:\n  ");
    field_path(ir, f, bs, size, item, body.first, carry, work, out);
    let local = Context { ir, bs, f, -1 };
    for part in 2 {
        if part == 0 {
            out.append(str("\n\ndef done", k, "(+v0: S.Value, +v1: S.Value, +state: S.Value) -> S.Value:\n  "));
        } else {
            out.append(str("\n\ndef walk", k, "(n: Nat, +v0: S.Value, +v1: S.Value, +state: S.Value) -> S.Value:\n",
                       "  match n:\n    case 0n: S.Fault{}\n    case 1n+fuel:\n      "));
        }
        for i in 2..size {
            out.append(str("+v", i, " = "));
            if i+1 < size { out.append("S.first("); }
            for j in 2..i { out.append("S.second("); }
            out.append("state");
            for j in 2..i { out.push(')'); }
            if i+1 < size { out.push(')'); }
            out.append(if part == 0 { "\n  " } else { "\n      " });
        }
        if part == 0 {
            if carry { out.append("S.apply(~S.pair, "); }
            expr(local, finish.right, work, out);
            if carry { out.append(", v0)"); }
        } else {
            out.append("S.choose(");
            expr(local, scan.left, work, out);
            out.append(str(",\n        ", if carry { "S.chain(" } else { "S.bind(" }, "move", k, "(v0, v1"));
            for i in 2..size { out.append(str(", v", i)); }
            let updated = if carry { "S.first(S.second(next)), v1, S.second(S.second(next))" }
                          else { "v0, v1, S.second(next)" };
            out.append(str("), +next => S.choose(S.first(next),\n",
                "          walk", k, "(fuel, ", updated, "), done", k, "(", updated, "))),\n",
                "        done", k, "(v0, v1, state))"));
        }
    }
    out.append("\n\n");
    out.append(prefix);
    out.append(if carry { "S.chain(" } else { "S.bind(" });
    out.append(str("S.choose(S.first(v", test, "), "));
    var setup: Binding[>..] = [];
    setup.append(c.bindings);
    var init = branch.first;
    for i in 2..size {
        out.append("S.bind(");
        expr(Context { ir, setup, f, -1 }, ir.nodes[init].right, work, out);
        out.append(str(", +v", setup.len, " => "));
        setup.push(bs[i]);
        init = ir.nodes[init].next;
    }
    out.append(str("walk", k, "(S.visits(S.member(v0, ", table, "n)), v", slot, ", v1, "));
    for i in 2..size {
        if i+1 < size { out.append("S.apply(~S.pair, "); }
        out.append(str("v", latest(setup, bs[i].symbol)));
        if i+1 < size { out.append(", "); }
    }
    for i in 3..size { out.push(')'); }
    out.append(")");
    for i in 2..size { out.push(')'); }
    if carry { out.append(str(", S.apply(~S.pair, v", result, ", v", slot, "))")); }
    else { out.append(str(", v", result, "), +v", c.bindings.len, " => ")); }
    return c.bindings[result];
}


fn fold_slots(ir: IR, f: Node, bs: const Binding[:], id: i64, work: Work&, out: u8[>..]&) -> Binding {
    let iteration = ir.nodes[id];
    if work.fold >= 0 || (f.flags & 16) == 0 || iteration.left < 0 || ir.nodes[iteration.left].ty != BOOL ||
       iteration.third >= 0 || !work.revising { reject(ir, iteration, "expected a single recursive field fold"); }
    if work.depth >= 0 { return scan_slots(ir, f, bs, id, work, out); }
    if work.finding { return search_slots(ir, f, bs, id, work, out); }
    let body = ir.nodes[next_required(ir, iteration.right, N_BLOCK, iteration)];
    if body.first >= 0 && (ir.nodes[body.first].kind != N_VARIABLE || revised_init(ir, ir.nodes[body.first])) {
        return indexed_slots(ir, f, bs, id, work, out);
    }
    if work.indexed.len != 0 { reject(ir, iteration, "mixed recursive field folds"); }
    let row = ir.nodes[next_required(ir, body.first, N_VARIABLE, iteration)];
    let condition = ir.nodes[next_required(ir, row.next, N_IF, iteration)];
    let advance = ir.nodes[next_required(ir, condition.next, N_ASSIGN, iteration)];
    let arm = ir.nodes[next_required(ir, condition.right, N_BLOCK, condition)];
    let child = ir.nodes[next_required(ir, arm.first, N_VARIABLE, condition)];
    let change = ir.nodes[next_required(ir, child.next, N_IF, condition)];
    let yes = ir.nodes[next_required(ir, change.right, N_BLOCK, change)];
    let replace = ir.nodes[next_required(ir, yes.first, N_ASSIGN, change)];
    let current = ir.nodes[next_required(ir, advance.left, N_NAME, iteration)];
    let acc = ir.nodes[next_required(ir, replace.left, N_NAME, iteration)];
    let key = latest(bs, current.symbol);
    let value = latest(bs, acc.symbol);
    if key < 0 || value < 0 || key == value || current.ty != I64 || acc.ty != I64 ||
       advance.next >= 0 || change.next >= 0 || replace.next >= 0 || condition.third >= 0 ||
       condition.left < 0 || ir.nodes[condition.left].ty != BOOL || row.right < 0 || child.right < 0 ||
       (child.flags & (F_VAR | F_MULTI)) != 0 || child.ty != I64 || child.symbol < 0 ||
       row.symbol < 0 || row_value(ir, ir.nodes[row.right]) < 0 || row.ty != ir.nodes[row.right].ty {
        reject(ir, iteration, "expected signed cursor, independent accumulator and child result");
    }
    loop_cursor(ir, id, current.symbol);
    work.fold = id;
    work.acc = acc.symbol;
    work.cursor = current.symbol;
    out.append(str("visit(v", latest(bs, ir.nodes[f.first].symbol),
                   ", v", key, ", v", value, ")"));
    return bs[value];
}

fn emit_ranked(ir: IR, index: i64, start: i64, body_start: i64, work: Work&, out: u8[>..]&) {
    let f = ir.nodes[index];
    let receiver = ir.nodes[f.first];
    if receiver.next < 0 || ir.nodes[receiver.next].next >= 0 || ir.nodes[receiver.next].ty != I64 ||
       work.shared.len != 0 { reject(ir, f, "expected a receiver and signed key"); }
    let iteration = ir.nodes[work.fold];
    let row = ir.nodes[ir.nodes[iteration.right].first];
    let condition = ir.nodes[row.next];
    let advance = ir.nodes[condition.next];
    let child = ir.nodes[ir.nodes[condition.right].first];
    let call = ir.nodes[child.right];
    if call.kind != N_CALL || call.symbol != f.symbol || call.ty != I64 ||
       call.first < 0 || ir.nodes[call.first].kind != N_NAME || ir.nodes[call.first].symbol != receiver.symbol {
        reject(ir, call, "expected direct recursion on the same receiver");
    }
    let arg = ir.nodes[call.first].next;
    if arg < 0 || ir.nodes[arg].next >= 0 || (ir.nodes[arg].ty != I64 && ir.nodes[arg].ty != I32) {
        reject(ir, call, "expected a signed child key");
    }
    var bs: Binding[>..] = [Binding { receiver.symbol, receiver.ty }, Binding { work.cursor, I64 },
                           Binding { work.acc, I64 }];
    var keys: i64 = -1;
    var at = ir.nodes[f.right].first;
    while at >= 0 {
        let item = ir.nodes[at];
        if item.kind == N_VARIABLE && item.right >= 0 && row_value(ir, ir.nodes[item.right]) >= 0 {
            let key = ir.nodes[row_value(ir, ir.nodes[item.right])];
            let slot, pos = table_member(Context { ir, bs, f, -1 }, ir.nodes[key.left], work);
            if slot != 0 || keys >= 0 { reject(ir, item, "expected one key table"); }
            keys = pos;
        }
        at = item.next;
    }
    let link = ir.nodes[row_value(ir, ir.nodes[row.right])];
    let slot, links = table_member(Context { ir, bs, f, -1 }, ir.nodes[link.left], work);
    if slot != 0 || keys < 0 || links == keys { reject(ir, iteration, "expected separate key and link tables"); }
    let name = str("query", work.ordinal);
    var entry: u8[>..] = [];
    entry.append(out[body_start..]);
    out.resize(start, 0);
    let args = "(+v0: S.Value, +v1: S.Value, +v2: S.Value";
    out.append(str("def test", work.ordinal, args, ") -> S.Value:\n  "));
    expr(Context { ir, bs, f, -1 }, iteration.left, work, out);
    out.append(str("\n\ndef read", work.ordinal, args, ") -> S.Value:\n  "));
    expr(Context { ir, bs, f, -1 }, row.right, work, out);
    bs.push(Binding { row.symbol, row.ty });
    out.append(str("\n\ndef key", work.ordinal, args, ", +v3: S.Value) -> S.Value:\n  "));
    if ir.nodes[arg].ty == I32 { out.append("S.widen32("); }
    expr(Context { ir, bs, f, -1 }, arg, work, out);
    if ir.nodes[arg].ty == I32 { out.push(')'); }
    out.append(str("\n\ndef adjust", work.ordinal, args, ", +answer: S.Value) -> S.Value:\n  ",
                   "S.bind(read", work.ordinal, "(v0,v1,v2), +v3 =>\n    S.apply(~S.pair, S.choose("));
    expr(Context { ir, bs, f, -1 }, condition.left, work, out);
    out.append(",\n      S.bind(answer, +pair => S.bind(S.second(pair), +v4 => S.bind(S.first(pair), +v5 => S.apply(~S.pair, ");
    bs.push(Binding { receiver.symbol, receiver.ty });
    bs.push(Binding { child.symbol, child.ty });
    let updated = local_choice(ir, f, -1, bs, child.next, work, out, true);
    if updated.symbol != work.acc { reject(ir, child, "expected the same accumulator"); }
    bs.pop(); bs.pop();
    out.append(", v4)))), S.apply(~S.pair, v2, v0)), ");
    let next = local_assignment(Context { ir, bs, f, -1 }, advance, -1, work, out);
    if next.symbol != work.cursor { reject(ir, advance, "expected the same cursor"); }
    out.append("))\n\n");
    out.append(str("def start", work.ordinal, "(+v0: S.Value, +v1: S.Value, ",
                   "visit: @+r: S.Value -> @+i: S.Value -> @+a: S.Value -> S.Value) -> S.Value:\n"));
    out.append(entry);
    out.append(str("\n\ndef ", name, "(plan: S.Schedule, +v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:\n",
                   "  match plan:\n    case S.Exhausted{}: S.Fault{}\n",
                   "    case S.NoChild{}: S.seq(v0,S.seq(v1,S.Fault{}))\n    case S.Query{fields}:\n",
                   "      start", work.ordinal, "(v0,v1,+r => +i => +a => ", name, "(fields,r,i,a))\n",
                   "    case S.Visit{child,again}:\n",
                   "      +row = read", work.ordinal, "(v0,v1,v2)\n",
                   "      +key = key", work.ordinal, "(v0,v1,v2,row)\n",
                   "      S.choose(test", work.ordinal, "(v0,v1,v2),\n",
                   "        S.bind(adjust", work.ordinal, "(v0,v1,v2,", name, "(child,v0,key,S.Fault{})), +state =>\n",
                   "          S.bind(S.second(state), +next => S.bind(S.first(S.first(state)), +acc =>\n",
                   "            S.bind(S.second(S.first(state)), +owner => ", name, "(again,owner,next,acc))))),\n",
                   "        S.apply(~S.pair, v2, v0))\n\n"));
    out.append(str("def fn", index, "(+v0: S.Value, +v1: S.Value) -> S.Value:\n  ", name,
                   "(S.schedule(S.visits(S.member(v0, ", keys, "n)), S.visits(S.member(v0, ",
                   links, "n))), v0, v1, S.Fault{})"));
}

// The child's key follows a row link and a node link from the current key.
// Each level enters one row of the key table, so its length bounds the
// depth. The caller writes its own answer after the child returns.
fn emit_descent(ir: IR, index: i64, start: i64, body_start: i64, work: Work&, out: u8[>..]&) {
    let f = ir.nodes[index];
    let receiver = ir.nodes[f.first];
    let key = ir.nodes[receiver.next];
    let call = ir.nodes[work.nested_child];
    let bs: Binding[2] = [Binding { receiver.symbol, receiver.ty }, Binding { key.symbol, key.ty }];
    let c = Context { ir, bs, f, -1 };
    let arg = if ir.nodes[call.first].next >= 0 { local_init(ir, f, ir.nodes[ir.nodes[call.first].next]) } else { -1 };
    if arg < 0 || ir.nodes[arg].kind != N_MEMBER || ir.nodes[arg].left < 0 ||
       ir.nodes[ir.nodes[arg].left].kind != N_INDEX { reject(ir, call, "expected a child key from a table link"); }
    let link = ir.nodes[ir.nodes[arg].left];
    check_row(ir, link);
    let step = local_init(ir, f, ir.nodes[link.right]);
    if step < 0 || ir.nodes[step].kind != N_MEMBER || ir.nodes[step].left < 0 ||
       ir.nodes[ir.nodes[step].left].kind != N_INDEX { reject(ir, call, "expected a link from the current row"); }
    let row = ir.nodes[ir.nodes[step].left];
    check_row(ir, row);
    let slot, links = table_member(c, ir.nodes[link.left], work);
    let from, keys = table_member(c, ir.nodes[row.left], work);
    if slot != 0 || from != 0 || links == keys || !counter(ir.nodes[row.right], key.symbol) {
        reject(ir, call, "expected separate key and link tables");
    }
    var entry: u8[>..] = [];
    entry.append(out[body_start..]);
    out.resize(start, 0);
    let name = str("query", work.ordinal);
    out.append(str("def ", name, "(depth: Nat, +v0: S.Value, +v1: S.Value"));
    flag_args(work.shared, true, true, out);
    out.append(") -> S.Value:\n  match depth:\n    case 0n:\n      S.Fault{}\n    case 1n+n:\n    ");
    out.append(entry);
    out.append(str("\n\ndef fn", index, "(+v0: S.Value, +v1: S.Value"));
    flag_args(work.shared, true, true, out);
    out.append(str(") -> S.Value:\n  ", name, "(S.visits(S.member(v0, ", keys, "n)), v0, v1"));
    flag_args(work.shared, true, false, out);
    out.push(')');
}

// An iteration first commits the child's returned owner. In particular
// the successor read is evaluated against that owner, even on a branch
// where the child's value failed to improve the accumulator.
fn indexed_step(ir: IR, f: Node, fold: IndexedFold, bs: Binding[>..]&, work: Work&, out: u8[>..]&) {
    let owner = ir.nodes[f.first];
    out.append("S.bind(");
    if fold.condition >= 0 {
        out.append("S.choose(");
        expr(Context { ir, bs, f, -1 }, fold.condition, work, out);
        out.append(", ");
    }
    out.append("S.bind(answer, +pair => S.bind(S.second(pair), +v3 => S.bind(S.first(pair), +v4 => S.apply(~S.pair, ");
    bs.push(Binding { owner.symbol, owner.ty });
    if ir.nodes[fold.action].kind == N_IF {
        let body = ir.nodes[ir.nodes[fold.loop_id].right];
        bs.push(Binding { ir.nodes[body.first].symbol, I64 });
        let changed = local_choice(ir, f, -1, bs, fold.action, work, out, true, true);
        if changed.symbol != fold.acc.symbol { reject(ir, body, "unexpected accumulator"); }
        bs.pop();
    } else {
        work.arithmetic = true;
        out.append("S.calculate(S.Plus{}, False{}, S.Exact{}, v2, v4)");
    }
    out.append(", v3))))");
    if fold.condition >= 0 { out.append(", S.apply(~S.pair, v2, v0))"); }
    out.append(", +step => S.bind(S.second(step), +v3 => S.apply(~S.pair, step, ");
    let next = local_assignment(Context { ir, bs, f, -1 }, ir.nodes[fold.advance], -1, work, out);
    if next.symbol != fold.cursor.symbol { reject(ir, ir.nodes[fold.advance], "unexpected cursor"); }
    out.append(")))");
}

fn emit_indexed(ir: IR, index: i64, start: i64, body_start: i64, work: Work&, out: u8[>..]&) {
    let f = ir.nodes[index];
    let owner = ir.nodes[f.first];
    if work.shared.len != 0 { reject(ir, f, "unexpected shared query arguments"); }
    var entry: u8[>..] = [];
    entry.append(out[body_start..]);
    out.resize(start, 0);
    let name = str("query", work.ordinal);
    for part in 3 {
        let tag = if part == 0 { "test" } else if part == 1 { "key" } else { "adjust" };
        out.append(str("def ", tag, work.ordinal, "(mode: Nat, +v0: S.Value, +v1: S.Value, +v2: S.Value"));
        if part == 2 { out.append(", +answer: S.Value"); }
        out.append(") -> S.Value:\n  match mode:\n");
        for mode in work.indexed.len {
            let fold = work.indexed[mode];
            var bs: Binding[>..] = [Binding { owner.symbol, owner.ty }, fold.cursor, fold.acc];
            out.append(str("    case ", mode, "n: "));
            if part == 0 {
                expr(Context { ir, bs, f, -1 }, ir.nodes[fold.loop_id].left, work, out);
            } else if part == 1 {
                let arg = ir.nodes[ir.nodes[fold.child].first].next;
                if ir.nodes[arg].ty == I32 { out.append("S.widen32("); }
                expr(Context { ir, bs, f, -1 }, arg, work, out);
                if ir.nodes[arg].ty == I32 { out.push(')'); }
            } else {
                indexed_step(ir, f, fold, bs, work, out);
            }
            out.push(10);
        }
        out.append("    case _: S.Fault{}\n\n");
    }
    // A Bend callback is affine. Share the schedule, passing each arm
    // its own continuation with that arm's mode already selected.
    out.append(str("def start", work.ordinal, "(+v0: S.Value, +v1: S.Value"));
    for mode in work.indexed.len {
        out.append(str(", visit", mode, ": @+r: S.Value -> @+i: S.Value -> @+a: S.Value -> S.Value"));
    }
    out.append(") -> S.Value:\n");
    out.append(entry);
    out.append(str("\n\ndef ", name, "(plan: S.Schedule, +mode: Nat, +v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:\n",
                   "  match plan:\n    case S.Exhausted{}: S.Fault{}\n",
                   "    case S.NoChild{}: S.seq(v0,S.seq(v1,S.Fault{}))\n    case S.Query{+fields}:\n",
                   "      start", work.ordinal, "(v0,v1"));
    for mode in work.indexed.len {
        out.append(str(",+r => +i => +a => ", name, "(fields,", mode, "n,r,i,a)"));
    }
    out.append(str(")\n",
                   "    case S.Visit{child,again}:\n",
                   "      +key = key", work.ordinal, "(mode,v0,v1,v2)\n",
                   "      S.choose(test", work.ordinal, "(mode,v0,v1,v2),\n",
                   "        S.bind(adjust", work.ordinal, "(mode,v0,v1,v2,", name, "(child,0n,v0,key,S.Fault{})), +state =>\n",
                   "          S.bind(S.second(state), +next => S.bind(S.first(S.first(state)), +acc =>\n",
                   "            S.bind(S.second(S.first(state)), +owner => ", name, "(again,mode,owner,next,acc))))),\n",
                   "        S.apply(~S.pair, v2, v0))\n\n"));
    out.append(str("def fn", index, "(+v0: S.Value, +v1: S.Value) -> S.Value:\n  ", name,
                   "(S.schedule(S.visits(S.member(v0, ", work.keys, "n)), S.visits(S.member(v0, ",
                   work.links, "n))), 0n, v0, v1, S.Fault{})"));
}

// Run the statements of a block from `first` up to `stop`. The result is the
// one local of the surrounding function that they change.
recursive fn local_block(ir: IR, f: Node, cell: i64, bs: Binding[>..]&, id: i64, first: i64, stop: i64,
                         work: Work&, out: u8[>..]&, carry: bool) -> Binding {
    let saved = bs.len;
    var item = first; var result = Binding { -1, -1 };
    while item >= 0 && item != stop {
        let action = ir.nodes[item];
        // A search flag stays local to the block. The conditional
        // after the loop can then assign the outer result.
        if carry && (work.tailing || work.framed) && (action.kind == N_WHILE || (action.kind == N_VARIABLE &&
           returns_receiver(ir, f, action.right)) || ((action.kind == N_IF || action.kind == N_ASSIGN) &&
           returns_receiver(ir, f, item))) {
            out.append("S.chain(");
            var change = Binding { action.symbol, action.ty };
            if action.kind == N_VARIABLE {
                if action.symbol < 0 || (action.flags & (F_VAR | F_MULTI)) != 0 ||
                   (action.ty != BOOL && (!work.framed || action.ty != I64)) ||
                   action.ty != ir.nodes[action.right].ty { reject(ir, action, "expected an immutable query answer"); }
                emit_query(Context { ir, bs, f, cell }, action.right, work, out);
            } else {
                change = if action.kind == N_WHILE && work.framed { frame_slots(ir, f, bs, item, work, out) }
                         else if action.kind == N_WHILE { search_slots(ir, f, bs, item, work, out) }
                         else { local_choice(ir, f, cell, bs, item, work, out, true, true, true) };
                if latest(bs[..saved], change.symbol) >= 0 {
                    if result.symbol >= 0 && result.symbol != change.symbol {
                        reject(ir, action, "expected one outer branch result");
                    }
                    result = change;
                }
            }
            save_query(bs, ir.nodes[f.first], out);
            bs.push(change);
            item = action.next;
            continue;
        }
        let visits = carry && choice_loop(ir, item);
        if visits { out.append("S.chain("); }
        else { out.append("S.bind("); }
        var next = Binding { -1, -1 };
        if visits {
            if action.kind == N_WHILE { next = fold_slots(ir, f, bs, item, work, out); }
            else if action.kind == N_IF { next = local_choice(ir, f, cell, bs, item, work, out, true, true, true); }
            else { reject(ir, action, "expected a recursive loop or conditional"); }
            if latest(bs[..saved], next.symbol) < 0 || (result.symbol >= 0 && result.symbol != next.symbol) {
                reject(ir, action, "expected one outer accumulator");
            }
            result = next;
            save_query(bs, ir.nodes[f.first], out);
            bs.push(next);
            item = action.next;
            continue;
        } else if action.kind == N_VARIABLE {
            if action.symbol < 0 || action.right < 0 || (action.flags & F_MULTI) != 0 ||
               action.ty != ir.nodes[action.right].ty { reject(ir, action, "expected one branch binding"); }
            expr(Context { ir, bs, f, cell }, action.right, work, out);
            next = Binding { action.symbol, action.ty };
        } else {
            if action.kind != N_IF && action.kind != N_ASSIGN { reject(ir, action, "unsupported branch statement"); }
            next = local_choice(ir, f, cell, bs, item, work, out, true, true);
            if latest(bs[..saved], next.symbol) >= 0 {
                if result.symbol >= 0 && result.symbol != next.symbol {
                    reject(ir, action, "expected one outer branch result");
                }
                result = next;
            }
        }
        out.append(str(", +v", bs.len, " => "));
        bs.push(next);
        item = action.next;
    }
    if result.symbol < 0 { reject(ir, ir.nodes[id], "missing local branch result"); }
    if carry { out.append("S.apply(~S.pair, "); }
    out.append(str("v", latest(bs, result.symbol)));
    if carry { out.append(str(", v", latest(bs, ir.nodes[f.first].symbol), ")")); }
    while bs.len > saved { bs.pop(); out.push(')'); }
    return result;
}

recursive fn local_choice(ir: IR, f: Node, cell: i64, bs: Binding[>..]&, id: i64,
                          work: Work&, out: u8[>..]&, block_locals: bool = false, linked: bool = false,
                          carry: bool = false) -> Binding {
    let n = ir.nodes[id];
    if carry && !choice_loop(ir, id) && !returns_receiver(ir, f, id) {
        out.append("S.apply(~S.pair, ");
        let value = local_choice(ir, f, cell, bs, id, work, out, block_locals, linked);
        out.append(str(", v", latest(bs, ir.nodes[f.first].symbol), ")"));
        return value;
    }
    if (!linked && n.next >= 0) || n.ty != 0 || n.coerced >= 0 { reject(ir, n, "expected one local update"); }
    if n.kind == N_ASSIGN { return local_assignment(Context { ir, bs, f, cell }, n, -1, work, out, carry); }
    if n.kind == N_BLOCK && n.first >= 0 {
        if ir.nodes[n.first].next < 0 { return local_choice(ir, f, cell, bs, n.first, work, out, block_locals, false, carry); }
        if !block_locals { reject(ir, n, "expected one local writer update"); }
        return local_block(ir, f, cell, bs, id, n.first, -1, work, out, carry);
    }
    if n.kind != N_IF || n.left < 0 || ir.nodes[n.left].ty != BOOL ||
       n.right < 0 || ir.nodes[n.right].kind != N_BLOCK { reject(ir, n, "expected a local update branch"); }
    let saved = bs.len;
    if carry && returns_receiver(ir, f, n.left) {
        out.append("S.chain(");
        emit_query(Context { ir, bs, f, cell }, n.left, work, out);
        let test = open_answer(bs, ir.nodes[f.first], out);
        out.append(str("S.choose(S.first(v", test, "), "));
    } else {
        out.append("S.choose("); expr(Context { ir, bs, f, cell }, n.left, work, out); out.append(", ");
    }
    let yes = local_choice(ir, f, cell, bs, n.right, work, out, block_locals, false, carry);
    out.append(", ");
    if n.third < 0 {
        if carry { out.append("S.apply(~S.pair, "); }
        out.append(str("v", latest(bs, yes.symbol)));
        if carry { out.append(str(", v", latest(bs, ir.nodes[f.first].symbol), ")")); }
    }
    else {
        if ir.nodes[n.third].kind != N_IF && ir.nodes[n.third].kind != N_BLOCK {
            reject(ir, n, "expected an else block or conditional");
        }
        let no = local_choice(ir, f, cell, bs, n.third, work, out, block_locals, false, carry);
        if no.symbol != yes.symbol { reject(ir, n, "conditional branches change different locals"); }
    }
    out.push(')');
    while bs.len > saved { bs.pop(); out.push(')'); }
    return yes;
}

// Whether a condition writes the buffer and always continues after it.
recursive fn write_effects(ir: IR, id: i64) -> i64 {
    let n = ir.nodes[id];
    if n.kind == N_CALL { return 1; }
    if n.kind == N_RETURN || n.kind == N_VARIABLE { return 2; }
    if n.kind == N_IF {
        let yes = if n.right < 0 { 2 } else { write_effects(ir, n.right) };
        return yes | (if n.third < 0 { 0 } else { write_effects(ir, n.third) });
    }
    if n.kind != N_BLOCK { return 0; }
    var effects = 0;
    var id = n.first;
    while id >= 0 {
        effects |= write_effects(ir, id);
        id = ir.nodes[id].next;
    }
    return effects;
}

fn writes_through(ir: IR, id: i64) -> bool {
    return ir.nodes[id].kind == N_IF && write_effects(ir, id) == 1;
}

fn emit_writer(ir: IR, index: i64, work: Work&, result: u8[>..]&) {
    let f = ir.nodes[index];
    var bindings: Binding[>..] = [];
    var out: u8[>..] = [];
    var entry: u8[>..] = [];
    var id = f.first;
    while id >= 0 {
        let p = ir.nodes[id];
        if p.kind != N_PARAM || p.symbol < 0 { reject(ir, p, "unsupported parameter"); }
        bindings.push(Binding { p.symbol, p.ty });
        id = p.next;
    }
    out.append(str("def fn", index, "("));
    loop_signature(work.shared, bindings.len, out, false);
    out.append("  ");
    var closes = bindings.len;
    for i in closes { out.append(str("S.seq(v", i, ", ")); }
    id = ir.nodes[f.right].first;
    var width = 0;
    var state = -1;
    let buffer = output_param(ir, f);
    var cell = output_slot(ir, f);
    var done = false;
    var scratched = false;
    while id >= 0 {
        let action = ir.nodes[id];
        if action.kind == N_RETURN {
            if width != 0 || action.next >= 0 || action.symbol != f.symbol || action.first < 0 ||
               ir.nodes[action.first].next >= 0 || ir.nodes[action.first].kind != N_IF {
                reject(ir, action, "expected a final writer condition");
            }
            writer_choice(ir, f, cell, bindings, action.first, work, out);
            done = true;
            break;
        }
        if action.kind == N_LOOP {
            if reads_records(ir, f) { reject(ir, action, "unsupported loop beside a record"); }
            if width != 0 || scratched || action.next >= 0 || action.right < 0 || ir.nodes[action.right].kind != N_BLOCK {
                reject(ir, action, "expected a final writer loop");
            }
            width = bindings.len;
            if state < 0 { reject(ir, action, "expected one mutable local carried by the writer loop"); }
            writer_edge(work.shared, index, bindings, width, -1, out);
            for i in closes { out.push(')'); }
            out.append("\n\n");
            entry.append(out);
            out.clear();
            closes = 0;
            out.append(str("def round", index, "(fuel: Nat"));
            loop_signature(work.shared, width, out, true);
            out.append("  match fuel:\n    case 0n:\n      S.Fault{}\n    case 1n+n:\n      S.resume(");
            id = ir.nodes[action.right].first;
            continue;
        }
        var op = id;
        var condition = -1;
        if writes_through(ir, id) {
            // Both arms run on to the next statement with the buffer they
            // leave behind.
            out.append("S.bind(");
            writer_choice(ir, f, cell, bindings, id, work, out);
            cell = bindings.len;
            bindings.push(Binding { buffer.symbol, buffer.ty });
            out.append(str(", +v", cell, " => "));
            closes++;
            id = action.next;
            continue;
        }
        if action.kind == N_IF {
            if action.ty != 0 || action.third >= 0 || action.left < 0 || ir.nodes[action.left].ty != BOOL ||
               action.right < 0 || ir.nodes[action.right].kind != N_BLOCK || ir.nodes[action.right].first < 0 {
                reject(ir, action, "expected a guarded writer action");
            }
            op = ir.nodes[action.right].first;
            condition = action.left;
            if ir.nodes[op].kind == N_IF {
                let context = Context { ir, bindings, f, cell };
                out.append("S.bind(S.choose(");
                expr(context, condition, work, out);
                out.append(", ");
                let item = local_choice(ir, f, cell, bindings, op, work, out);
                out.append(str(", v", latest(bindings, item.symbol), "), +v", bindings.len, " => "));
                bindings.push(item);
                closes++;
                id = action.next;
                continue;
            }
            if ir.nodes[op].kind != N_ASSIGN {
                out.append("S.choose(");
                expr(Context { ir, bindings, f, cell }, condition, work, out);
                out.append(", ");
                let local = ir.nodes[op];
                if local.kind == N_VARIABLE && local.right >= 0 && ir.nodes[local.right].kind == N_ARRAY_REPEAT {
                    if width != 0 || scratched { reject(ir, local, "expected one scratch loop"); }
                    scratched = true;
                    let last = scratch_suffix(ir, index, op, cell, bindings, work, out, result);
                    if last < 0 || ir.nodes[last].kind != N_RETURN || ir.nodes[last].symbol != f.symbol ||
                       ir.nodes[last].first >= 0 || ir.nodes[last].next >= 0 {
                        reject(ir, local, "expected an early void return");
                    }
                } else { writer_return(Context { ir, bindings, f, cell }, op, work, out); }
                out.append(", ");
                closes++;
                id = action.next;
                continue;
            }
            if ir.nodes[op].next >= 0 {
                // Test once. Each update is then chosen in source order, so
                // a later value sees the earlier ones.
                if width != 0 { reject(ir, action, "expected a single conditional update"); }
                let test = bindings.len;
                out.append("S.bind(");
                expr(Context { ir, bindings, f, cell }, condition, work, out);
                out.append(str(", +v", test, " => "));
                closes++;
                bindings.push(Binding { -1, BOOL });
                while op >= 0 {
                    let update = ir.nodes[op];
                    if update.kind != N_ASSIGN || update.left < 0 { reject(ir, update, "expected a conditional update"); }
                    let old = latest(bindings, ir.nodes[update.left].symbol);
                    out.append(str("S.bind(S.choose(v", test, ", "));
                    let item = local_assignment(Context { ir, bindings, f, cell }, update, -1, work, out);
                    out.append(str(", v", old, "), +v", bindings.len, " => "));
                    bindings.push(item);
                    closes++;
                    op = update.next;
                }
                id = action.next;
                continue;
            }
        }
        let n = ir.nodes[op];
        if n.kind == N_VARIABLE && n.right >= 0 && ir.nodes[n.right].kind == N_ARRAY_REPEAT {
            if width != 0 || condition >= 0 { reject(ir, n, "expected a final scratch loop"); }
            if scratched || scratch_suffix(ir, index, op, cell, bindings, work, out, result) >= 0 {
                reject(ir, n, "expected one final scratch loop");
            }
            done = true;
            break;
        }
        let transfer = n.kind == N_CALL && n.symbol >= 0 && (ir.symbols[n.symbol].flags & S_BUILTIN) == 0;
        out.append(if transfer { "S.chain(" } else { "S.bind(" });
        let slot = bindings.len;
        if n.kind == N_VARIABLE {
            if n.symbol < 0 || (n.flags & F_MULTI) != 0 || n.right < 0 ||
               n.ty != ir.nodes[n.right].ty || n.coerced >= 0 { reject(ir, n, "expected a single writer local"); }
            let compact = ir.nodes[n.right].kind == N_INTEGER && n.ty == I64 && (n.flags & F_VAR) != 0 &&
                          encoded_local(ir, f, n.symbol);
            expr(Context { ir, bindings, f, cell }, n.right, work, out, false, false, -1, compact);
            if width == 0 && (n.flags & F_VAR) != 0 {
                state = if state != -1 { -2 } else { n.symbol };
            }
            bindings.push(Binding { n.symbol, n.ty });
        } else if n.kind == N_ASSIGN {
            let item = local_assignment(Context { ir, bindings, f, cell }, n, condition, work, out);
            bindings.push(item);
        } else {
            writer_action(Context { ir, bindings, f, cell }, op, work, out);
            cell = slot;
            bindings.push(Binding { buffer.symbol, buffer.ty });
        }
        out.append(str(", +v", slot, " => "));
        closes++;
        id = action.next;
    }
    if width != 0 { out.append(str("S.apply(~S.pair, v", cell, ", v", latest(bindings, state), ")")); }
    else if !done { out.append(str("v", cell)); }
    for i in closes { out.push(')'); }
    if width > 0 {
        out.append(", +buffer => +next => ");
        writer_edge(work.shared, index, bindings, width, state, out);
        out.push(')');
    }
    out.append("\n\n");
    result.append(out);
    result.append(entry);
}

// A search carries just a signed cursor. The bound is an invariant
// receiver field or the immutable table length. A reverse search reads
// the decremented index. An item loop binds a checked copy of each row.
fn scan_node(ir: IR, id: i64, kind: i64) -> Node {
    if id < 0 || ir.nodes[id].kind != kind || ir.nodes[id].coerced >= 0 {
        fail("unexpected expression in table search");
    }
    return ir.nodes[id];
}

fn emit_row_search(c: Context, loop_node: Node, cursor: i64, start: i64, close: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let body = scan_node(ir, loop_node.right, N_BLOCK);
    if c.cell >= 0 || work.revising || loop_node.third >= 0 || loop_node.left < 0 ||
       loop_node.next < 0 || body.first < 0 || ir.nodes[c.function.left].next >= 0 {
        reject(ir, loop_node, "expected a terminal table search");
    }
    let source = ir.nodes[loop_node.left];
    let backward = cursor >= 0;
    let each = !backward && source.kind == N_MEMBER;
    let direct = !backward && source.kind == N_RANGE && source.right >= 0 && ir.nodes[source.right].kind == N_CALL;
    let name = if backward { scan_node(ir, cursor, N_VARIABLE) } else { scan_node(ir, loop_node.first, N_BINDING) };
    if name.symbol < 0 || (!backward && name.next >= 0) || (!each && name.ty != I64) {
        reject(ir, name, "expected one scan binding");
    }
    var action = body.first;
    var origin = -1;
    if backward {
        let change = scan_node(ir, action, N_ASSIGN);
        let one = scan_node(ir, change.right, N_INTEGER);
        let zero = scan_node(ir, source.right, N_INTEGER);
        if loop_node.kind != N_WHILE || name.right < 0 || (name.flags & F_VAR) == 0 ||
           source.kind != N_BINARY || source.integer != 40 || source.left < 0 ||
           !counter(ir.nodes[source.left], name.symbol) || zero.integer != 0 || zero.ty != I64 ||
           change.integer != 27 || change.left < 0 || !counter(ir.nodes[change.left], name.symbol) ||
           one.integer != 1 || one.ty != I64 || change.next < 0 {
            reject(ir, change, "expected a decrement after a positive guard");
        }
        action = change.next;
    } else if each {
        if row_type(ir, source.ty) != name.ty || name.ty < 0 || ir.types[name.ty].kind != 8 {
            reject(ir, source, "expected a record array and item of its element type");
        }
    } else if source.kind != N_RANGE || source.ty != I64 || source.integer != 17 ||
              source.left < 0 || source.right < 0 || ir.nodes[source.left].ty != I64 ||
              ir.nodes[source.right].ty != I64 ||
              (ir.nodes[source.left].kind != N_NAME && ir.nodes[source.left].kind != N_INTEGER) {
        reject(ir, source, "expected an i64 range with an invariant bound");
    } else if !direct && ir.nodes[source.right].kind != N_MEMBER {
        let start_at = scan_node(ir, source.left, N_NAME);
        let limit = scan_node(ir, source.right, N_BINARY);
        let width = scan_node(ir, limit.right, N_INTEGER);
        if limit.integer != 21 || limit.left < 0 || !counter(ir.nodes[limit.left], start_at.symbol) ||
           width.ty != I64 || start_at.symbol == name.symbol {
            reject(ir, limit, "expected an invariant start plus a fixed width");
        }
    }
    var item = -1;
    if !each && ir.nodes[action].kind == N_VARIABLE {
        let local = ir.nodes[action];
        if local.right < 0 || local.next < 0 || local.symbol < 0 || local.ty != ir.nodes[local.right].ty ||
           (local.flags & (F_VAR | F_MULTI)) != 0 { reject(ir, local, "expected an immutable row"); }
        let init = ir.nodes[local.right];
        origin = if init.kind == N_INDEX { local.right } else { row_value(ir, init) };
        item = action;
        action = local.next;
    }
    let choice = scan_node(ir, action, N_IF);
    let branch = scan_node(ir, choice.right, N_BLOCK);
    if choice.third >= 0 || choice.next >= 0 || choice.left < 0 || ir.nodes[choice.left].ty != BOOL {
        reject(ir, choice, "expected one guarded search result");
    }
    var record = -1;
    var field = -1;
    if direct {
        let zero = scan_node(ir, source.left, N_INTEGER);
        let limit = ir.nodes[source.right];
        let value = scan_node(ir, limit.first, N_NAME);
        if zero.integer != 0 || item >= 0 || value.ty < 0 || value.symbol < 0 ||
           ir.symbols[value.symbol].declaration < 0 || ir.nodes[ir.symbols[value.symbol].declaration].kind != N_PARAM ||
           (value.ty != BYTES && !integer_slice(ir.types[value.ty])) {
            reject(ir, source, "expected zero to the length of a slice parameter");
        }
        // expr checks the builtin and its single argument when emitting the guard.
        record = latest(c.bindings, value.symbol);
        if record < 0 { reject(ir, value, "range slice out of scope"); }
    } else if each {
        record, field = member(c, source, work, true);
    } else {
        if item < 0 {
            let comparison = scan_node(ir, choice.left, N_BINARY);
            let column = scan_node(ir, comparison.left, N_MEMBER);
            origin = column.left;
        }
        let row = scan_node(ir, origin, N_INDEX);
        check_row(ir, row);
        if !counter(ir.nodes[row.right], name.symbol) { reject(ir, row, "expected current index"); }
        record, field = table_member(c, ir.nodes[row.left], work);
    }
    work.arithmetic = true;
    work.memory = true;
    let pos = c.bindings.len;
    var helper: u8[>..] = [];
    helper.append("scan");
    if work.ordinal != 0 { helper.append(str(work.ordinal)); }
    out.append("S.bind(");
    if backward { expr(c, name.right, work, out); }
    else if each { out.append("S.word(0n)"); }
    else { expr(c, source.left, work, out); }
    out.append(str(", +v", pos, " => ", helper, "(S.visits("));
    if direct { out.append(str("v", record, ")")); }
    else { out.append(str("S.member(v", record, ", ", field, "n))")); }
    for i in pos + 1 { out.append(str(", v", i)); }
    flag_args(work.shared, true, false, out);
    for i in close + 2 { out.push(')'); }
    var entry: u8[>..] = [];
    entry.append(out[start..]);
    out.resize(start, 0);
    out.append(str("def ", helper, "(fuel: Nat"));
    loop_signature(work.shared, pos + 1, out, true);
    out.append("  match fuel:\n    case 0n: S.Fault{}\n    case 1n+n:\n      S.choose(");
    var bindings: Binding[>..] = [];
    bindings.append(c.bindings);
    bindings.push(Binding { if each { -1 } else { name.symbol }, I64 });
    let active = Context { ir, bindings, c.function, -1 };
    if backward {
        expr(active, loop_node.left, work, out);
        out.append(str(", S.bind(S.calculate(S.Minus{}, False{}, S.Exact{}, v", pos, ", S.word(1n)), +v", pos, " => "));
    } else if each {
        out.append(str("S.binary(S.Lt{}, S.Exact{}, v", pos, ", S.length(S.member(v", record, ", ", field, "n))), "));
    } else {
        out.append(str("S.binary(S.SignedLt{}, S.Exact{}, v", pos, ", "));
        expr(c, source.right, work, out);
        out.append("), ");
    }
    if each || item >= 0 {
        out.append(str("S.bind(S.apply(~S.index, S.member(v", record, ", ", field, "n), v", pos,
                       "), +v", pos + 1, " => "));
        let local = if each { name } else { ir.nodes[item] };
        bindings.push(Binding { local.symbol, local.ty });
    }
    let inner = Context { ir, bindings, c.function, -1 };
    out.append("S.choose(");
    expr(inner, choice.left, work, out);
    out.append(", ");
    emit_result(inner, branch.first, work, out);
    out.append(", ");
    if !backward {
        out.append(str("S.bind(S.calculate(S.Plus{}, False{}, S.Exact{}, v", pos, ", S.word(1n)), +next => "));
    }
    out.append(str(helper, "(n"));
    for i in pos { out.append(str(", v", i)); }
    if backward { out.append(str(", v", pos)); } else { out.append(", next"); }
    flag_args(work.shared, true, false, out);
    out.append(")))");
    if each || item >= 0 { out.push(')'); }
    out.append(", ");
    emit_result(c, loop_node.next, work, out);
    out.append(")\n\n");
    out.append(entry);
    out.append("\n\n");
}

// The value of an accumulator after a block of local values and nested
// guards. An untaken guard keeps the old value.
fn fold_step(c: Context, first: i64, carry: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    var bindings: Binding[>..] = [];
    bindings.append(c.bindings);
    // Every open value ends with a parenthesis. A guard adds the old value.
    var guards: bool[>..] = [];
    var id = first;
    loop {
        if id < 0 { reject(ir, c.function, "expected one final accumulator update"); }
        let n = ir.nodes[id];
        let active = Context { ir, bindings, c.function, -1 };
        if n.kind == N_VARIABLE {
            if (n.flags & (F_VAR | F_MULTI)) != 0 || n.symbol < 0 || n.right < 0 || n.coerced >= 0 ||
               n.ty < BOOL || n.ty > 12 || n.ty != ir.nodes[n.right].ty { reject(ir, n, "expected an immutable scalar in a fold"); }
            out.append("S.bind(");
            expr(active, n.right, work, out);
            out.append(str(", +v", bindings.len, " => "));
            bindings.push(Binding { n.symbol, n.ty });
            guards.push(false);
            id = n.next;
            continue;
        }
        if n.next >= 0 { reject(ir, n, "expected one final accumulator update"); }
        if n.kind == N_ASSIGN {
            if n.integer != 36 || n.left < 0 || ir.nodes[n.left].symbol != c.bindings[carry].symbol {
                reject(ir, n, "expected an assignment to the loop accumulator");
            }
            local_assignment(active, n, -1, work, out);
            break;
        }
        let branch = scan_node(ir, n.right, N_BLOCK);
        if n.kind != N_IF || n.third >= 0 || n.left < 0 || ir.nodes[n.left].ty != BOOL {
            reject(ir, n, "expected a guarded accumulator update");
        }
        out.append("S.choose(");
        expr(active, n.left, work, out);
        out.append(", ");
        guards.push(true);
        id = branch.first;
    }
    while guards.len > 0 {
        if guards.pop() { out.append(str(", v", carry)); }
        out.push(')');
    }
}

// Visit the rows of one table and update the last local before the loop.
fn emit_fold(c: Context, n: Node, start: i64, close: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let body = scan_node(ir, n.right, N_BLOCK);
    let source = ir.nodes[n.left];
    let name = scan_node(ir, n.first, N_BINDING);
    if c.cell >= 0 || work.revising || n.third >= 0 || n.next < 0 || body.first < 0 ||
       ir.nodes[c.function.left].ty != I64 || ir.nodes[c.function.left].next >= 0 || (source.flags & F_INCLUSIVE) != 0 ||
       name.symbol < 0 || name.next >= 0 || name.ty != I64 || source.ty != I64 || source.integer != 17 ||
       source.left < 0 || source.right < 0 || ir.nodes[source.right].ty != I64 || ir.nodes[source.right].kind != N_MEMBER {
        reject(ir, n, "expected a range from zero to a record field");
    }
    let zero = scan_node(ir, source.left, N_INTEGER);
    if zero.ty != I64 || zero.integer != 0 { reject(ir, zero, "expected a range from zero to a record field"); }
    let local = scan_node(ir, body.first, N_VARIABLE);
    if local.right < 0 || local.next < 0 || local.symbol < 0 || local.ty != ir.nodes[local.right].ty ||
       (local.flags & (F_VAR | F_MULTI)) != 0 { reject(ir, local, "expected an immutable row"); }
    let origin = if ir.nodes[local.right].kind == N_INDEX { local.right } else { row_value(ir, ir.nodes[local.right]) };
    let row = scan_node(ir, origin, N_INDEX);
    check_row(ir, row);
    if !counter(ir.nodes[row.right], name.symbol) { reject(ir, row, "expected current index"); }
    let record, field = table_member(c, ir.nodes[row.left], work);
    work.arithmetic = true;
    work.memory = true;
    let pos = c.bindings.len;
    let carry = pos - 1;
    var helper: u8[>..] = [];
    helper.append("scan");
    if work.ordinal != 0 { helper.append(str(work.ordinal)); }
    out.append(str(helper, "(S.visits(S.member(v", record, ", ", field, "n))"));
    for i in pos { out.append(str(", v", i)); }
    out.append(", S.word(0n)");
    flag_args(work.shared, true, false, out);
    for i in close + 1 { out.push(')'); }
    var entry: u8[>..] = [];
    entry.append(out[start..]);
    out.resize(start, 0);
    out.append(str("def ", helper, "(fuel: Nat"));
    loop_signature(work.shared, pos + 1, out, true);
    out.append(str("  match fuel:\n    case 0n: S.Fault{}\n    case 1n+n:\n      S.choose(S.binary(S.SignedLt{}, S.Exact{}, v", pos, ", "));
    expr(c, source.right, work, out);
    out.append(str("), S.bind(S.apply(~S.index, S.member(v", record, ", ", field, "n), v", pos, "), +v", pos + 1, " => "));
    var bindings: Binding[>..] = [];
    bindings.append(c.bindings);
    bindings.push(Binding { name.symbol, I64 });
    bindings.push(Binding { local.symbol, local.ty });
    out.append("S.bind(");
    fold_step(Context { ir, bindings, c.function, -1 }, local.next, carry, work, out);
    out.append(str(", +updated => S.bind(S.calculate(S.Plus{}, False{}, S.Exact{}, v", pos, ", S.word(1n)), +next => ", helper, "(n"));
    for i in carry { out.append(str(", v", i)); }
    out.append(", updated, next");
    flag_args(work.shared, true, false, out);
    out.append(")))), ");
    emit_result(c, n.next, work, out);
    out.append(")\n\n");
    out.append(entry);
    out.append("\n\n");
}

// Traverse the whole slice or leave through a guarded early return.
// The generated recursive function consumes one byte of fuel per step.
fn emit_each(c: Context, n: Node, carry: i64, start: i64, close: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    if c.cell >= 0 || n.first < 0 || n.right < 0 || n.left < 0 || n.next < 0 ||
       n.third >= 0 || ir.nodes[c.function.left].next >= 0 {
        reject(ir, n, "expected a slice traversal and a final return");
    }
    let source = ir.nodes[n.left];
    let input = latest(c.bindings, source.symbol);
    let item = ir.nodes[n.first];
    let loop_body = ir.nodes[n.right];
    if source.kind != N_NAME || input < 0 || source.ty < 0 || !byte_slice(ir.types[source.ty]) ||
       item.kind != N_BINDING || item.ty != U8 || item.symbol < 0 || loop_body.kind != N_BLOCK || loop_body.first < 0 {
        reject(ir, n, "expected a byte slice and byte binding");
    }
    let test = ir.nodes[loop_body.first];
    if carry >= 0 {
        if test.kind != N_ASSIGN || test.integer != 36 || test.next >= 0 || test.left < 0 || test.right < 0 ||
           ir.nodes[test.left].kind != N_NAME || ir.nodes[test.left].symbol != c.bindings[carry].symbol ||
           ir.nodes[test.right].ty != c.bindings[carry].ty {
            reject(ir, test, "expected one accumulator assignment");
        }
    } else if test.kind != N_IF || test.third >= 0 || test.next >= 0 || test.left < 0 || test.right < 0 ||
       ir.nodes[test.left].ty != BOOL || ir.nodes[test.right].kind != N_BLOCK {
        reject(ir, test, "expected a guarded return");
    }
    var bindings: Binding[>..] = [];
    bindings.append(c.bindings);
    let pos = bindings.len;
    if item.next >= 0 {
        let ix = ir.nodes[item.next];
        if ix.kind != N_BINDING || ix.ty != I64 || ix.symbol < 0 || ix.next >= 0 {
            reject(ir, ix, "expected an i64 index");
        }
        bindings.push(Binding { ix.symbol, I64 });
    } else {
        bindings.push(Binding { -1, I64 });
    }
    bindings.push(Binding { item.symbol, U8 });
    work.memory = true;
    // Distinct callees can traverse different slices in one proof.
    // Number their helpers by graph visit, independent of IR node IDs.
    var helper: u8[>..] = [];
    helper.append("traverse");
    if work.ordinal != 0 { helper.append(str(work.ordinal)); }
    out.append(str(helper, "(S.span(v", input, ")"));
    for i in pos { out.append(str(", v", i)); }
    out.append(", 0n");
    flag_args(work.shared, true, false, out);
    for i in close + 1 { out.push(')'); }
    var entry: u8[>..] = [];
    entry.append(out[start..]);
    out.resize(start, 0);
    out.append(str("def ", helper, "(fuel: Nat"));
    for i in pos { out.append(str(", +v", i, ": S.Value")); }
    out.append(", +at: Nat");
    flag_args(work.shared, true, true, out);
    out.append(") -> S.Value:\n  match fuel:\n    case 0n:\n      ");
    emit_result(c, n.next, work, out);
    out.append(str("\n    case 1n+n:\n      +v", pos, " = S.word(at)\n      "));
    out.append(str("S.bind(S.apply(~S.index, v", input, ", v", pos, "), +v", pos + 1, " => "));
    let active = Context { ir, bindings, c.function, -1 };
    if carry >= 0 {
        out.append("S.bind(");
        expr(active, test.right, work, out);
        out.append(str(", +updated => ", helper, "(n"));
    } else {
        out.append("S.choose(");
        expr(active, test.left, work, out);
        out.append(", ");
        emit_result(active, ir.nodes[test.right].first, work, out);
        out.append(str(", ", helper, "(n"));
    }
    for i in pos {
        if i == carry { out.append(", updated"); }
        else { out.append(str(", v", i)); }
    }
    out.append(", 1n+at");
    flag_args(work.shared, true, false, out);
    out.append(")))\n\n");
    out.append(entry);
    out.append("\n\n");
}

// A terminal branch may publish several fields before returning.
// Never append its continuation after the return.
fn returning_edits(ir: IR, f: Node, cell: i64, bs: Binding[>..]&, branch: Node, work: Work&, out: u8[>..]&) {
    if branch.kind != N_BLOCK || branch.ty != -1 || branch.coerced >= 0 ||
       branch.first < 0 || branch.next >= 0 { reject(ir, branch, "expected a terminal record block"); }
    var id = branch.first;
    while ir.nodes[id].next >= 0 { id = ir.nodes[id].next; }
    let ret = ir.nodes[id];
    if ret.kind != N_RETURN || ret.symbol != f.symbol || ret.ty != 0 || ret.coerced >= 0 ||
       ret.first >= 0 || ret.left >= 0 || ret.right >= 0 || ret.third >= 0 || ret.aux >= 0 {
        reject(ir, ret, "expected a bare return");
    }
    if id == branch.first { out.append(str("v", cell)); }
    else { edit_sequence(ir, f, cell, bs, branch.first, id, work, out); }
}

// The first assignment determines whether local_choice or edit must
// check the branch. Both reject inconsistent destinations.
fn writes_local(ir: IR, first: i64) -> bool {
    var id = first;
    while id >= 0 {
        let n = ir.nodes[id];
        if n.kind == N_IF { id = n.right; }
        else if n.kind == N_BLOCK {
            id = n.first;
            while id >= 0 && ir.nodes[id].kind == N_VARIABLE { id = ir.nodes[id].next; }
        } else { return n.kind == N_ASSIGN && n.left >= 0 && ir.nodes[n.left].kind == N_NAME; }
    }
    return false;
}

// Search one linked list with an index and its predecessor. The step moves
// both, so a failed guard leaves the two rows around the wanted position.
fn trail_step(c: Context, loop_node: Node, work: Work&, out: u8[>..]&) -> Binding, Binding {
    let ir = c.ir;
    let test = link_node(ir, loop_node.left, N_BINARY);
    let ground = link_node(ir, test.left, N_BINARY);
    let goal = link_node(ir, test.right, N_BINARY);
    let body = link_node(ir, loop_node.right, N_BLOCK);
    let save = link_node(ir, body.first, N_ASSIGN);
    let step = link_node(ir, save.next, N_ASSIGN);
    let previous = link_node(ir, save.left, N_NAME);
    let at = link_node(ir, step.left, N_NAME);
    let limit = link_node(ir, goal.right, N_NAME);
    let zero = link_node(ir, ground.right, N_INTEGER);
    if loop_node.ty != 0 || loop_node.coerced >= 0 || loop_node.third >= 0 || loop_node.symbol >= 0 ||
       test.ty != BOOL || test.integer != 52 || test.symbol >= 0 ||
       ground.ty != BOOL || ground.integer != 42 || ground.aux != I64 || ground.symbol >= 0 ||
       goal.ty != BOOL || (goal.integer != 39 && goal.integer != 38) || goal.aux != I64 || goal.symbol >= 0 ||
       zero.ty != I64 || zero.integer != 0 || save.integer != 36 || step.integer != 36 || step.next >= 0 ||
       save.ty != 0 || step.ty != 0 || previous.symbol == at.symbol || limit.symbol == at.symbol ||
       limit.symbol == previous.symbol || limit.ty != I64 ||
       !counter(ir.nodes[ground.left], at.symbol, I64) || !counter(ir.nodes[goal.left], at.symbol, I64) ||
       !counter(ir.nodes[save.right], at.symbol, I64) {
        reject(ir, loop_node, "expected a list search with a trailing index");
    }
    let next = link_node(ir, step.right, N_MEMBER);
    let row = link_node(ir, next.left, N_INDEX);
    check_row(ir, row);
    if next.ty != I64 || !counter(ir.nodes[row.right], at.symbol, I64) { reject(ir, next, "expected an i64 link"); }
    let slot, field = table_member(c, ir.nodes[row.left], work);
    if slot != c.cell { reject(ir, row, "expected a list of the edited record"); }
    for name in [previous, at] {
        let slot = latest(c.bindings, name.symbol);
        let decl = if slot >= 0 { ir.symbols[name.symbol].declaration } else { -1 };
        if decl < 0 || c.bindings[slot].ty != I64 || ir.nodes[decl].kind != N_VARIABLE ||
           (ir.nodes[decl].flags & F_VAR) == 0 { reject(ir, name, "expected a mutable i64 index"); }
    }
    let bound = latest(c.bindings, limit.symbol);
    if bound < 0 { reject(ir, limit, "expected a local search limit"); }
    out.append(str("S.trail(S.member(v", slot, ", ", field, "n), ", column_key(ir, row, next), "n, ",
                   if goal.integer == 39 { "True" } else { "False" }, "{}, v", bound,
                   ", v", latest(c.bindings, previous.symbol), ", v", latest(c.bindings, at.symbol), ")"));
    return Binding { previous.symbol, I64 }, Binding { at.symbol, I64 };
}

fn record_parameters(ir: IR, f: Node) -> i64 {
    var count = 0;
    var id = f.first;
    while id >= 0 {
        if projected(ir, ir.nodes[id].ty) { count++; }
        id = ir.nodes[id].next;
    }
    return count;
}

// A local captures the receiver version at the binding site. Each
// subsequent write shadows only the receiver, preserving that snapshot.
fn computed_edits(ir: IR, f: Node, first: i64, bs: Binding[>..]&, cell: i64,
                  start: i64, work: Work&, out: u8[>..]&) -> bool {
    var id = first;
    var prelude: u8[>..] = [];
    var compute = false;
    var leading = true;
    let multiple = record_parameters(ir, f) > 1;
    while ir.nodes[id].next >= 0 {
        let n = ir.nodes[id];
        if (n.kind == N_VARIABLE && (!multiple || !leading)) ||
           (n.kind == N_IF && n.right >= 0 && ir.nodes[n.right].ty < 0) ||
           (n.kind == N_FOR && searches_elements(ir, n)) {
            compute = true;
        }
        if n.kind != N_VARIABLE { leading = false; }
        id = n.next;
    }
    // The checker wraps a final guarded update in a return. A final loop
    // over the record needs its budget from the entry state.
    var last = ir.nodes[id];
    if last.kind == N_RETURN && last.first >= 0 {
        last = ir.nodes[last.first];
        if id != first && last.kind == N_IF { compute = true; }
    }
    let repeats = last.kind == N_WHILE && !idle_growth(ir, last) && cell == 0 && bs.len == 1;
    if !compute && !repeats { return false; }
    out.append("  ");
    var close = bs.len;
    for i in bs.len { out.append(str("S.seq(v", i, ", ")); }
    if repeats {
        work.origin = bs.len;
        out.append(str("S.bind(v", cell, ", +v", bs.len, " => "));
        bs.push(Binding { -1, -1 });
        close++;
    }
    id = first;
    while ir.nodes[id].next >= 0 {
        let n = ir.nodes[id];
        let c = Context { ir, bs, f, cell };
        if n.kind == N_IF && n.right >= 0 && ir.nodes[n.right].ty < 0 {
            if n.left < 0 || ir.nodes[n.left].ty != BOOL || n.third >= 0 || n.ty != 0 || n.coerced >= 0 {
                reject(ir, n, "expected a void return guard");
            }
            out.append("S.choose(");
            expr(c, n.left, work, out);
            out.append(", ");
            returning_edits(ir, f, cell, bs, ir.nodes[n.right], work, out);
            out.append(", ");
        } else if n.kind == N_FOR {
            if prelude.len != 0 { reject(ir, n, "expected one search before a slot write"); }
            out.append("S.choose(");
            if searches_elements(ir, n) { element_search(c, n, work, prelude, out); }
            else { range_search(c, id, work, prelude, out); }
            out.append(str(", v", cell, ", "));
        } else if n.kind == N_WHILE && searches_list(ir, n) {
            if ir.nodes[ir.nodes[n.right].first].kind == N_ASSIGN {
                let pair = bs.len;
                out.append("S.bind(");
                let previous, at = trail_step(c, n, work, out);
                out.append(str(", +v", pair, " => S.bind(S.first(v", pair, "), +v", pair + 1,
                               " => S.bind(S.second(v", pair, "), +v", pair + 2, " => "));
                bs.push(Binding { -1, -1 });
                bs.push(previous);
                bs.push(at);
                close += 2;
            } else {
                out.append("S.choose(");
                let cursor = list_search(c, n, work, out);
                out.append(str(", v", cell, ", "));
                // The cursor has moved to the end of the list.
                for i in bs.len { if bs[i].symbol == cursor { bs[i].symbol = -1; } }
            }
        } else if n.kind == N_VARIABLE || writes_local(ir, id) {
            out.append("S.bind(");
            var next = Binding { -1, -1 };
            if n.kind == N_VARIABLE {
                let built = n.right >= 0 && ir.nodes[n.right].kind == N_PRODUCT;
                let held = n.right >= 0 && (built || row_value(ir, ir.nodes[n.right]) >= 0) && (n.flags & F_VAR) == 0;
                if n.right < 0 || n.symbol < 0 || n.ty != ir.nodes[n.right].ty ||
                   (n.flags & F_MULTI) != 0 || (!held && (n.ty < BOOL || n.ty > U64)) {
                    reject(ir, n, "expected a scalar initializer");
                }
                if built { push_item(c, n.right, n.ty, work, out); } else { expr(c, n.right, work, out); }
                next = Binding { n.symbol, n.ty };
            } else {
                next = local_choice(ir, f, cell, bs, id, work, out, true, true);
            }
            out.append(str(", +v", bs.len, " => "));
            bs.push(next);
        } else {
            let refresh = work.origin >= 0 || table_update(ir, id);
            out.append(if refresh { "S.chain(" } else { "S.bind(" });
            edit(ir, f, cell, bs, id, work, out);
            out.append(str(", +v", cell, " => "));
        }
        close += 1;
        id = n.next;
    }
    let action = ir.nodes[id];
    if action.kind == N_RETURN {
        if action.symbol != f.symbol || action.first < 0 || ir.nodes[action.first].next >= 0 {
            reject(ir, action, "expected a final action");
        }
        id = action.first;
    }
    edit(ir, f, cell, bs, id, work, out);
    for i in close { out.push(')'); }
    out.append("\n\n");
    if prelude.len != 0 {
        prelude.append(out[start..]);
        out.resize(start, 0);
        out.append(prelude);
    }
    return true;
}

// The only byte slice of a record update. Its length limits the trips of
// every loop in the body. Running out of trips is a fault.
fn block_source(ir: IR, f: Node) -> i64 {
    var id = f.first;
    var at = 0;
    var found = -1;
    while id >= 0 {
        if ir.nodes[id].ty == BYTES {
            if found >= 0 { reject(ir, f, "expected one byte slice"); }
            found = at;
        }
        id = ir.nodes[id].next;
        at += 1;
    }
    if found < 0 { reject(ir, f, "expected a byte slice beside the record"); }
    return found;
}

// A loop beside a byte slice reads that slice. Without one it walks linked rows.
fn has_block_loop(ir: IR, f: Node, first: i64) -> bool {
    var bytes = false;
    var param = f.first;
    while param >= 0 {
        if ir.nodes[param].ty == BYTES { bytes = true; }
        param = ir.nodes[param].next;
    }
    if !bytes { return false; }
    var id = first;
    while id >= 0 {
        if ir.nodes[id].kind == N_WHILE { return true; }
        id = ir.nodes[id].next;
    }
    return false;
}

// Put text before the pending end of a definition.
fn prepend(text: const u8[:], rest: u8[>..]&) {
    var joined: u8[>..] = [];
    joined.append(text);
    joined.append(rest[..]);
    rest.resize(0, 0);
    rest.append(joined[..]);
}

// Record updates, scalar locals and byte loops in source order. Every
// statement continues into the ones after it, so a guard must come last.
// A loop changes scalar locals only. Its helper receives every live value
// and contains the later statements. The helper is written before the
// definition that calls it: out holds the definition in progress, ending
// holds what is left of it, and callers holds the finished text after it.
fn emit_blocks(ir: IR, f: Node, first: i64, bs: Binding[>..]&, cell: i64, start: i64, work: Work&,
               ending: u8[>..]&, out: u8[>..]&) {
    let source = block_source(ir, f);
    var callers: u8[>..] = [];
    var id = first;
    while id >= 0 {
        let n = ir.nodes[id];
        if n.kind == N_WHILE {
            if n.ty != 0 || n.coerced >= 0 || n.left < 0 || ir.nodes[n.left].ty != BOOL || n.third >= 0 ||
               n.right < 0 || ir.nodes[n.right].kind != N_BLOCK || ir.nodes[n.right].first < 0 {
                reject(ir, n, "expected a loop over scalar locals");
            }
            let width = bs.len;
            out.append(str("loop", id, "(S.visits(v", source, ")"));
            for i in width { out.append(str(", v", i)); }
            flag_args(work.shared, true, false, out);
            out.push(')');
            out.append(ending[..]);
            prepend(out[start..], callers);
            ending.resize(0, 0);
            ending.append(")\n\n");
            out.resize(start, 0);
            out.append(str("def loop", id, "(fuel: Nat"));
            loop_signature(work.shared, width, out, true);
            out.append("  match fuel:\n    case 0n:\n      S.Fault{}\n    case 1n+n:\n      S.choose(");
            expr(Context { ir, bs, f, cell }, n.left, work, out);
            out.append(",\n    ");
            var item = ir.nodes[n.right].first;
            while item >= 0 {
                let action = ir.nodes[item];
                let here = Context { ir, bs, f, cell };
                var next = Binding { -1, -1 };
                out.append("S.bind(");
                if action.kind == N_VARIABLE {
                    if action.right < 0 || action.symbol < 0 || (action.flags & (F_VAR | F_MULTI)) != 0 ||
                       action.ty != ir.nodes[action.right].ty || action.ty < BOOL || action.ty > U64 {
                        reject(ir, action, "expected an immutable loop local");
                    }
                    expr(here, action.right, work, out);
                    next = Binding { action.symbol, action.ty };
                } else { next = local_assignment(here, action, -1, work, out); }
                out.append(str(", +v", bs.len, " =>\n    "));
                bs.push(next);
                item = action.next;
            }
            out.append(str("loop", id, "(n"));
            for i in width {
                let slot = if i == cell { i } else { latest(bs, bs[i].symbol) };
                out.append(str(", v", slot));
            }
            flag_args(work.shared, true, false, out);
            out.push(')');
            for i in bs.len - width { out.push(')'); }
            out.append(",\n    ");
            bs.resize(width, Binding { -1, -1 });
            if n.next < 0 { out.append(str("v", cell)); }
            id = n.next;
            continue;
        }
        let c = Context { ir, bs, f, cell };
        if n.kind == N_RETURN {
            if n.symbol != f.symbol || n.next >= 0 || n.first < 0 || ir.nodes[n.first].next >= 0 {
                reject(ir, n, "expected a final action");
            }
            id = n.first;
            continue;
        }
        if n.kind == N_IF {
            if n.next >= 0 || n.left < 0 || ir.nodes[n.left].ty != BOOL || n.third >= 0 || n.ty != 0 ||
               n.coerced >= 0 || n.right < 0 || ir.nodes[n.right].kind != N_BLOCK || ir.nodes[n.right].first < 0 {
                reject(ir, n, "expected a final guard");
            }
            out.append("S.choose(");
            expr(c, n.left, work, out);
            out.append(",\n    ");
            prepend(str(", v", cell, ")"), ending);
            id = ir.nodes[n.right].first;
            continue;
        }
        if n.kind == N_VARIABLE || (n.kind == N_ASSIGN && n.left >= 0 && ir.nodes[n.left].kind == N_NAME) {
            if n.next < 0 { reject(ir, n, "expected a statement after a local"); }
            out.append("S.bind(");
            var next = Binding { -1, -1 };
            if n.kind == N_VARIABLE {
                if n.right < 0 || n.symbol < 0 || n.ty != ir.nodes[n.right].ty ||
                   (n.flags & F_MULTI) != 0 || n.ty < BOOL || n.ty > U64 {
                    reject(ir, n, "expected a scalar initializer");
                }
                expr(c, n.right, work, out);
                next = Binding { n.symbol, n.ty };
            } else { next = local_assignment(c, n, -1, work, out); }
            out.append(str(", +v", bs.len, " =>\n    "));
            bs.push(next);
            prepend(")", ending);
        } else if n.next < 0 {
            edit(ir, f, cell, bs, id, work, out);
        } else {
            out.append(if effect_call(ir, id) { "S.chain(" } else { "S.bind(" });
            edit(ir, f, cell, bs, id, work, out);
            out.append(str(", +v", cell, " =>\n    "));
            prepend(")", ending);
        }
        id = n.next;
    }
    out.append(ending[..]);
    out.append(callers[..]);
}

// Bind the output of a long series of dependent scalar updates at
// explicit boundaries. A proof can check each stage independently.
// No arguments or local variables besides the receiver cross a boundary.
fn edit_stages(ir: IR, f: Node, index: i64, first: i64, bs: Binding[>..]&, start: i64,
               work: Work&, out: u8[>..]&) -> bool {
    if bs.len != 1 || work.shared.len != 0 { return false; }
    var id = first;
    var total = 0;
    var computed = false;
    while id >= 0 {
        let n = ir.nodes[id];
        if n.kind != N_ASSIGN || n.left < 0 || n.right < 0 || ir.nodes[n.left].kind != N_MEMBER ||
           column_assignment(ir, n) { return false; }
        let kind = ir.nodes[n.right].kind;
        if kind == N_BINARY || kind == N_CALL { computed = true; }
        total++;
        id = n.next;
    }
    let width = 5;
    if total <= width || !computed { return false; }
    out.resize(start, 0);
    id = first;
    var part = 0;
    while id >= 0 {
        out.append(str("def stage", work.stages, "_", part, "(+v0: S.Value) -> S.Value:\n  "));
        var close = 0;
        for i in width {
            let last = i == width - 1 || ir.nodes[id].next < 0;
            if !last { out.append("S.chain("); }
            edit(ir, f, 0, bs, id, work, out);
            id = ir.nodes[id].next;
            if last { break; }
            out.append(", +v0 =>\n    ");
            close++;
        }
        for i in close { out.push(')'); }
        out.append("\n\n");
        part++;
    }
    out.append(str("def staged", work.stages, "(+v0: S.Value) -> S.Value:\n  S.seq(v0, "));
    for i in part {
        if i < part - 1 { out.append("S.chain("); }
        out.append(str("stage", work.stages, "_", i, "(v0)"));
        if i < part - 1 { out.append(", +v0 => "); }
    }
    for i in part { out.push(')'); }
    out.append(str("\n\ndef fn", index, "(+v0: S.Value) -> S.Value:\n  staged", work.stages, "(v0)"));
    work.stages++;
    out.append("\n\n");
    return true;
}

// A mutable byte slice followed by a separate i64 offset cell. The
// third argument supplies the word, never an address or a length.
fn slice_groups(ir: IR, f: Node) -> bool {
    if f.first < 0 || f.left >= 0 { return false; }
    let bytes = ir.nodes[f.first];
    if bytes.ty < 0 || !byte_slice(ir.types[bytes.ty]) || ir.types[bytes.ty].flags != 0 ||
       bytes.next < 0 { return false; }
    let cell = ir.nodes[bytes.next];
    if cell.ty < 0 || cell.next < 0 { return false; }
    let ref = ir.types[cell.ty];
    let word = ir.nodes[cell.next];
    return ref.kind == 7 && ref.flags == 0 && ref.storage == 0 && ref.element == I64 &&
           ref.size == 4 && word.ty == I64 && word.next < 0;
}

fn group_node(ir: IR, id: i64, kind: i64, ty: i64, op: i64 = 0) -> Node {
    if id < 0 { fail("missing operand in immediate writer"); }
    let n = ir.nodes[id];
    if n.kind != kind || n.ty != ty || n.integer != op || n.coerced >= 0 ||
       n.symbol >= 0 || n.third >= 0 {
        reject(ir, n, "unexpected immediate writer operation");
    }
    return n;
}

fn group_operand(ir: IR, id: i64, expected: Node) {
    if id < 0 || !counter(ir.nodes[id], expected.symbol, expected.ty) {
        reject(ir, expected, "wrong local in immediate writer");
    }
}

fn group_store(ir: IR, id: i64, dest: Node, pos: Node, rem: Node, more: bool) -> i64 {
    let store = group_node(ir, id, N_ASSIGN, 0, 36);
    let place = group_node(ir, store.left, N_INDEX, U8);
    group_operand(ir, place.left, dest);
    let deref = group_node(ir, place.right, N_UNARY, I64, 23);
    group_operand(ir, deref.left, pos);
    let cast = group_node(ir, store.right, N_CAST, U8);
    if (cast.flags & F_WRAPPING_CAST) != 0 { reject(ir, cast, "expected checked byte"); }
    var payload = cast.left;
    if more {
        let marker = group_node(ir, payload, N_BINARY, rem.ty, 50);
        group_node(ir, marker.right, N_INTEGER, rem.ty, 128);
        payload = marker.left;
    }
    if more || rem.ty == I64 {
        let mask = group_node(ir, payload, N_BINARY, rem.ty, 49);
        group_node(ir, mask.right, N_INTEGER, rem.ty, 127);
        payload = mask.left;
    }
    group_operand(ir, payload, rem);
    let step = group_node(ir, store.next, N_ASSIGN, 0, 34);
    group_operand(ir, step.left, pos);
    if step.right >= 0 { reject(ir, step, "expected unit increment"); }
    return step.next;
}

fn emit_groups(ir: IR, f: Node, index: i64, out: u8[>..]&) {
    let dest = ir.nodes[f.first];
    let pos = ir.nodes[dest.next];
    let word = ir.nodes[pos.next];
    let start = ir.nodes[f.right].first;
    if start < 0 { reject(ir, f, "missing immediate writer"); }
    let rem = ir.nodes[start];
    if rem.kind != N_VARIABLE || rem.symbol < 0 || rem.flags != (F_CHECKED | F_VAR) ||
       rem.coerced >= 0 || rem.right < 0 || (rem.ty != I64 && rem.ty != U64) {
        reject(ir, rem, "expected mutable i64 or u64 remainder");
    }
    let scan = group_node(ir, rem.next, N_WHILE, 0);
    if rem.ty == I64 {
        group_operand(ir, rem.right, word);
        let test = group_node(ir, scan.left, N_BINARY, BOOL, 53);
        let low = group_node(ir, test.left, N_BINARY, BOOL, 39);
        let high = group_node(ir, test.right, N_BINARY, BOOL, 42);
        group_operand(ir, low.left, rem);
        group_operand(ir, high.left, rem);
        let minus = group_node(ir, low.right, N_UNARY, I64, 22);
        group_node(ir, minus.left, N_INTEGER, I64, 64);
        group_node(ir, high.right, N_INTEGER, I64, 64);
    } else {
        let initial = group_node(ir, rem.right, N_CAST, U64);
        if (initial.flags & F_WRAPPING_CAST) == 0 { reject(ir, initial, "expected all 64 bits"); }
        group_operand(ir, initial.left, word);
        let test = group_node(ir, scan.left, N_BINARY, BOOL, 42);
        group_operand(ir, test.left, rem);
        group_node(ir, test.right, N_INTEGER, U64, 128);
    }
    let body = group_node(ir, scan.right, N_BLOCK, 0);
    let after = group_store(ir, body.first, dest, pos, rem, true);
    let shift = group_node(ir, after, N_ASSIGN, 0, 46);
    group_operand(ir, shift.left, rem);
    group_node(ir, shift.right, N_INTEGER, I64, 7);
    if shift.next >= 0 || group_store(ir, scan.next, dest, pos, rem, false) >= 0 {
        reject(ir, scan, "unexpected effect in immediate writer");
    }
    out.append(str("def fn", index, "(v0: S.Value, v1: S.Value, v2: S.Value) -> S.Value:\n  S.slice_groups("));
    out.append(if rem.ty == I64 { "True{}" } else { "False{}" });
    out.append(", v0, v1, v2)\n\n");
}

// Only tests, returns, bindings that never change, and loops with a
// cursor of their own.
fn plain_statements(ir: IR, first: i64, guarded: bool = false) -> bool {
    var id = first;
    while id >= 0 {
        let n = ir.nodes[id];
        if n.kind == N_VARIABLE && (n.flags & F_VAR) != 0 {
            if n.next < 0 || (ir.nodes[n.next].kind != N_WHILE && (!guarded || deep_loop(ir, n) < 0)) { return false; }
        } else if n.kind != N_IF && n.kind != N_RETURN && n.kind != N_WHILE && n.kind != N_VARIABLE { return false; }
        id = n.next;
    }
    return true;
}

// What a query with a bound on its nested calls can answer.
fn flag_or_number(ty: i64) -> bool { return ty == BOOL || ty == I64; }

// Without a depth, the rows of a table bound the calls. After any guards
// the query binds the row at one of its numbers, or reads its first local from it.
// Return the expression that reads the row.
fn row_bound(ir: IR, f: Node) -> i64 {
    var id = ir.nodes[f.right].first;
    if (f.flags & 16) == 0 || id < 0 || f.first < 0 || f.left < 0 || !flag_or_number(ir.nodes[f.left].ty) ||
       ir.nodes[f.left].next >= 0 || !projected(ir, ir.nodes[f.first].ty) { return -1; }
    var numbers = 0;
    var last: i64 = -1;
    var param = ir.nodes[f.first].next;
    while param >= 0 {
        if ir.nodes[param].ty != I64 { return -1; }
        numbers += 1;
        last = param;
        param = ir.nodes[param].next;
    }
    // A row and a depth can also select a guarded cursor with the
    // calls bounded by rows. Keep the one-row descent reader separate.
    if numbers < 1 || numbers > 4 || !plain_statements(ir, id, numbers == 2) { return -1; }
    // With more than one row, a guard on the depth in the first statement
    // leaves the bound to it.
    if numbers > 2 && depth_limit(ir, id, ir.nodes[last].symbol) >= 0 { return -1; }
    while id >= 0 && ir.nodes[id].kind == N_IF { id = ir.nodes[id].next; }
    if id < 0 { return -1; }
    let first = ir.nodes[id];
    if first.kind != N_VARIABLE || first.right < 0 { return -1; }
    let value = ir.nodes[first.right];
    let index = if value.kind == N_INDEX { first.right } else if value.kind == N_MEMBER { value.left } else { row_value(ir, value) };
    if index < 0 || ir.nodes[index].kind != N_INDEX || scalar_element(ir.nodes[index].ty) ||
       ir.nodes[index].right < 0 { return -1; }
    param = ir.nodes[f.first].next;
    while param >= 0 {
        if counter(ir.nodes[ir.nodes[index].right], ir.nodes[param].symbol) { return index; }
        param = ir.nodes[param].next;
    }
    return -1;
}

// An entry guard `node < 0 || depth > K` bounds the calls of a read-only
// query. The model reads the number of calls left from the depth.
fn last_depth(ir: IR, f: Node) -> i64 {
    var id = ir.nodes[f.right].first;
    if (f.flags & 16) == 0 || id < 0 || f.first < 0 || f.left < 0 || !flag_or_number(ir.nodes[f.left].ty) ||
       ir.nodes[f.left].next >= 0 || !projected(ir, ir.nodes[f.first].ty) { return -1; }
    let node = ir.nodes[f.first].next;
    if node < 0 || ir.nodes[node].next < 0 { return -1; }
    let depth = ir.nodes[ir.nodes[node].next];
    if ir.nodes[node].ty != I64 || depth.ty != I64 || depth.next >= 0 || ir.nodes[id].kind != N_IF { return -1; }
    if !plain_statements(ir, id, true) { return -1; }
    // A row-range guard can precede a separate depth cutoff. Count
    // calls by depth and visits to siblings by their own loop budget.
    let second = ir.nodes[ir.nodes[f.right].first].next;
    if second >= 0 && ir.nodes[second].kind == N_IF && ir.nodes[second].third < 0 && ir.nodes[second].left >= 0 {
        let test = ir.nodes[ir.nodes[second].left];
        if test.kind == N_BINARY && (test.integer == 42 || test.integer == 40) && test.aux == I64 && test.left >= 0 && test.right >= 0 &&
           counter(ir.nodes[test.left], depth.symbol) && ir.nodes[test.right].kind == N_INTEGER && ir.nodes[test.right].ty == I64 {
            let stop = ir.nodes[test.right].integer;
            if test.integer == 42 && stop > 0 && stop <= 254 { return stop - 1; }
            if test.integer == 40 && stop >= 0 && stop < 254 { return stop; }
        }
    }
    while id >= 0 { if ir.nodes[id].kind == N_WHILE { return -1; } id = ir.nodes[id].next; }
    let either = ir.nodes[ir.nodes[ir.nodes[f.right].first].left];
    if either.kind != N_BINARY || either.integer != 53 { return -1; }
    let over = ir.nodes[either.right];
    if over.kind != N_BINARY || over.integer != 40 || over.aux != I64 { return -1; }
    let last = ir.nodes[over.right];
    if ir.nodes[over.left].kind != N_NAME || ir.nodes[over.left].symbol != depth.symbol ||
       last.kind != N_INTEGER || last.integer < 0 || last.integer >= 254 { return -1; }
    return last.integer;
}

// The returned number of a kind-33 node, or -1 if it ends a block without one.
fn returned_number(ir: IR, n: Node) -> i64 {
    if n.kind != N_RETURN || n.first < 0 || (ir.nodes[n.first].ty != I64 && ir.nodes[n.first].ty != I32) { return -1; }
    return n.first;
}

recursive fn returns_number(ir: IR, id: i64) -> bool {
    var at = id;
    while at >= 0 {
        let n = ir.nodes[at];
        if returned_number(ir, n) >= 0 { return true; }
        if n.kind == N_IF && ((n.right >= 0 && returns_number(ir, ir.nodes[n.right].first)) ||
                              (n.third >= 0 && returns_number(ir, ir.nodes[n.third].first))) { return true; }
        at = n.next;
    }
    return false;
}

// Count the assignments to i32 elements and the rows pushed as literals.
recursive fn placements(ir: IR, id: i64) -> i64, i64 {
    var stores = 0;
    var pushes = 0;
    var at = id;
    while at >= 0 {
        let n = ir.nodes[at];
        if n.kind == N_ASSIGN && n.left >= 0 && ir.nodes[n.left].kind == N_INDEX && ir.nodes[n.left].ty == I32 { stores++; }
        if push_builtin(ir, n) && n.first >= 0 && ir.nodes[n.first].next >= 0 &&
           ir.nodes[ir.nodes[n.first].next].kind == N_PRODUCT { pushes++; }
        if n.kind == N_IF || n.kind == N_WHILE || n.kind == N_FOR {
            for part in [n.right, n.third] {
                if part >= 0 {
                    let a, b = placements(ir, ir.nodes[part].first);
                    stores += a;
                    pushes += b;
                }
            }
        }
        at = n.next;
    }
    return stores, pushes;
}

// A function that records new rows in an index of i32 entries and returns
// the number of the row.
fn places_rows(ir: IR, f: Node) -> bool {
    if f.first < 0 || f.left < 0 || ir.nodes[f.left].ty != I64 || ir.nodes[f.left].next >= 0 ||
       !projected(ir, ir.nodes[f.first].ty) || ir.types[ir.nodes[f.first].ty].flags != 0 { return false; }
    var id = ir.nodes[f.first].next;
    while id >= 0 {
        if ir.nodes[id].ty < BOOL || ir.nodes[id].ty > U64 { return false; }
        id = ir.nodes[id].next;
    }
    let stores, pushes = placements(ir, ir.nodes[f.right].first);
    return stores > 0 && pushes > 0;
}

// An i32 array of the record, as an operand of one of its updates.
fn entry_array(c: Context, header: Node, work: Work&) -> i64 {
    let ir = c.ir;
    if row_type(ir, header.ty) != I32 || ir.types[header.ty].flags != 0 { reject(ir, header, "expected a mutable i32 array"); }
    let slot, key = table_member(c, header, work);
    if slot != c.cell { reject(ir, header, "write outside the exclusive record"); }
    return key;
}

fn place_entry(c: Context, n: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let item = ir.nodes[n.left];
    if n.integer != 36 || n.symbol >= 0 || n.right < 0 || ir.nodes[n.right].ty != I32 || item.kind != N_INDEX || item.ty != I32 ||
       item.coerced >= 0 || item.integer != 0 || item.symbol >= 0 || item.third >= 0 || item.left < 0 || item.right < 0 ||
       (ir.nodes[item.right].ty != I64 && ir.nodes[item.right].ty != I32) {
        reject(ir, n, "expected an i32 element assignment");
    }
    let key = entry_array(c, ir.nodes[item.left], work);
    let narrow = ir.nodes[item.right].ty == I32;
    out.append(str("S.update(S.apply(~S.revise, S.member(v", c.cell, ", ", key, "n), S.apply(~S.pair, "));
    if narrow { out.append("S.widen32("); }
    expr(c, item.right, work, out);
    if narrow { out.push(')'); }
    out.append(", S.apply(~S.pair, S.word(0n), ");
    expr(c, n.right, work, out);
    out.append(str("))), v", c.cell, ", ", key, "n)"));
}

// The array that a loop fills with zeros up to the length in a local.
fn zeros_until(c: Context, loop_id: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let test = loop_test(ir, ir.nodes[loop_id]);
    let size = ir.nodes[test.left];
    if size.kind != N_CALL || size.first < 0 || ir.nodes[test.right].kind != N_NAME { reject(ir, test, "expected a loop up to an array length"); }
    let key = entry_array(c, ir.nodes[size.first], work);
    work.memory = true;
    out.append("S.choose(");
    expr(c, ir.nodes[loop_id].left, work, out);
    out.append(str(", S.update(S.apply(~S.resize, S.member(v", c.cell, ", ", key, "n), S.apply(~S.pair, "));
    expr(c, test.right, work, out);
    out.append(str(", S.apply(~S.row_cell, S.word(0n), S.Good{S.PendingRow{Nil{}}}))), v", c.cell, ", ", key, "n), v", c.cell, ")"));
}

// Clear an array, or store entries for every row of another table.
recursive fn place_loop(ir: IR, f: Node, cell: i64, bs: Binding[>..]&, id: i64, work: Work&, out: u8[>..]&) {
    let n = ir.nodes[id];
    let c = Context { ir, bs, f, cell };
    if n.left < 0 || n.right < 0 || n.first < 0 || n.third >= 0 || ir.nodes[n.right].kind != N_BLOCK { reject(ir, n, "expected a loop over a table"); }
    let span = ir.nodes[n.left];
    let item = ir.nodes[n.first];
    if span.kind == N_RANGE {
        // The capture checks that the loop clears every element.
        let limit = ir.nodes[span.right];
        if limit.kind != N_CALL || limit.first < 0 { reject(ir, span, "expected a loop over all elements"); }
        let key = entry_array(c, ir.nodes[limit.first], work);
        out.append("S.choose(S.binary(S.SignedLt{}, S.Exact{}, S.word(0n), ");
        expr(c, span.right, work, out);
        out.append(str("), S.update(S.apply(~S.resize, S.clear(S.member(v", cell, ", ", key, "n)), S.apply(~S.pair, "));
        expr(c, span.right, work, out);
        out.append(str(", S.apply(~S.row_cell, S.word(0n), S.Good{S.PendingRow{Nil{}}}))), v", cell, ", ", key, "n), v", cell, ")"));
        return;
    }
    if item.next < 0 || ir.nodes[item.next].ty != I64 { reject(ir, n, "expected the rows of a table and their numbers"); }
    let owner, key = if span.kind == N_UNARY { table_member(c, span, work) } else { member(c, span, work, true) };
    if owner != cell { reject(ir, span, "expected a table of the record"); }
    let saved = bs.len;
    bs.push(Binding { ir.nodes[item.next].symbol, I64 });
    let repeat = work.repeats;
    work.repeats++;
    let at = saved;
    let mark = out.len;
    out.append(str("def place", f.symbol, "_", repeat, "(n: Nat"));
    for i in bs.len { out.append(str(", +v", i, ": S.Value")); }
    flag_args(work.shared, true, true, out);
    out.append(str(") -> S.Value:\n  match n:\n    case 0n: S.Fault{}\n    case 1n+n:\n      S.choose(S.binary(S.SignedLt{}, S.Exact{}, v", at,
                    ", S.length(S.member(v", cell, ", ", key, "n))), S.chain(S.bind(S.apply(~S.index, S.member(v", cell, ", ", key, "n), v", at,
                    "), +v", bs.len, " => "));
    bs.push(Binding { item.symbol, item.ty });
    place_block(ir, f, cell, bs, ir.nodes[n.right].first, work, out);
    bs.pop();
    work.arithmetic = true;
    out.append(str("), +v", cell, " => S.bind(S.calculate(S.Plus{}, False{}, S.Exact{}, v", at, ", S.word(1n)), +v", at,
                    " => place", f.symbol, "_", repeat, "(n"));
    for i in bs.len { out.append(str(", v", i)); }
    flag_args(work.shared, true, false, out);
    out.append(str("))), v", cell, ")\n\n"));
    // Definitions cannot nest, so move this one before the function.
    work.helpers.append(out[mark..]);
    out.resize(mark, 0);
    out.append(str("S.bind(S.word(0n), +v", at, " => place", f.symbol, "_", repeat, "(S.visits(S.member(v", cell, ", ", key, "n))"));
    for i in bs.len { out.append(str(", v", i)); }
    flag_args(work.shared, true, false, out);
    out.append("))");
    while bs.len > saved { bs.pop(); }
}

// The record after one statement.
recursive fn place_edit(ir: IR, f: Node, cell: i64, bs: Binding[>..]&, id: i64, work: Work&, out: u8[>..]&) {
    let n = ir.nodes[id];
    if n.kind == N_RETURN && n.first >= 0 {
        // The checker wraps the last loop of a block in its result.
        if ir.nodes[n.first].kind != N_WHILE && ir.nodes[n.first].kind != N_FOR { reject(ir, n, "expected a loop"); }
        place_edit(ir, f, cell, bs, n.first, work, out);
    } else if n.kind == N_IF {
        if n.left < 0 || ir.nodes[n.left].ty != BOOL || n.right < 0 || n.ty != 0 || n.coerced >= 0 { reject(ir, n, "expected an if statement"); }
        out.append("S.choose(");
        expr(Context { ir, bs, f, cell }, n.left, work, out);
        out.append(", ");
        place_block(ir, f, cell, bs, ir.nodes[n.right].first, work, out);
        out.append(", ");
        place_block(ir, f, cell, bs, if n.third >= 0 { ir.nodes[n.third].first } else { -1 }, work, out);
        out.push(')');
    } else if n.kind == N_WHILE {
        zeros_until(Context { ir, bs, f, cell }, id, work, out);
    } else if n.kind == N_FOR {
        place_loop(ir, f, cell, bs, id, work, out);
    } else if n.kind == N_ASSIGN && n.left >= 0 && ir.nodes[n.left].kind == N_INDEX {
        place_entry(Context { ir, bs, f, cell }, n, work, out);
    } else { edit_action(Context { ir, bs, f, cell }, id, work, out); }
}

// Bind a local or the next version of the record. Returns the last
// statement that the binding covers.
recursive fn place_step(ir: IR, f: Node, cell: i64, bs: Binding[>..]&, id: i64, own: i64, work: Work&, out: u8[>..]&) -> i64 {
    let n = ir.nodes[id];
    let c = Context { ir, bs, f, cell };
    if n.kind == N_VARIABLE && ir.types[n.ty].kind == 5 {
        // A zero array on the stack and the loop that appends its slices.
        if n.next < 0 { reject(ir, n, "expected a loop that appends zeros"); }
        var action = n.next;
        if ir.nodes[action].kind == N_RETURN { action = ir.nodes[action].first; }
        out.append("S.chain(");
        zeros_until(c, action, work, out);
        out.append(str(", +v", cell, " => "));
        return n.next;
    }
    if n.kind == N_VARIABLE {
        if n.symbol < 0 || n.right < 0 || (n.ty != I64 && n.ty != I32) || ir.nodes[n.right].ty != n.ty || (n.flags & F_MULTI) != 0 {
            reject(ir, n, "expected an integer binding without conversion");
        }
        out.append("S.bind(");
        expr(c, n.right, work, out);
        out.append(str(", +v", bs.len, " => "));
        bs.push(Binding { n.symbol, n.ty });
        return id;
    }
    if n.kind == N_IF && n.right >= 0 && n.third < 0 && ir.nodes[n.right].first >= 0 {
        let step = ir.nodes[ir.nodes[n.right].first];
        if step.kind == N_ASSIGN && step.next < 0 && step.left >= 0 && ir.nodes[step.left].kind == N_NAME {
            if latest(bs, ir.nodes[step.left].symbol) < own { reject(ir, n, "expected a local of the same block"); }
            out.append("S.bind(");
            let next = local_assignment(c, step, n.left, work, out);
            out.append(str(", +v", bs.len, " => "));
            bs.push(next);
            return id;
        }
    }
    out.append("S.chain(");
    place_edit(ir, f, cell, bs, id, work, out);
    out.append(str(", +v", cell, " => "));
    return id;
}

// Thread the record through a block that does not return.
recursive fn place_block(ir: IR, f: Node, cell: i64, bs: Binding[>..]&, first: i64, work: Work&, out: u8[>..]&) {
    let saved = bs.len;
    var close = 0;
    var id = first;
    while id >= 0 {
        id = ir.nodes[place_step(ir, f, cell, bs, id, saved, work, out)].next;
        close++;
    }
    out.append(str("v", cell));
    for i in close { out.push(')'); }
    while bs.len > saved { bs.pop(); }
}

// Every exit pairs the returned number with the current record. A branch
// that can end without a return goes on with the statements behind it,
// whose text is work.tails[from..to].
recursive fn place(ir: IR, f: Node, cell: i64, bs: Binding[>..]&, first: i64, from: i64, to: i64, work: Work&, out: u8[>..]&) {
    let saved = bs.len;
    var close = 0;
    var id = first;
    while id >= 0 {
        let n = ir.nodes[id];
        let number = returned_number(ir, n);
        if number >= 0 {
            if n.next >= 0 || n.symbol != f.symbol || ir.nodes[number].next >= 0 { reject(ir, n, "expected one final row number"); }
            let narrow = ir.nodes[number].ty == I32;
            out.append("S.apply(~S.pair, ");
            if narrow { out.append("S.widen32("); }
            expr(Context { ir, bs, f, cell }, number, work, out);
            if narrow { out.push(')'); }
            out.append(str(", v", cell, ")"));
            break;
        }
        if n.kind == N_IF && (returns_number(ir, ir.nodes[n.right].first) || (n.third >= 0 && returns_number(ir, ir.nodes[n.third].first))) {
            var start = from;
            var end = to;
            if n.next >= 0 {
                let mark = out.len;
                place(ir, f, cell, bs, n.next, from, to, work, out);
                start = work.tails.len;
                work.tails.append(out[mark..]);
                end = work.tails.len;
                out.resize(mark, 0);
            }
            out.append("S.choose(");
            expr(Context { ir, bs, f, cell }, n.left, work, out);
            out.append(", ");
            place(ir, f, cell, bs, ir.nodes[n.right].first, start, end, work, out);
            out.append(", ");
            place(ir, f, cell, bs, if n.third >= 0 { ir.nodes[n.third].first } else { -1 }, start, end, work, out);
            out.push(')');
            break;
        }
        id = ir.nodes[place_step(ir, f, cell, bs, id, saved, work, out)].next;
        close++;
    }
    if id < 0 {
        if from == to { reject(ir, f, "missing return"); }
        out.append(work.tails[from..to]);
    }
    for i in close { out.push(')'); }
    while bs.len > saved { bs.pop(); }
}

// Loops in any nesting, read one statement at a time. Each loop becomes a
// function of its remaining rounds and all live locals. A local keeps its
// position when it changes, so text for the statements behind a branch fits
// both arms. This mirrors trusted/general_loops.py.
struct Text { start: i64 = 0, end: i64 = 0 }

struct LoopPlace {
    // Text in work.text for the end of the statements, and for leaving or
    // repeating the innermost loop. Without an end, every path must return.
    end: Text, leave: Text, again: Text, ends: bool, loop_id: i64,
    // A return gives a flag and its answer to an enclosing loop.
    valued: bool,
    // A single statement. The ones behind it are read elsewhere.
    only: i64 = -1,
    // Whether a round is read statement by statement, with calls and pushes.
    steps: bool = false
}

fn outside_loops() -> LoopPlace { let none = Text { .. }; return LoopPlace { none, none, none, false, -1, false }; }

fn behind(ir: IR, id: i64, place: LoopPlace) -> i64 { return if id == place.only { -1 } else { ir.nodes[id].next }; }

// Move the newest output behind the other saved text.
fn save_text(start: i64, work: Work&, out: u8[>..]&) -> Text {
    let at = work.text.len;
    work.text.append(out[start..]);
    out.resize(start, 0);
    return Text { at, work.text.len };
}

fn put_text(text: Text, work: const Work&, out: u8[>..]&) { out.append(work.text[text.start..text.end]); }

recursive fn contains_kind(ir: IR, id: i64, first: i64, last: i64) -> bool {
    let n = ir.nodes[id];
    if n.kind >= first && n.kind <= last { return true; }
    for part in [n.left, n.right, n.third] { if part >= 0 && contains_kind(ir, part, first, last) { return true; } }
    var child = n.first;
    while child >= 0 {
        if contains_kind(ir, child, first, last) { return true; }
        child = ir.nodes[child].next;
    }
    return false;
}

fn contains_loop(ir: IR, id: i64) -> bool {
    return contains_kind(ir, id, N_WHILE, N_WHILE) || contains_kind(ir, id, N_FOR, N_FOR) || contains_kind(ir, id, N_LOOP, N_LOOP);
}

// Whether a statement runs a loop, itself or in a function that it calls
// for its effect.
recursive fn runs_loop(ir: IR, id: i64) -> bool {
    let n = ir.nodes[id];
    if n.kind == N_WHILE || n.kind == N_FOR || n.kind == N_LOOP { return true; }
    if n.kind == N_CALL && n.ty == 0 {
        let callee = direct_callee(ir.nodes, ir.symbols, n);
        if callee >= 0 && ir.nodes[callee].right >= 0 && (ir.nodes[callee].flags & 16) == 0 &&
           runs_loop(ir, ir.nodes[callee].right) { return true; }
    }
    for part in [n.left, n.right, n.third] { if part >= 0 && runs_loop(ir, part) { return true; } }
    var child = n.first;
    while child >= 0 {
        if runs_loop(ir, child) { return true; }
        child = ir.nodes[child].next;
    }
    return false;
}

fn loops_later(ir: IR, first: i64) -> bool {
    var id = first;
    while id >= 0 {
        if runs_loop(ir, id) { return true; }
        id = ir.nodes[id].next;
    }
    return false;
}

// A recursive query keeps the loop rule of its own shape.
fn general_loop(ir: IR, f: Node) -> bool {
    return (f.flags & 16) == 0 && contains_loop(ir, f.right);
}

// Whether a function with a result and loops writes a record. Its answer comes with that record.
fn writes_in_loops(ir: IR, f: Node) -> bool {
    return f.left >= 0 && general_loop(ir, f) && written_slot(ir, f) >= 0;
}

// The parameter or local that holds the target of a longer assignment.
fn stored_base(ir: IR, target: i64) -> i64 {
    var id = target;
    while id >= 0 && (ir.nodes[id].kind == N_MEMBER || ir.nodes[id].kind == N_INDEX ||
                      ir.nodes[id].kind == N_UNARY && ir.nodes[id].integer == 23) { id = ir.nodes[id].left; }
    return id;
}

// The locals of this scope that a statement assigns, one bit for each.
// An assignment to a field or a call without a result changes the record.
recursive fn loop_targets(ir: IR, id: i64, bindings: const Binding[:], written: i64) -> i64 {
    let n = ir.nodes[id];
    var targets = 0;
    if n.kind == N_ASSIGN && n.left >= 0 {
        let base = stored_base(ir, n.left);
        if base >= 0 && ir.nodes[base].kind == N_NAME {
            let slot = latest(bindings, ir.nodes[base].symbol);
            if slot >= 0 && (base == n.left || slot == written || sets_field(ir, n) || fixed_local(ir, ir.nodes[base])) { targets |= 1 << slot; }
        }
    }
    if n.kind == N_CALL && n.first >= 0 && growing_local(ir, ir.nodes[n.first]) && push_builtin(ir, n) {
        let slot = latest(bindings, ir.nodes[n.first].symbol);
        if slot >= 0 { targets |= 1 << slot; }
    }
    if n.kind == N_CALL && n.ty == 0 && written >= 0 { targets |= 1 << written; }
    for part in [n.left, n.right, n.third] { if part >= 0 { targets |= loop_targets(ir, part, bindings, written); } }
    var child = n.first;
    while child >= 0 {
        targets |= loop_targets(ir, child, bindings, written);
        child = ir.nodes[child].next;
    }
    return targets;
}

// Whether these statements assign this scalar field of the record.
recursive fn assigns_field(ir: IR, id: i64, field: i64, owner: i64) -> bool {
    let n = ir.nodes[id];
    if n.kind == N_ASSIGN && n.left >= 0 && ir.nodes[n.left].kind == N_MEMBER && ir.nodes[n.left].symbol == field &&
       ir.nodes[ir.nodes[n.left].left].kind != N_INDEX {
        let base = stored_base(ir, n.left);
        if base >= 0 && ir.nodes[base].kind == N_NAME && ir.nodes[base].symbol == owner { return true; }
    }
    for part in [n.left, n.right, n.third] { if part >= 0 && assigns_field(ir, part, field, owner) { return true; } }
    var child = n.first;
    while child >= 0 {
        if assigns_field(ir, child, field, owner) { return true; }
        child = ir.nodes[child].next;
    }
    return false;
}

// The first index with one of these locals, or with a scalar field that
// the body of the loop assigns. Inside an index, the first such name.
// With `named` also a name that each round sets from such a name, as in a
// binary search.
struct Moving { targets: i64, body: i64, owner: i64, named: bool }

// The declaration of a name inside a statement.
recursive fn declared_inside(ir: IR, id: i64, symbol: i64) -> i64 {
    let n = ir.nodes[id];
    if n.kind == N_VARIABLE && n.symbol == symbol { return id; }
    for part in [n.left, n.right, n.third] {
        if part >= 0 {
            let found = declared_inside(ir, part, symbol);
            if found >= 0 { return found; }
        }
    }
    var child = n.first;
    while child >= 0 {
        let found = declared_inside(ir, child, symbol);
        if found >= 0 { return found; }
        child = ir.nodes[child].next;
    }
    return -1;
}

recursive fn moving_index(ir: IR, id: i64, bindings: const Binding[:], moving: Moving, inside: bool) -> i64 {
    let n = ir.nodes[id];
    if inside && n.kind == N_NAME {
        let slot = latest(bindings, n.symbol);
        if slot >= 0 && (moving.targets >> slot) & 1 == 1 { return id; }
        if moving.named {
            let set = declared_inside(ir, moving.body, n.symbol);
            if set >= 0 && ir.nodes[set].right >= 0 && moving_index(ir, ir.nodes[set].right, bindings, moving, true) >= 0 { return id; }
        }
    }
    if inside && n.kind == N_MEMBER && moving.owner >= 0 && assigns_field(ir, moving.body, n.symbol, moving.owner) { return id; }
    if !inside && n.kind == N_INDEX && n.right >= 0 && !growing_local(ir, ir.nodes[n.left]) && moving_index(ir, n.right, bindings, moving, true) >= 0 {
        // In `roots[alts[i].root]` the loop goes through `alts`.
        let within = moving_index(ir, n.right, bindings, moving, false);
        if within >= 0 { return within; }
        return id;
    }
    for part in [n.left, n.right, n.third] {
        if part >= 0 {
            let found = moving_index(ir, part, bindings, moving, inside);
            if found >= 0 { return found; }
        }
    }
    var child = n.first;
    while child >= 0 {
        let found = moving_index(ir, child, bindings, moving, inside);
        if found >= 0 { return found; }
        child = ir.nodes[child].next;
    }
    return -1;
}

recursive fn reads_local_array(ir: IR, id: i64) -> bool {
    let n = ir.nodes[id];
    if growing_local(ir, n) { return true; }
    for part in [n.left, n.right, n.third] { if part >= 0 && reads_local_array(ir, part) { return true; } }
    var child = n.first;
    while child >= 0 {
        if reads_local_array(ir, child) { return true; }
        child = ir.nodes[child].next;
    }
    return false;
}

// Append one integer to a local array, or to an empty one.
fn append_element(c: Context, id: i64, list: i64, work: Work&, out: u8[>..]&) {
    let n = c.ir.nodes[id];
    if n.ty != I64 && n.ty != I32 { reject(c.ir, n, "expected an element of the local array"); }
    out.append(if list < 0 { "S.apply(~S.push_row, S.table(Nil{}), S.apply(~S.row_cell, " } else { str("S.apply(~S.push_row, v", list, ", S.apply(~S.row_cell, ") });
    if n.ty == I32 { out.append("S.widen32("); }
    expr(c, id, work, out);
    if n.ty == I32 { out.push(')'); }
    out.append(", S.Good{S.PendingRow{Nil{}}}))");
}

// The first call of a function below this node.
recursive fn call_of(ir: IR, id: i64, symbol: i64) -> i64 {
    let n = ir.nodes[id];
    if n.kind == N_CALL && n.symbol == symbol { return id; }
    for part in [n.left, n.right, n.third] {
        if part >= 0 {
            let found = call_of(ir, part, symbol);
            if found >= 0 { return found; }
        }
    }
    var child = n.first;
    while child >= 0 {
        let found = call_of(ir, child, symbol);
        if found >= 0 { return found; }
        child = ir.nodes[child].next;
    }
    return -1;
}

fn is_parameter(ir: IR, f: Node, n: Node) -> bool {
    var id = f.first;
    while id >= 0 {
        if n.kind == N_NAME && n.symbol == ir.nodes[id].symbol { return true; }
        id = ir.nodes[id].next;
    }
    return false;
}

// The slice whose length bounds a loop over this one. The first call can
// pass an input for another slice, and that length is the same in every
// round of the caller. Any choice is safe.
fn bounding_slice(c: Context, base: Node, work: const Work&) -> Node {
    if work.given_first < 0 || base.kind != N_NAME || base.ty < 0 || !byte_slice(c.ir.types[base.ty]) { return base; }
    let caller = c.ir.nodes[work.loop_caller];
    var fixed = base;
    var found = false;
    var arg = work.given_first;
    var param = c.function.first;
    while arg >= 0 && param >= 0 {
        let p = c.ir.nodes[param];
        if p.ty >= 0 && byte_slice(c.ir.types[p.ty]) && is_parameter(c.ir, caller, c.ir.nodes[arg]) {
            if p.symbol == base.symbol { return base; }
            if !found { fixed = Node { kind: N_NAME, symbol: p.symbol, ty: p.ty, .. }; found = true; }
        }
        arg = c.ir.nodes[arg].next;
        param = p.next;
    }
    return fixed;
}

// The table or slice that a loop moves through.
fn table_place(c: Context, base: Node, work: Work&) -> i64, i64 {
    // A field that refers to an array stands here without a dereference.
    if base.kind == N_MEMBER && base.coerced < 0 && base.ty >= 0 && c.ir.types[base.ty].kind == 7 &&
       c.ir.types[base.ty].element >= 0 && c.ir.types[c.ir.types[base.ty].element].kind == 5 {
        return member(c, base, work, true);
    }
    return table_member(c, base, work);
}

fn loop_table(c: Context, base: Node, work: Work&, out: u8[>..]&) {
    if base.kind == N_NAME && base.ty >= 0 && base.coerced < 0 &&
       (integer_slice(c.ir.types[base.ty]) || byte_slice(c.ir.types[base.ty]) ||
        (work.copied >= 0 && base.symbol == work.copied)) {
        let slot = latest(c.bindings, base.symbol);
        if slot < 0 { reject(c.ir, base, "slice out of scope"); }
        work.memory = true;
        out.append(str("v", slot));
        return;
    }
    let slot, pos = table_place(c, base, work);
    table_name(slot, pos, out);
}

// One value that a loop changes: a local, or a field of the record in it.
struct Part { slot: i64, field: i64 = -1 }

// The locals that a loop changes, one bit for each. If the fields of the
// written record are known, only those stand for the record: `fields` is
// their place in the list of all loops.
struct Changed { targets: i64, count: i64, written: i64 = -1, known: bool = false, fields: Text = Text { .. } }

fn changed_parts(changed: Changed, work: const Work&) -> Part[>..] {
    var parts: Part[>..] = [];
    for i in changed.count {
        if (changed.targets >> i) & 1 == 0 { continue; }
        if i != changed.written || !changed.known { parts.push(Part { i }); continue; }
        for k in changed.fields.start..changed.fields.end { parts.push(Part { i, work.changes[k] }); }
    }
    return parts;
}

// The value of a nested loop: what it changes, as nested pairs.
fn changed_state(changed: Changed, work: const Work&, out: u8[>..]&) {
    let parts = changed_parts(changed, work);
    if parts.len == 0 { out.append("S.word(0n)"); return; }
    for part, i in parts {
        if i + 1 < parts.len { out.append("S.apply(~S.pair, "); }
        if part.field < 0 { out.append(str("v", part.slot)); }
        else { out.append(str("S.member(v", part.slot, ", ", part.field, "n)")); }
        if i + 1 < parts.len { out.append(", "); }
    }
    for i in parts.len - 1 { out.push(')'); }
}

// Give each changed local its new value, and count the open bindings.
fn bind_state(changed: Changed, work: const Work&, result: i64, returns: bool, out: u8[>..]&) -> i64 {
    let parts = changed_parts(changed, work);
    for part, i in parts {
        let last = i + 1 == parts.len;
        out.append("S.bind(");
        if part.field >= 0 { out.append("S.update("); }
        if !last { out.append("S.first("); }
        for j in i { out.append("S.second("); }
        if returns { out.append("S.second("); }
        out.append(str("v", result));
        if returns { out.push(')'); }
        for j in i { out.push(')'); }
        if !last { out.push(')'); }
        if part.field >= 0 { out.append(str(", v", part.slot, ", ", part.field, "n)")); }
        out.append(str(", +v", part.slot, " => "));
    }
    return parts.len;
}

// Add the own fields of the record that a loop assigns, in their order. The
// answer is false if it can change any field.
recursive fn changed_fields(ir: IR, id: i64, bindings: const Binding[:], written: i64, start: i64, fields: i64[>..]&) -> bool {
    let n = ir.nodes[id];
    if n.kind == N_CALL && n.ty == 0 { return false; }
    if n.kind == N_ASSIGN && n.left >= 0 {
        let base = stored_base(ir, n.left);
        if base >= 0 && base != n.left && ir.nodes[base].kind == N_NAME && latest(bindings, ir.nodes[base].symbol) == written {
            var at = n.left;
            var member = -1;
            while at != base {
                if ir.nodes[at].kind == N_MEMBER || ir.nodes[at].kind == N_INDEX { member = at; }
                at = ir.nodes[at].left;
            }
            if member < 0 || ir.nodes[member].kind != N_MEMBER || ir.types[ir.nodes[member].ty].kind == 8 { return false; }
            let key = field_ordinal(ir, ir.types[ir.nodes[base].ty].element, ir.nodes[member].symbol);
            if key < 0 { return false; }
            var known = false;
            for i in start..fields.len { if fields[i] == key { known = true; } }
            if !known {
                fields.push(key);
                var place = fields.len - 1;
                while place > start && fields[place - 1] > key { fields[place] = fields[place - 1]; place--; }
                fields[place] = key;
            }
        }
    }
    for part in [n.left, n.right, n.third] {
        if part >= 0 && !changed_fields(ir, part, bindings, written, start, fields) { return false; }
    }
    var child = n.first;
    while child >= 0 {
        if !changed_fields(ir, child, bindings, written, start, fields) { return false; }
        child = ir.nodes[child].next;
    }
    return true;
}

fn loop_call(ordinal: i64, number: i64, count: i64, work: const Work&, limit: Text, rest: Text, out: u8[>..]&) {
    out.append(str("loop", ordinal, "_", number, "("));
    put_text(limit, work, out);
    for i in count { if i != work.absent { out.append(str(", v", i)); } }
    put_text(rest, work, out);
    flag_args(work.shared, true, false, out);
    out.push(')');
}

// What one loop needs before its body is read. The new names of a range
// are its counter and end. Those of a slice or table are the position.
struct LoopHead {
    seeds: Text, steps: Text, test: Text, load: Text, limit: Text, names: i64
}

// A function with a result reads the record that it writes like any other.
fn read_cell(f: Node, work: const Work&) -> i64 {
    return if f.left >= 0 { -1 } else { work.written };
}

// A fresh local followed by an append of one entire table.
fn copied_table(ir: IR, local: Node) -> i64 {
    if local.kind != N_VARIABLE || local.right < 0 || local.next < 0 || ir.nodes[local.right].kind != N_ARRAY { return -1; }
    let call = ir.nodes[local.next];
    if !append_builtin(ir, call) { return -1; }
    let dest = ir.nodes[call.first];
    if dest.kind != N_NAME || dest.symbol != local.symbol || dest.next < 0 ||
       ir.nodes[dest.next].kind != N_MEMBER || ir.nodes[dest.next].next >= 0 { return -1; }
    return dest.next;
}

// An empty array followed by one append has the value of the table at
// that point. Restrict its use to one scan of the copy, by value.
fn snapshot(c: Context, local: Node, table: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    if work.copied >= 0 || work.first_version < 0 || local.left < 0 || local.symbol < 0 ||
       (local.flags & F_VAR) == 0 || local.ty < 0 || ir.types[local.ty].kind != 5 ||
       ir.types[local.ty].array_kind != 3 || !value_record(ir, row_type(ir, local.ty)) {
        reject(ir, local, "expected one local array of records");
    }
    let label = ir.nodes[local.left];
    let init = ir.nodes[local.right];
    let call = ir.nodes[local.next];
    let dest = ir.nodes[call.first];
    if label.kind != N_TYPE_ARRAY || label.integer != 3 || label.left < 0 || label.right >= 0 ||
       label.first >= 0 || label.third >= 0 || ir.nodes[label.left].kind != N_TYPE_NAME ||
       ir.nodes[label.left].ty != row_type(ir, local.ty) || init.first >= 0 || init.left >= 0 ||
       init.right >= 0 || init.third >= 0 || local.coerced >= 0 || label.coerced >= 0 || init.coerced >= 0 ||
       call.coerced >= 0 || dest.coerced >= 0 || table.coerced >= 0 || label.ty != local.ty ||
       init.ty != local.ty || dest.ty != local.ty || table.ty != local.ty || call.ty != 0 ||
       call.right >= 0 || call.third >= 0 || call.left < 0 || ir.nodes[call.left].kind != N_NAME ||
       ir.nodes[call.left].symbol != call.symbol {
        reject(ir, local, "expected a fresh local and a whole table");
    }
    var cursor = call.next;
    while cursor >= 0 {
        let n = ir.nodes[cursor];
        if n.kind == N_RETURN && n.next < 0 { cursor = n.first; continue; }
        if n.kind == N_FOR && n.first >= 0 && n.left >= 0 && ir.nodes[n.left].kind == N_NAME &&
           ir.nodes[n.left].symbol == local.symbol && n.next < 0 && !mentions(ir, n.right, local.symbol) {
            let item = ir.nodes[n.first];
            if item.kind != N_BINDING || item.next >= 0 || item.flags != 0 || item.coerced >= 0 ||
               item.ty != row_type(ir, local.ty) || ir.nodes[n.left].ty != local.ty {
                reject(ir, item, "expected one row by value");
            }
            work.copied_item = item.symbol;
            break;
        }
        if mentions(ir, n.left, local.symbol) || mentions(ir, n.right, local.symbol) ||
           mentions(ir, n.third, local.symbol) || mentions(ir, n.first, local.symbol) {
            reject(ir, n, "expected only a scan of the copy");
        }
        cursor = n.next;
    }
    if work.copied_item < 0 { reject(ir, local, "missing scan of the copy"); }
    work.copied = local.symbol;
    let slot, key = table_place(c, table, work);
    if slot != work.edited { reject(ir, table, "expected a table of the written record"); }
    let start = out.len;
    out.append(str("S.visits(S.member(v", work.first_version, ", ", key, "n))"));
    work.list_limit = save_text(start, work, out);
    out.append(str("S.bind(S.member(v", slot, ", ", key, "n), +v", c.bindings.len, " => "));
}

// A procedure may choose a table size before it visits the rows.
// There is no moving subscript here. Bound the doubling by the number
// of rows in the test, with the usual fault on exhausting the budget.
fn doubling_table(ir: IR, n: Node) -> i64 {
    if !ir.steps || !doubles(ir, n) || n.left < 0 { return -1; }
    let test = ir.nodes[n.left];
    let step = ir.nodes[ir.nodes[n.right].first];
    if test.kind != N_BINARY || test.integer != 41 || test.left < 0 || test.right < 0 ||
       step.integer != 45 || step.right < 0 { return -1; }
    let mul = ir.nodes[test.left];
    let len = ir.nodes[test.right];
    // size <= 2 * (record.count + 1), then a copy of the old rows.
    if counter(mul, ir.nodes[step.left].symbol) && len.kind == N_BINARY && len.integer == 23 &&
       len.left >= 0 && len.right >= 0 && n.next >= 0 {
        let factor = ir.nodes[len.left];
        let plus = ir.nodes[len.right];
        let shift = ir.nodes[step.right];
        if factor.kind == N_INTEGER && factor.integer == 2 && shift.kind == N_INTEGER && shift.integer == 1 &&
           plus.kind == N_BINARY && plus.integer == 21 && plus.left >= 0 && plus.right >= 0 &&
           ir.nodes[plus.left].kind == N_MEMBER && ir.nodes[plus.right].kind == N_INTEGER &&
           ir.nodes[plus.right].integer == 1 { return copied_table(ir, ir.nodes[n.next]); }
    }
    if mul.kind != N_BINARY || mul.integer != 23 || mul.left < 0 || mul.right < 0 ||
       !length_builtin(ir, len) || ir.nodes[len.first].kind != N_MEMBER { return -1; }
    let factor = ir.nodes[mul.left];
    let shift = ir.nodes[step.right];
    if factor.kind != N_INTEGER || factor.integer != 2 || shift.kind != N_INTEGER || shift.integer != 1 ||
       !counter(ir.nodes[mul.right], ir.nodes[step.left].symbol) { return -1; }
    return len.first;
}

fn loop_head(ir: IR, f: Node, bs: Binding[>..]&, id: i64, targets: i64, work: Work&, out: u8[>..]&) -> LoopHead {
    let n = ir.nodes[id];
    let count = bs.len;
    let start = out.len;
    let ranged = n.kind == N_FOR && n.left >= 0 && ir.nodes[n.left].kind == N_RANGE;
    var seeds = Text { .. };
    var steps = Text { .. };
    var test = Text { .. };
    var load = Text { .. };
    var limit = Text { .. };
    var names = 0;
    // Fields count only by name, because most of a record stays the same.
    var moving = if work.written >= 0 { targets & ~(1 << work.written) } else { targets };
    if n.kind == N_FOR {
        if n.first < 0 || n.left < 0 { reject(ir, n, "expected a for loop"); }
        let item = ir.nodes[n.first];
        let source = ir.nodes[n.left];
        if item.symbol < 0 || item.left >= 0 || item.right >= 0 { reject(ir, item, "expected a loop variable"); }
        if ranged {
            if item.ty != I64 || item.next >= 0 || source.ty != I64 || source.integer != 17 || source.left < 0 ||
               source.right < 0 || ir.nodes[source.left].ty != I64 || ir.nodes[source.right].ty != I64 {
                reject(ir, n, "expected a half-open i64 range");
            }
            for part in [source.left, source.right] {
                out.append(", ");
                expr(Context { ir, bs, f, read_cell(f, work) }, part, work, out);
            }
            seeds = save_text(start, work, out);
            out.append(str("S.binary(S.SignedLt{}, S.Exact{}, v", count, ", v", count + 1, ")"));
            test = save_text(start, work, out);
            out.append(str(", S.calculate(S.Plus{}, False{}, S.Exact{}, v", count, ", S.word(1n)), v", count + 1));
            steps = save_text(start, work, out);
            names = 2;
            moving |= 1 << count;
        } else {
            if item.next >= 0 {
                let index = ir.nodes[item.next];
                if index.ty != I64 || index.symbol < 0 || index.next >= 0 { reject(ir, index, "expected an i64 index"); }
            }
            out.append("S.visits(");
            loop_table(Context { ir, bs, f, read_cell(f, work) }, source, work, out);
            out.push(')');
            limit = save_text(start, work, out);
            let table = Text { limit.start + 9, limit.end - 1 };
            let bound = bounding_slice(Context { ir, bs, f, read_cell(f, work) }, source, work);
            if bound.symbol != source.symbol {
                out.append("S.visits(");
                loop_table(Context { ir, bs, f, read_cell(f, work) }, bound, work, out);
                out.push(')');
                limit = save_text(start, work, out);
            }
            // The rows that bound the loop that fills a local array also bound the array.
            if growing_local(ir, source) || (work.copied >= 0 && source.symbol == work.copied) {
                if work.list_limit.end == 0 { reject(ir, n, "a local array without a limit"); }
                limit = work.list_limit;
            }
            out.append(", S.word(0n)");
            seeds = save_text(start, work, out);
            out.append(str("S.binary(S.Lt{}, S.Exact{}, v", count, ", S.length("));
            put_text(table, work, out);
            out.append("))");
            test = save_text(start, work, out);
            let bytes = source.kind == N_NAME && byte_slice(ir.types[source.ty]);
            out.append(str(", S.calculate(S.Plus{}, False{}, S.Exact{}, v", count, ", S.word(1n))"));
            steps = save_text(start, work, out);
            if if bytes { item.ty != U8 } else { row_type(ir, source.ty) != item.ty } {
                reject(ir, item, "expected an element of the table");
            }
            let whole = bytes || ir.types[item.ty].kind == 8;
            if item.ty == BOOL { out.append("S.binary(S.Ne{}, S.Exact{}, "); }
            out.append(if whole { "S.apply(~S.index, " } else { "S.apply(~S.column, " });
            put_text(table, work, out);
            out.append(if whole { str(", v", count, ")") } else { str(", S.apply(~S.pair, v", count, ", S.word(0n)))") });
            if item.ty == BOOL { out.append(", S.word(0n))"); }
            load = save_text(start, work, out);
            names = 1;
        }
    } else if n.kind == N_LOOP {
        if n.left >= 0 || n.first >= 0 { reject(ir, n, "expected a loop without a test"); }
    } else {
        if n.kind != N_WHILE || n.left < 0 || ir.nodes[n.left].ty != BOOL { reject(ir, n, "expected a loop with a test"); }
        expr(Context { ir, bs, f, read_cell(f, work) }, n.left, work, out);
        test = save_text(start, work, out);
    }
    if limit.end == 0 {
        // Any choice is safe, because too few rounds are a fault.
        if ranged { bs.push(Binding { ir.nodes[n.first].symbol, I64 }); }
        let places = Moving { moving, n.right, if work.written >= 0 { bs[work.written].symbol } else { -1 }, false };
        var found = if n.kind == N_WHILE { moving_index(ir, n.left, bs, places, false) } else { -1 };
        if found < 0 { found = moving_index(ir, n.right, bs, places, false); }
        if found < 0 {
            let named = Moving { places.targets, places.body, places.owner, true };
            if n.kind == N_WHILE { found = moving_index(ir, n.left, bs, named, false); }
            if found < 0 { found = moving_index(ir, n.right, bs, named, false); }
        }
        if ranged { bs.pop(); }
        let base = if found >= 0 { ir.nodes[found].left } else { doubling_table(ir, n) };
        if base < 0 {
            // A word loop gets 64 visits and a final test. Continuing
            // after those visits faults, even if the body would stop later.
            if n.kind != N_WHILE || work.written >= 0 || f.first < 0 ||
               moving_index(ir, n.left, bs, places, true) < 0 {
                reject(ir, n, "expected a loop that moves through a table or a word loop with a changing test");
            }
            var arg = f.first;
            while arg >= 0 {
                if ir.nodes[arg].ty != I64 && ir.nodes[arg].ty != U64 {
                    reject(ir, n, "expected only word parameters for a loop without a table");
                }
                arg = ir.nodes[arg].next;
            }
            let delay = latest(bs, ir.nodes[f.first].symbol);
            if delay < 0 { reject(ir, n, "unbound loop parameter"); }
            out.append(str("S.allowed(63n, v", delay, ")"));
            limit = save_text(start, work, out);
            return LoopHead { seeds, steps, test, load, limit, names };
        }
        let bound = bounding_slice(Context { ir, bs, f, read_cell(f, work) }, ir.nodes[base], work);
        if fixed_local(ir, bound) {
            // Reserve one final test after the last possible indexed visit.
            // Delay unfolding the constant while a word argument is unknown.
            var delay = 0;
            var arg = f.first;
            while arg >= 0 {
                if ir.nodes[arg].ty == I64 {
                    delay = latest(bs, ir.nodes[arg].symbol);
                    if delay < 0 { reject(ir, n, "unbound loop parameter"); }
                    break;
                }
                arg = ir.nodes[arg].next;
            }
            out.append(str("S.allowed(", ir.types[bound.ty].count - 1, "n, v", delay, ")"));
            limit = save_text(start, work, out);
            return LoopHead { seeds, steps, test, load, limit, names };
        }
        out.append("S.visits(");
        if work.first_version >= 0 && bound.kind != N_NAME {
            // Use the entry record for the limit, even after a resize.
            // A scan that needs more rounds will fault.
            let slot, pos = table_place(Context { ir, bs, f, read_cell(f, work) }, bound, work);
            table_name(if slot == work.written { work.first_version } else { slot }, pos, out);
        } else { loop_table(Context { ir, bs, f, read_cell(f, work) }, bound, work, out); }
        out.push(')');
        limit = save_text(start, work, out);
        // An inner scan of a local array can use the enclosing while
        // loop's row budget. Exhaustion still faults.
        if n.kind == N_WHILE && (reads_local_array(ir, n.left) ||
           (work.list_limit.end == 0 && reads_local_array(ir, n.right))) {
            work.list_limit = limit;
        }
    }
    return LoopHead { seeds, steps, test, load, limit, names };
}

// Whether a statement can leave the given loop. Nothing behind a loop
// without a test and without such a statement ever runs.
recursive fn breaks_loop(ir: IR, id: i64, target: i64) -> bool {
    let n = ir.nodes[id];
    if n.kind == N_BREAK { return n.symbol == target; }
    for part in [n.left, n.right, n.third] { if part >= 0 && breaks_loop(ir, part, target) { return true; } }
    var child = n.first;
    while child >= 0 {
        if breaks_loop(ir, child, target) { return true; }
        child = ir.nodes[child].next;
    }
    return false;
}

// A block without a value. Its type is -1 when it always leaves.
fn plain_block(ir: IR, id: i64) -> bool {
    return id >= 0 && ir.nodes[id].kind == N_BLOCK && ir.nodes[id].ty <= 0;
}

recursive fn emit_loop(ir: IR, f: Node, bs: Binding[>..]&, id: i64, place: LoopPlace, work: Work&, out: u8[>..]&) {
    let n = ir.nodes[id];
    if n.ty != 0 || n.third >= 0 || !plain_block(ir, n.right) {
        reject(ir, n, "expected an ordinary loop");
    }
    let count = bs.len;
    if count > 60 { reject(ir, n, "too many locals"); }
    var targets = loop_targets(ir, n.right, bs, work.written);
    if place.steps { targets |= written_bits(work); }
    let head = loop_head(ir, f, bs, id, targets, work, out);
    // What follows a loop stands inside its last round. A writer with more
    // loops behind this one gets the changed values, like a nested loop.
    let nested = place.loop_id >= 0 || work.written >= 0 && loops_later(ir, behind(ir, id, place));
    let returns = contains_kind(ir, n.right, N_RETURN, N_RETURN);
    // The fields that stay as they are keep their known values behind the loop.
    let own = nested && place.loop_id < 0 && (targets >> work.written) & 1 == 1;
    var changed = Changed { targets, count, work.written };
    changed.fields.start = work.changes.len;
    if own { changed.known = changed_fields(ir, n.right, bs, work.written, changed.fields.start, work.changes); }
    changed.fields.end = work.changes.len;
    let start = out.len;
    if nested {
        if returns { out.append("S.apply(~S.pair, S.bit(False{}), "); }
        changed_state(changed, work, out);
        if returns { out.push(')'); }
    } else if n.kind != N_LOOP || breaks_loop(ir, n.right, id) {
        emit_loop_statements(ir, f, bs, behind(ir, id, place), place, work, out);
    }
    let done = save_text(start, work, out);
    let number = work.rounds;
    work.rounds += 1;
    out.push('n');
    let fuel = save_text(start, work, out);
    loop_call(work.ordinal, number, count, work, fuel, head.steps, out);
    let again = save_text(start, work, out);
    if head.load.end > 0 {
        let item = ir.nodes[n.first];
        bs.push(Binding { if item.next >= 0 { ir.nodes[item.next].symbol } else { -1 }, I64 });
        out.append("S.bind(");
        put_text(head.load, work, out);
        out.append(str(", +v", count + 1, " => "));
        bs.push(Binding { item.symbol, item.ty });
    } else if head.names > 0 {
        bs.push(Binding { ir.nodes[n.first].symbol, I64 });
        bs.push(Binding { -1, I64 });
    }
    let within = LoopPlace { again, done, again, true, id, nested && returns, -1, place.steps };
    if place.steps { emit_steps(ir, f, bs, ir.nodes[n.right].first, -1, true, within, work, out); }
    else { emit_loop_statements(ir, f, bs, ir.nodes[n.right].first, within, work, out); }
    if head.load.end > 0 { out.push(')'); }
    while bs.len > count { bs.pop(); }
    let body = save_text(start, work, out);
    out.append(str("def loop", work.ordinal, "_", number, "(fuel: Nat"));
    loop_signature(work.shared, count + head.names, out, true, work.absent);
    out.append("  match fuel:\n    case 0n:\n      S.Fault{}\n    case 1n++n:\n      ");
    if n.kind == N_LOOP { put_text(body, work, out); } else {
        out.append("S.choose(");
        put_text(head.test, work, out);
        out.append(", ");
        put_text(body, work, out);
        out.append(", ");
        put_text(done, work, out);
        out.push(')');
    }
    out.append("\n\n");
    work.helpers.append(out[start..]);
    out.resize(start, 0);
    if !nested {
        loop_call(work.ordinal, number, count, work, head.limit, head.seeds, out);
        return;
    }
    // A chain names the value once, so that a proof does not repeat the loop.
    out.append(if place.loop_id < 0 || (work.copied >= 0 && place.loop_id != id) { "S.chain(" } else { "S.bind(" });
    // In a scan after resizing, the table is a result of a previous
    // step. Evaluate the range bounds before entering the first round.
    let strict_range = ir.steps && work.first_version >= 0 && head.names == 2;
    if strict_range {
        let span = ir.nodes[n.left];
        for part in [span.left, span.right] {
            out.append("S.seq(");
            expr(Context { ir, bs, f, read_cell(f, work) }, part, work, out);
            out.append(", ");
        }
    }
    loop_call(work.ordinal, number, count, work, head.limit, head.seeds, out);
    if strict_range { out.append("))"); }
    out.append(str(", +v", count, " => "));
    if returns {
        out.append(str("S.choose(S.first(v", count, "), "));
        out.append(if place.valued { str("v", count) } else { str("S.second(v", count, ")") });
        out.append(", ");
    }
    let closers = bind_state(changed, work, count, returns, out);
    bs.push(Binding { -1, -1 });
    emit_loop_statements(ir, f, bs, behind(ir, id, place), place, work, out);
    bs.pop();
    for i in closers { out.push(')'); }
    if returns { out.push(')'); }
    out.push(')');
}

fn fixed_type_part(n: Node) -> bool {
    return n.next < 0 && n.third < 0 && n.first < 0 && n.coerced < 0 && n.captures < 0 && n.symbol < 0;
}

fn fixed_initial(ir: IR, n: Node, f: Node, place: LoopPlace, work: Work&, out: u8[>..]&) {
    if !work.general || f.left < 0 || f.first < 0 || work.written >= 0 || place.loop_id >= 0 ||
       (n.flags & F_VAR) == 0 || n.left < 0 || n.first >= 0 || n.third >= 0 || n.captures >= 0 ||
       n.coerced >= 0 || n.symbol < 0 || (ir.symbols[n.symbol].flags & 8) == 0 ||
       !fixed_words(ir, n.ty) { reject(ir, n, "expected a local fixed array of i64"); }
    let size = ir.types[n.ty].count;
    let label = ir.nodes[n.left];
    if label.kind != N_TYPE_ARRAY || label.ty != n.ty || label.left < 0 || label.right < 0 ||
       !fixed_type_part(label) || !fixed_type_part(ir.nodes[label.left]) || !fixed_type_part(ir.nodes[label.right]) ||
       ir.nodes[label.left].kind != N_TYPE_NAME || ir.nodes[label.left].ty != I64 ||
       ir.nodes[label.right].kind != N_INTEGER || ir.nodes[label.right].integer != size || ir.nodes[label.right].ty >= 0 {
        reject(ir, n, "expected an explicit fixed array type");
    }
    let v = ir.nodes[n.right];
    if v.ty != n.ty || v.first < 0 || v.right < 0 || v.left >= 0 || v.third >= 0 || v.coerced >= 0 || v.captures >= 0 ||
       v.integer != 0 || v.symbol >= 0 || v.next >= 0 {
        reject(ir, v, "expected a fixed array repeat");
    }
    let cell = ir.nodes[v.first];
    let length = ir.nodes[v.right];
    if cell.kind != N_INTEGER || cell.ty != I64 || cell.integer != 0 || cell.next >= 0 || cell.coerced >= 0 ||
       length.kind != N_INTEGER || length.ty != I64 || length.integer != size || length.next >= 0 || length.coerced >= 0 {
        reject(ir, v, "expected an exact zero repeat");
    }
    work.memory = true;
    out.append(str("S.apply(~S.resize, S.table(Nil{}), S.apply(~S.pair, S.word(", size,
                   "n), S.apply(~S.row_cell, S.word(0n), S.Good{S.PendingRow{Nil{}}})))"));
}

fn fixed_update(c: Context, n: Node, work: Work&, out: u8[>..]&) -> i64 {
    let ir = c.ir;
    let target = ir.nodes[n.left];
    let base = ir.nodes[target.left];
    let slot = latest(c.bindings, base.symbol);
    if slot < 0 || c.bindings[slot].ty != base.ty || n.integer != 36 || n.ty != 0 || n.first >= 0 || n.third >= 0 ||
       n.coerced >= 0 || n.captures >= 0 || n.symbol >= 0 || n.right < 0 ||
       ir.nodes[n.right].ty != I64 || ir.nodes[n.right].coerced >= 0 {
        reject(ir, n, "expected an indexed assignment to a fixed i64 array");
    }
    out.append(str("S.apply(~S.revise, v", slot, ", S.apply(~S.pair, "));
    expr(c, target.right, work, out);
    out.append(", S.apply(~S.pair, S.word(0n), ");
    expr(c, n.right, work, out);
    out.append(")))");
    return slot;
}

recursive fn emit_loop_statements(ir: IR, f: Node, bs: Binding[>..]&, id: i64, place: LoopPlace, work: Work&, out: u8[>..]&) {
    if id < 0 {
        if !place.ends { reject(ir, f, "missing final return"); }
        put_text(place.end, work, out);
        return;
    }
    let n = ir.nodes[id];
    if n.coerced >= 0 { reject(ir, n, "converted statement"); }
    if ends_claim(ir, id, CLAIM_DEPTH) { out.append("S.Fault{}"); return; }
    if n.kind == N_FOR || n.kind == N_WHILE || n.kind == N_LOOP {
        emit_loop(ir, f, bs, id, place, work, out);
    } else if n.kind == N_VARIABLE {
        if n.symbol < 0 || n.right < 0 || (n.flags & F_MULTI) != 0 { reject(ir, n, "expected one local"); }
        let widen = ir.nodes[n.right].ty == I32 && n.ty == I64;
        if ir.nodes[n.right].kind == N_ARRAY_REPEAT && (n.flags & F_VAR) != 0 {
            out.append("S.bind(");
            fixed_initial(ir, n, f, place, work, out);
            out.append(str(", +v", bs.len, " => "));
            bs.push(Binding { n.symbol, n.ty });
            emit_loop_statements(ir, f, bs, n.next, place, work, out);
            bs.pop();
            out.push(')');
            return;
        }
        if ir.nodes[n.right].kind == N_ARRAY {
            let value = ir.nodes[n.right];
            if !growing_local(ir, Node { kind: N_NAME, ty: n.ty, .. }) || value.ty != n.ty || value.coerced >= 0 {
                reject(ir, n, "expected a growing local array of i64");
            }
            for b in bs { if growing_local(ir, Node { kind: N_NAME, ty: b.ty, .. }) { reject(ir, n, "expected one local array"); } }
            out.append("S.bind(");
            if value.first < 0 { out.append("S.table(Nil{})"); }
            else {
                if ir.nodes[value.first].next >= 0 { reject(ir, n, "expected at most one element"); }
                append_element(Context { ir, bs, f, -1 }, value.first, -1, work, out);
            }
            out.append(str(", +v", bs.len, " => "));
            bs.push(Binding { n.symbol, n.ty });
            emit_loop_statements(ir, f, bs, n.next, place, work, out);
            bs.pop();
            out.push(')');
            return;
        }
        // A live index reads the updated row. Keep the more restrictive
        // rule for scans that also retain an earlier version of the record.
        if ir.steps && work.written >= 0 && n.ty >= 0 && ir.types[n.ty].kind == 7 &&
           (work.first_version >= 0 || !live_borrow(ir, f, n.ty)) {
            var later = n.next;
            while later >= 0 {
                if (loop_targets(ir, later, bs, work.written) & (1 << work.written)) != 0 {
                    if read_only_row(ir, f, n, work.written) { break; }
                    let first = ir.nodes[n.next];
                    if later == n.next || first.kind != N_VARIABLE || first.ty < BOOL || first.ty > U64 ||
                       (first.flags & F_VAR) != 0 || has_effects(ir, n.next) || mentions(ir, first.next, n.symbol) {
                        reject(ir, n, "a row is borrowed beside a record that changes");
                    }
                    break;
                }
                later = ir.nodes[later].next;
            }
        }
        if n.ty != ir.nodes[n.right].ty && !widen { reject(ir, n, "converted local"); }
        out.append(if work.copied >= 0 && (n.flags & F_VAR) != 0 { "S.chain(" } else { "S.bind(" });
        if widen { out.append("S.widen32("); }
        expr(Context { ir, bs, f, read_cell(f, work) }, n.right, work, out);
        if widen { out.push(')'); }
        out.append(str(", +v", bs.len, " => "));
        bs.push(Binding { n.symbol, n.ty });
        emit_loop_statements(ir, f, bs, behind(ir, id, place), place, work, out);
        bs.pop();
        out.push(')');
    } else if n.kind == N_CALL && n.first >= 0 && growing_local(ir, ir.nodes[n.first]) && push_builtin(ir, n) {
        let list = ir.nodes[n.first];
        if list.next < 0 || ir.nodes[list.next].next >= 0 { reject(ir, n, "expected one pushed element"); }
        let slot = latest(bs, list.symbol);
        if slot < 0 { reject(ir, n, "local array out of scope"); }
        out.append("S.bind(");
        append_element(Context { ir, bs, f, -1 }, list.next, slot, work, out);
        out.append(str(", +v", slot, " => "));
        emit_loop_statements(ir, f, bs, n.next, place, work, out);
        out.push(')');
    } else if n.kind == N_ASSIGN && n.left >= 0 && fixed_index(ir, ir.nodes[n.left]) {
        out.append("S.bind(");
        let slot = fixed_update(Context { ir, bs, f, -1 }, n, work, out);
        out.append(str(", +v", slot, " => "));
        emit_loop_statements(ir, f, bs, n.next, place, work, out);
        out.push(')');
    } else if n.kind == N_CALL || n.kind == N_ASSIGN && (n.left < 0 || ir.nodes[n.left].kind != N_NAME) {
        if work.written < 0 { reject(ir, n, "expected a function that writes a record"); }
        if push_builtin(ir, n) || resize_builtin(ir, n) || clear_builtin(ir, n) { reject(ir, n, "a loop beside a table that grows"); }
        let refresh = table_update(ir, id) || output_call(ir, n);
        out.append(if refresh { "S.chain(" } else { "S.bind(" });
        edit_action(Context { ir, bs, f, work.written }, id, work, out);
        out.append(str(", +v", work.written, " => "));
        emit_loop_statements(ir, f, bs, behind(ir, id, place), place, work, out);
        out.push(')');
    } else if n.kind == N_ASSIGN {
        out.append(if work.copied >= 0 { "S.chain(" } else { "S.bind(" });
        let update = local_assignment(Context { ir, bs, f, read_cell(f, work) }, n, -1, work, out);
        out.append(str(", +v", latest(bs, update.symbol), " => "));
        emit_loop_statements(ir, f, bs, behind(ir, id, place), place, work, out);
        out.push(')');
    } else if n.kind == N_IF {
        if n.left < 0 || ir.nodes[n.left].ty != BOOL || n.ty != 0 || !plain_block(ir, n.right) ||
           (n.third >= 0 && !plain_block(ir, n.third) && (ir.nodes[n.third].kind != N_IF || ir.nodes[n.third].next >= 0)) { reject(ir, n, "expected a Boolean guard"); }
        // Select a single replacement before the common continuation.
        // This keeps a series of independent minima linear in its length.
        if n.third < 0 && ir.nodes[n.right].first >= 0 && ir.nodes[n.right].next < 0 {
            let arm = ir.nodes[ir.nodes[n.right].first];
            if arm.kind == N_ASSIGN && arm.integer == 36 && arm.next < 0 && arm.coerced < 0 && arm.left >= 0 && ir.nodes[arm.left].kind == N_NAME {
                var fixed = false;
                for b in bs { if fixed_words(ir, b.ty) { fixed = true; } }
                var later = behind(ir, id, place);
                for _ in ir.nodes.len {
                    if fixed || later < 0 { break; }
                    let x = ir.nodes[later];
                    fixed = x.kind == N_VARIABLE && (x.flags & F_VAR) != 0 && x.right >= 0 && ir.nodes[x.right].kind == N_ARRAY_REPEAT;
                    later = x.next;
                }
                if fixed {
                    out.append("S.bind(");
                    let update = local_assignment(Context { ir, bs, f, -1 }, arm, n.left, work, out);
                    out.append(str(", +v", latest(bs, update.symbol), " => "));
                    emit_loop_statements(ir, f, bs, behind(ir, id, place), place, work, out);
                    out.push(')');
                    return;
                }
            }
        }
        // Both arms continue behind the guard with the same text.
        var rest = place.end;
        let more = behind(ir, id, place) >= 0;
        if more {
            let start = out.len;
            emit_loop_statements(ir, f, bs, behind(ir, id, place), place, work, out);
            rest = save_text(start, work, out);
        }
        let arm = LoopPlace { rest, place.leave, place.again, more || place.ends, place.loop_id, place.valued };
        out.append("S.choose(");
        expr(Context { ir, bs, f, read_cell(f, work) }, n.left, work, out);
        out.append(", ");
        emit_loop_statements(ir, f, bs, ir.nodes[n.right].first, arm, work, out);
        out.append(", ");
        emit_loop_statements(ir, f, bs, if n.third >= 0 && ir.nodes[n.third].kind == N_BLOCK { ir.nodes[n.third].first } else { n.third }, arm, work, out);
        out.push(')');
    } else if n.kind == N_RETURN && work.written >= 0 && f.left < 0 {
        if n.next >= 0 { reject(ir, n, "expected a final return"); }
        if n.first >= 0 {
            // The last action of a function can stand inside its return.
            if ir.nodes[n.first].ty != 0 || ir.nodes[n.first].next >= 0 || place.loop_id >= 0 { reject(ir, n, "expected a final record action"); }
            let start = out.len;
            out.append(str("v", work.written));
            let left = LoopPlace { save_text(start, work, out), place.leave, place.again, place.ends, place.loop_id, place.valued };
            emit_loop_statements(ir, f, bs, n.first, left, work, out);
            return;
        }
        if place.valued { out.append("S.apply(~S.pair, S.bit(True{}), "); }
        out.append(str("v", work.written));
        if place.valued { out.push(')'); }
    } else if n.kind == N_RETURN && f.left < 0 {
        // The caller of this statement list supplies the record.
        if !place.valued || n.next >= 0 || n.first >= 0 || n.symbol != f.symbol { reject(ir, n, "expected a return without a value"); }
        out.append("S.apply(~S.pair, S.bit(True{}), S.word(0n))");
    } else if n.kind == N_RETURN {
        if place.valued { out.append("S.apply(~S.pair, S.bit(True{}), "); }
        // The result stands beside the last version of a written record. A
        // revising function gets that pair from emit_result.
        let beside = work.written >= 0 && !work.revising;
        if beside { out.append("S.apply(~S.pair, "); }
        // A loop that leaves the records alone gives the number only. The
        // records stand beside it behind the loop.
        let revising = work.revising;
        if place.valued && work.written < 0 { work.revising = false; }
        emit_result(Context { ir, bs, f, -1 }, id, work, out);
        work.revising = revising;
        if beside { out.append(str(", v", work.written, ")")); }
        if place.valued { out.push(')'); }
    } else if n.kind == N_BREAK || n.kind == N_CONTINUE {
        if n.next >= 0 || n.symbol != place.loop_id { reject(ir, n, "expected a jump to the current loop"); }
        put_text(if n.kind == N_BREAK { place.leave } else { place.again }, work, out);
    } else { reject(ir, n, "unsupported statement in a function with loops"); }
}

fn emit_loop_function(ir: IR, f: Node, inputs: const Binding[:], first: i64, start: i64, work: Work&, out: u8[>..]&) {
    var bs: Binding[>..] = [];
    bs.append(inputs);
    work.memory = true;
    work.arithmetic = true;
    out.append("  ");
    for i in bs.len { out.append(str("S.seq(v", i, ", ")); }
    let none = Text { .. };
    var end = none;
    if work.written >= 0 && f.left < 0 {
        let at = out.len;
        out.append(str("v", work.written));
        end = save_text(at, work, out);
    }
    var apart = 0;
    var statement = if work.written >= 0 { first } else { -1 };
    while statement >= 0 {
        if runs_loop(ir, statement) { apart++; }
        statement = ir.nodes[statement].next;
    }
    if apart > 1 {
        out.append(str("S.bind(v", work.written, ", +v", bs.len, " => "));
        work.first_version = bs.len;
        bs.push(Binding { -1, -1 });
    }
    emit_loop_statements(ir, f, bs, first, LoopPlace { end, none, none, work.written >= 0, -1, false }, work, out);
    if apart > 1 { out.push(')'); }
    work.first_version = -1;
    for i in inputs.len { out.push(')'); }
    out.append("\n\n");
    let entry = save_text(start, work, out);
    out.append(work.helpers);
    put_text(entry, work, out);
    work.helpers.resize(0, 0);
    work.text.resize(0, 0);
    work.list_limit = Text { .. };
}

fn text_name(ir: IR, n: Node, local: i64) -> bool {
    n.kind == N_NAME && n.symbol == ir.nodes[local].symbol && n.ty == ir.nodes[local].ty &&
        n.coerced < 0 && n.captures < 0 && n.left < 0 && n.right < 0 && n.third < 0 && n.first < 0
}

fn text_length(c: Context, n: Node, local: i64, out: u8[>..]&) {
    let ir = c.ir;
    if n.ty != I64 || !length_builtin(ir, n) || n.left < 0 ||
       n.coerced >= 0 || n.captures >= 0 || n.right >= 0 || n.third >= 0 ||
       ir.nodes[n.left].kind != N_NAME || ir.nodes[n.left].symbol != n.symbol ||
       ir.nodes[n.left].token != n.token || !ir.tokens[n.token].len_name ||
       !text_name(ir, ir.nodes[n.first], local) || ir.nodes[n.first].next >= 0 {
        reject(ir, n, "expected the length of the local text");
    }
    out.append(str("S.length(S.argument(v", c.bindings.len, "))"));
}

fn text_open(ir: IR, start: i64, out: u8[>..]&) -> i64 {
    var at = start;
    var updates: i64[>..] = [];
    while at >= 0 && (append_builtin(ir, ir.nodes[at]) || ir.nodes[at].kind == N_IF) {
        updates.push(at);
        at = ir.nodes[at].next;
    }
    for i in updates.len {
        if ir.nodes[updates[updates.len-1-i]].kind == N_IF { out.append("S.bind("); }
        else { out.append("S.apply(~S.splice, "); }
    }
    return at;
}

// Read a sequence of appends as a value, binding the prefix once at each
// guard. Within a guard the program can ask for its current length. No
// appended slice can refer to the private text.
recursive fn text_updates(c: Context, id: i64, start: i64, arm: bool, work: Work&, out: u8[>..]&) -> i64 {
    let ir = c.ir;
    let at = text_open(ir, start, out);
    if arm && at >= 0 { reject(ir, ir.nodes[at], "expected an append in the local text arm"); }
    if arm { out.append(str("v", c.bindings.len)); }
    else { out.append("S.buffer(Nil{})"); }
    var next = start;
    while next != at {
        let call = ir.nodes[next];
        next = call.next;
        if call.kind == N_IF {
            if call.ty != 0 || call.symbol >= 0 || call.left < 0 || call.right < 0 ||
               call.first >= 0 || call.captures >= 0 || call.coerced >= 0 ||
               ir.nodes[call.left].ty != BOOL || ir.nodes[call.left].next >= 0 {
                reject(ir, call, "expected a local text guard");
            }
            out.append(str(", +v", c.bindings.len, " => S.choose("));
            work.text_guard = id;
            expr(c, call.left, work, out);
            work.text_guard = -1;
            for n in 2 {
                let side = if n == 0 { call.right } else { call.third };
                out.append(", ");
                if side < 0 { out.append(str("v", c.bindings.len)); continue; }
                let branch = ir.nodes[side];
                if branch.kind != N_BLOCK || branch.ty != 0 || branch.left >= 0 || branch.right >= 0 ||
                   branch.third >= 0 || branch.next >= 0 || branch.captures >= 0 || branch.coerced >= 0 {
                    reject(ir, branch, "expected a branch of local text updates");
                }
                text_updates(c, id, branch.first, true, work, out);
            }
            out.append("))");
            continue;
        }
        let dest = ir.nodes[call.first];
        if call.ty != 0 || call.left < 0 || call.right >= 0 || call.third >= 0 || call.captures >= 0 ||
           call.coerced >= 0 || ir.nodes[call.left].kind != N_NAME || ir.nodes[call.left].symbol != call.symbol ||
           ir.nodes[call.left].token != call.token || !ir.tokens[call.token].append_name ||
           !text_name(ir, dest, id) || dest.next < 0 {
            reject(ir, call, "expected append to the local text");
        }
        let piece = ir.nodes[dest.next];
        if piece.next >= 0 || piece.ty < 0 || piece.coerced >= 0 || piece.captures >= 0 ||
           (piece.kind != N_NAME && piece.kind != N_CALL && piece.kind != N_SLICE && piece.kind != N_STRING) ||
           !byte_slice(ir.types[piece.ty]) { reject(ir, piece, "expected an appended byte slice"); }
        out.append(", S.part(");
        expr(c, dest.next, work, out, false, false, -1, false, piece.kind == N_CALL);
        out.append("))");
    }
    return at;
}

fn text_report(c: Context, id: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let n = ir.nodes[id];
    let ty = ir.types[n.ty];
    if c.function.left >= 0 || work.ordinal != 0 || n.left < 0 || n.right < 0 || n.symbol < 0 ||
       n.third >= 0 || n.first >= 0 || (n.flags & (F_VAR | F_MULTI)) != F_VAR || n.coerced >= 0 || n.captures >= 0 ||
       ir.symbols[n.symbol].declaration != id || ty.kind != 5 || ty.array_kind != 3 || ty.element != U8 ||
       ty.count != -1 || ty.storage != 0 || ty.flags != 0 || ty.size != 24 {
        reject(ir, n, "expected a private growing text");
    }
    let label = ir.nodes[n.left];
    let init = ir.nodes[n.right];
    if label.kind != N_TYPE_ARRAY || label.integer != 3 || label.ty != n.ty || label.left < 0 ||
       ir.nodes[label.left].kind != N_TYPE_NAME || ir.nodes[label.left].ty != U8 ||
       label.right >= 0 || label.third >= 0 || label.first >= 0 || init.kind != N_ARRAY || init.ty != n.ty ||
       init.first >= 0 || init.left >= 0 || init.right >= 0 || init.third >= 0 || init.captures >= 0 || init.coerced >= 0 {
        reject(ir, n, "expected an empty local text");
    }
    out.append("S.bind(");
    var at = text_updates(c, id, n.next, false, work, out);
    if at < 0 || ir.nodes[at].next >= 0 { reject(ir, n, "expected a final report with the local text"); }
    if ir.nodes[at].kind == N_RETURN {
        if ir.nodes[at].symbol != c.function.symbol || ir.nodes[at].first < 0 { reject(ir, n, "expected a final void action"); }
        at = ir.nodes[at].first;
    }
    if ir.nodes[at].kind != N_CALL || ir.nodes[at].next >= 0 { reject(ir, n, "expected one final report"); }
    out.append(str(", +v", c.bindings.len, " => "));
    emit_report(c, at, work, out, id);
    out.push(')');
}

// The call that reports an error lists its token and message. Whatever
// the reporter stores is unknown, so the path ends there or returns a
// constant or a local.
fn emit_report(c: Context, id: i64, work: Work&, out: u8[>..]&, local: i64 = -1) {
    let ir = c.ir;
    let n = ir.nodes[id];
    let callee = direct_callee(ir.nodes, ir.symbols, n);
    if callee < 0 || n.ty != 0 || n.coerced >= 0 || n.captures >= 0 { reject(ir, n, "expected an error report"); }
    let f = ir.nodes[callee];
    if !ir.tokens[f.token].reporter {
        if local >= 0 || !reports(ir, f) || f.left >= 0 { reject(ir, n, "expected an error report"); }
        expr(c, id, work, out, true);
        return;
    }
    let owner = ir.nodes[n.first];
    let param = ir.nodes[f.first];
    if owner.next < 0 || param.next < 0 || f.left >= 0 || owner.ty != param.ty || record_local(c, owner) != 0 {
        reject(ir, n, "expected a report to the same record");
    }
    let token = ir.nodes[owner.next];
    let formal = ir.nodes[param.next];
    if token.next < 0 || formal.next < 0 || formal.ty != I64 || (token.ty != I64 && token.ty != I32) ||
       ir.nodes[token.next].next >= 0 || ir.nodes[formal.next].next >= 0 || !byte_slice(ir.types[ir.nodes[formal.next].ty]) ||
       (if local >= 0 { !text_name(ir, ir.nodes[token.next], local) } else { !byte_slice(ir.types[ir.nodes[token.next].ty]) }) {
        reject(ir, n, "expected a token and a message");
    }
    work.memory = true;
    out.append("S.apply(~S.pair, S.apply(~S.pair, ");
    if token.ty == I32 { out.append("S.widen32("); }
    if local >= 0 && token.kind == N_CALL {
        text_length(c, token, local, out);
    } else { expr(c, owner.next, work, out); }
    if token.ty == I32 { out.push(')'); }
    out.append(", ");
    if local >= 0 { out.append(str("S.argument(v", c.bindings.len, ")")); }
    else { expr(c, token.next, work, out); }
    out.append("), S.bit(True{}))");
}

fn emit_unreported(c: Context, value: i64, trace: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let left = c.function.left;
    if (value >= 0) != (left >= 0) { reject(ir, c.function, "result count differs"); }
    if value >= 0 {
        if ir.nodes[value].next >= 0 || ir.nodes[left].next >= 0 || ir.nodes[value].ty != ir.nodes[left].ty {
            reject(ir, ir.nodes[value], "expected one result without conversion");
        }
        out.append("S.apply(~S.pair, ");
    }
    if trace >= 0 { emit_report(c, trace, work, out); } else { out.append("S.bit(True{})"); }
    if value >= 0 {
        let kind = ir.nodes[value].kind;
        if trace >= 0 && kind != N_INTEGER && kind != N_BOOL && kind != N_NAME {
            reject(ir, ir.nodes[value], "expected a fixed result after an error report");
        }
        out.append(", ");
        expr(c, value, work, out);
        out.push(')');
    }
}

// The statements on one path. A block that falls off its end continues
// with the statements behind it, without the names it has bound.
recursive fn report_path(ir: IR, f: Node, first: i64, at: i64, bindings: Binding[>..]&, work: Work&, out: u8[>..]&) {
    let saved = bindings.len;
    var id = first;
    var close = 0;
    var done = false;
    while id >= 0 && !done {
        let n = ir.nodes[id];
        let c = Context { ir, bindings, f, -1 };
        if n.kind == N_VARIABLE {
            if (n.flags & F_MULTI) != 0 || n.symbol < 0 || n.right < 0 || n.ty != ir.nodes[n.right].ty {
                reject(ir, n, "expected a single local without conversion");
            }
            out.append("S.bind(");
            expr(c, n.right, work, out);
            out.append(str(", +v", bindings.len, " => "));
            bindings.push(Binding { n.symbol, n.ty });
            close++;
        } else if n.kind == N_ASSIGN || (n.kind == N_IF && n.third < 0 && n.right >= 0 && ir.nodes[n.right].first >= 0 &&
                  ir.nodes[ir.nodes[n.right].first].kind == N_ASSIGN && ir.nodes[ir.nodes[n.right].first].next < 0) {
            let change = if n.kind == N_IF { ir.nodes[ir.nodes[n.right].first] } else { n };
            if ir.nodes[change.left].kind != N_NAME { reject(ir, n, "store beside an error report"); }
            out.append("S.bind(");
            let next = local_assignment(c, change, if n.kind == N_IF { n.left } else { -1 }, work, out);
            out.append(str(", +v", bindings.len, " => "));
            bindings.push(next);
            close++;
        } else if n.kind == N_IF {
            if n.third >= 0 || n.ty != 0 || ir.nodes[n.left].ty != BOOL || ir.nodes[n.right].kind != N_BLOCK {
                reject(ir, n, "expected a plain guard");
            }
            out.append("S.choose(");
            expr(c, n.left, work, out);
            out.append(",\n    ");
            work.resumes.push(Resume { n.next, at });
            report_path(ir, f, ir.nodes[n.right].first, work.resumes.len - 1, bindings, work, out);
            out.append(",\n    ");
            let tail = out.len;
            report_path(ir, f, n.next, at, bindings, work, out);
            if out.len - tail > 16384 { reject(ir, n, "too many paths behind a branch"); }
            out.push(')');
            done = true;
        } else if n.kind == N_CALL {
            var last = n.next;
            var behind = at;
            while last < 0 && behind >= 0 { last = work.resumes[behind].id; behind = work.resumes[behind].next; }
            if last >= 0 && (ir.nodes[last].kind != N_RETURN || ir.nodes[last].symbol != f.symbol || ir.nodes[last].next >= 0) {
                reject(ir, n, "expected an error report at the end");
            }
            emit_unreported(c, if last >= 0 { ir.nodes[last].first } else { -1 }, id, work, out);
            done = true;
        } else if n.kind == N_RETURN {
            if n.symbol != f.symbol || n.next >= 0 { reject(ir, n, "expected a final return"); }
            // The checker wraps a final void expression in a return.
            if n.first >= 0 && ir.nodes[n.first].ty == 0 && ir.nodes[n.first].next < 0 {
                report_path(ir, f, n.first, -1, bindings, work, out);
            } else { emit_unreported(c, n.first, -1, work, out); }
            done = true;
        } else { reject(ir, n, "unsupported statement before an error report"); }
        id = n.next;
    }
    if !done {
        if at >= 0 { report_path(ir, f, work.resumes[at].id, work.resumes[at].next, bindings, work, out); }
        else { emit_unreported(Context { ir, bindings, f, -1 }, -1, -1, work, out); }
    }
    for i in close { out.push(')'); }
    while bindings.len > saved { bindings.pop(); }
}

// The helper of a mutually recursive query: a callee other than the query
// itself whose final return hands its own arguments back to the query.
recursive fn component_call(ir: IR, id: i64, root: i64) -> i64 {
    if id < 0 { return -1; }
    let n = ir.nodes[id];
    if n.kind == N_CALL && n.symbol >= 0 {
        let at = ir.symbols[n.symbol].declaration;
        if at >= 0 && at != root && ir.nodes[at].kind == N_FUNCTION && ir.nodes[at].right >= 0 &&
           candidate_receiver(ir, ir.nodes[at]) {
            let g = ir.nodes[at];
            var last = ir.nodes[g.right].first;
            while last >= 0 && ir.nodes[last].next >= 0 { last = ir.nodes[last].next; }
            if last >= 0 && ir.nodes[last].kind == N_RETURN && ir.nodes[last].first >= 0 {
                let call = ir.nodes[ir.nodes[last].first];
                if call.kind == N_CALL && call.symbol == ir.nodes[root].symbol { return at; }
            }
        }
    }
    for part in 5 {
        let next = if part == 0 { n.left } else if part == 1 { n.right } else if part == 2 { n.third }
                   else if part == 3 { n.first } else { n.next };
        let found = component_call(ir, next, root);
        if found >= 0 { return found; }
    }
    return -1;
}

// The first outer signed local that a loop body assigns, other than its
// cursor. The extraction of the body rejects a second one.
recursive fn frame_target(ir: IR, bs: const Binding[:], id: i64, cursor: i64) -> i64 {
    if id < 0 { return -1; }
    let n = ir.nodes[id];
    if n.kind == N_ASSIGN && n.left >= 0 && ir.nodes[n.left].kind == N_NAME &&
       ir.nodes[n.left].symbol != cursor && latest(bs, ir.nodes[n.left].symbol) >= 0 { return ir.nodes[n.left].symbol; }
    for part in 4 {
        let next = if part == 0 { n.first } else if part == 1 { n.right } else if part == 2 { n.third } else { n.next };
        let found = frame_target(ir, bs, next, cursor);
        if found >= 0 { return found; }
    }
    return -1;
}

// The leading row reference of a loop body, when the advance reads it.
fn frame_row(ir: IR, at: FrameLoop) -> i64 {
    let first = ir.nodes[ir.nodes[at.loop_id].right].first;
    let n = ir.nodes[first];
    if n.kind != N_VARIABLE || n.symbol < 0 || n.right < 0 || (n.flags & (F_VAR | F_MULTI)) != 0 ||
       n.ty != ir.nodes[n.right].ty || row_value(ir, ir.nodes[n.right]) < 0 ||
       !mentions(ir, ir.nodes[at.advance].right, n.symbol) { return -1; }
    return first;
}

fn frame_slots(ir: IR, f: Node, bs: const Binding[:], id: i64, work: Work&, out: u8[>..]&) -> Binding {
    let scan = ir.nodes[id];
    let body = ir.nodes[next_required(ir, scan.right, N_BLOCK, scan)];
    var last = body.first;
    while last >= 0 && ir.nodes[last].next >= 0 { last = ir.nodes[last].next; }
    let advance = ir.nodes[next_required(ir, last, N_ASSIGN, body)];
    let current = ir.nodes[next_required(ir, advance.left, N_NAME, advance)];
    let link = ir.nodes[next_required(ir, advance.right, N_MEMBER, advance)];
    let pos = latest(bs, current.symbol);
    let acc = frame_target(ir, bs, body.first, current.symbol);
    let value = latest(bs, acc);
    if scan.ty != 0 || scan.coerced >= 0 || scan.third >= 0 || scan.left < 0 || ir.nodes[scan.left].ty != BOOL ||
       body.ty != 0 || body.coerced >= 0 || body.first == last || advance.integer != 36 || advance.coerced >= 0 ||
       current.symbol < 0 || acc < 0 || pos < 0 || value < 0 || pos == value || bs[value].ty != I64 ||
       (current.ty != I32 && current.ty != I64) || !counter(current, bs[pos].symbol, bs[pos].ty) ||
       returns_receiver(ir, f, scan.left) {
        reject(ir, scan, "expected a field loop with one signed result");
    }
    loop_cursor(ir, id, current.symbol);
    let at = FrameLoop { id, last, bs[pos], bs[value] };
    // Both forms of the successor read the row at the cursor.
    let c = Context { ir, bs, f, -1 };
    let base = ir.nodes[link.left];
    let index = if base.kind == N_INDEX { link.left } else {
        let row = frame_row(ir, at);
        if row < 0 || base.kind != N_UNARY || base.integer != 23 || base.left < 0 ||
           !counter(ir.nodes[base.left], ir.nodes[row].symbol, ir.nodes[row].ty) {
            reject(ir, link, "expected the link of the current row");
        }
        row_value(ir, ir.nodes[ir.nodes[row].right])
    };
    let row = ir.nodes[index];
    check_row(ir, row);
    let slot, links = table_member(c, ir.nodes[row.left], work);
    if slot != latest(bs, ir.nodes[f.first].symbol) || !counter(ir.nodes[row.right], current.symbol, current.ty) ||
       (work.links >= 0 && work.links != links) {
        reject(ir, link, "expected the row at the cursor in one link table");
    }
    work.links = links;
    let tmp = bs.len;
    out.append(str("S.chain(visit", work.frames.len, "(v", slot, ", v", pos, ", v", value, "), +v", tmp, " => S.bind(S.second(v", tmp,
                   "), +v", tmp + 1, " => S.apply(~S.pair, S.first(v", tmp, "), v", tmp + 1, ")))"));
    work.frames.push(at);
    return bs[value];
}

// One table of queries by key, one of links. Every child query uses one row
// of the first, so its length bounds the depth, and each loop has the budget
// of the second. emit_graph puts the helper in front of these definitions.
fn emit_frame(ir: IR, index: i64, start: i64, body_start: i64, work: Work&, out: u8[>..]&) {
    let f = ir.nodes[index];
    let owner = ir.nodes[f.first];
    if work.shared.len != 0 || work.frames.len == 0 || work.links < 0 || work.indexed.len != 0 ||
       work.scans.len != 0 || work.fold >= 0 {
        reject(ir, f, "expected field loops in a query with a mutual helper");
    }
    var entry: u8[>..] = [];
    entry.append(out[body_start..]);
    out.resize(start, 0);
    let k = work.ordinal;
    var bs: Binding[>..] = [Binding { owner.symbol, owner.ty }, Binding { ir.nodes[owner.next].symbol, I64 }];
    // The table that the query borrows its own row from. Only its own body can
    // name its key.
    for item in ir.nodes {
        if item.kind != N_VARIABLE || item.right < 0 { continue; }
        let ref = row_value(ir, ir.nodes[item.right]);
        if ref < 0 || !counter(ir.nodes[ir.nodes[ref].right], ir.nodes[owner.next].symbol) { continue; }
        let slot, table = table_member(Context { ir, bs, f, -1 }, ir.nodes[ir.nodes[ref].left], work);
        if slot != 0 || (work.keys >= 0 && work.keys != table) { reject(ir, item, "expected one key table"); }
        work.keys = table;
    }
    if work.keys < 0 || work.keys == work.links { reject(ir, f, "expected separate key and link tables"); }

    let args = "(mode: Nat, +v0: S.Value, +v1: S.Value, +v2: S.Value";
    let direct = ", child: @+r: S.Value -> @+i: S.Value -> S.Value";
    out.append(str("def test", k, args, ") -> S.Value:\n  match mode:\n"));
    for mode in work.frames.len {
        let at = work.frames[mode];
        var local: Binding[>..] = [Binding { owner.symbol, owner.ty }, at.cursor, at.acc];
        out.append(str("    case ", mode, "n: "));
        expr(Context { ir, local, f, -1 }, ir.nodes[at.loop_id].left, work, out);
        out.push(10);
    }
    out.append("    case _: S.Fault{}\n\n");
    // The successor is read after the child, through its returned receiver.
    for mode in work.frames.len {
        let at = work.frames[mode];
        var local: Binding[>..] = [Binding { owner.symbol, owner.ty }, at.cursor, at.acc];
        out.append(str("def step", k, "_", mode, "(+v0: S.Value, +v1: S.Value, +v2: S.Value", direct, ") -> S.Value:\n  "));
        let body = ir.nodes[at.loop_id].right;
        var first = ir.nodes[body].first;
        let row = frame_row(ir, at);
        if row >= 0 {
            out.append("S.bind(");
            expr(Context { ir, local, f, -1 }, ir.nodes[row].right, work, out);
            out.append(str(", +v", local.len, " =>\n  "));
            local.push(Binding { ir.nodes[row].symbol, ir.nodes[row].ty });
            first = ir.nodes[row].next;
        }
        out.append("S.chain(");
        let changed = local_block(ir, f, -1, local, body, first, at.advance, work, out, true);
        if changed.symbol != at.acc.symbol { reject(ir, ir.nodes[body], "expected the same accumulator"); }
        out.append(str(", +pair => S.bind(S.second(pair), +v", local.len, " => S.apply(~S.pair, pair, "));
        local.push(Binding { owner.symbol, owner.ty });
        let next = local_assignment(Context { ir, local, f, -1 }, ir.nodes[at.advance], -1, work, out);
        if next.symbol != at.cursor.symbol { reject(ir, ir.nodes[at.advance], "expected the same cursor"); }
        out.append(if row >= 0 { "))))\n\n" } else { ")))\n\n" });
    }
    out.append(str("def step", k, args, direct, ") -> S.Value:\n  match mode:\n"));
    for mode in work.frames.len { out.append(str("    case ", mode, "n: step", k, "_", mode, "(v0,v1,v2,child)\n")); }
    out.append(str("    case _: S.Fault{}\n\ndef start", k, "(+v0: S.Value, +v1: S.Value", direct));
    for mode in work.frames.len {
        out.append(str(", visit", mode, ": @+r: S.Value -> @+i: S.Value -> @+a: S.Value -> S.Value"));
    }
    out.append(") -> S.Value:\n");
    out.append(entry);
    let name = str("query", k);
    out.append(str("\n\ndef ", name, "(plan: S.Schedule, +mode: Nat, +v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:\n",
                   "  match plan:\n    case S.Exhausted{}: S.Fault{}\n    case S.NoChild{}: S.Fault{}\n",
                   "    case S.Query{S.Visit{+sub,+tail}}:\n",
                   "      start", k, "(v0,v1,+r => +i => ", name, "(sub,0n,r,i,S.Fault{})"));
    for mode in work.frames.len {
        out.append(str(",+r => +i => +a => ", name, "(S.Visit{sub,tail},", mode, "n,r,i,a)"));
    }
    out.append(str(")\n    case S.Visit{sub,rest}:\n",
                   "      S.choose(test", k, "(mode,v0,v1,v2),\n",
                   "        S.chain(step", k, "(mode,v0,v1,v2,+r => +i => ", name, "(sub,0n,r,i,S.Fault{})), +step =>\n",
                   "          S.bind(S.second(step), +next => S.bind(S.first(S.first(step)), +acc =>\n",
                   "            S.bind(S.second(S.first(step)), +r => ", name, "(rest,mode,r,next,acc))))),\n",
                   "        S.apply(~S.pair, v2, v0))\n    case _: S.Fault{}\n\n",
                   "def fn", index, "(+v0: S.Value, +v1: S.Value) -> S.Value:\n  ", name,
                   "(S.schedule(S.visits(S.member(v0, ", work.keys, "n)), S.visits(S.member(v0, ", work.links, "n))), 0n, v0, v1, S.Fault{})"));
}

fn emit_function(ir: IR, index: i64, work: Work&, out: u8[>..]&) {
    let start = out.len;
    let f = ir.nodes[index];
    check_function(ir, f);
    if slice_groups(ir, f) {
        work.memory = true;
        emit_groups(ir, f, index, out);
        return;
    }
    if writer(ir, f) {
        work.memory = true;
        if growth_loop(ir, f) {
            if work.ordinal != 0 { reject(ir, f, "nested array growth"); }
            emit_growth(ir, index, out);
        } else { emit_writer(ir, index, work, out); }
        if work.helpers.len > 0 {
            var entry: u8[>..] = [];
            entry.append(out[start..]);
            out.resize(start, 0);
            out.append(work.helpers);
            out.append(entry);
            work.helpers.resize(0, 0);
        }
        return;
    }
    var bindings: Binding[>..] = [];
    let pair = work.ordinal == 0 && array_pair(ir, f);
    let output_slot = if pair { 0 } else { edit_slot(ir, f) };
    work.revising = returns_receiver(ir, f);
    var cell = if output_slot >= 0 { output_slot } else if word_cell(ir, f) >= 0 { word_cell(ir, f) }
                   else if stateful(ir, f) { 0 } else { -1 };
    if cell >= 0 { work.memory = true; }
    out.append(if work.back >= 0 { str("def part", work.ordinal, "(") } else { str("def fn", index, "(") });
    var id = f.first;
    while id >= 0 {
        let p = ir.nodes[id];
        if p.kind != N_PARAM || p.symbol < 0 { reject(ir, p, "unsupported parameter"); }
        if bindings.len > 0 && (cursor_type(ir, p.ty) || buffer_type(ir, p.ty) ||
           (projected(ir, p.ty) && (cursor_type(ir, bindings[0].ty) || buffer_type(ir, bindings[0].ty) ||
            (cell >= 0 && output_slot == -1)))) {
            reject(ir, p, "expected read-only record references");
        }
        // The record already holds the table of such a parameter.
        if bindings.len == 0 || work.same_field < 0 || bindings.len != same_position(ir, f) {
            if bindings.len > 0 { out.append(", "); }
            out.append(str("+v", bindings.len, ": S.Value"));
        }
        bindings.push(Binding { p.symbol, p.ty });
        id = p.next;
    }
    flag_args(work.shared, bindings.len > 0, true, out);
    if work.back >= 0 { out.append(", child: @+r: S.Value -> @+i: S.Value -> S.Value"); }
    out.append(") -> S.Value:\n");
    let body_start = out.len;
    if ir.nodes[f.right].kind != N_BLOCK { reject(ir, f, "expected a function block"); }
    id = ir.nodes[f.right].first;
    if pair {
        for i in 2 { work.views.push(ArrayView { bindings[i].symbol, bindings[i].ty, i + 1 }); }
        var todo: i64[>..] = [f.right];
        out.append("  S.bind(S.put(1n, S.member(v0, 0n), S.put(2n, S.member(v1, 0n), S.blank())), +v0 => ");
        array_actions(ir, f, 0, &bindings, &todo, work, out);
        if !work.pair_first || !work.pair_second || !work.pair_growth {
            reject(ir, f, "expected updates to both arrays and a resize");
        }
        work.views.clear();
        out.append(")\n\n");
        return;
    }
    if places_rows(ir, f) {
        work.memory = true;
        out.append("  ");
        for i in bindings.len { out.append(str("S.seq(v", i, ", ")); }
        let count = bindings.len;
        place(ir, f, 0, &bindings, id, 0, 0, work, out);
        for i in count { out.push(')'); }
        out.append("\n\n");
        place_helpers(start, work, out);
        return;
    }
    if work.general && general_loop(ir, f) {
        if f.left < 0 && output_slot >= 0 && output_slot == cell && link_mode(ir, f) == 0 { work.written = cell; }
        else if work.ordinal == 0 && writes_in_loops(ir, f) { work.written = written_slot(ir, f); }
        else if cell >= 0 || work.revising || f.left < 0 { reject(ir, f, "expected loops in a read-only function with a result"); }
        emit_loop_function(ir, f, bindings, id, start, work, out);
        return;
    }
    if reports(ir, f) && !(ir.steps && (work.ordinal == 0 || work.procedure)) {
        if record_parameters(ir, f) > 1 { reject(ir, f, "expected one record beside an error report"); }
        out.append("  ");
        for i in bindings.len { out.append(str("S.seq(v", i, ", ")); }
        let count = bindings.len;
        if id >= 0 && ir.nodes[id].kind == N_VARIABLE && ir.nodes[id].ty >= 0 &&
           ir.types[ir.nodes[id].ty].array_kind == 3 {
            text_report(Context { ir, bindings, f, -1 }, id, work, out);
        } else { report_path(ir, f, id, -1, bindings, work, out); }
        for i in count { out.push(')'); }
        out.append("\n\n");
        return;
    }
    if ir.steps && (work.ordinal == 0 || work.procedure) {
        work.joined.clear();
        if written_slot(ir, f) < 0 { written_slots(ir, f, work.joined); }
        for slot in work.joined {
            var id = f.first;
            for _ in slot { id = ir.nodes[id].next; }
            // A number behind a reference is no record.
            if work.joined.len > 1 && scalar_output(ir, ir.nodes[id].ty) { reject(ir, f, "expected ordinary records"); }
        }
    }
    if ir.steps && (work.ordinal == 0 || work.procedure) && (written_slot(ir, f) >= 0 || work.joined.len > 1) {
        if !emit_procedure(Context { ir, bindings, f, -1 }, id, work, out) { reject(ir, f, "expected one written record"); }
        // The loops of the body come first.
        let entry = save_text(start, work, out);
        out.append(work.helpers);
        put_text(entry, work, out);
        work.helpers.resize(0, 0);
        work.text.resize(0, 0);
        return;
    }
    // The older rules can write several records, but none knows a borrowed number.
    if work.ordinal == 0 {
        for at in bindings.len { if scalar_output(ir, bindings[at].ty) { reject(ir, f, "expected one written record"); } }
    }
    if output_status(Context { ir, bindings, f, cell }, id, work, out) { return; }
    if output_body(ir, f) {
        emit_output(Context { ir, bindings, f, cell }, id, work, out);
        return;
    }
    if cell < 0 && work.revising && (f.flags & 16) != 0 && bindings.len == 2 && work.back < 0 &&
       projected(ir, bindings[0].ty) && bindings[1].ty == I64 && f.left >= 0 &&
       ir.nodes[f.left].next < 0 && ir.nodes[f.left].ty == I64 {
        work.helper = component_call(ir, f.right, index);
        work.framed = work.helper >= 0;
    }
    if cell < 0 && work.revising && (f.flags & 16) != 0 && bindings.len == 3 &&
       projected(ir, bindings[0].ty) && bindings[1].ty == I64 && bindings[2].ty == I64 &&
       f.left >= 0 && ir.nodes[f.left].next < 0 && ir.nodes[f.left].ty == BOOL && choice_loop(ir, f.right) {
        work.depth = bindings[2].symbol;
        work.lifting = true;
    }
    if cell < 0 && work.revising && (f.flags & 16) != 0 && (bindings.len == 2 || bindings.len == 3) &&
       projected(ir, bindings[0].ty) && bindings[1].ty == I64 && (bindings.len == 2 || bindings[2].ty == BOOL) &&
       f.left >= 0 && ir.nodes[f.left].next < 0 && ir.nodes[f.left].ty == BOOL && choice_loop(ir, f.right) {
        work.finding = true;
    }
    if work.finding && bindings.len == 2 {
        var item = id;
        while item >= 0 {
            if tail_branch(ir, f, item) { work.tailing = true; }
            item = ir.nodes[item].next;
        }
        if work.tailing { work.finding = false; work.lifting = true; }
    }
    if cell < 0 && !work.revising && (f.flags & 16) != 0 && bindings.len == 2 &&
       bindings[1].ty == I64 && projected(ir, bindings[0].ty) && f.left >= 0 &&
       ir.nodes[f.left].ty == BOOL && ir.nodes[f.left].next < 0 && id >= 0 &&
       ir.nodes[id].kind == N_VARIABLE && ir.nodes[id].right >= 0 &&
       row_value(ir, ir.nodes[ir.nodes[id].right]) >= 0 {
        var item = id;
        while item >= 0 {
            let at = ir.nodes[item];
            if at.kind == N_IF && at.next >= 0 && ir.nodes[at.next].kind == N_WHILE {
                let last = ir.nodes[at.next].next;
                if last >= 0 && ir.nodes[last].kind == N_RETURN && ir.nodes[last].next < 0 {
                    work.search = body_start;
                    work.child_row = ir.nodes[id].symbol;
                }
            }
            item = at.next;
        }
    }
    if cell < 0 && work.revising && bindings.len == 2 && bindings[1].ty == I64 && projected(ir, bindings[0].ty) &&
       f.left >= 0 && ir.nodes[f.left].ty == BOOL && ir.nodes[f.left].next < 0 && !work.tailing && work.back < 0 {
        work.nested_child = nested_child(ir, f);
    }
    let limit = if cell < 0 && !work.revising { last_depth(ir, f) } else { -1 };
    let bound = if cell < 0 && !work.revising && limit < 0 { row_bound(ir, f) } else { -1 };
    let marked = if cell < 0 && !work.revising && limit < 0 && bound < 0 { marked_rows(ir, f, id) } else { -1 };
    work.deep = limit >= 0 || bound >= 0 || marked >= 0;
    work.marked_loop = marked;
    if !work.deep && cell < 0 && !work.revising && (f.flags & 16) != 0 && bindings.len > 2 && f.left >= 0 &&
       ir.nodes[f.left].ty == BOOL && ir.nodes[f.left].next < 0 && projected(ir, bindings[0].ty) {
        var scalars = true;
        for b, i in bindings { if i > 0 && b.ty != I64 { scalars = false; } }
        if scalars {
            work.limit = depth_limit(ir, id, bindings[bindings.len - 1].symbol);
            if work.limit < 0 { reject(ir, f, "expected a recursion depth cutoff"); }
            work.nest = body_start;
            work.locals = walk_locals(ir, id);
        }
    }
    if link_mode(ir, f) != 0 {
        if work.ordinal != 0 { reject(ir, f, "nested table link"); }
        if link_mode(ir, f) == 3 {
            emit_chain(Context { ir, bindings, f, -1 }, id, start, work, out);
        } else { emit_link(Context { ir, bindings, f, -1 }, id, work, out); }
        return;
    }
    if (work.ordinal == 0 || work.procedure) &&
       emit_instructions(Context { ir, bindings, f, -1 }, id, work, out) { return; }
    if (work.ordinal == 0 || work.procedure || work.sequence && event_writer(ir, index) >= 0) &&
       id >= 0 && f.first >= 0 && projected(ir, ir.nodes[f.first].ty) &&
       emit_record_writer(Context { ir, bindings, f, -1 }, id, work, out) { return; }
    if work.ordinal == 0 && counter_choice(ir, f) {
        emit_queried_counter(Context { ir, bindings, f, -1 }, id, work, out);
        return;
    }
    // Another counting writer can call this one and keep its number, or
    // pass its record on between two writes.
    if work.ordinal != 0 && !work.procedure && (counter_start(ir, f, COUNTER_DEPTH) >= 0 || work.passed) &&
       emit_field_writer(Context { ir, bindings, f, -1 }, id, work, out) { return; }
    if (work.ordinal == 0 || work.procedure) && emit_procedure(Context { ir, bindings, f, -1 }, id, work, out) { return; }
    if output_slot == SEVERAL {
        out.append("  ");
        for i in bindings.len { out.append(str("S.seq(v", i, ", ")); }
        var code = stored_records(ir, f);
        let done = code.len;
        var helper: u8[>..] = [];
        var spare: u8[>..] = [];
        store_actions(ir, f, bindings, id, code, 0, done, done, work, helper, spare, out);
        for i in bindings.len { out.push(')'); }
        out.append("\n\n");
        if helper.len != 0 {
            // The probe comes before the function that calls it.
            helper.append(out[start..]);
            out.resize(start, 0);
            out.append(helper);
        }
        return;
    }
    let published = answer_slot(ir, f);
    if published >= 0 {
        if cell >= 0 || work.revising { reject(ir, f, "mixed effects in a Boolean query"); }
        work.memory = true;
        let owner = bindings[published];
        out.append("  ");
        for i in bindings.len { out.append(str("S.seq(v", i, ", ")); }
        let count = bindings.len;
        var rest: Resume[>..] = [];
        emit_answer(ir, f, ir.nodes[ir.symbols[owner.symbol].declaration], bindings, id, rest, -1, ir.nodes.len, work, out);
        for i in count { out.push(')'); }
        out.append("\n\n");
        return;
    }
    if edits(ir, f) {
        if id < 0 { reject(ir, f, "empty record body"); }
        if emit_guarded_push(Context { ir, bindings, f, -1 }, id, work, out) { return; }
        if has_block_loop(ir, f, id) {
            if cell != 0 || bindings.len < 2 || record_parameters(ir, f) > 1 { reject(ir, f, "expected one record"); }
            work.memory = true;
            out.append("  ");
            for i in bindings.len { out.append(str("S.seq(v", i, ", ")); }
            var closing: u8[>..] = [];
            for i in bindings.len { closing.push(')'); }
            closing.append("\n\n");
            emit_blocks(ir, f, id, bindings, cell, start, work, closing, out);
            return;
        }
        if cell == 0 && edit_stages(ir, f, index, id, bindings, start, work, out) { return; }
        if computed_edits(ir, f, id, bindings, cell, start, work, out) {
            place_helpers(start, work, out);
            return;
        }
        if record_parameters(ir, f) > 1 {
            while id >= 0 && ir.nodes[id].kind == N_VARIABLE {
                let local = ir.nodes[id];
                if local.next < 0 || local.right < 0 || local.symbol < 0 || local.ty != ir.nodes[local.right].ty ||
                   (local.flags & F_MULTI) != 0 || local.ty < BOOL || local.ty > U64 {
                    reject(ir, local, "expected a scalar binding before a record update");
                }
                out.append(str("  +v", bindings.len, " : S.Value = "));
                expr(Context { ir, bindings, f, cell }, local.right, work, out);
                out.push(10);
                bindings.push(Binding { local.symbol, local.ty });
                id = local.next;
            }
        }
        // A reborrow before a column assignment can invalidate the
        // row. Bind the returned record once, as in a nested branch.
        var item = id;
        while item >= 0 {
            if column_assignment(ir, ir.nodes[item]) {
                out.append("  ");
                for i in bindings.len { out.append(str("S.seq(v", i, ", ")); }
                edit(ir, f, cell, &bindings, f.right, work, out);
                for i in bindings.len { out.push(')'); }
                out.append("\n\n");
                return;
            }
            item = ir.nodes[item].next;
        }
        while id >= 0 {
            let action = ir.nodes[id];
            // The checker wraps a final void expression in a return.
            var change = id;
            if action.kind == N_RETURN {
                if action.symbol != f.symbol || action.next >= 0 || action.first < 0 ||
                   ir.nodes[action.first].next >= 0 { reject(ir, action, "expected a final action"); }
                change = action.first;
            }
            out.append(str("  +v", bindings.len, " : S.Value = "));
            edit(ir, f, cell, &bindings, change, work, out);
            out.push(10);
            cell = bindings.len;
            bindings.push(Binding { -1, bindings[output_slot].ty });
            id = action.next;
        }
        out.append("  ");
        for i in cell { out.append(str("S.seq(v", i, ", ")); }
        out.append(str("v", cell));
        for i in cell { out.push(')'); }
        out.append("\n\n");
        place_helpers(start, work, out);
        return;
    }
    while id >= 0 && ir.nodes[id].kind == N_VARIABLE {
        let n = ir.nodes[id];
        if (n.flags & F_VAR) != 0 || append_field(ir, n.right) >= 0 ||
           (work.revising && returns_receiver(ir, f, n.right)) { break; }
        if n.symbol < 0 || n.right < 0 ||
            ((n.flags & F_MULTI) == 0 && n.ty != ir.nodes[n.right].ty) {
            reject(ir, n, "expected immutable let without conversion");
        }
        let effect = (n.flags & F_MULTI) != 0 && effect_call(ir, n.right);
        out.append(str("  +v", bindings.len, " : S.Value = "));
        expr(Context { ir, bindings, f, cell }, n.right, work, out, effect);
        out.push(10);
        if (n.flags & F_MULTI) != 0 {
            let a, b = pair_bindings(ir, n);
            if effect {
                // Capture the call once. All subsequent field accesses
                // see the returned state, even in later call arguments.
                let outcome = bindings.len;
                bindings.push(Binding { -1, ir.nodes[n.right].ty });
                cell = bindings.len;
                out.append(str("  +v", cell, " : S.Value = S.second(v", outcome, ")\n"));
                bindings.push(Binding { -1, ir.nodes[f.first].ty });
                out.append(str("  +v", bindings.len, " : S.Value = S.first(v", outcome, ")\n"));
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
    // A guarded update creates one fresh version of the borrowed record.
    if cell >= 0 && id >= 0 && ir.nodes[id].kind == N_IF {
        let branch = ir.nodes[id];
        let body = ir.nodes[branch.right];
        if body.kind == N_BLOCK && body.first >= 0 && ir.nodes[body.first].kind == N_ASSIGN &&
           ir.nodes[body.first].left >= 0 && ir.nodes[ir.nodes[body.first].left].kind == N_MEMBER {
            let change = ir.nodes[body.first];
            let before = Context { ir, bindings, f, cell };
            if branch.third >= 0 || branch.ty != 0 || ir.nodes[branch.left].ty != BOOL ||
                change.next >= 0 || change.integer != 26 || change.right < 0 || ir.nodes[change.right].ty != I64 ||
                cursor_field(before, ir.nodes[change.left]) != 1 {
                reject(ir, change, "expected a guarded cursor increment");
            }
            out.append(str("  +v", bindings.len, " : S.Value = S.choose("));
            expr(before, branch.left, work, out);
            out.append(str(", S.apply(~S.advance, v", cell, ", "));
            expr(before, change.right, work, out);
            out.append(str("), v", cell, ")\n"));
            cell = bindings.len;
            bindings.push(Binding { -1, ir.nodes[f.first].ty });
            id = branch.next;
        }
    }
    if cell < 0 && !work.revising && drafts(ir, f, id) {
        out.append("  ");
        for i in bindings.len { out.append(str("S.seq(v", i, ", ")); }
        let count = bindings.len;
        draft_body(ir, f, bindings, id, work, out);
        for i in count { out.push(')'); }
        out.append("\n\n");
        return;
    }
    if !stage_counted_guard(ir, index, id, bindings, cell, start, work, out) {
        out.append("  ");
        for i in bindings.len { out.append(str("S.seq(v", i, ", ")); }
        emit_statements(ir, index, id, bindings, cell, start, false, work, out);
    }
    // A query that never calls itself needs no bound.
    if work.deep && work.edges == 0 { work.deep = false; }
    if work.deep {
        if work.shared.len != 0 { reject(ir, f, "expected a recursive query without module flags"); }
        // Recur on the remaining calls. The body calls the same function
        // with one less, and the original name supplies the whole limit.
        var body: u8[>..] = [];
        var code: u8[>..] = [];
        code.append(out[body_start..]);
        var plain: u8[>..] = [];
        walk_section(code, -1, plain);
        fill_walks(work, plain, body);
        var heading: u8[>..] = [];
        heading.append(out[start..body_start]);
        out.resize(start, 0);
        let staged = work.child_walks > 0;
        var params: i64 = 0;
        var param = f.first;
        while param >= 0 { params += 1; param = ir.nodes[param].next; }
        out.append(str("def deep", work.ordinal, "(n: Nat, "));
        if staged {
            out.append("stage: Nat, visits: Nat, ");
            for i in work.walk_locals { out.append(str("+v", params + i, ": S.Value, ")); }
        }
        out.append("+v0: S.Value");
        nested_values(1, params, true, out);
        out.append(if staged { ") -> S.Value:\n  match n stage visits:\n    case 0n _ _: " } else { ") -> S.Value:\n  match n:\n    case 0n: " });
        for i in params { out.append(str("S.seq(v", i, ",")); }
        out.append("S.Fault{}");
        for i in params { out.push(')'); }
        out.push('\n');
        for walk in work.child_walks {
            var section: u8[>..] = [];
            walk_section(code, walk, section);
            fill_walks(work, section, out);
        }
        if staged { out.append(str("    case 1n+ +n ", work.child_walks, "n _:\n    ")); } else { out.append("    case 1n+ +n:\n    "); }
        for b in body {
            out.push(b);
            if b == 10 { out.append("    "); }
        }
        if staged { out.append("\n    case 1n+_ _ _: S.Fault{}"); }
        out.append("\n\n");
        out.append(heading);
        var fuel: u8[>..] = [];
        if limit >= 0 { fuel.append(str("S.allowed(", limit, "n,v1)")); }
        else {
            let source = if bound >= 0 { bound } else {
                walk_index(ir, ir.nodes[ir.nodes[marked].right].first, ir.nodes[ir.nodes[marked].first].symbol, I64)
            };
            let owner, table = table_member(Context { ir, bindings, f, -1 }, ir.nodes[ir.nodes[source].left], work);
            if owner != 0 { reject(ir, f, "expected a table of the receiver"); }
            fuel.append(str("S.visits(S.member(v0, ", table, "n))"));
        }
        out.append(str("  deep", work.ordinal, "(", fuel, ","));
        var entry: u8[>..] = [];
        entry.push(DEEP_ENTRY);
        fill_walks(work, entry, out);
        for i in params { out.append(str(if i > 0 { "," } else { "" }, "v", i)); }
        out.push(')');
    }
    if work.framed { emit_frame(ir, index, start, body_start, work, out); }
    if work.fold >= 0 { emit_ranked(ir, index, start, body_start, work, out); }
    if work.tailing { emit_tail(ir, index, start, body_start, work, out); }
    else if work.nested_child >= 0 { emit_descent(ir, index, start, body_start, work, out); }
    work.lifting = false;
    if work.depth >= 0 {
        emit_break_scans(ir, index, start, body_start, work, out);
    }
    if work.finding { emit_search(ir, index, start, body_start, work, out); }
    if work.indexed.len > 0 { emit_indexed(ir, index, start, body_start, work, out); }
    out.append("\n\n");
}

fn push_builtin(ir: IR, n: Node) -> bool {
    if n.kind != N_CALL || n.symbol < 0 { return false; }
    let s = ir.symbols[n.symbol];
    return s.flags == (S_FUNCTION | S_BUILTIN) && s.declaration < 0 &&
           s.name >= 0 && ir.tokens[s.name].push_name;
}

// Recognize the guard by following its callee. A name match cannot
// establish that the call has one table effect and no other effects.
fn guarded_field(ir: IR, id: i64) -> i64 {
    if id < 0 { return -1; }
    let call = ir.nodes[id];
    if call.kind != N_CALL || call.symbol < 0 { return -1; }
    let root = ir.symbols[call.symbol].declaration;
    if root < 0 || ir.nodes[root].right < 0 { return -1; }
    let first = ir.nodes[ir.nodes[root].right].first;
    if first < 0 || ir.nodes[first].kind != N_RETURN || ir.nodes[first].first < 0 { return -1; }
    let test = ir.nodes[ir.nodes[first].first];
    if test.kind != N_IF || test.right < 0 { return -1; }
    let body = ir.nodes[test.right];
    if body.kind != N_BLOCK || body.first < 0 { return -1; }
    let push = ir.nodes[body.first];
    if !push_builtin(ir, push) || push.first < 0 { return -1; }
    return ir.nodes[push.first].symbol;
}

// Compose calls on disjoint record fields. The optional saved-index
// constructor is evaluated once and supplies its result to both writers.
// A terminal branch may lend the same exclusive byte field to a
// different writer on each arm. Other fields never leave the record.
fn emit_field_choice(c: Context, ret: Node, work: Work&, out: u8[>..]&) -> bool {
    let ir = c.ir;
    if ret.kind != N_RETURN || ret.first < 0 || ret.next >= 0 || c.function.left >= 0 {
        return false;
    }
    let test = ir.nodes[ret.first];
    if test.kind != N_IF || test.right < 0 || test.third < 0 { return false; }
    let yes = ir.nodes[test.right]; let no = ir.nodes[test.third];
    if yes.kind != N_BLOCK || no.kind != N_BLOCK || yes.first < 0 || no.first < 0 { return false; }
    let a = ir.nodes[yes.first]; let b = ir.nodes[no.first];
    if a.kind != N_CALL || b.kind != N_CALL || a.next >= 0 || b.next >= 0 || a.first < 0 || b.first < 0 {
        return false;
    }
    let first = ir.nodes[a.first]; let second = ir.nodes[b.first];
    if first.kind != N_MEMBER || !buffer_type(ir, first.ty) { return false; }
    if ir.types[ir.nodes[c.function.first].ty].flags != 0 || test.next >= 0 || test.ty != 0 ||
       test.left < 0 || ir.nodes[test.left].ty != BOOL || a.ty != 0 || b.ty != 0 ||
       second.kind != N_MEMBER || second.symbol != first.symbol || second.ty != first.ty {
        reject(ir, ret, "expected two writers of the same exclusive byte field");
    }
    out.append("  ");
    open_nested(c, work, out);
    out.append("S.choose(");
    expr(c, test.left, work, out);
    out.append(", ");
    emit_field_call(c, yes.first, true, work, out);
    out.append(", ");
    emit_field_call(c, no.first, true, work, out);
    out.push(')');
    close_nested(c, work, out);
    out.push(10);
    return true;
}

// A guarded exit has either no writes or two calls. The fallthrough
// has two calls. Bind the first result before the next borrow so the
// second instruction appends after the previous bytes.
fn emit_field_pair(c: Context, id: i64, early: bool, ordinal: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    if id < 0 { reject(ir, c.function, "missing field writer"); }
    var next = id;
    if ir.nodes[id].kind == N_RETURN {
        out.append(str("S.member(v0, ", ordinal, "n)"));
    } else {
        let a = ir.nodes[id];
        if a.next < 0 || a.ty != 0 { reject(ir, a, "expected two byte field writers"); }
        let b = ir.nodes[a.next];
        if b.ty != 0 { reject(ir, b, "unexpected writer result"); }
        out.append("S.bind(");
        emit_field_call(c, id, true, work, out);
        out.append(str(", +v", c.bindings.len, " => "));
        emit_field_call(c, a.next, true, work, out, c.bindings.len);
        out.push(')');
        next = b.next;
    }
    if early {
        if next < 0 || ir.nodes[next].kind != N_RETURN || ir.nodes[next].symbol != c.function.symbol ||
           ir.nodes[next].first >= 0 || ir.nodes[next].next >= 0 {
            reject(ir, ir.nodes[id], "expected early return after writing");
        }
    } else if next >= 0 { reject(ir, ir.nodes[next], "expected end of field writer"); }
}

fn emit_guarded_pairs(c: Context, start: i64, work: Work&, out: u8[>..]&) -> bool {
    let ir = c.ir;
    var id = start;
    var count = 0;
    while id >= 0 && ir.nodes[id].kind == N_IF {
        if last_kind(ir, ir.nodes[id].right) != N_RETURN { return false; }
        id = ir.nodes[id].next;
        count++;
    }
    if count == 0 || id < 0 || ir.nodes[id].kind != N_CALL || ir.nodes[id].next < 0 ||
       ir.nodes[ir.nodes[id].next].kind != N_CALL || ir.nodes[ir.nodes[id].next].next >= 0 ||
       ir.nodes[id].first < 0 || c.function.left >= 0 { return false; }
    let dest = ir.nodes[ir.nodes[id].first];
    if dest.kind != N_MEMBER || !buffer_type(ir, dest.ty) { return false; }
    if ir.types[ir.nodes[c.function.first].ty].flags != 0 { reject(ir, dest, "expected exclusive receiver"); }
    let base, ordinal = member(c, dest, work, true);
    if base != 0 { reject(ir, dest, "wrong receiver for writer pair"); }
    work.byte_field = dest.symbol;
    out.append("  ");
    open_nested(c, work, out);
    var test = start;
    while test != id {
        let branch = ir.nodes[test];
        if branch.ty != 0 || branch.left < 0 || ir.nodes[branch.left].ty != BOOL ||
           branch.third >= 0 || branch.right < 0 || ir.nodes[branch.right].kind != N_BLOCK {
            reject(ir, branch, "expected a conditional exit");
        }
        out.append("S.choose(");
        expr(c, branch.left, work, out);
        out.append(", ");
        emit_field_pair(c, ir.nodes[branch.right].first, true, ordinal, work, out);
        out.append(", ");
        test = branch.next;
    }
    emit_field_pair(c, id, false, ordinal, work, out);
    for i in 0..count { out.push(')'); }
    close_nested(c, work, out);
    out.push(10);
    return true;
}

// A nested procedure runs only on defined arguments. Its caller passes
// them as terms, so test each one first.
fn open_nested(c: Context, work: Work&, out: u8[>..]&) {
    let same = if work.same_field >= 0 { same_position(c.ir, c.function) } else { -1 };
    if work.ordinal != 0 { for i in c.bindings.len { if i != same { out.append(str("S.seq(v", i, ", ")); } } }
}

fn close_nested(c: Context, work: Work&, out: u8[>..]&) {
    let same = if work.same_field >= 0 { same_position(c.ir, c.function) } else { -1 };
    if work.ordinal != 0 { for i in c.bindings.len { if i != same { out.push(')'); } } }
}

// A function that may append one event and then writes its instruction.
// Returns the event table's field, or -1.
fn event_writer(ir: IR, root: i64) -> i64 {
    if root < 0 || ir.nodes[root].kind != N_FUNCTION || ir.nodes[root].right < 0 || ir.nodes[root].left >= 0 { return -1; }
    let id = ir.nodes[ir.nodes[root].right].first;
    if id < 0 || ir.nodes[id].next < 0 { return -1; }
    let first = ir.nodes[id];
    let send = ir.nodes[first.next];
    if send.kind != N_CALL || send.next >= 0 || send.first < 0 || ir.nodes[send.first].kind != N_MEMBER ||
       !buffer_type(ir, ir.nodes[send.first].ty) { return -1; }
    if first.kind != N_IF { return guarded_field(ir, id); }
    if first.right < 0 || ir.nodes[first.right].kind != N_BLOCK { return -1; }
    return guarded_field(ir, ir.nodes[first.right].first);
}

fn event_call(ir: IR, n: Node) -> i64 {
    if n.kind != N_CALL || n.symbol < 0 || n.first < 0 || ir.nodes[n.first].kind != N_NAME { return -1; }
    return event_writer(ir, ir.symbols[n.symbol].declaration);
}

// Consecutive instructions written through one record. Every call gets
// the record left by the calls before it, with its buffer closed.
fn emit_instructions(c: Context, start: i64, work: Work&, out: u8[>..]&) -> bool {
    let ir = c.ir;
    if start < 0 || ir.nodes[start].next < 0 || c.function.left >= 0 || c.function.first < 0 ||
       !projected(ir, ir.nodes[c.function.first].ty) { return false; }
    var field = -1;
    var code = -1;
    var id = start;
    while id >= 0 {
        let n = ir.nodes[id];
        if n.kind != N_CALL || n.symbol < 0 || n.first < 0 { return false; }
        let events = event_call(ir, n);
        if events < 0 && (ir.nodes[n.first].kind != N_MEMBER || !buffer_type(ir, ir.nodes[n.first].ty)) { return false; }
        if events >= 0 {
            let body = ir.nodes[ir.nodes[ir.symbols[n.symbol].declaration].right];
            let send = ir.nodes[ir.nodes[body.first].next];
            let output = ir.nodes[send.first].symbol;
            if field >= 0 && (field != events || code != output) { reject(ir, n, "different output fields"); }
            field = events;
            code = output;
        }
        id = n.next;
    }
    if field < 0 { return false; }
    let record = ir.types[ir.nodes[c.function.first].ty];
    if record.flags != 0 { reject(ir, c.function, "expected an exclusive record"); }
    let events = field_ordinal(ir, record.element, field);
    let bytes = field_ordinal(ir, record.element, code);
    if events < 0 || bytes < 0 { reject(ir, c.function, "unrelated output fields"); }
    work.sequence = true;
    work.byte_field = code;
    out.append("  ");
    open_nested(c, work, out);
    var depth = 0;
    id = start;
    while id >= 0 {
        let n = ir.nodes[id];
        if n.ty != 0 { reject(ir, n, "expected a direct emission call"); }
        if event_call(ir, n) >= 0 {
            out.append("S.chain(");
            emit_field_call(c, id, false, work, out);
            out.append(str(", +pair", depth, " => S.chain(S.update(S.first(pair", depth, "), v0, ", events,
                           "n), +v0 => S.chain(S.update(S.settle(S.second(pair", depth, ")), v0, ", bytes, "n), +v0 => "));
            depth += 3;
        } else {
            out.append("S.chain(S.update(S.settle(");
            emit_field_call(c, id, true, work, out);
            out.append(str("), v0, ", bytes, "n), +v0 => "));
            depth++;
        }
        id = n.next;
    }
    out.append("v0");
    for i in depth { out.push(')'); }
    close_nested(c, work, out);
    out.append("\n\n");
    return true;
}

// How a call in a procedure uses the record behind its first argument.
let NOT_EMISSION = 0;
let TO_BUFFER = 1;      // One field: the callee returns the longer buffer.
let CHOSEN_BUFFER = 2;  // The record: the callee returns only its buffer.
let ONE_EVENT = 3;      // The callee returns the event table.
let NEW_LOCAL = 4;      // An index and the table of local types.
let EVENT_AND_CODE = 5; // Both tables of one instruction.
let SAVED_LOCAL = 6;    // NEW_LOCAL and EVENT_AND_CODE.
let PROCEDURE = 7;      // The record, after a number if there is one.

fn last_kind(ir: IR, body: i64) -> i64 {
    if body < 0 { return -1; }
    if ir.nodes[body].kind != N_BLOCK { return ir.nodes[body].kind; }
    var id = ir.nodes[body].first;
    var kind = -1;
    while id >= 0 { kind = ir.nodes[id].kind; id = ir.nodes[id].next; }
    return kind;
}

// Whether a path through an arm of an if ends the function.
recursive fn can_return(ir: IR, arm: i64) -> bool {
    if arm < 0 { return false; }
    let n = ir.nodes[arm];
    if n.kind == N_RETURN || n.kind == N_BREAK || n.kind == N_CONTINUE { return true; }
    if n.kind == N_IF { return can_return(ir, n.right) || can_return(ir, n.third); }
    if n.kind != N_BLOCK { return false; }
    var id = n.first;
    while id >= 0 { if can_return(ir, id) { return true; } id = ir.nodes[id].next; }
    return false;
}

// Whether every path through an arm of an if ends the function.
recursive fn always_returns(ir: IR, arm: i64) -> bool {
    if arm < 0 { return false; }
    let n = ir.nodes[arm];
    if n.kind == N_RETURN || n.kind == N_BREAK || n.kind == N_CONTINUE { return true; }
    if n.kind == N_IF { return always_returns(ir, n.right) && always_returns(ir, n.third); }
    if n.kind != N_BLOCK { return false; }
    var id = n.first;
    while id >= 0 && ir.nodes[id].next >= 0 { id = ir.nodes[id].next; }
    return id >= 0 && always_returns(ir, id);
}

// An assignment to a local name, not to the number behind a reference.
fn changes_local(ir: IR, n: Node) -> bool {
    return ir.steps && n.kind == N_ASSIGN && n.left >= 0 && ir.nodes[n.left].kind == N_NAME &&
           ir.nodes[n.left].ty >= 0 && ir.types[ir.nodes[n.left].ty].kind != 7;
}

// Whether a loop changes a local that it doesn't declare itself.
recursive fn loop_sets_local(ir: IR, id: i64, loop_id: i64) -> bool {
    let n = ir.nodes[id];
    if changes_local(ir, n) || sets_field(ir, n) {
        let name = if changes_local(ir, n) { n.left } else { ir.nodes[n.left].left };
        if declared_inside(ir, loop_id, ir.nodes[name].symbol) < 0 { return true; }
    }
    for part in [n.left, n.right, n.third] { if part >= 0 && loop_sets_local(ir, part, loop_id) { return true; } }
    var child = n.first;
    while child >= 0 {
        if loop_sets_local(ir, child, loop_id) { return true; }
        child = ir.nodes[child].next;
    }
    return false;
}

// Whether a path through an arm of an if changes a local. The statements
// after the if then belong to both arms, as they do after a return.
recursive fn sets_local(ir: IR, arm: i64) -> bool {
    if arm < 0 { return false; }
    let n = ir.nodes[arm];
    if changes_local(ir, n) || sets_field(ir, n) { return true; }
    if n.kind == N_IF { return sets_local(ir, n.right) || sets_local(ir, n.third); }
    if n.kind == N_WHILE || n.kind == N_FOR || n.kind == N_LOOP { return ir.steps && loop_sets_local(ir, arm, arm); }
    if n.kind != N_BLOCK { return false; }
    var id = n.first;
    while id >= 0 { if sets_local(ir, id) { return true; } id = ir.nodes[id].next; }
    return false;
}

fn writes_buffer(ir: IR, id: i64) -> bool {
    if id < 0 || ir.nodes[id].kind != N_CALL || ir.nodes[id].first < 0 { return false; }
    let dest = ir.nodes[ir.nodes[id].first];
    return dest.kind == N_MEMBER && buffer_type(ir, dest.ty);
}

// Two instructions or a choice of one, written without an event.
fn buffer_choice(ir: IR, first: i64) -> bool {
    var id = first;
    if ir.nodes[id].kind == N_RETURN {
        if ir.nodes[id].first < 0 { return false; }
        let test = ir.nodes[ir.nodes[id].first];
        if test.kind != N_IF || test.right < 0 || test.third < 0 { return false; }
        let yes = ir.nodes[test.right]; let no = ir.nodes[test.third];
        return yes.kind == N_BLOCK && no.kind == N_BLOCK && writes_buffer(ir, yes.first) && writes_buffer(ir, no.first) &&
               ir.nodes[yes.first].next < 0 && ir.nodes[no.first].next < 0;
    }
    if ir.nodes[id].kind != N_IF { return false; }
    while id >= 0 && ir.nodes[id].kind == N_IF {
        if last_kind(ir, ir.nodes[id].right) != N_RETURN { return false; }
        id = ir.nodes[id].next;
    }
    return writes_buffer(ir, id) && writes_buffer(ir, ir.nodes[id].next) && ir.nodes[ir.nodes[id].next].next < 0;
}

recursive fn emission_kind(ir: IR, id: i64, depth: i64) -> i64 {
    if id < 0 || depth == 0 { return NOT_EMISSION; }
    let call = ir.nodes[id];
    if call.kind != N_CALL || call.symbol < 0 || call.first < 0 { return NOT_EMISSION; }
    let root = ir.symbols[call.symbol].declaration;
    if root < 0 || ir.nodes[root].kind != N_FUNCTION || ir.nodes[root].right < 0 { return NOT_EMISSION; }
    if writes_buffer(ir, id) { return TO_BUFFER; }
    let owner = if ir.steps { first_written_argument(ir, call, ir.nodes[root]) } else { call.first };
    if owner < 0 || ir.nodes[owner].kind != N_NAME || !projected(ir, ir.nodes[owner].ty) { return NOT_EMISSION; }
    if ir.steps { return PROCEDURE; }
    let first = ir.nodes[ir.nodes[root].right].first;
    if first < 0 { return NOT_EMISSION; }
    if event_writer(ir, root) >= 0 { return EVENT_AND_CODE; }
    if guarded_field(ir, id) >= 0 { return ONE_EVENT; }
    let second = ir.nodes[first].next;
    if ir.nodes[first].kind == N_VARIABLE && second >= 0 && ir.nodes[second].next >= 0 {
        let third = ir.nodes[second].next;
        if push_builtin(ir, ir.nodes[second]) && ir.nodes[third].kind == N_RETURN { return NEW_LOCAL; }
        if guarded_field(ir, second) >= 0 && writes_buffer(ir, third) && last_kind(ir, ir.nodes[root].right) == N_RETURN &&
           ir.nodes[ir.nodes[third].next].next < 0 { return SAVED_LOCAL; }
    }
    if buffer_choice(ir, first) { return CHOSEN_BUFFER; }
    return if written_slot(ir, ir.nodes[root]) >= 0 && emits(ir, first, depth - 1, false) { PROCEDURE } else { NOT_EMISSION };
}

// Whether a statement list writes instructions, in a branch or not. With
// `event`, one of them must also be recorded in the event table.
recursive fn emits(ir: IR, start: i64, depth: i64, event: bool) -> bool {
    var id = start;
    while id >= 0 {
        var at = id;
        if ir.nodes[at].kind == N_RETURN && ir.nodes[at].first >= 0 { at = ir.nodes[at].first; }
        if ir.nodes[at].kind == N_VARIABLE && ir.nodes[at].right >= 0 { at = ir.nodes[at].right; }
        let n = ir.nodes[at];
        if n.kind == N_IF {
            if emits_inside(ir, n.left, depth, event) { return true; }
            for side in [n.right, n.third] {
                if side >= 0 {
                    let arm = ir.nodes[side];
                    if emits(ir, if arm.kind == N_BLOCK { arm.first } else { side }, depth, event) { return true; }
                }
            }
        } else if emits_inside(ir, at, depth, event) { return true; }
        id = ir.nodes[id].next;
    }
    return false;
}

recursive fn writes_code(ir: IR, id: i64, depth: i64, event: bool) -> bool {
    let kind = emission_kind(ir, id, depth);
    if !event { return kind != NOT_EMISSION && kind != ONE_EVENT && kind != NEW_LOCAL; }
    if kind == PROCEDURE {
        let callee = ir.nodes[ir.symbols[ir.nodes[id].symbol].declaration];
        return emits(ir, ir.nodes[callee.right].first, depth - 1, true);
    }
    return kind == ONE_EVENT || kind == EVENT_AND_CODE || kind == SAVED_LOCAL;
}

// Whether an expression contains a call that writes instructions, or with
// `event` one that also records an event. Only
// operands that term order settles are searched, so expr rejects others.
recursive fn emits_inside(ir: IR, id: i64, depth: i64, event: bool) -> bool {
    if id < 0 { return false; }
    let n = ir.nodes[id];
    if n.kind == N_UNARY || n.kind == N_CAST { return emits_inside(ir, n.left, depth, event); }
    if n.kind == N_BINARY { return emits_inside(ir, n.left, depth, event) || emits_inside(ir, n.right, depth, event); }
    if n.kind != N_CALL { return false; }
    if writes_code(ir, id, depth, event) { return true; }
    var arg = n.first;
    while arg >= 0 {
        if emits_inside(ir, arg, depth, event) { return true; }
        arg = ir.nodes[arg].next;
    }
    return false;
}

// The operands of a call, a unary or a binary expression, in source order.
fn next_operand(ir: IR, n: Node, part: i64) -> i64 {
    if n.kind == N_CALL { return ir.nodes[part].next; }
    return if n.kind == N_BINARY && part == n.left { n.right } else { -1 };
}

// Run the calls inside an expression that write instructions, in source
// order, and give each result a slot. An operand that is read before such
// a call gets a slot as well. Returns the open parentheses.
recursive fn lift(ir: IR, f: Node, bindings: Binding[>..]&, id: i64, whole: bool, work: Work&, out: u8[>..]&) -> i64 {
    if id < 0 || !emits_inside(ir, id, 32, false) { return 0; }
    let n = ir.nodes[id];
    var close = 0;
    if n.kind == N_BINARY && (n.integer == 52 || n.integer == 53) && emits_inside(ir, n.right, 32, false) {
        // The right side runs only if the left one does not decide.
        close += lift(ir, f, bindings, n.left, true, work, out);
        out.append("S.chain(S.choose(");
        expr(Context { ir, bindings, f, -1 }, n.left, work, out);
        let saved = bindings.len;
        for arm in 2 {
            out.append(", ");
            if (arm == 0) == (n.integer == 52) {
                let inner = lift(ir, f, bindings, n.right, true, work, out);
                out.append("S.apply(~S.pair, ");
                expr(Context { ir, bindings, f, -1 }, n.right, work, out);
                out.append(", ");
                written_records(work, out);
                out.push(')');
                for i in inner { out.push(')'); }
                bindings.resize(saved, Binding { -1, -1 });
            } else {
                out.append(str("S.apply(~S.pair, S.bit(", if n.integer == 52 { "False" } else { "True" }, "{}), "));
                written_records(work, out);
                out.push(')');
            }
        }
        out.append(str("), +v", saved, " => "));
        var slots: i64[>..] = [];
        if work.joined.len < 2 { slots.push(work.edited); } else { slots.append(work.joined); }
        close += take_records(slots, str("S.second(v", saved, ")"), out);
        out.append(str("S.chain(S.first(v", saved, "), +v", saved + 1, " => "));
        bindings.push(Binding { -1, -1 });
        bindings.push(Binding { -1, -1 });
        work.lifted.push(Lifted { id, saved + 1 });
        return close + 2;
    }
    var last = -1;
    var part = if n.kind == N_CALL { n.first } else { n.left };
    while part >= 0 {
        if emits_inside(ir, part, 32, false) { last = part; }
        part = next_operand(ir, n, part);
    }
    part = if n.kind == N_CALL { n.first } else { n.left };
    var before = last >= 0;
    while part >= 0 {
        let p = ir.nodes[part];
        if part == last { before = false; }
        if emits_inside(ir, part, 32, false) { close += lift(ir, f, bindings, part, true, work, out); }
        var ready = p.kind == N_INTEGER || p.kind == N_BOOL || p.kind == N_NAME || (p.kind == N_MEMBER && buffer_type(ir, p.ty) && p.coerced < 0);
        for done in work.lifted { if done.node == part { ready = true; } }
        if before && !ready {
            if p.ty < BOOL || p.ty > U64 { reject(ir, p, "expected a number before an effect"); }
            out.append("S.chain(");
            expr(Context { ir, bindings, f, -1 }, part, work, out);
            out.append(str(", +v", bindings.len, " => "));
            work.lifted.push(Lifted { part, bindings.len });
            bindings.push(Binding { -1, -1 });
            close++;
        }
        part = next_operand(ir, n, part);
    }
    if whole && writes_code(ir, id, 32, false) {
        let at = bindings.len;
        let kind = emission_kind(ir, id, 32);
        close += emit_step(Context { ir, bindings, f, -1 }, id, kind, true, work, out);
        out.append(str(if kind == SAVED_LOCAL { "S.chain(S.first(S.first(v" } else { "S.chain(S.first(v" }, at,
                       if kind == SAVED_LOCAL { ")), +v" } else { "), +v" }, at + 1, " => "));
        bindings.push(Binding { -1, -1 });
        bindings.push(Binding { -1, -1 });
        work.lifted.push(Lifted { id, at + 1 });
        close++;
    }
    return close;
}

fn pop_builtin(ir: IR, n: Node) -> bool {
    if n.kind != N_CALL || n.symbol < 0 { return false; }
    let s = ir.symbols[n.symbol];
    return s.flags == (S_FUNCTION | S_BUILTIN) && s.declaration < 0 && s.name >= 0 && ir.tokens[s.name].pop_name;
}

fn append_builtin(ir: IR, n: Node) -> bool {
    if n.kind != N_CALL || n.symbol < 0 || n.first < 0 { return false; }
    let s = ir.symbols[n.symbol];
    return s.flags == (S_FUNCTION | S_BUILTIN) && s.declaration < 0 && s.name >= 0 && ir.tokens[s.name].append_name;
}

fn length_builtin(ir: IR, n: Node) -> bool {
    if n.kind != N_CALL || n.symbol < 0 || n.first < 0 { return false; }
    let s = ir.symbols[n.symbol];
    return s.flags == (S_FUNCTION | S_BUILTIN) && s.declaration < 0 && s.name >= 0 && ir.tokens[s.name].len_name;
}

// The position of the parameter with this name.
fn named_parameter(ir: IR, f: Node, symbol: i64) -> i64 {
    var id = f.first;
    var slot = 0;
    while id >= 0 {
        if ir.nodes[id].symbol == symbol { return slot; }
        id = ir.nodes[id].next;
        slot++;
    }
    return -1;
}

// The scalars that a function read one statement at a time may take or return.
fn step_value(ty: i64) -> bool { return ty == BOOL || ty == I32 || ty == I64; }

// The scalars that a local or a called body can take there.
fn step_input(ty: i64) -> bool { return step_value(ty) || ty == I8 || ty == U8 || ty == U32 || ty == U64; }

// A body of instructions with branches, saved numbers and edits of the
// same record. Every step gets the record left by the step before it.
fn emit_procedure(c: Context, start: i64, work: Work&, out: u8[>..]&) -> bool {
    let ir = c.ir;
    if start < 0 || c.function.first < 0 || (c.function.flags & 16) != 0 ||
       (!ir.steps && !projected(ir, ir.nodes[c.function.first].ty)) { return false; }
    let slot = if work.joined.len > 1 { work.joined[0] } else { written_slot(ir, c.function) };
    if slot < 0 || (!ir.steps && !emits(ir, start, 32, work.ordinal == 0)) { return false; }
    var param = c.function.first;
    while param >= 0 {
        let ty = ir.nodes[param].ty;
        if ty != I64 && ty != BOOL && !(ir.steps && step_input(ty)) && !(ty >= 0 && byte_slice(ir.types[ty])) &&
           !(ir.steps && value_record(ir, ty)) && !projected(ir, ty) { return false; }
        param = ir.nodes[param].next;
    }
    work.edited = slot;
    if c.function.left >= 0 && ((ir.nodes[c.function.left].ty != I64 && !(ir.steps && step_value(ir.nodes[c.function.left].ty))) ||
                                ir.nodes[c.function.left].next >= 0) { return false; }
    work.sequence = true;
    work.procedure = true;
    work.absent = if work.same_field >= 0 { same_position(ir, c.function) } else { -1 };
    var bindings: Binding[>..] = [];
    bindings.append(c.bindings);
    out.append("  ");
    open_nested(c, work, out);
    // Keep an entry record for a scan after a sizing loop. Its
    // budget can be read before the resize.
    var cursor = if ir.steps && work.ordinal == 0 { start } else { -1 };
    while cursor >= 0 {
        if doubling_table(ir, ir.nodes[cursor]) >= 0 {
            work.first_version = bindings.len;
            out.append(str("S.bind(v", work.edited, ", +v", bindings.len, " => "));
            bindings.push(Binding { -1, -1 });
            break;
        }
        cursor = ir.nodes[cursor].next;
    }
    emit_steps(ir, c.function, bindings, start, -1, true, outside_loops(), work, out);
    if work.first_version >= 0 { out.push(')'); work.first_version = -1; }
    close_nested(c, work, out);
    out.append("\n\n");
    return true;
}

// Whether every assignment inside changes a local.
recursive fn assigns_names(ir: IR, id: i64) -> bool {
    if id < 0 { return true; }
    let n = ir.nodes[id];
    if n.kind == N_ASSIGN && (n.left < 0 || ir.nodes[n.left].kind != N_NAME) { return false; }
    for part in [n.left, n.right, n.third] { if !assigns_names(ir, part) { return false; } }
    var child = n.first;
    while child >= 0 {
        if !assigns_names(ir, child) { return false; }
        child = ir.nodes[child].next;
    }
    return true;
}

// Whether any call inside adds or removes rows, or writes to a record.
recursive fn has_effects(ir: IR, id: i64) -> bool {
    if id < 0 { return false; }
    let n = ir.nodes[id];
    if n.kind == N_CALL && (writes_code(ir, id, 32, false) || push_builtin(ir, n) || pop_builtin(ir, n) || clear_builtin(ir, n) ||
                            append_builtin(ir, n) || resize_builtin(ir, n)) { return true; }
    for part in [n.left, n.right, n.third] { if has_effects(ir, part) { return true; } }
    var child = n.first;
    while child >= 0 {
        if has_effects(ir, child) { return true; }
        child = ir.nodes[child].next;
    }
    return false;
}

// The slots of all written records, one bit for each.
fn written_bits(work: const Work&) -> i64 {
    if work.joined.len < 2 { return 1 << work.edited; }
    var bits = 0;
    for slot in work.joined { bits |= 1 << slot; }
    return bits;
}

// Whether a statement with a loop is read as one value.
fn only_computes(ir: IR, id: i64) -> bool {
    let kind = ir.nodes[id].kind;
    if kind != N_IF && kind != N_FOR && kind != N_WHILE && kind != N_LOOP && kind != N_ASSIGN { return false; }
    if has_effects(ir, id) { return kind == N_FOR || kind == N_WHILE || kind == N_LOOP; }
    return contains_kind(ir, id, N_WHILE, N_WHILE) || contains_kind(ir, id, N_FOR, N_FOR);
}

// Run such a statement as one value: the locals that it changes, and the
// changed fields of the record. If it can return, the value is a flag with
// either the answer or those parts. Returns the open parentheses.
recursive fn compute_locals(ir: IR, f: Node, bindings: Binding[>..]&, id: i64, final: bool, place: LoopPlace, work: Work&, out: u8[>..]&) -> i64 {
    let count = bindings.len;
    let returns = contains_kind(ir, id, N_RETURN, N_RETURN);
    if count > 60 { reject(ir, ir.nodes[id], "too many locals"); }
    if returns && !final { reject(ir, ir.nodes[id], "return inside a nested branch"); }
    work.memory = true;
    work.arithmetic = true;
    // A round that calls a writer or adds rows leaves the records as a whole.
    let full = has_effects(ir, id);
    let writes = full || !assigns_names(ir, id);
    let outer = work.written;
    work.written = -1;
    if full { work.written = if work.joined.len > 1 { work.joined[0] } else { work.edited }; }
    else if writes {
        if returns && f.left >= 0 { reject(ir, ir.nodes[id], "a loop that changes the record and returns a value"); }
        if work.joined.len > 1 { reject(ir, ir.nodes[id], "a loop that changes one of several written records"); }
        work.written = work.edited;
    }
    var targets = loop_targets(ir, id, bindings, work.written);
    if full { targets |= written_bits(work); }
    var changed = Changed { targets, count, work.written };
    changed.fields.start = work.changes.len;
    if writes && !full { changed.known = changed_fields(ir, id, bindings, work.written, changed.fields.start, work.changes); }
    changed.fields.end = work.changes.len;
    let start = out.len;
    if returns { out.append("S.apply(~S.pair, S.bit(False{}), "); }
    changed_state(changed, work, out);
    if returns { out.push(')'); }
    let done = save_text(start, work, out);
    let none = Text { .. };
    // Match on the size once, so the scan doesn't repeat the sizing loop.
    out.append(if doubling_table(ir, ir.nodes[id]) >= 0 { "S.chain(" } else { "S.bind(" });
    // The statement itself takes the place of an enclosing loop, so that a
    // loop inside it gives its value.
    emit_loop_statements(ir, f, bindings, id, LoopPlace { done, none, none, true, id, returns, id, full }, work, out);
    work.written = outer;
    out.append(str(", +v", count, " => "));
    var close = 1;
    if returns {
        out.append(str("S.choose(S.first(v", count, "), "));
        // Inside another loop the answer goes on to that one.
        if place.loop_id >= 0 { out.append("S.apply(~S.pair, S.bit(True{}), "); }
        if writes { out.append(str("S.second(v", count, ")")); }
        else {
            if f.left >= 0 { out.append(str("S.apply(~S.pair, S.second(v", count, "), ")); }
            written_records(work, out);
            if f.left >= 0 { out.push(')'); }
        }
        if place.loop_id >= 0 { out.push(')'); }
        out.append(", ");
        close += 1;
    }
    close += bind_state(changed, work, count, returns, out);
    bindings.push(Binding { -1, -1 });
    return close;
}

// The record that a procedure leaves, or a pair of all that it writes.
fn written_records(work: const Work&, out: u8[>..]&) {
    if work.joined.len < 2 { out.append(str("v", work.edited)); return; }
    for slot, i in work.joined {
        if i + 1 < work.joined.len { out.append("S.apply(~S.pair, "); }
        out.append(str("v", slot));
        if i + 1 < work.joined.len { out.append(", "); }
    }
    for i in work.joined.len - 1 { out.push(')'); }
}

// Give these slots the records that a call or a branch left, nested in pairs.
// Returns the open parentheses.
fn take_records(slots: const i64[:], whole: const u8[:], out: u8[>..]&) -> i64 {
    for slot, i in slots {
        let last = i + 1 == slots.len;
        out.append("S.chain(");
        if !last { out.append("S.first("); }
        for j in i { out.append("S.second("); }
        out.append(whole);
        for j in i { out.push(')'); }
        if !last { out.push(')'); }
        out.append(str(", +v", slot, " => "));
    }
    return slots.len;
}

// The slots of the records that a call changes, in the order of its parameters.
fn lent_records(c: Context, id: i64, work: const Work&, out: i64[>..]&) {
    let ir = c.ir;
    let n = ir.nodes[id];
    var places: i64[>..] = [];
    written_slots(ir, ir.nodes[ir.symbols[n.symbol].declaration], places);
    for place in places {
        var arg = n.first;
        for i in place { if arg >= 0 { arg = ir.nodes[arg].next; } }
        if arg < 0 { reject(ir, n, "wrong writer arity"); }
        let slot = record_local(c, ir.nodes[arg]);
        var known = false;
        for one in work.joined { if one == slot { known = true; } }
        for one in out { if one == slot { known = false; } }
        if !known { reject(ir, n, "expected a written record"); }
        out.push(slot);
    }
}

// With several written records, each statement names the one that it changes.
fn choose_record(ir: IR, bindings: const Binding[:], id: i64, work: Work&) {
    if work.joined.len < 2 { return; }
    let base = stored_base(ir, id);
    let slot = if base >= 0 && ir.nodes[base].kind == N_NAME { latest(bindings, ir.nodes[base].symbol) } else { -1 };
    for known in work.joined { if known == slot { work.edited = slot; return; } }
    reject(ir, ir.nodes[id], "expected a written record");
}

// Emit the statements from start, then the list named by rest and those
// linked to it. A final list ends the function with its result. Any other
// list ends with the record. Inside a loop a final list ends its round instead.
recursive fn emit_steps(ir: IR, f: Node, bindings: Binding[>..]&, start: i64, rest: i64, final: bool, place: LoopPlace,
                        work: Work&, out: u8[>..]&) {
    let saved = bindings.len;
    var waiting = rest;
    var id = start;
    var close = 0;
    var ended = false;
    var leaving = false;
    let looped = place.loop_id >= 0;
    while !ended {
        while id < 0 && waiting >= 0 { id = work.later[waiting].id; waiting = work.later[waiting].link; }
        if id < 0 { break; }
        if ends_claim(ir, id, CLAIM_DEPTH) {
            out.append("S.Fault{}");
            ended = true;
            break;
        }
        var at = id;
        var returned = false;
        let more = ir.nodes[id].next >= 0 || waiting >= 0;
        if looped && (ir.nodes[id].kind == N_BREAK || ir.nodes[id].kind == N_CONTINUE) {
            if !final || more || ir.nodes[id].symbol != place.loop_id { reject(ir, ir.nodes[id], "expected a jump to the current loop"); }
            put_text(if ir.nodes[id].kind == N_BREAK { place.leave } else { place.again }, work, out);
            ended = true;
            break;
        }
        if ir.nodes[id].kind == N_RETURN {
            let ret = ir.nodes[id];
            if !final || more || ret.symbol != f.symbol || ret.ty != 0 || ret.coerced >= 0 {
                reject(ir, ret, "expected a final return");
            }
            returned = true;
            leaving = true;
            if ret.first < 0 {
                if f.left >= 0 { reject(ir, ret, "missing returned number"); }
                break;
            }
            at = ret.first;
            if ir.nodes[at].next >= 0 { reject(ir, ret, "expected one returned number"); }
        }
        let n = ir.nodes[at];
        work.lifted.clear();
        let copy = if ir.steps && !looped && !returned { copied_table(ir, n) } else { -1 };
        if copy >= 0 {
            snapshot(Context { ir, bindings, f, work.edited }, n, ir.nodes[copy], work, out);
            bindings.push(Binding { n.symbol, n.ty });
            close++;
            id = ir.nodes[n.next].next;
            continue;
        }
        if ir.steps && (!returned || f.left < 0) && only_computes(ir, at) {
            // The last statement of a function without results can stand in its return.
            close += compute_locals(ir, f, bindings, at, final, place, work, out);
            id = ir.nodes[id].next;
            continue;
        }
        // Effects inside the operands come first. A call that is a step of
        // its own keeps its place, and only its arguments are searched.
        if n.kind == N_IF { close += lift(ir, f, bindings, n.left, true, work, out); }
        else if n.kind == N_ASSIGN {
            // Goose loads the old value of `+=` before the right side runs.
            // A call can't change a local, so there the order is all the same.
            if n.integer != 36 && !changes_local(ir, n) && emits_inside(ir, n.right, 32, false) {
                reject(ir, n, "effect in a compound assignment");
            }
            close += lift(ir, f, bindings, n.right, true, work, out);
        }
        else if push_builtin(ir, n) && n.first >= 0 { close += lift(ir, f, bindings, ir.nodes[n.first].next, true, work, out); }
        else if resize_builtin(ir, n) && n.first >= 0 { close += lift(ir, f, bindings, ir.nodes[n.first].next, true, work, out); }
        else if n.kind == N_VARIABLE { close += lift(ir, f, bindings, n.right, false, work, out); }
        else { close += lift(ir, f, bindings, at, false, work, out); }
        let ctx = Context { ir, bindings, f, -1 };
        if n.kind == N_IF {
            if n.ty != 0 || n.left < 0 || ir.nodes[n.left].ty != BOOL { reject(ir, n, "expected a Boolean guard"); }
            let yes = always_returns(ir, n.right);
            let no = always_returns(ir, n.third);
            let leaves = can_return(ir, n.right) || can_return(ir, n.third) || returned ||
                         sets_local(ir, n.right) || sets_local(ir, n.third);
            if leaves && (!final || (returned && more) || (yes && no && more)) { reject(ir, n, "return inside a nested branch"); }
            if leaves && returned && looped { reject(ir, n, "return of a branch that returns"); }
            if !leaves { out.append("S.chain("); close++; }
            out.append("S.choose(");
            expr(ctx, n.left, work, out);
            let arms = out.len;
            for side, i in [n.right, n.third] {
                out.append(", ");
                var first = side;
                if side >= 0 && ir.nodes[side].kind == N_BLOCK { first = ir.nodes[side].first; }
                var after = -1;
                if leaves && !(if i == 0 { yes } else { no }) && more {
                    after = waiting;
                    if ir.nodes[id].next >= 0 {
                        after = work.later.len;
                        work.later.push(Later { ir.nodes[id].next, waiting });
                    }
                }
                emit_steps(ir, f, bindings, first, after, leaves, if leaves { place } else { outside_loops() }, work, out);
            }
            out.push(')');
            // Each branch that changes a local doubles what follows it.
            if more && out.len - arms > 65536 && (sets_local(ir, n.right) || sets_local(ir, n.third)) {
                reject(ir, n, "too many paths behind a branch");
            }
            if leaves { ended = true; break; }
            if work.joined.len < 2 { out.append(str(", +v", work.edited, " => ")); }
            else {
                // Both arms leave all records, so take them apart again.
                let whole = bindings.len;
                out.append(str(", +v", whole, " => "));
                bindings.push(Binding { -1, -1 });
                for slot, i in work.joined {
                    let last = i + 1 == work.joined.len;
                    out.append("S.bind(");
                    if !last { out.append("S.first("); }
                    for j in i { out.append("S.second("); }
                    out.append(str("v", whole));
                    for j in i { out.push(')'); }
                    if !last { out.push(')'); }
                    out.append(str(", +v", slot, " => "));
                    close++;
                }
            }
        } else if sets_field(ir, n) {
            let cell = latest(bindings, ir.nodes[ir.nodes[n.left].left].symbol);
            if cell < 0 { reject(ir, n, "expected a local record"); }
            out.append("S.chain(");
            draft_change(ir, f, cell, bindings, at, work, out);
            out.append(str(", +v", cell, " => "));
            close++;
        } else if changes_local(ir, n) {
            out.append("S.chain(");
            let name = local_assignment(ctx, n, -1, work, out);
            out.append(str(", +v", latest(bindings, name.symbol), " => "));
            close++;
        } else if n.kind == N_ASSIGN {
            let named = named_row(ir, n);
            if ir.steps && (column_assignment(ir, n) || row_store(ir, n) || named >= 0) {
                // The address of the row is taken before the right side runs.
                if n.right >= 0 && emits_inside(ir, n.right, 32, false) { reject(ir, n, "effect in an assignment to a row"); }
                choose_record(ir, bindings, if named >= 0 { named } else { n.left }, work);
                out.append("S.chain(");
                if embedded_element(ir, n) { edit_cell(ctx, n, work, out, work.edited); }
                else if row_store(ir, n) { edit_row(ctx, n, work, out, work.edited); }
                else { edit_column(ctx, n, work, out, work.edited); }
                out.append(str(", +v", work.edited, " => "));
                close++;
                id = ir.nodes[id].next;
                continue;
            }
            if embedded_element(ir, n) || column_assignment(ir, n) { reject(ir, n, "expected a scalar field update"); }
            choose_record(ir, bindings, n.left, work);
            out.append("S.chain(");
            edit_action(Context { ir, bindings, f, work.edited }, at, work, out);
            out.append(str(", +v", work.edited, " => "));
            close++;
        } else if ir.steps && append_builtin(ir, n) {
            let first = ir.nodes[n.first];
            if n.ty != 0 || n.coerced >= 0 || first.kind != N_MEMBER || !buffer_type(ir, first.ty) || first.next < 0 ||
               ir.nodes[first.next].next >= 0 { reject(ir, n, "expected an append to a byte field"); }
            choose_record(ir, bindings, n.first, work);
            let slot, key = member(ctx, first, work, true);
            if slot != work.edited { reject(ir, n, "append outside the written record"); }
            let text = ir.nodes[first.next];
            let from = if text.kind == N_NAME { named_parameter(ir, f, text.symbol) } else { -1 };
            if from < 0 || text.coerced >= 0 || !byte_slice(ir.types[text.ty]) || parameter(ir, f, from).ty != text.ty {
                reject(ir, text, "expected a byte slice parameter");
            }
            if work.byte_field >= 0 && work.byte_field != first.symbol { reject(ir, n, "different output field"); }
            work.byte_field = first.symbol;
            out.append(str("S.chain(S.update(S.settle(S.apply(~S.splice, S.member(v", work.edited, ", ", key, "n), v", from,
                           ")), v", work.edited, ", ", key, "n), +v", work.edited, " => "));
            close++;
        } else if ir.steps && clear_builtin(ir, n) {
            let array = ir.nodes[n.first];
            if n.ty != 0 || n.coerced >= 0 || array.kind != N_MEMBER || array.next >= 0 || ir.types[array.ty].flags != 0 {
                reject(ir, n, "expected an exclusive growing array");
            }
            choose_record(ir, bindings, n.first, work);
            let slot, key = member(ctx, array, work, true);
            if slot != work.edited { reject(ir, n, "expected a table of the record"); }
            if row_type(ir, array.ty) == U8 { work.cleared_bytes.push(array.symbol); }
            out.append(str("S.chain(S.update(S.clear(S.member(v", work.edited, ", ", key, "n)), v", work.edited, ", ", key, "n), +v",
                           work.edited, " => "));
            close++;
        } else if ir.steps && resize_builtin(ir, n) {
            out.append("S.chain(");
            fit_table(ctx, n, work, out);
            out.append(str(", +v", work.edited, " => "));
            close++;
        } else if push_builtin(ir, n) || pop_builtin(ir, n) {
            let pushes = push_builtin(ir, n);
            if n.first < 0 || ir.types[ir.nodes[n.first].ty].flags != 0 ||
               (row_type(ir, ir.nodes[n.first].ty) != I64 && !(pushes && ir.steps)) {
                reject(ir, n, "expected a growing list of numbers");
            }
            choose_record(ir, bindings, n.first, work);
            let slot, key = member(ctx, ir.nodes[n.first], work, true);
            if slot != work.edited { reject(ir, n, "expected a list of the record"); }
            out.append(if pushes { "S.chain(S.update(S.apply(~S.push_row, " } else { "S.chain(S.update(S.drop_row(" });
            out.append(str("S.member(v", work.edited, ", ", key, "n)"));
            if pushes {
                let element = push_element(ir, n);
                if element != I64 && !ir.steps { reject(ir, n, "expected a push of a number"); }
                work.row_push = true;
                out.append(", ");
                push_item(ctx, ir.nodes[n.first].next, element, work, out);
            } else if ir.nodes[n.first].next >= 0 || n.ty != I64 || n.coerced >= 0 {
                reject(ir, n, "expected a pop of one number");
            }
            out.append(str("), v", work.edited, ", ", key, "n), +v", work.edited, " => "));
            close++;
        } else {
            var call = at;
            if keeps_record(ir, n) {
                close += keep_record(ir, f, bindings, n, work, out);
                id = ir.nodes[id].next;
                continue;
            }
            if ir.steps && n.kind == N_VARIABLE && n.right >= 0 && (row_value(ir, ir.nodes[n.right]) >= 0 || copies_row(ir, n)) {
                if (n.flags & (F_VAR | F_MULTI)) != 0 || n.ty != ir.nodes[n.right].ty { reject(ir, n, "expected a const row borrow"); }
                out.append("S.chain(");
                expr(ctx, n.right, work, out);
                out.append(str(", +v", bindings.len, " => "));
                bindings.push(Binding { n.symbol, n.ty });
                close++;
                id = ir.nodes[id].next;
                continue;
            }
            if n.kind == N_VARIABLE {
                if n.right < 0 || (n.ty != I64 && !(ir.steps && (step_input(n.ty) || n.ty == I16 || n.ty == U16))) ||
                   (n.flags & F_MULTI) != 0 || ((n.flags & F_VAR) != 0 && !ir.steps) || (ir.nodes[n.right].ty != n.ty && !widens_name(ir, n)) {
                    reject(ir, n, "expected an immutable i64 name");
                }
                call = n.right;
            }
            let kind = emission_kind(ir, call, 32);
            let number = n.kind == N_VARIABLE || (returned && f.left >= 0);
            // Goose widens an i32 answer without a node of its own.
            let widens = ir.steps && kind == NOT_EMISSION && n.kind == N_NAME && n.ty == I32 && returned && f.left >= 0 && ir.nodes[f.left].ty == I64;
            if returned && f.left >= 0 && !widens && n.ty != ir.nodes[f.left].ty { reject(ir, n, "expected a returned number"); }
            if kind != NOT_EMISSION && n.kind == N_VARIABLE && ir.nodes[call].ty != n.ty { reject(ir, n, "a converted answer of a writer"); }
            if kind == NOT_EMISSION {
                if !number { reject(ir, n, "expected a direct emission call"); }
                if n.kind == N_VARIABLE {
                    out.append("S.chain(");
                    if ir.nodes[call].ty != n.ty { widened(ctx, call, work, out); } else { expr(ctx, call, work, out); }
                    out.append(str(", +v", bindings.len, " => "));
                    bindings.push(Binding { n.symbol, n.ty });
                    close++;
                } else {
                    if looped { out.append("S.apply(~S.pair, S.bit(True{}), "); }
                    out.append(if widens { "S.apply(~S.pair, S.widen32(" } else { "S.apply(~S.pair, " });
                    expr(ctx, at, work, out);
                    if widens { out.push(')'); }
                    out.append(", ");
                    written_records(work, out);
                    out.push(')');
                    if looped { out.push(')'); }
                    ended = true;
                    break;
                }
            } else {
                let whole = bindings.len;
                close += emit_step(ctx, call, kind, number, work, out);
                if number {
                    // The outcome of the call keeps the number that it returned.
                    bindings.push(Binding { -1, -1 });
                    let value = str(if kind == SAVED_LOCAL { "S.first(S.first(v" } else { "S.first(v" }, whole,
                                    if kind == SAVED_LOCAL { "))" } else { ")" });
                    if n.kind == N_VARIABLE {
                        out.append(str("S.chain(", value, ", +v", bindings.len, " => "));
                        bindings.push(Binding { n.symbol, n.ty });
                        close++;
                    } else {
                        if looped { out.append("S.apply(~S.pair, S.bit(True{}), "); }
                        out.append(str("S.apply(~S.pair, ", value, ", "));
                        written_records(work, out);
                        out.push(')');
                        if looped { out.push(')'); }
                        ended = true;
                        break;
                    }
                } else if kind == PROCEDURE && written_slot(ir, ir.nodes[ir.symbols[ir.nodes[call].symbol].declaration]) < 0 {
                    // The records that the call left stay in a slot of their own.
                    bindings.push(Binding { -1, -1 });
                }
            }
        }
        if returned { break; }
        id = ir.nodes[id].next;
    }
    if !ended {
        if looped && final && !leaving { put_text(place.end, work, out); }
        else {
            if final && f.left >= 0 { reject(ir, f, "missing final return"); }
            if looped && leaving { out.append("S.apply(~S.pair, S.bit(True{}), "); }
            written_records(work, out);
            if looped && leaving { out.push(')'); }
        }
    }
    for i in close { out.push(')'); }
    bindings.resize(saved, Binding { -1, -1 });
}

// An i64 name that starts from a narrower number.
fn widens_name(ir: IR, n: Node) -> bool {
    let from = ir.nodes[n.right].ty;
    return ir.steps && n.ty == I64 && (from == I32 || from == U8 || from == U16);
}

// One call, then the fields that it changed. Returns the open parentheses.
fn emit_step(c: Context, id: i64, kind: i64, number: bool, work: Work&, out: u8[>..]&) -> i64 {
    let ir = c.ir;
    let n = ir.nodes[id];
    let callee = ir.nodes[ir.symbols[n.symbol].declaration];
    var lent: i64[>..] = [];
    if work.joined.len > 1 {
        if kind == TO_BUFFER { choose_record(ir, c.bindings, n.first, work); }
        else if kind != PROCEDURE { reject(ir, n, "expected a procedure beside several written records"); }
        else { lent_records(c, id, work, lent); work.edited = lent[0]; }
    }
    let record = ir.types[parameter(ir, c.function, work.edited).ty].element;
    let owner = str("v", work.edited);
    if number && callee.left < 0 { reject(ir, n, "expected a call with a number"); }
    let first = ir.nodes[callee.right].first;
    out.append("S.chain(");
    if kind == TO_BUFFER || kind == CHOSEN_BUFFER || kind == ONE_EVENT {
        out.append(if kind == ONE_EVENT { "S.update(" } else { "S.update(S.settle(" });
        emit_field_call(c, id, kind == TO_BUFFER, work, out);
        var field = -1;
        if kind == ONE_EVENT { field = guarded_field(ir, id); }
        else if kind == TO_BUFFER { field = ir.nodes[n.first].symbol; }
        else { field = chosen_field(ir, first); }
        let key = field_ordinal(ir, record, field);
        if key < 0 { reject(ir, n, "unrelated output field"); }
        out.append(if kind == ONE_EVENT { ", " } else { "), " });
        out.append(str(owner, ", ", key, "n), +", owner, " => "));
        return 1;
    }
    emit_field_call(c, id, false, work, out);
    if kind == PROCEDURE && callee.left < 0 && lent.len < 2 {
        out.append(str(", +", owner, " => "));
        return 1;
    }
    let at = c.bindings.len;
    out.append(str(", +v", at, " => "));
    if kind == PROCEDURE && lent.len > 1 {
        return 1 + take_records(lent, str(if callee.left < 0 { "v" } else { "S.second(v" }, at, if callee.left < 0 { "" } else { ")" }), out);
    }
    if kind == PROCEDURE {
        out.append(str("S.chain(S.second(v", at, "), +", owner, " => "));
        return 2;
    }
    var count = 1;
    var pair = str("v", at);
    var action = first;
    if kind == NEW_LOCAL || kind == SAVED_LOCAL {
        let locals = append_field(ir, id);
        if locals < 0 { reject(ir, n, "unrelated table of locals"); }
        out.append(str("S.chain(S.update(S.second(", if kind == SAVED_LOCAL { str("S.first(", pair, ")") } else { str(pair) }, "), ", owner, ", ",
                       locals, "n), +", owner, " => "));
        count++;
        if kind == NEW_LOCAL { return count; }
        pair = str("S.second(v", at, ")");
        action = ir.nodes[first].next;
    }
    var event = action;
    if ir.nodes[event].kind == N_IF { event = ir.nodes[ir.nodes[event].right].first; }
    let events = field_ordinal(ir, record, guarded_field(ir, event));
    let output = ir.nodes[ir.nodes[ir.nodes[action].next].first].symbol;
    let bytes = field_ordinal(ir, record, output);
    if work.byte_field >= 0 && work.byte_field != output { reject(ir, n, "different output field"); }
    work.byte_field = output;
    if events < 0 || bytes < 0 { reject(ir, n, "unrelated output fields"); }
    out.append(str("S.chain(S.update(S.first(", pair, "), ", owner, ", ", events, "n), +", owner,
                   " => S.chain(S.update(S.settle(S.second(", pair, ")), ", owner, ", ", bytes, "n), +", owner, " => "));
    return count + 2;
}

// The byte field that a choice of instructions returns.
fn chosen_field(ir: IR, first: i64) -> i64 {
    var id = first;
    if ir.nodes[id].kind == N_RETURN { id = ir.nodes[ir.nodes[ir.nodes[id].first].right].first; }
    while ir.nodes[id].kind == N_IF { id = ir.nodes[id].next; }
    return ir.nodes[ir.nodes[id].first].symbol;
}

fn field_ordinal(ir: IR, record: i64, wanted: i64) -> i64 {
    var id = ir.types[record].first;
    var ordinal = 0;
    while id >= 0 {
        if id == wanted { return ordinal; }
        id = ir.nodes[id].next;
        ordinal++;
    }
    return -1;
}

fn emit_record_writer(c: Context, id: i64, work: Work&, out: u8[>..]&) -> bool {
    let ir = c.ir;
    let first = ir.nodes[id];
    if emit_field_choice(c, first, work, out) || emit_guarded_pairs(c, id, work, out) { return true; }
    if work.ordinal == 0 && emit_field_writer(c, id, work, out) { return true; }
    let saved = first.kind == N_VARIABLE;
    let action = if saved { first.next } else { id };
    if action < 0 || ir.nodes[action].next < 0 { return false; }
    let record = ir.nodes[action];
    let conditional = record.kind == N_IF;
    if conditional && (record.right < 0 || ir.nodes[record.right].kind != N_BLOCK) { return false; }
    let call = if conditional { ir.nodes[record.right].first } else { action };
    let target = guarded_field(ir, call);
    if target < 0 { return false; }
    let writer_call = ir.nodes[record.next];
    if writer_call.kind != N_CALL || writer_call.symbol < 0 || writer_call.first < 0 { return false; }
    let dest = ir.nodes[writer_call.first];
    if dest.kind != N_MEMBER || !buffer_type(ir, dest.ty) { return false; }
    if !saved && writer_call.next >= 0 { return false; }
    if ir.types[ir.nodes[c.function.first].ty].flags != 0 || record.ty != 0 || writer_call.ty != 0 ||
       (conditional && (record.third >= 0 || record.left < 0 || ir.nodes[record.left].ty != BOOL ||
                        ir.nodes[call].next >= 0)) { reject(ir, record, "invalid guarded writer"); }
    var bindings: Binding[>..] = [];
    bindings.append(c.bindings);
    let slot = bindings.len;
    if saved {
        if first.right < 0 || first.ty != I64 || (first.flags & (F_VAR | F_MULTI)) != 0 ||
           append_field(ir, first.right) < 0 || writer_call.next < 0 {
            reject(ir, first, "expected a saved append index");
        }
        let ret = ir.nodes[writer_call.next];
        if ret.kind != N_RETURN || ret.first < 0 || ret.next >= 0 || ir.nodes[ret.first].next >= 0 ||
           !counter(ir.nodes[ret.first], first.symbol) { reject(ir, ret, "expected the saved local"); }
        if work.sequence && !work.procedure { reject(ir, first, "allocation in a sequence of instructions"); }
        out.append("  ");
        open_nested(c, work, out);
        out.append("S.bind(");
        emit_field_call(c, first.right, false, work, out);
        out.append(str(", +allocation => S.bind(S.first(allocation), +v", slot, " => S.apply(~S.pair, allocation, "));
        bindings.push(Binding { first.symbol, I64 });
    } else {
        if writer_call.next >= 0 || c.function.left >= 0 { reject(ir, writer_call, "expected a final byte writer"); }
        out.append("  ");
        // A caller's record is not known to be defined here.
        if work.sequence { for i in c.bindings.len { out.append(str("S.seq(v", i, ", ")); } }
    }
    let ctx = Context { ir, bindings, c.function, -1 };
    out.append("S.apply(~S.pair, ");
    if conditional { out.append("S.choose("); expr(ctx, record.left, work, out); out.append(", "); }
    emit_field_call(ctx, call, false, work, out);
    if conditional {
        var field = ir.types[ir.types[ir.nodes[c.function.first].ty].element].first;
        var ordinal = 0;
        while field >= 0 && field != target { field = ir.nodes[field].next; ordinal++; }
        if field < 0 { reject(ir, record, "unrelated event table"); }
        out.append(str(", S.member(v0, ", ordinal, "n))"));
    }
    out.append(", ");
    emit_field_call(ctx, record.next, true, work, out);
    if work.sequence && !saved { for i in c.bindings.len { out.push(')'); } }
    out.append(if saved { "))))" } else { ")" });
    if saved { close_nested(c, work, out); }
    out.append("\n\n");
    return true;
}

// Every write of a void function goes through one byte field of its
// record. Find the first call in source order and look at its target.
fn field_sequence(ir: IR, start: i64) -> bool {
    var id = start;
    while id >= 0 {
        let n = ir.nodes[id];
        if n.kind == N_IF && n.right >= 0 {
            let inner = ir.nodes[n.right].first;
            if n.third < 0 && inner >= 0 && ir.nodes[inner].kind == N_RETURN { id = n.next; }
            else { id = inner; }
        } else if n.kind == N_RETURN {
            id = n.first;
        } else {
            if n.kind != N_CALL || n.symbol < 0 || n.first < 0 || (ir.symbols[n.symbol].flags & S_BUILTIN) != 0 {
                return false;
            }
            let target = ir.nodes[n.first];
            return target.kind == N_MEMBER && buffer_type(ir, target.ty);
        }
    }
    return false;
}

// Only inline byte writers. A call using another proof needs the
// procedure rule to reserve space for that call.
recursive fn only_bytes(ir: IR, start: i64) -> bool { return writes_bytes(ir, start, false); }

// The same before a last statement that returns a number.
recursive fn writes_bytes(ir: IR, start: i64, number: bool) -> bool {
    var id = start;
    while id >= 0 {
        let n = ir.nodes[id];
        if number && n.next < 0 { return true; }
        if n.kind == N_RETURN {
            if !only_bytes(ir, n.first) { return false; }
        } else if n.kind == N_IF {
            for side in [n.right, n.third] {
                if side >= 0 && !only_bytes(ir, ir.nodes[side].first) { return false; }
            }
        } else if n.kind != N_CALL || !field_sequence(ir, id) ||
                  known_reading(ir, ir.symbols[n.symbol].declaration) >= 0 { return false; }
        id = n.next;
    }
    return true;
}

fn field_return(ir: IR, first: i64) -> bool {
    var id = first;
    while id >= 0 && ir.nodes[id].next >= 0 { id = ir.nodes[id].next; }
    return id >= 0 && ir.nodes[id].kind == N_RETURN && ir.nodes[id].first < 0;
}

// The record keeps the bytes it had on entry, and only the threaded
// field has the later ones. An operand can read any other field.
recursive fn unchanged_read(ir: IR, id: i64, receiver: i64, output: i64) -> bool {
    if id < 0 { return true; }
    let n = ir.nodes[id];
    if n.kind == N_MEMBER && n.left >= 0 && ir.nodes[n.left].kind == N_UNARY && ir.nodes[n.left].left >= 0 {
        let name = ir.nodes[ir.nodes[n.left].left];
        if name.kind == N_NAME && name.symbol == receiver { return n.symbol != output; }
    }
    if n.kind == N_NAME && n.symbol == receiver { return false; }
    if !unchanged_read(ir, n.left, receiver, output) || !unchanged_read(ir, n.right, receiver, output) ||
       !unchanged_read(ir, n.third, receiver, output) { return false; }
    var item = n.first;
    while item >= 0 {
        if !unchanged_read(ir, item, receiver, output) { return false; }
        item = ir.nodes[item].next;
    }
    return true;
}

fn field_operand(c: Context, id: i64, work: Work&) {
    // Behind a query, the written record is not the first parameter.
    let receiver = if work.counter == 0 { c.ir.nodes[c.function.first].symbol } else { c.bindings[work.counter].symbol };
    if !unchanged_read(c.ir, id, receiver, work.byte_field) {
        reject(c.ir, c.ir.nodes[id], "read of the output field between appends");
    }
}

// Thread the field through calls and conditions in source order. Only
// an arm in tail position can return.
recursive fn field_actions(c: Context, id: i64, cell: i64, tail: bool, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    if id < 0 { out.append(str("v", cell)); return; }
    let n = ir.nodes[id];
    if n.kind == N_RETURN && work.counted >= 0 {
        // Return the saved number with the final record.
        if !tail || n.next >= 0 || n.symbol != c.function.symbol || n.first < 0 ||
           ir.nodes[n.first].kind != N_NAME || ir.nodes[n.first].symbol != c.bindings[work.counted].symbol ||
           ir.nodes[n.first].next >= 0 || ir.nodes[n.first].coerced >= 0 {
            reject(ir, n, "expected a return of the saved number");
        }
        out.append(str("S.apply(~S.pair, v", work.counted, ", "));
        if work.counter != 0 { out.append("S.apply(~S.pair, v0, "); }
        out.append(str("S.update(v", cell, ", v", work.counter, ", ", work.field_ordinal, "n))"));
        if work.counter != 0 { out.push(')'); }
        return;
    }
    if n.ty != 0 || n.coerced >= 0 { reject(ir, n, "unexpected field writer result"); }
    let next = cell + 1;
    if n.kind == N_RETURN {
        if !tail || n.next >= 0 || n.symbol != c.function.symbol ||
           (n.first >= 0 && (ir.nodes[n.first].kind != N_IF || ir.nodes[n.first].next >= 0)) {
            reject(ir, n, "expected a final return of the same writer");
        }
        field_actions(c, n.first, cell, true, work, out);
        return;
    }
    if n.kind == N_CALL {
        if n.next >= 0 { out.append("S.chain("); }
        emit_field_call(c, id, true, work, out, cell);
        if n.next >= 0 {
            out.append(str(", +v", next, " => "));
            field_actions(c, n.next, next, tail, work, out);
            out.push(')');
        }
        return;
    }
    if n.kind != N_IF || n.left < 0 || ir.nodes[n.left].ty != BOOL || n.right < 0 ||
       ir.nodes[n.right].kind != N_BLOCK || (n.third >= 0 && ir.nodes[n.third].kind != N_BLOCK) {
        reject(ir, n, "expected a field writer call");
    }
    field_operand(c, n.left, work);
    let yes = ir.nodes[n.right].first;
    if n.third < 0 && field_return(ir, yes) {
        if !tail { reject(ir, n, "return below an enclosing condition"); }
        out.append("S.choose(");
        expr(c, n.left, work, out);
        out.append(", ");
        field_actions(c, yes, cell, true, work, out);
        out.append(", ");
        field_actions(c, n.next, cell, true, work, out);
        out.push(')');
        return;
    }
    let last = tail && n.next < 0;
    if n.next >= 0 { out.append("S.bind("); }
    out.append("S.choose(");
    expr(c, n.left, work, out);
    out.append(", ");
    field_actions(c, yes, cell, last, work, out);
    out.append(", ");
    field_actions(c, if n.third >= 0 { ir.nodes[n.third].first } else { -1 }, cell, last, work, out);
    out.push(')');
    if n.next >= 0 {
        out.append(str(", +v", next, " => "));
        field_actions(c, n.next, next, tail, work, out);
        out.push(')');
    }
}

const COUNTER_DEPTH = 4;

fn local_name(ir: IR, id: i64, symbol: i64) -> bool {
    return id >= 0 && ir.nodes[id].kind == N_NAME && ir.nodes[id].symbol == symbol;
}

fn callee_of(ir: IR, call: Node) -> i64 {
    return if call.kind == N_CALL && call.symbol >= 0 && (ir.symbols[call.symbol].flags & S_BUILTIN) == 0 {
        ir.symbols[call.symbol].declaration
    } else { -1 };
}

// A call can pass the whole record on to another field writer.
fn passes_record(ir: IR, id: i64, receiver: i64) -> bool {
    if id < 0 || receiver < 0 { return false; }
    let root = callee_of(ir, ir.nodes[id]);
    return root >= 0 && local_name(ir, ir.nodes[id].first, receiver) && ir.nodes[root].left < 0 &&
           ir.nodes[root].right >= 0 && ir.nodes[ir.nodes[root].right].kind == N_BLOCK &&
           field_sequence(ir, ir.nodes[ir.nodes[root].right].first);
}

// A cached query on the first record selects one of two counting writers
// of the second.
fn counter_choice(ir: IR, f: Node) -> bool {
    if f.first < 0 || f.right < 0 || ir.nodes[f.right].kind != N_BLOCK { return false; }
    let first = ir.nodes[f.first];
    if first.next < 0 || ir.nodes[f.right].first < 0 { return false; }
    let second = ir.nodes[first.next];
    let choice = ir.nodes[ir.nodes[f.right].first];
    if !projected(ir, first.ty) || !projected(ir, second.ty) || ir.types[first.ty].flags != 0 || ir.types[second.ty].flags != 0 ||
       choice.kind != N_IF || choice.third >= 0 || choice.left < 0 || choice.right < 0 || choice.next < 0 ||
       f.left < 0 || ir.nodes[f.left].ty != I64 || ir.nodes[f.left].next >= 0 { return false; }
    let leave = ir.nodes[choice.next];
    if leave.kind != N_RETURN || leave.next >= 0 || leave.first < 0 { return false; }
    let other = callee_of(ir, ir.nodes[leave.first]);
    return callee_of(ir, ir.nodes[choice.left]) >= 0 && local_name(ir, ir.nodes[choice.left].first, first.symbol) &&
           other >= 0 && local_name(ir, ir.nodes[leave.first].first, second.symbol) &&
           counter_start(ir, ir.nodes[other], COUNTER_DEPTH) >= 0 &&
           counter_from(ir, ir.nodes[choice.right].first, second.symbol, COUNTER_DEPTH) >= 0;
}

// A function can first save an i64 field and count it up by one. It
// then returns the saved number after its last write.
fn counts_field(ir: IR, saved: Node) -> bool {
    if saved.kind != N_VARIABLE || saved.right < 0 || saved.next < 0 { return false; }
    let step = ir.nodes[saved.next];
    let field = ir.nodes[saved.right];
    return step.kind == N_ASSIGN && step.integer == 34 && step.right < 0 && step.left >= 0 && step.next >= 0 &&
           field.kind == N_MEMBER && ir.nodes[step.left].kind == N_MEMBER && ir.nodes[step.left].symbol == field.symbol &&
           ir.nodes[step.next].kind == N_CALL && field_sequence(ir, step.next) && writes_bytes(ir, step.next, true);
}

// The number can also come from another such function on the same
// record. Saved values and early returns can stand before it.
recursive fn counter_start(ir: IR, f: Node, depth: i64) -> i64 {
    if depth == 0 || f.first < 0 || !projected(ir, ir.nodes[f.first].ty) || ir.types[ir.nodes[f.first].ty].flags != 0 ||
       f.left < 0 || ir.nodes[f.left].ty != I64 || ir.nodes[f.left].next >= 0 ||
       f.right < 0 || ir.nodes[f.right].kind != N_BLOCK { return -1; }
    return counter_from(ir, ir.nodes[f.right].first, -1, depth);
}

recursive fn counter_from(ir: IR, start: i64, receiver: i64, depth: i64) -> i64 {
    var id = start;
    while id >= 0 {
        let n = ir.nodes[id];
        if counts_field(ir, n) { return id; }
        if n.kind == N_VARIABLE && n.right >= 0 {
            let call = ir.nodes[n.right];
            if call.kind == N_CALL && call.symbol >= 0 && (ir.symbols[call.symbol].flags & S_BUILTIN) == 0 &&
               ir.symbols[call.symbol].declaration >= 0 && n.next >= 0 && ir.nodes[n.next].kind == N_CALL &&
               counter_start(ir, ir.nodes[ir.symbols[call.symbol].declaration], depth - 1) >= 0 {
                return if field_sequence(ir, n.next) && writes_bytes(ir, n.next, true) || passes_record(ir, n.next, receiver) { id } else { -1 };
            }
        } else if n.kind != N_IF || n.third >= 0 || n.right < 0 || ir.nodes[n.right].first < 0 ||
                  ir.nodes[ir.nodes[n.right].first].kind != N_RETURN { return -1; }
        id = n.next;
    }
    return -1;
}

fn saved_number(c: Context, id: i64) {
    let n = c.ir.nodes[id];
    if n.kind != N_VARIABLE || n.right < 0 || n.ty != I64 || c.ir.nodes[n.right].ty != I64 || n.symbol < 0 ||
       n.coerced >= 0 || c.ir.nodes[n.right].coerced >= 0 || (n.flags & (F_VAR | F_MULTI)) != 0 {
        reject(c.ir, n, "expected an immutable saved number");
    }
}

fn emit_field_counter(c: Context, start: i64, saved: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    var bindings: Binding[>..] = []; bindings.append(c.bindings);
    var closing = 0;
    var id = start;
    while id != saved {
        let n = ir.nodes[id];
        let at = Context { ir, bindings, c.function, -1 };
        if n.kind == N_VARIABLE {
            saved_number(at, id);
            out.append("S.bind(");
            expr(at, n.right, work, out);
            out.append(str(", +v", bindings.len, " => "));
            bindings.push(Binding { n.symbol, n.ty });
        } else {
            let leave = ir.nodes[ir.nodes[n.right].first];
            if ir.nodes[n.left].ty != BOOL || leave.next >= 0 || leave.symbol != c.function.symbol || leave.first < 0 ||
               ir.nodes[leave.first].next >= 0 || ir.nodes[leave.first].ty != I64 {
                reject(ir, n, "expected an early return of a number");
            }
            out.append("S.choose(");
            expr(at, n.left, work, out);
            out.append(", S.apply(~S.pair, ");
            expr(at, leave.first, work, out);
            out.append(if work.counter == 0 { ", v0), " } else { ", S.apply(~S.pair, v0, v1)), " });
        }
        closing++;
        id = n.next;
    }
    let number = ir.nodes[saved];
    saved_number(c, saved);
    let slot = bindings.len;
    var first = number.next;
    if ir.nodes[number.right].kind == N_CALL {
        // The callee returns its number together with the updated record.
        let call = ir.nodes[number.right];
        let target = ir.nodes[ir.symbols[call.symbol].declaration];
        if call.first < 0 || ir.nodes[call.first].next >= 0 || ir.nodes[call.first].kind != N_NAME ||
           ir.nodes[call.first].symbol != bindings[work.counter].symbol || ir.nodes[target.first].next >= 0 ||
           ir.nodes[target.first].ty != ir.nodes[call.first].ty {
            reject(ir, call, "expected a counting writer of the same record");
        }
        out.append("S.bind(");
        expr(Context { ir, bindings, c.function, -1 }, number.right, work, out);
        bindings.push(Binding { number.symbol, number.ty });
        out.append(str(", +v", slot, " => S.bind(S.second(v", slot, "), +v", work.counter, " => S.bind(S.first(v", slot, "), +v", slot, " => "));
        closing = closing + 3;
    } else {
        out.append("S.bind(");
        expr(Context { ir, bindings, c.function, -1 }, number.right, work, out);
        out.append(str(", +v", slot, " => S.bind("));
        bindings.push(Binding { number.symbol, number.ty });
        edit_action(Context { ir, bindings, c.function, work.counter }, number.next, work, out);
        out.append(str(", +v", work.counter, " => "));
        first = ir.nodes[number.next].next;
        closing = closing + 2;
    }
    let cell = slot + 1;
    // A call that passes the record on does not name the output field.
    let receiver = if work.counter == 0 { -1 } else { bindings[work.counter].symbol };
    var named = first;
    while passes_record(ir, named, receiver) { named = ir.nodes[named].next; }
    if named < 0 || ir.nodes[named].kind != N_CALL { reject(ir, ir.nodes[first], "expected a write to the output field"); }
    let base, ordinal = member(c, ir.nodes[ir.nodes[named].first], work, true);
    if base != work.counter { reject(ir, ir.nodes[named], "wrong receiver for a field writer"); }
    // A test between the writes can come before the first direct one.
    work.byte_field = ir.nodes[ir.nodes[named].first].symbol;
    work.counted = slot;
    work.field_ordinal = ordinal;
    out.append(str("S.bind(S.member(v", work.counter, ", ", ordinal, "n), +v", cell, " => "));
    field_actions(Context { ir, bindings, c.function, -1 }, first, cell, true, work, out);
    for i in closing + 1 { out.push(')'); }
}

// Run the query once, then count in the selected arm. Neither arm gets
// the first record, so both hand it on as the query left it.
fn emit_queried_counter(c: Context, start: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let choice = ir.nodes[start];
    let query = ir.nodes[choice.left];
    let leave = ir.nodes[choice.next];
    let source = ir.nodes[leave.first];
    if choice.ty != 0 || choice.coerced >= 0 || query.ty != BOOL || query.coerced >= 0 || leave.symbol != c.function.symbol ||
       source.ty != I64 || source.coerced >= 0 || source.next >= 0 || !updating_query(ir, c.function, choice.left) {
        reject(ir, choice, "expected a cached query before two counting writers");
    }
    work.memory = true;
    work.field_writer = true;
    work.counter = 1;
    var bindings: Binding[>..] = []; bindings.append(c.bindings);
    let answer = bindings.len;
    out.append("  S.bind(");
    emit_query(Context { ir, bindings, c.function, 0 }, choice.left, work, out);
    bindings.push(Binding { -1, -1 });
    out.append(str(", +v", answer, " => S.bind(S.second(v", answer, "), +v0 => S.choose(S.first(v", answer, "),\n    "));
    let begin = ir.nodes[choice.right].first;
    emit_field_counter(Context { ir, bindings, c.function, -1 }, begin,
                       counter_from(ir, begin, bindings[1].symbol, COUNTER_DEPTH), work, out);
    out.append(",\n    S.bind(");
    expr(Context { ir, bindings, c.function, -1 }, leave.first, work, out);
    out.append(str(", +v", answer, " => S.apply(~S.pair, S.first(v", answer, "), S.apply(~S.pair, v0, S.second(v", answer, ")))))))\n\n"));
}

fn emit_field_writer(c: Context, start: i64, work: Work&, out: u8[>..]&) -> bool {
    let ir = c.ir;
    let saved = counter_start(ir, c.function, COUNTER_DEPTH);
    if saved >= 0 {
        work.field_writer = true;
        out.append("  ");
        emit_field_counter(c, start, saved, work, out);
        out.append("\n\n");
        return true;
    }
    if c.function.left >= 0 || ir.types[ir.nodes[c.function.first].ty].flags != 0 ||
       !field_sequence(ir, start) || !only_bytes(ir, start) { return false; }
    work.field_writer = true;
    // Find the field before the first condition reads the record.
    var id = start;
    while ir.nodes[id].kind != N_CALL {
        let n = ir.nodes[id];
        let inner = if n.kind == N_IF { ir.nodes[n.right].first } else { n.first };
        id = if n.kind == N_IF && n.third < 0 && ir.nodes[inner].kind == N_RETURN { n.next } else { inner };
    }
    let cell = c.bindings.len;
    let base, ordinal = member(c, ir.nodes[ir.nodes[id].first], work, true);
    if base != 0 { reject(ir, ir.nodes[id], "wrong receiver for a field writer"); }
    work.byte_field = ir.nodes[ir.nodes[id].first].symbol;
    out.append(str("  S.chain(S.member(v0, ", ordinal, "n), +v", cell, " => "));
    field_actions(c, start, cell, true, work, out);
    out.append(")\n\n");
    return true;
}

fn emit_field_call(c: Context, id: i64, bytes: bool, work: Work&, out: u8[>..]&, prior: i64 = -1) {
    let ir = c.ir;
    let n = ir.nodes[id];
    if n.kind != N_CALL || n.left < 0 || n.symbol < 0 || n.first < 0 || n.coerced >= 0 ||
       ir.nodes[n.left].kind != N_NAME || ir.nodes[n.left].symbol != n.symbol ||
       ir.symbols[n.symbol].declaration < 0 || (n.flags & F_DISPATCH) != 0 {
        reject(ir, n, "expected a direct record or byte writer call");
    }
    let root = ir.symbols[n.symbol].declaration;
    let f = ir.nodes[root];
    // Outside a procedure the record is the first parameter.
    let owner = str("v", work.edited);
    let place = if bytes || written_slot(ir, f) < 0 { 0 } else { written_slot(ir, f) };
    if f.first < 0 || (bytes && ir.nodes[f.first].ty != ir.nodes[n.first].ty) ||
       (n.ty == 0) != (f.left < 0) { reject(ir, n, "wrong call signature"); }
    var places: i64[>..] = [];
    var lent: i64[>..] = [];
    if work.joined.len > 1 && !bytes {
        written_slots(ir, f, places);
        lent_records(c, id, work, lent);
    }
    var seen = false;
    for callee in work.pending { if callee == root { seen = true; } }
    if !seen { work.pending.push(root); }
    out.append(str("fn", root, "("));
    if bytes && prior >= 0 && work.counter != 0 && passes_record(ir, id, c.bindings[work.counter].symbol) {
        // The callee gets the record with every byte written so far.
        out.append(str("S.update(v", prior, ", v", work.counter, ", ", work.field_ordinal, "n)"));
        work.passes.push(root);
    } else if bytes {
        let base, ordinal = member(c, ir.nodes[n.first], work, true);
        let writes = if work.counter != 0 { work.counter } else { work.edited };
        if base != writes || !buffer_type(ir, ir.nodes[n.first].ty) { reject(ir, n, "expected byte field"); }
        let symbol = ir.nodes[n.first].symbol;
        if work.byte_field >= 0 && work.byte_field != symbol { reject(ir, n, "different output field"); }
        work.byte_field = symbol;
        if prior >= 0 { out.append(str("v", prior)); }
        else { out.append(str("S.member(", owner, ", ", ordinal, "n)")); }
    }
    var arg = if bytes { ir.nodes[n.first].next } else { n.first };
    var param = if bytes { ir.nodes[f.first].next } else { f.first };
    var position = if bytes { 1 } else { 0 };
    let same = if ir.steps && !bytes && work.procedure { given_field(ir, n) } else { -1 };
    if same != (if bytes { -1 } else { same_position(ir, f) }) { reject(ir, n, "different table parameters in two calls"); }
    while arg >= 0 && param >= 0 {
        let given = ir.nodes[arg]; let formal = ir.nodes[param];
        if position == same {
            let slot, key = member(c, given, work, true);
            if slot != work.edited || given.ty != formal.ty { reject(ir, n, "different table owner"); }
            work.given.push(Same { root, same, given.symbol });
            arg = given.next;
            param = formal.next;
            position++;
            continue;
        }
        if position > 0 { out.append(", "); }
        if projected(ir, formal.ty) {
            // Only the written record of the callee is the one written here.
            let slot = record_local(c, given);
            if given.ty != formal.ty && (ir.types[formal.ty].flags != 4 || ir.types[formal.ty].element != ir.types[given.ty].element) {
                reject(ir, n, "wrong call signature");
            }
            if lent.len > 0 {
                // A record that the callee writes can't be lent to it twice.
                var changes = false;
                for i in places { if i == position { changes = true; } }
                var written = false;
                for i in lent { if i == slot { written = true; } }
                if written != changes { reject(ir, n, "different table owner"); }
            } else if (slot == work.edited) != (position == place) { reject(ir, n, "different table owner"); }
            out.append(str("v", slot));
        } else {
            let ty = given.ty;
            // An i32 or a shorter unsigned number can stand for the i64 with the same value.
            // A procedure may print a signed i32 column through an i64
            // writer, or pass an explicitly converted u64 to its writer.
            let field = bytes && ir.steps && work.procedure;
            let widens = (!bytes || field && ty == I32) && widens_argument(ty) && formal.ty == I64 && given.coerced < 0;
            let scalar = ir.steps && !bytes && step_input(ty) || field && ty == U64;
            if ty != formal.ty && !widens || (ty != I64 && ty != BOOL && !scalar && !widens && !((bytes || work.procedure) && ty >= 0 && byte_slice(ir.types[ty]))) {
                reject(ir, n, "expected i64 writer operand");
            }
            if bytes && prior >= 0 { field_operand(c, arg, work); }
            let compact = given.kind == N_INTEGER && wrapped_input(ir, f, formal);
            if widens { emit_promoted(c, arg, I64, work, out); }
            else { expr(c, arg, work, out, false, false, -1, compact); }
        }
        arg = given.next;
        param = formal.next;
        position++;
    }
    if arg >= 0 || param >= 0 { reject(ir, n, "wrong writer arity"); }
    flag_args(work.shared, true, false, out);
    out.push(')');
}

// A checked conversion of an i64 local, as in out.push(symbol as i32).
fn narrowed_name(ir: IR, n: Node) -> bool {
    return n.kind == N_CAST && (n.flags & F_WRAPPING_CAST) == 0 && n.ty == I32 && n.left >= 0 &&
           ir.nodes[n.left].kind == N_NAME && ir.nodes[n.left].ty == I64;
}

// The checker expands omitted fields and orders the explicit initializers
// by declaration. Accept only pure scalar inputs so ordering is immaterial.
// A flag column holds one byte with the value zero or one.
fn flag_cell(c: Context, id: i64, work: Work&, out: u8[>..]&) {
    let value = c.ir.nodes[id];
    if value.ty != BOOL || value.coerced >= 0 || (value.kind != N_NAME && value.kind != N_BOOL && value.kind != N_MEMBER) {
        reject(c.ir, value, "expected a flag from a local, a literal or a column");
    }
    if value.kind == N_BOOL { out.append(str("S.word(", value.integer, "n)")); return; }
    out.append("S.choose(");
    expr(c, id, work, out);
    out.append(", S.word(1n), S.word(0n))");
}

// The value of one column of a new row.
fn initial_cell(c: Context, part: Node, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let value = ir.nodes[part.right];
    if (part.ty == I32 || part.ty == I64) && value.kind == N_UNARY && value.integer == 22 && value.ty == I64 &&
       value.left >= 0 && value.coerced < 0 && ir.nodes[value.left].kind == N_INTEGER &&
       ir.nodes[value.left].integer == 1 && ir.nodes[value.left].ty == I64 &&
       ir.nodes[value.left].coerced < 0 {
        // This number stands in the module of new rows, also for a row that replaces another one.
        if part.ty == I32 { work.row_push = true; }
        out.append(if part.ty == I32 { "R.minus_one32()" } else { "S.boundary(False{}, 64n)" });
    } else if part.ty == BOOL {
        flag_cell(c, part.right, work, out);
    } else if part.ty == U8 && value.ty == U8 && value.kind == N_CAST &&
              (value.flags & F_WRAPPING_CAST) == 0 && value.left >= 0 &&
              ir.nodes[value.left].kind == N_NAME && ir.nodes[value.left].ty == I64 {
        out.append("S.apply(~S.narrow, S.word(8n), S.checked_signed(S.Exact{}, 8n, ");
        expr(c, value.left, work, out);
        out.append("))");
    } else if ir.steps && part.ty == I8 && value.ty == I8 && value.coerced < 0 {
        byte_bits(c, part.right, work, out);
    } else if ir.steps && value.kind == N_MEMBER && value.ty == part.ty && value.coerced < 0 &&
              (part.ty == I32 || part.ty == U8 || part.ty == U32) {
        // A cell of another row, unchanged.
        expr(c, part.right, work, out);
    } else if (part.ty == I64 || part.ty == I32 || part.ty == U8) && value.ty == part.ty &&
              ((value.kind == N_INTEGER && value.integer == 0) ||
               ((value.kind == N_NAME || value.kind == N_MEMBER ||
                 (value.kind == N_CALL && (work.origin >= 0 || ir.steps && length_builtin(ir, value)))) && part.ty == I64) ||
                (value.kind == N_NAME && part.ty == I32) ||
               (value.kind == N_CAST && part.ty == I32 &&
                (value.flags & F_WRAPPING_CAST) == 0 && value.left >= 0 &&
                (ir.nodes[value.left].kind == N_NAME || ir.nodes[value.left].kind == N_CALL) &&
                ir.nodes[value.left].ty == I64)) {
        expr(c, part.right, work, out);
    } else { reject(ir, value, "unsupported table initializer"); }
}

// Keep the members of a nested record in their own local value.
// They occupy adjacent scalar columns at the end of the destination row.
struct GivenCell { field: i64, ordinal: i64, inner: i64 = -1 }

fn given_columns(ir: IR, item: Node, cells: GivenCell[>..]&) {
    var at = ir.types[item.ty].first;
    while at >= 0 {
        let field = ir.nodes[at];
        if value_record(ir, field.ty) {
            if field.next >= 0 || !ir.steps || !number_record(ir, field.ty, false) || item.symbol < 0 ||
               !keeps_record(ir, ir.nodes[ir.symbols[item.symbol].declaration]) {
                reject(ir, item, "expected a final record field of a local");
            }
            let ordinal = cells.len;
            var inner = ir.types[field.ty].first;
            while inner >= 0 {
                cells.push(GivenCell { field: inner, ordinal: ordinal, inner: cells.len - ordinal });
                inner = ir.nodes[inner].next;
            }
        } else { cells.push(GivenCell { field: at, ordinal: cells.len }); }
        at = field.next;
    }
}

fn given_cell(c: Context, slot: i64, cell: GivenCell, work: Work&, out: u8[>..]&) {
    let ty = c.ir.nodes[cell.field].ty;
    if ty != BOOL && ty != U8 && ty != U16 && ty != I32 && ty != I64 && ty != U32 && ty != U64 {
        reject(c.ir, c.ir.nodes[cell.field], "unsupported record field");
    }
    work.fields.push(cell.field);
    if ty == BOOL { out.append("S.choose("); }
    if cell.inner >= 0 { out.append("S.chain("); }
    out.append(str("S.member(v", slot, ", ", cell.ordinal, "n)"));
    if cell.inner >= 0 { out.append(str(", +part => S.member(part, ", cell.inner, "n))")); }
    if ty == BOOL { out.append(", S.word(1n), S.word(0n))"); }
}

fn push_item(c: Context, item_id: i64, element: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let item = ir.nodes[item_id];
    if item.ty != element || item.coerced >= 0 || item.next >= 0 {
        reject(ir, item, "expected one unconverted table element");
    }
    if (element == I64 && (item.kind == N_NAME || work.procedure)) || (element == I32 && (narrowed_name(ir, item) || ir.steps && item.kind == N_NAME)) {
        out.append("R.cons(");
        expr(c, item_id, work, out);
        out.append(", R.empty())");
        return;
    }
    if ir.steps && item.kind == N_NAME && value_record(ir, element) {
        let slot = record_local(c, item);
        var cells: GivenCell[>..] = [];
        given_columns(ir, item, cells);
        for i in cells.len {
            out.append("R.cons(");
            given_cell(c, slot, cells[i], work, out);
            out.append(", ");
        }
        out.append("R.empty()");
        for i in cells.len { out.push(')'); }
        return;
    }
    if item.kind == N_NAME && ir.types[element].kind == 8 {
        let param = ir.nodes[c.function.first].next;
        if param < 0 || ir.nodes[param].next >= 0 || ir.nodes[param].ty != element ||
           ir.nodes[param].symbol != item.symbol || ir.nodes[param].right >= 0 || work.ordinal != 0 {
            reject(ir, item, "expected the by-value row parameter");
        }
        work.row_argument = param;
        out.append("v1");
        return;
    }
    if item.kind != N_PRODUCT || item.left < 0 || ir.nodes[item.left].ty != element ||
       ir.types[element].kind != 8 || item.first < 0 {
        reject(ir, item, "expected a record initializer");
    }
    var field = ir.types[element].first;
    var at = item.first;
    var count = 0;
    while at >= 0 {
        let part = ir.nodes[at];
        if field < 0 || part.kind != N_BINDING || part.symbol != field || part.right < 0 ||
           part.coerced >= 0 || ir.nodes[field].kind != N_FIELD || ir.nodes[field].ty != part.ty {
            reject(ir, part, "expected one initializer per table column");
        }
        out.append("R.cons(");
        initial_cell(c, part, work, out);
        out.append(", ");
        count++;
        field = ir.nodes[field].next;
        at = part.next;
    }
    if field >= 0 { reject(ir, item, "incomplete table initializer"); }
    out.append("R.empty()");
    for i in count { out.push(')'); }
}

// Check a push whose returned reference is discarded. The caller still
// has to establish which record owns the receiver.
fn push_element(ir: IR, call: Node) -> i64 {
    if call.left < 0 || ir.nodes[call.left].kind != N_NAME ||
       ir.nodes[call.left].symbol != call.symbol || call.first < 0 || call.ty < 0 ||
       call.coerced >= 0 || (call.flags & F_DISPATCH) != 0 { reject(ir, call, "expected a single push"); }
    let receiver = ir.nodes[call.first];
    let element = row_type(ir, receiver.ty);
    let result = ir.types[call.ty];
    if element < 0 || receiver.next < 0 || receiver.coerced >= 0 || ir.types[receiver.ty].flags != 0 ||
       result.kind != 7 || result.element != element || result.flags != 0 {
        reject(ir, receiver, "expected a mutable dynamic table");
    }
    return element;
}

// A terminal conditional push discards the reference returned by push.
// The observable result is the receiver table on both paths.
fn emit_guarded_push(c: Context, id: i64, work: Work&, out: u8[>..]&) -> bool {
    let ir = c.ir;
    let ret = ir.nodes[id];
    if ret.kind != N_RETURN || ret.next >= 0 || ret.first < 0 || ret.symbol != c.function.symbol { return false; }
    let branch = ir.nodes[ret.first];
    if branch.kind != N_IF || branch.next >= 0 || branch.left < 0 || branch.right < 0 ||
       branch.ty != 0 || branch.third >= 0 || ir.nodes[branch.left].ty != BOOL { return false; }
    let arm = ir.nodes[branch.right];
    if arm.kind != N_BLOCK || arm.first < 0 { return false; }
    let call = ir.nodes[arm.first];
    if !push_builtin(ir, call) { return false; }
    if call.next >= 0 { reject(ir, call, "expected a single push"); }
    let element = push_element(ir, call);
    let receiver = ir.nodes[call.first];
    let slot, ordinal = member(c, receiver, work, true);
    if slot != 0 || ir.types[ir.nodes[c.function.first].ty].flags != 0 {
        reject(ir, receiver, "expected an exclusive leading record");
    }
    work.row_push = true;
    // Arguments are evaluated before we inspect the guard. In particular
    // a saved index may still carry a failed checked addition.
    out.append("  ");
    for i in c.bindings.len { out.append(str("S.seq(v", i, ", ")); }
    out.append("S.choose(");
    expr(c, branch.left, work, out);
    out.append(str(", S.apply(~S.push_row, S.member(v0, ", ordinal, "n), "));
    push_item(c, receiver.next, element, work, out);
    out.append(str("), S.member(v0, ", ordinal, "n))"));
    for i in c.bindings.len { out.push(')'); }
    out.append("\n\n");
    return true;
}

fn saved_append(c: Context, id: i64, work: Work&) -> i64, i64, i64 {
    let ir = c.ir;
    let f = c.function;
    let call = ir.nodes[id];
    let saved = ir.nodes[ir.nodes[f.right].first];
    if c.cell >= 0 || f.first < 0 || !projected(ir, ir.nodes[f.first].ty) ||
       ir.types[ir.nodes[f.first].ty].flags != 0 || call.left < 0 || ir.nodes[call.left].kind != N_NAME ||
       ir.nodes[call.left].symbol != call.symbol ||
       saved.kind != N_VARIABLE || saved.next != id || saved.ty != I64 || saved.right < 0 ||
       (saved.flags & (F_VAR | F_MULTI)) != 0 || call.first < 0 || call.next < 0 || call.ty < 0 ||
       (call.flags & F_DISPATCH) != 0 || call.coerced >= 0 {
        reject(ir, call, "expected an append after saving the index");
    }
    let receiver = ir.nodes[call.first];
    let element = row_type(ir, receiver.ty);
    let result = ir.types[call.ty];
    if element < 0 || receiver.next < 0 || receiver.coerced >= 0 ||
       ir.types[receiver.ty].flags != 0 || result.kind != 7 || result.element != element || result.flags != 0 {
        reject(ir, receiver, "expected a mutable dynamic table");
    }
    let slot, ordinal = member(c, receiver, work, true);
    let init = ir.nodes[saved.right];
    let length = if init.kind == N_BINARY && init.integer == 21 && init.left >= 0 &&
                    ir.nodes[init.left].kind == N_MEMBER && init.right >= 0 { ir.nodes[init.right] } else { init };
    if length.kind != N_CALL || length.first < 0 || length.symbol < 0 ||
       ir.symbols[length.symbol].flags != (S_FUNCTION | S_BUILTIN) ||
       ir.symbols[length.symbol].name < 0 || !ir.tokens[ir.symbols[length.symbol].name].len_name {
        reject(ir, saved, "expected a saved table length");
    }
    let owner, field = table_member(c, ir.nodes[length.first], work);
    if slot != 0 || owner != slot || field != ordinal {
        reject(ir, receiver, "push must update the table whose length was saved");
    }
    work.row_push = true;
    return slot, ordinal, element;
}

// Check the branches and writes before projecting their joint post-state.
// The saved append index occupies slot 3, just like the node parameter
// when the caller supplied a pre-existing table.
fn link_node(ir: IR, id: i64, kind: i64) -> Node {
    if id < 0 || ir.nodes[id].kind != kind || ir.nodes[id].coerced >= 0 {
        fail("unexpected expression in table link");
    }
    return ir.nodes[id];
}

fn link_arm(ir: IR, branch: i64, kind: i64) -> Node {
    let b = link_node(ir, branch, N_BLOCK);
    let stmt = link_node(ir, b.first, kind);
    if stmt.next >= 0 { reject(ir, stmt, "expected one list action"); }
    return stmt;
}

fn link_negative(ir: IR, test: Node) -> Node {
    let cmp = link_node(ir, test.left, N_BINARY);
    let zero = link_node(ir, cmp.right, N_INTEGER);
    if cmp.integer != 39 || cmp.ty != BOOL || cmp.aux != I64 || cmp.symbol >= 0 || cmp.left < 0 ||
       zero.integer != 0 || zero.ty != I64 || ir.nodes[cmp.left].ty != I64 {
        reject(ir, cmp, "expected a signed negative test");
    }
    return ir.nodes[cmp.left];
}

fn link_endpoint(c: Context, n: Node, field: i64, work: Work&, read: bool = false) {
    let ir = c.ir;
    if n.coerced >= 0 { reject(ir, n, "converted endpoint"); }
    if c.bindings.len == 4 {
        var name = n;
        if read {
            if n.kind != N_UNARY || n.integer != 23 || n.ty != I64 { reject(ir, n, "expected a cell read"); }
            name = link_node(ir, n.left, N_NAME);
        }
        let param = c.bindings[field + 1];
        if name.kind != N_NAME || name.symbol != param.symbol || name.ty != param.ty {
            reject(ir, name, "wrong list cell");
        }
    } else {
        let slot, key = member(c, n, work);
        if slot != 1 || field != key || n.ty != I64 { reject(ir, n, "wrong list field"); }
    }
}

fn link_write(ir: IR, stmt: Node, id: i64, narrow: bool = false) -> Node {
    if stmt.integer != 36 || stmt.left < 0 || stmt.right < 0 || stmt.symbol >= 0 || stmt.ty != 0 {
        reject(ir, stmt, "expected a list assignment");
    }
    var value = ir.nodes[stmt.right];
    if narrow {
        if value.kind != N_CAST || value.ty != I32 || value.left < 0 || value.coerced >= 0 ||
           (value.flags & F_WRAPPING_CAST) != 0 { reject(ir, value, "expected an i32 conversion"); }
        value = ir.nodes[value.left];
    }
    if !counter(value, id) { reject(ir, value, "wrong new tail index"); }
    return ir.nodes[stmt.left];
}

// A reference to a parent row is stable across field updates because
// neither arm resizes the table. Check every later use of the reference.
fn parent_field(ir: IR, access: Node, borrow: Node, row: Node) -> i64 {
    let owner = link_node(ir, access.left, N_UNARY);
    let name = link_node(ir, owner.left, N_NAME);
    if access.kind != N_MEMBER || access.ty != I32 || access.coerced >= 0 ||
       owner.integer != 23 || owner.ty != row.ty || name.ty != borrow.ty || name.symbol != borrow.symbol {
        reject(ir, access, "expected a field of the parent row");
    }
    return column_key(ir, row, access);
}

fn chain_field(c: Context, access: Node, table: i64, decl: Node, work: Work&) -> i64 {
    let ir = c.ir;
    let row = link_node(ir, access.left, N_INDEX);
    check_row(ir, row);
    let slot, key = table_member(c, ir.nodes[row.left], work);
    let cursor = link_node(ir, row.right, N_NAME);
    if slot != 0 || key != table || cursor.symbol != decl.symbol || cursor.ty != decl.ty ||
       access.ty != I32 || access.kind != N_MEMBER || access.coerced >= 0 {
        reject(ir, access, "expected a link indexed by the cursor");
    }
    return column_key(ir, row, access);
}

fn chain_test(ir: IR, test: Node, op: i64, decl: Node) {
    let cmp = link_node(ir, test.left, N_BINARY);
    let zero = link_node(ir, cmp.right, N_INTEGER);
    let name = link_node(ir, cmp.left, N_NAME);
    if cmp.integer != op || cmp.ty != BOOL || cmp.aux != I32 || cmp.symbol >= 0 ||
       zero.integer != 0 || zero.ty != I32 || name.symbol != decl.symbol || name.ty != I32 {
        reject(ir, cmp, "expected a signed link guard");
    }
}

fn emit_chain(c: Context, start: i64, offset: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let parent = c.bindings[1].symbol;
    let child = c.bindings[2].symbol;
    let skip = link_node(ir, start, N_IF);
    let ret = link_arm(ir, skip.right, N_RETURN);
    if !counter(link_negative(ir, skip), child) || skip.third >= 0 ||
       ret.first >= 0 || ret.symbol != c.function.symbol { reject(ir, skip, "expected a negative child exit"); }
    let borrow = link_node(ir, skip.next, N_VARIABLE);
    let addr = link_node(ir, borrow.right, N_UNARY);
    let row = link_node(ir, addr.left, N_INDEX);
    check_row(ir, row);
    let slot, table = table_member(c, ir.nodes[row.left], work);
    if slot != 0 || !counter(ir.nodes[row.right], parent) || addr.integer != 49 ||
       borrow.symbol < 0 || borrow.ty < 0 || (borrow.flags & (F_VAR | F_MULTI)) != 0 ||
       addr.ty != borrow.ty || ir.types[borrow.ty].kind != 7 || ir.types[borrow.ty].flags != 0 ||
       ir.types[borrow.ty].element != row.ty || ir.nodes[row.left].kind != N_UNARY ||
       ir.types[ir.nodes[ir.nodes[row.left].left].ty].flags != 0 {
        reject(ir, borrow, "expected a mutable parent row");
    }
    let tail = link_node(ir, borrow.next, N_VARIABLE);
    let old = parent_field(ir, link_node(ir, tail.right, N_MEMBER), borrow, row);
    if tail.symbol < 0 || tail.ty != I32 || (tail.flags & (F_VAR | F_MULTI)) != 0 {
        reject(ir, tail, "expected a saved tail link");
    }
    let branch = link_node(ir, tail.next, N_IF);
    chain_test(ir, branch, 39, tail);
    let head = link_write(ir, link_arm(ir, branch.right, N_ASSIGN), child, true);
    let patch = link_write(ir, link_arm(ir, branch.third, N_ASSIGN), child, true);
    let first = parent_field(ir, head, borrow, row);
    let link = chain_field(c, patch, table, tail, work);
    let last = link_node(ir, branch.next, N_VARIABLE);
    let nxt = link_node(ir, last.next, N_VARIABLE);
    if last.ty != I64 || nxt.ty != I32 || last.symbol < 0 || nxt.symbol < 0 ||
       (last.flags & (F_VAR | F_MULTI)) != F_VAR || (nxt.flags & (F_VAR | F_MULTI)) != F_VAR ||
       last.right < 0 || !counter(ir.nodes[last.right], child) { reject(ir, last, "wrong initial child cursor"); }
    let key = chain_field(c, link_node(ir, nxt.right, N_MEMBER), table, last, work);
    let scan = link_node(ir, nxt.next, N_WHILE);
    chain_test(ir, scan, 42, nxt);
    let body = link_node(ir, scan.right, N_BLOCK);
    let step = link_node(ir, body.first, N_ASSIGN);
    let reload = link_node(ir, step.next, N_ASSIGN);
    let left = link_node(ir, reload.left, N_NAME);
    let value = link_node(ir, step.right, N_NAME);
    if scan.third >= 0 || reload.next >= 0 || step.integer != 36 || reload.integer != 36 ||
       step.symbol >= 0 || reload.symbol >= 0 || !counter(link_node(ir, step.left, N_NAME), last.symbol) ||
       left.ty != I32 || left.symbol != nxt.symbol || value.ty != I32 || value.symbol != nxt.symbol ||
       chain_field(c, link_node(ir, reload.right, N_MEMBER), table, last, work) != key {
        reject(ir, scan, "expected advance followed by a fresh successor read");
    }
    let finish = link_node(ir, scan.next, N_ASSIGN);
    let end = parent_field(ir, link_write(ir, finish, last.symbol, true), borrow, row);
    if finish.next >= 0 { reject(ir, finish, "trailing actions after chain update"); }

    // Test the successor in the updated table on every visit. The
    // initial table size bounds the walk because both edits are in place.
    var entry: u8[>..] = [];
    entry.append(out[offset..]);
    out.resize(offset, 0);
    out.append("def walk(fuel: Nat, +rows: S.Value, +last: S.Value) -> S.Value:\n");
    out.append("  match fuel:\n    case 0n: S.Fault{}\n    case 1n+n:\n");
    out.append(str("      +nxt = S.apply(~S.column, rows, S.apply(~S.pair, last, S.word(", key, "n)))\n"));
    out.append("      S.choose(S.binary(S.SignedGe32{}, S.Exact{}, nxt, S.word(0n)), ");
    out.append("S.bind(S.widen32(nxt), +next => walk(n, rows, next)), last)\n\n");
    out.append(entry);
    out.append(str("  +rows = S.member(v0, ", table, "n)\n"));
    out.append(str("  old = S.apply(~S.column, rows, S.apply(~S.pair, v1, S.word(", old, "n)))\n"));
    out.append("  +child = S.cast32(S.Exact{}, v2)\n");
    out.append("  S.choose(S.binary(S.SignedLt{}, S.Exact{}, v2, S.word(0n)), rows, S.bind(old, +tail =>\n");
    out.append("    S.bind(S.choose(S.binary(S.SignedLt32{}, S.Exact{}, tail, S.word(0n)),\n");
    out.append(str("      S.apply(~S.revise, rows, S.apply(~S.pair, v1, S.apply(~S.pair, S.word(", first, "n), child))),\n"));
    out.append(str("      S.apply(~S.revise, rows, S.apply(~S.pair, S.widen32(tail), S.apply(~S.pair, S.word(", link, "n), child)))),\n"));
    out.append(str("      +updated => S.apply(~S.revise, updated, S.apply(~S.pair, v1, S.apply(~S.pair, S.word(", end, "n),\n"));
    out.append("        S.cast32(S.Exact{}, S.bind(v2, +start => walk(S.visits(rows), updated, start)))))))))\n\n");
}

fn emit_link(c: Context, start: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let cells = c.bindings.len == 4;
    var symbol = -1;
    var next = -1;
    var pushed = -1;
    out.append("  ");
    if cells {
        let early = link_node(ir, start, N_IF);
        let ret = link_arm(ir, early.right, N_RETURN);
        symbol = c.bindings[3].symbol;
        if !counter(link_negative(ir, early), symbol) || early.third >= 0 ||
           ret.symbol != c.function.symbol || ret.first >= 0 {
            reject(ir, early, "expected return on a negative node");
        }
        next = early.next;
    } else {
        let saved = link_node(ir, start, N_VARIABLE);
        let call = link_node(ir, saved.next, N_CALL);
        let slot, pos, element = saved_append(c, saved.next, work);
        if !push_builtin(ir, call) || ir.nodes[saved.right].kind != N_CALL || slot != 0 {
            reject(ir, saved, "expected list append");
        }
        let dest = ir.nodes[call.first];
        if ir.types[dest.ty].kind != 5 { reject(ir, dest, "expected an embedded list table"); }
        out.append(str("S.bind(S.length(S.member(v0, ", pos, "n)), +v3 => S.bind(S.apply(~S.push_row, S.member(v0, ", pos, "n), "));
        push_item(c, dest.next, element, work, out);
        out.append("), +v4 => ");
        pushed = pos;
        symbol = saved.symbol;
        next = call.next;
    }
    let test = link_node(ir, next, N_IF);
    link_endpoint(c, link_negative(ir, test), if cells { 0 } else { 1 }, work, true);
    let head = link_arm(ir, test.right, N_ASSIGN);
    link_endpoint(c, link_write(ir, head, symbol), 0, work);
    let patch = link_arm(ir, test.third, N_ASSIGN);
    let dest = link_write(ir, patch, symbol, cells);
    if dest.kind != N_MEMBER || dest.left < 0 || dest.coerced >= 0 || dest.ty != (if cells { I32 } else { I64 }) {
        reject(ir, dest, "invalid list tail field");
    }
    let row = ir.nodes[dest.left];
    check_row(ir, row);
    let col = column_key(ir, row, dest);
    let slot, table = table_member(c, ir.nodes[row.left], work);
    if slot != 0 || (!cells && (pushed != table || col != 1)) ||
       (cells && (ir.nodes[row.left].kind != N_UNARY || ir.types[ir.nodes[ir.nodes[row.left].left].ty].flags != 0)) {
        reject(ir, row, "wrong list table");
    }
    link_endpoint(c, ir.nodes[row.right], 1, work, true);
    let tail = link_node(ir, test.next, N_ASSIGN);
    link_endpoint(c, link_write(ir, tail, symbol), 1, work);
    if cells {
        if tail.next >= 0 { reject(ir, tail, "unexpected trailing action"); }
        out.append(str("S.choose(S.binary(S.SignedLt{}, S.Exact{}, v3, S.word(0n)), S.apply(~S.pair, S.member(v0, ",
                       table, "n), S.apply(~S.pair, v1, v2)), "));
    } else {
        let inc = link_node(ir, tail.next, N_ASSIGN);
        let one = link_node(ir, inc.right, N_INTEGER);
        if inc.next >= 0 || inc.integer != 26 || inc.symbol >= 0 || inc.left < 0 ||
           one.ty != I64 || one.integer != 1 { reject(ir, inc, "expected list count += 1"); }
        link_endpoint(c, ir.nodes[inc.left], 2, work);
    }
    let first = if cells { "v1" } else { "S.member(v1, 0n)" };
    let last = if cells { "v2" } else { "S.member(v1, 1n)" };
    let data = if cells { str("S.member(v0, ", table, "n)") } else { str("v4") };
    let value = if cells { "S.cast32(S.Exact{}, v3)" } else { "v3" };
    let result = if cells { "v3" } else {
        "S.apply(~S.pair, v3, S.calculate(S.Plus{}, False{}, S.Exact{}, S.member(v1, 2n), S.word(1n)))"
    };
    out.append(str("S.choose(S.binary(S.SignedLt{}, S.Exact{}, ", if cells { first } else { last }, ", S.word(0n)), ",
                   "S.apply(~S.pair, ", data, ", S.apply(~S.pair, v3, ", result, ")), ",
                   "S.apply(~S.pair, S.apply(~S.revise, ", data, ", S.apply(~S.pair, ", last,
                   ", S.apply(~S.pair, S.word(", col, "n), ", value, "))), S.apply(~S.pair, ", first, ", ", result, ")))"));
    out.append(if cells { ")\n" } else { "))\n" });
}

fn emit_push(c: Context, id: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let slot, ordinal, element = saved_append(c, id, work);
    let call = ir.nodes[id];
    let saved = ir.nodes[ir.nodes[c.function.right].first];
    let receiver = ir.nodes[call.first];
    let ret = ir.nodes[call.next];
    if ret.kind != N_RETURN || ret.first < 0 || ir.nodes[ret.first].next >= 0 ||
       !counter(ir.nodes[ret.first], saved.symbol) {
        reject(ir, ret, "expected return of the saved append index");
    }
    out.append("S.apply(~S.pair, ");
    emit_result(c, call.next, work, out);
    out.append(str(", S.apply(~S.push_row, S.member(v", slot, ", ", ordinal, "n), "));
    push_item(c, receiver.next, element, work, out);
    out.append("))");
}

// Follow direct constructor wrappers to the push receiver. The declaration
// ordinal, not a helper name, identifies the table in the returned pair.
// Bound the walk even on rejected recursive input.
fn append_field(ir: IR, call: i64) -> i64 {
    var id = call;
    var left = ir.nodes.len;
    while id >= 0 && left > 0 {
        left--;
        let n = ir.nodes[id];
        if n.kind != N_CALL || n.symbol < 0 || n.ty != I64 { break; }
        let target = ir.symbols[n.symbol].declaration;
        if target < 0 { break; }
        let f = ir.nodes[target];
        if f.first < 0 || f.right < 0 || !projected(ir, ir.nodes[f.first].ty) ||
           ir.types[ir.nodes[f.first].ty].flags != 0 { break; }
        id = -1;
        var item = ir.nodes[f.right].first;
        while item >= 0 {
            let stmt = ir.nodes[item];
            if stmt.kind == N_RETURN { id = stmt.first; break; }
            if stmt.kind != N_VARIABLE { break; }
            if stmt.next >= 0 && push_builtin(ir, ir.nodes[stmt.next]) {
                let receiver = ir.nodes[stmt.next].first;
                if receiver < 0 { break; }
                var field = ir.types[ir.types[ir.nodes[f.first].ty].element].first;
                var pos = 0;
                while field >= 0 {
                    if field == ir.nodes[receiver].symbol { return pos; }
                    field = ir.nodes[field].next;
                    pos++;
                }
                break;
            }
            if stmt.right >= 0 && ir.nodes[stmt.right].kind == N_CALL {
                id = stmt.right;
                break;
            }
            item = stmt.next;
        }
    }
    return -1;
}

// Bind a constructor exactly once, then replace only its table in the
// borrowed record. The original index remains available after later calls.
fn bind_append(ir: IR, f: Node, bindings: Binding[>..]&, call: i64, pos: i64,
               work: Work&, out: u8[>..]&) -> i64 {
    let n = ir.nodes[call];
    if f.first < 0 || n.first < 0 || ir.nodes[n.first].symbol != ir.nodes[f.first].symbol {
        reject(ir, n, "append must reborrow the same table owner");
    }
    let arg = ir.nodes[f.first];
    let c = Context { ir, bindings, f, -1 };
    let slot = record_local(c, ir.nodes[n.first]);
    let tmp = bindings.len;
    out.append("S.bind(");
    expr(c, call, work, out, true);
    out.append(str(", +v", tmp, " => S.chain(S.update(S.second(v", tmp, "), v", slot, ", ", pos,
                   "n), +v", tmp + 1, " => "));
    bindings.push(Binding { -1, I64 });
    bindings.push(Binding { arg.symbol, arg.ty });
    return tmp;
}

fn write_column(ir: IR, f: Node, bindings: Binding[>..]&, n: Node, condition: i64, field: i64,
                work: Work&, out: u8[>..]&) -> i64 {
    if n.left < 0 || n.right < 0 || n.ty != 0 || n.integer != 36 || field < 0 {
        reject(ir, n, "expected an assignment to an appended table");
    }
    let access = ir.nodes[n.left];
    let value = ir.nodes[n.right];
    if access.kind != N_MEMBER || access.left < 0 || access.ty != value.ty ||
       (value.ty != I32 && value.ty != I64) { reject(ir, n, "expected an integer column"); }
    let row = ir.nodes[access.left];
    check_row(ir, row);
    let col = column_key(ir, row, access);
    let cast = value.kind == N_CAST && value.ty == I32 && (value.flags & F_WRAPPING_CAST) == 0;
    let rhs = if cast { value.left } else { n.right };
    let pos = append_field(ir, rhs);
    var tmp = -1;
    if pos >= 0 {
        if pos != field || condition >= 0 { reject(ir, n, "unsupported conditional or mixed table effect"); }
        tmp = bind_append(ir, f, bindings, rhs, field, work, out);
    }
    let c = Context { ir, bindings, f, -1 };
    let slot, ordinal = table_member(c, ir.nodes[row.left], work);
    let param = ir.nodes[f.first];
    if ordinal != field || bindings[slot].symbol != param.symbol { reject(ir, n, "write outside appended table"); }
    out.append(if condition < 0 { "S.chain(" } else { "S.bind(" });
    if condition >= 0 { out.append("S.choose("); expr(c, condition, work, out); out.append(", "); }
    out.append(str("S.update(S.apply(~S.revise, S.member(v", slot, ", ", field, "n), S.apply(~S.pair, "));
    if ir.nodes[row.right].ty == I32 { out.append("S.widen32("); }
    expr(c, row.right, work, out);
    if ir.nodes[row.right].ty == I32 { out.push(')'); }
    out.append(str(", S.apply(~S.pair, S.word(", col, "n), "));
    if tmp < 0 { expr(c, n.right, work, out); }
    else {
        if cast { out.append("S.cast32(S.Exact{}, "); }
        out.append(str("S.first(v", tmp, ")"));
        if cast { out.push(')'); }
    }
    out.append(str("))), v", slot, ", ", field, "n)"));
    if condition >= 0 { out.append(str(", v", slot, ")")); }
    out.append(str(", +v", bindings.len, " => "));
    bindings.push(Binding { param.symbol, param.ty });
    return if tmp < 0 { 0 } else { 2 };
}

fn counted_return(ir: IR, id: i64) -> Node {
    let ret = scan_node(ir, id, N_RETURN);
    if ret.ty != 0 || ret.next >= 0 || ret.captures >= 0 ||
       ret.left >= 0 || ret.right >= 0 || ret.third >= 0 {
        reject(ir, ret, "expected an ordinary local return");
    }
    return ret;
}

// Keep the returning guard as a separate definition. The first branch
// must skip both the potentially large subtraction and every row lookup.
// Its strict parameters are evaluated once in the ordinary wrapper.
fn stage_counted_guard(ir: IR, index: i64, id: i64, bindings: Binding[>..]&, cell: i64, start: i64,
               work: Work&, out: u8[>..]&) -> bool {
    let f = ir.nodes[index];
    if id < 0 || id != ir.nodes[f.right].first || cell >= 0 || work.revising || work.ordinal != 0 ||
       work.shared.len != 0 || ir.nodes[id].kind != N_IF { return false; }
    let head = ir.nodes[id];
    if head.next < 0 || head.third >= 0 || ir.nodes[head.next].kind != N_IF { return false; }
    let gate = ir.nodes[head.next];
    if gate.right < 0 || gate.third >= 0 || gate.next < 0 || ir.nodes[gate.next].kind != N_RETURN { return false; }
    let count = ir.nodes[gate.right].first;
    if count < 0 || ir.nodes[count].kind != N_VARIABLE { return false; }
    let cursor = ir.nodes[count].next;
    if cursor < 0 || ir.nodes[cursor].kind != N_VARIABLE || ir.nodes[cursor].next < 0 ||
       ir.nodes[ir.nodes[cursor].next].kind != N_FOR { return false; }
    let direct = scan_node(ir, head.right, N_BLOCK);
    let arm = scan_node(ir, gate.right, N_BLOCK);
    if head.ty != 0 || head.left < 0 || ir.nodes[head.left].ty != BOOL || head.coerced >= 0 ||
       head.captures >= 0 || gate.captures >= 0 || gate.coerced >= 0 || gate.left < 0 ||
       gate.ty != 0 || ir.nodes[gate.left].ty != BOOL || bindings.len == 0 ||
       direct.next >= 0 || direct.ty != -1 || direct.captures >= 0 ||
       direct.left >= 0 || direct.right >= 0 || direct.third >= 0 ||
       arm.next >= 0 || arm.ty != -1 || arm.captures >= 0 ||
       arm.left >= 0 || arm.right >= 0 || arm.third >= 0 {
        reject(ir, head, "expected a returning guard");
    }
    counted_return(ir, direct.first);
    counted_return(ir, gate.next);
    var signature: u8[>..] = [];
    signature.append(out[start..]);
    out.resize(start, 0);
    var params: u8[>..] = [];
    var args: u8[>..] = [];
    for i in bindings.len {
        params.append(str(", +v", i, ": S.Value"));
        args.append(str(", v", i));
    }
    // Only this definition can bind a literal. Zero means no groups have
    // been needed yet. Outside this helper the value stays at -1.
    work.guard_literal = 0;
    out.append(str("def rest(+groups: List<&2,Nat>", params, ") -> S.Value:\n  "));
    emit_statements(ir, index, head.next, bindings, cell, start, false, work, out);
    if !work.counted_link { reject(ir, gate, "expected a single counted link"); }
    let groups = work.guard_literal;
    work.guard_literal = -1;
    out.append(str("\n\ndef guarded(+groups: List<&2,Nat>", params, ", sign: S.Value, direct: S.Value) -> S.Value:\n",
                   "  match sign:\n    case S.Good{S.Bit{True{}}}: direct\n",
                   "    case S.Good{S.Bit{False{}}}: rest(groups", args, ")\n    case _: S.Fault{}\n\n"));
    out.append(signature);
    out.append("  ");
    for i in bindings.len { out.append(str("S.seq(v", i, ", ")); }
    out.append("guarded(");
    magnitude_groups(groups, out);
    out.append(str(args, ", "));
    let context = Context { ir, bindings, f, cell };
    expr(context, head.left, work, out);
    out.append(", ");
    emit_result(context, direct.first, work, out);
    for i in bindings.len + 1 { out.push(')'); }
    return true;
}

// The initial read uses a parameter. Both later reads use the one
// changing cursor, with an explicit signed widening at each read.
fn link_column(c: Context, id: i64, cursor: i64, work: Work&) -> i64, i64 {
    let ir = c.ir;
    let cast = scan_node(ir, id, N_CAST);
    let target = scan_node(ir, cast.right, N_TYPE_NAME);
    let access = scan_node(ir, cast.left, N_MEMBER);
    let row = scan_node(ir, access.left, N_INDEX);
    check_row(ir, row);
    let key = scan_node(ir, row.right, N_NAME);
    if cast.ty != I64 || target.ty != I64 || (cast.flags & F_WRAPPING_CAST) != 0 ||
       cast.next >= 0 || cast.first >= 0 || cast.third >= 0 || access.ty != I32 ||
       key.ty != I64 || key.symbol < 0 {
        reject(ir, cast, "expected a signed i32 column widened to i64");
    }
    if cursor < 0 {
        let slot = latest(c.bindings, key.symbol);
        if slot < 0 || c.bindings[slot].ty != I64 || ir.symbols[key.symbol].declaration < 0 ||
           ir.nodes[ir.symbols[key.symbol].declaration].kind != N_PARAM {
            reject(ir, key, "expected a signed parameter as the initial index");
        }
    } else if key.symbol != cursor { reject(ir, key, "expected the local cursor as the index"); }
    let owner, table = table_member(c, ir.nodes[row.left], work);
    if owner != 0 { reject(ir, row, "expected the first record parameter"); }
    return table, column_key(ir, row, access);
}

// A returning guard can bind a count, initialize a cursor, follow one
// link for each discarded index in 0..count and return a final column.
// Keep both initializers inside that guard and use the usual row budget.
fn emit_counted_link(c: Context, first: i64, id: i64, start: i64, work: Work&, out: u8[>..]&) {
    let ir = c.ir;
    let count = scan_node(ir, first, N_VARIABLE);
    let decl = scan_node(ir, id, N_VARIABLE);
    let limit = c.bindings.len - 1;
    if c.cell >= 0 || work.revising || work.ordinal != 0 || work.counted_link || work.guard_literal < 0 ||
       c.function.left < 0 || ir.nodes[c.function.left].ty != I64 || ir.nodes[c.function.left].next >= 0 ||
       limit < 2 || !projected(ir, c.bindings[0].ty) || ir.types[c.bindings[0].ty].flags != 4 ||
       projected(ir, c.bindings[1].ty) || count.next != id || count.symbol < 0 ||
       ir.symbols[count.symbol].declaration != first || c.bindings[limit].symbol != count.symbol ||
       count.ty != I64 || (count.flags & (F_VAR | F_MULTI)) != 0 || count.left >= 0 ||
       count.first >= 0 || count.third >= 0 || count.captures >= 0 ||
       decl.symbol < 0 || ir.symbols[decl.symbol].declaration != id || decl.ty != I64 ||
       (decl.flags & (F_VAR | F_MULTI)) != F_VAR || decl.left >= 0 ||
       decl.first >= 0 || decl.third >= 0 || decl.captures >= 0 {
        reject(ir, decl, "expected a fixed count and a mutable cursor in a read-only guard");
    }
    let loop_node = scan_node(ir, decl.next, N_FOR);
    let name = scan_node(ir, loop_node.first, N_BINDING);
    let source = scan_node(ir, loop_node.left, N_RANGE);
    let zero = scan_node(ir, source.left, N_INTEGER);
    let bound = scan_node(ir, source.right, N_NAME);
    if loop_node.ty != 0 || loop_node.third >= 0 || loop_node.captures >= 0 ||
       name.token < 0 || !ir.tokens[name.token].discard || name.symbol < 0 ||
       ir.symbols[name.symbol].declaration != loop_node.first || name.ty != I64 || name.next >= 0 ||
       name.left >= 0 || name.right >= 0 || name.first >= 0 || name.third >= 0 || name.captures >= 0 ||
       source.token != loop_node.token || source.ty != I64 || source.integer != 17 ||
       source.next >= 0 || source.first >= 0 || source.third >= 0 || source.captures >= 0 ||
       zero.ty != I64 || zero.integer != 0 || !counter(bound, count.symbol) {
        reject(ir, loop_node, "expected a discarded i64 index over zero to the fixed count");
    }
    let body = scan_node(ir, loop_node.right, N_BLOCK);
    let change = scan_node(ir, body.first, N_ASSIGN);
    let lhs = scan_node(ir, change.left, N_NAME);
    let last = counted_return(ir, loop_node.next);
    if body.ty != 0 || body.next >= 0 || body.third >= 0 || body.captures >= 0 ||
       change.ty != 0 || change.next >= 0 || change.first >= 0 || change.third >= 0 ||
       change.integer != 36 || !counter(lhs, decl.symbol) || last.symbol != c.function.symbol {
        reject(ir, change, "expected one cursor assignment followed by a local return");
    }
    let table, initial = link_column(c, decl.right, -1, work);
    let links, link = link_column(c, change.right, decl.symbol, work);
    let results, answer = link_column(c, last.first, decl.symbol, work);
    if table != links || table != results { reject(ir, decl, "expected one immutable table"); }
    work.counted_link = true;
    work.arithmetic = true;
    var entry: u8[>..] = [];
    entry.append(out[start..]);
    out.resize(start, 0);
    out.append("def walk(fuel: Nat, +rows: S.Value, +want: S.Value, +state: S.Value) -> S.Value:\n");
    out.append("  match fuel:\n    case 0n: S.Fault{}\n    case 1n+n:\n");
    out.append("      +step : S.Value = S.apply(~S.pair, S.calculate(S.Plus{}, False{}, S.Exact{}, S.first(state), S.word(1n)),\n");
    out.append(str("        S.widen32(S.apply(~S.column, rows, S.apply(~S.pair, S.second(state), S.word(", link, "n)))))\n"));
    out.append("      S.choose(S.binary(S.SignedLt{}, S.Exact{}, S.first(state), want),\n");
    out.append("        S.seq(step, walk(n, rows, want, step)),\n");
    out.append(str("        S.widen32(S.apply(~S.column, rows, S.apply(~S.pair, S.second(state), S.word(", answer, "n)))))\n\n"));
    out.append(entry);
    out.append("S.bind(S.apply(~S.pair, S.word(0n), ");
    expr(c, decl.right, work, out);
    out.append(str("), +state => walk(S.visits(S.member(v0, ", table, "n)), S.member(v0, ", table, "n), v", limit, ", state)))"));
}

// A nested guard at the end of a block can reuse the return behind it.
// A bounded query repeats everything up to that return, also after a walk.
fn shared_return(ir: IR, n: Node, last: i64, fallback: i64, deep: bool) -> bool {
    if ir.nodes[last].kind != N_IF && !(deep && ir.nodes[last].kind == N_WHILE) { return false; }
    var resume = if n.next >= 0 { n.next } else { fallback };
    while deep && resume >= 0 && ir.nodes[resume].next >= 0 { resume = ir.nodes[resume].next; }
    return resume >= 0 && ir.nodes[resume].kind == N_RETURN && ir.nodes[resume].next < 0;
}

// Each returning branch inherits its surrounding locals. Its new
// bindings and assignments cannot reach the outer fall-through path.
recursive fn emit_statements(ir: IR, index: i64, first: i64, bindings: Binding[>..]&, initial: i64,
                             start: i64, nested: bool, work: Work&, out: u8[>..]&, fallback: i64 = -1, at: i64 = -1) {
    let f = ir.nodes[index];
    var id = first;
    var cell = initial;
    var field = -1;
    // The wrapper around a staged guard already checks every argument.
    var close = if nested || work.guard_literal >= 0 { 0 } else { bindings.len };
    var rest = fallback;
    // The closers that were due at each walk of a bounded query.
    var marks: i64[8] = [0; 8];
    var opened: i64 = 0;
    // Keep every initializer on its own fall-through path. Hoisting
    // p.types[id] above an early return would fault on a rejected id.
    while id >= 0 {
        let n = ir.nodes[id];
        let child = if work.deep { deep_loop(ir, n) } else { -1 };
        let setters = work.revising && n.kind == N_IF && setter_arm(ir, n.right) &&
                      (n.third < 0 || setter_arm(ir, n.third));
        // A tail query's branch evaluates its own condition.
        let tail = !nested && work.tailing && tail_branch(ir, f, id);
        // A guard can enclose the field search of a recursive query.
        let search = work.finding && !nested && n.kind == N_IF && choice_loop(ir, id);
        var test = -1;
        if work.revising && n.kind == N_IF && (setters || n.third < 0) && !search && !tail && returns_receiver(ir, f, n.left) {
            out.append("S.chain(");
            emit_query(Context { ir, bindings, f, cell }, n.left, work, out);
            test = open_answer(bindings, ir.nodes[f.first], out);
            close += 2;
        }
        let c = Context { ir, bindings, f, cell };
        if setters {
            if n.ty != 0 || n.coerced >= 0 || ir.nodes[n.left].ty != BOOL { reject(ir, n, "expected setter guard"); }
            let owner = ir.nodes[f.first];
            out.append("S.chain(S.choose(");
            if test >= 0 { out.append(str("S.first(v", test, ")")); } else { expr(c, n.left, work, out); }
            out.append(", "); emit_setter(c, ir.nodes[n.right].first, work, out); out.append(", ");
            if n.third >= 0 { emit_setter(c, ir.nodes[n.third].first, work, out); }
            else { out.append(str("v", latest(bindings, owner.symbol))); }
            out.append(str("), +v", bindings.len, " => "));
            bindings.push(Binding { owner.symbol, owner.ty });
        } else if work.revising && (n.kind == N_CALL || revised_init(ir, n)) {
            let action = n.kind == N_CALL;
            let pos = if action { id } else { n.right };
            let call = ir.nodes[pos];
            let owner = ir.nodes[f.first];
            if field >= 0 || call.first < 0 || call.symbol < 0 ||
               ir.nodes[call.first].kind != N_NAME || ir.nodes[call.first].symbol != owner.symbol ||
               (action && (call.ty != 0 || !effect_call(ir, pos))) ||
               (!action && (n.symbol < 0 || (n.flags & (F_VAR | F_MULTI)) != 0 || n.ty != call.ty)) {
                reject(ir, n, "expected an update to the same receiver");
            }
            out.append(if action { "S.chain(" } else { "S.bind(" });
            expr(c, pos, work, out, true);
            let temp = bindings.len;
            out.append(str(", +v", temp, " => "));
            if !action {
                bindings.push(Binding { -1, call.ty });
                out.append(str("S.bind(S.second(v", temp, "), +v", bindings.len, " => "));
                close += 1;
            }
            bindings.push(Binding { owner.symbol, owner.ty });
            if !action {
                out.append(str("S.bind(S.first(v", temp, "), +v", bindings.len, " => "));
                bindings.push(Binding { n.symbol, n.ty });
                close += 1;
            }
        } else if work.revising && (work.indexed.len > 0 || work.framed) && column_assignment(ir, n) {
            let owner = ir.nodes[f.first];
            if n.ty != 0 || n.coerced >= 0 || cell >= 0 || field >= 0 {
                reject(ir, n, "expected a column update on the returned record");
            }
            out.append("S.chain(");
            edit_column(c, n, work, out, latest(bindings, owner.symbol));
            out.append(str(", +v", bindings.len, " => "));
            bindings.push(Binding { owner.symbol, owner.ty });
        } else if n.kind == N_VARIABLE && append_field(ir, n.right) >= 0 {
            let pos = append_field(ir, n.right);
            if (n.flags & (F_VAR | F_MULTI)) != 0 || n.ty != I64 || (field >= 0 && field != pos) {
                reject(ir, n, "expected a saved index on the same table");
            }
            field = pos;
            let tmp = bind_append(ir, f, bindings, n.right, field, work, out);
            out.append(str("S.bind(S.first(v", tmp, "), +v", bindings.len, " => "));
            bindings.push(Binding { n.symbol, I64 });
            close += 2;
        } else if field >= 0 && n.kind == N_ASSIGN && n.left >= 0 && ir.nodes[n.left].kind == N_MEMBER {
            close += write_column(ir, f, bindings, n, -1, field, work, out);
        } else if n.kind == N_IF && (n.third >= 0 || search || tail) {
            let carry = work.revising && returns_receiver(ir, f, id);
            if carry { out.append("S.chain("); } else { out.append("S.bind("); }
            let next = local_choice(ir, f, cell, bindings, id, work, out, true, true, carry);
            if carry {
                save_query(bindings, ir.nodes[f.first], out);
                close += 2;
            } else { out.append(str(", +v", bindings.len, " => ")); }
            bindings.push(next);
        } else if n.kind == N_IF {
            if n.third >= 0 || n.ty != 0 || ir.nodes[n.left].ty != BOOL ||
                ir.nodes[n.right].kind != N_BLOCK { reject(ir, n, "expected a returning guard"); }
            let action = ir.nodes[n.right].first;
            if test >= 0 && !nested && field < 0 && choice_loop(ir, n.right) {
                let carry = updating_query(ir, f, n.right);
                let changed = field_scan(c, ir.nodes[n.right], test, start, carry, work, out);
                if carry { save_query(bindings, ir.nodes[f.first], out); close += 2; }
                bindings.push(changed);
            } else if action >= 0 && ir.nodes[action].kind == N_ASSIGN && ir.nodes[action].next < 0 {
                if field >= 0 && ir.nodes[action].left >= 0 && ir.nodes[ir.nodes[action].left].kind == N_MEMBER {
                    close += write_column(ir, f, bindings, ir.nodes[action], n.left, field, work, out);
                } else {
                    out.append("S.bind(");
                    let next = local_assignment(c, ir.nodes[action], n.left, work, out, false, test);
                    out.append(str(", +v", bindings.len, " => "));
                    bindings.push(next);
                }
            } else {
                out.append("S.choose(");
                if test >= 0 { out.append(str("S.first(v", test, ")")); } else { expr(c, n.left, work, out); }
                out.append(", ");
                let saved = bindings.len;
                var last = action;
                while last >= 0 && ir.nodes[last].next >= 0 { last = ir.nodes[last].next; }
                var resume = -1;
                if last >= 0 && ir.nodes[last].kind != N_RETURN && !shared_return(ir, n, last, rest, work.deep) {
                    // Both arms continue with the statements behind the
                    // block. A name bound in the block is gone by then.
                    if work.revising || field >= 0 || word_cell(ir, f) >= 0 {
                        reject(ir, n, "branch falls through in an update");
                    }
                    var back = at;
                    if rest >= 0 {
                        back = work.resumes.len;
                        work.resumes.push(Resume { rest, -1 });
                    }
                    if n.next < 0 && back < 0 { reject(ir, n, "missing final return"); }
                    work.resumes.push(Resume { n.next, back });
                    emit_statements(ir, index, action, bindings, cell, start, true, work, out, -1, work.resumes.len - 1);
                    while bindings.len > saved { bindings.pop(); }
                    out.append(",\n    ");
                    let tail = out.len;
                    emit_statements(ir, index, n.next, bindings, cell, start, true, work, out, -1, back);
                    if out.len - tail > 16384 { reject(ir, n, "too many paths behind a branch"); }
                    for i in close + 1 { out.push(')'); }
                    return;
                }
                if last >= 0 && (ir.nodes[last].kind == N_IF || work.deep && ir.nodes[last].kind == N_WHILE) {
                    // A nested guard can fall off its block. Inherit only
                    // the immediate return, never skip intervening work.
                    resume = if n.next >= 0 { n.next } else { rest };
                    var final = resume;
                    // A bounded query has no effects. Its nested guard can
                    // continue with a copy of all the following statements.
                    while work.deep && final >= 0 && ir.nodes[final].next >= 0 { final = ir.nodes[final].next; }
                    if final < 0 || field >= 0 || ir.nodes[final].kind != N_RETURN ||
                       ir.nodes[final].next >= 0 { reject(ir, n, "expected a return after the nested guard"); }
                }
                emit_statements(ir, index, action, bindings, cell, start, true, work, out, resume);
                while bindings.len > saved { bindings.pop(); }
                out.append(",\n    ");
            }
        } else if n.kind == N_VARIABLE && (n.flags & F_MULTI) != 0 && effect_call(ir, n.right) &&
                  (word_cell(ir, f) >= 0 || lent_argument(c, n.right) >= 0) {
            // The callee returns its results with the new cursor. Later
            // statements see the new cursor and never the old one.
            let a, b = pair_bindings(ir, n);
            let lent = if word_cell(ir, f) >= 0 { -1 } else { lent_argument(c, n.right) };
            let outcome = bindings.len;
            out.append("S.bind(");
            // Only this binding unpacks a lent word from the results.
            work.lending = if lent >= 0 { n.right } else { -1 };
            expr(c, n.right, work, out, true);
            work.lending = -1;
            bindings.push(Binding { -1, ir.nodes[n.right].ty });
            out.append(str(", +v", outcome, " => S.bind(S.second(v", outcome, "), +v", bindings.len, " => "));
            if lent >= 0 {
                bindings.push(Binding { ir.nodes[ir.nodes[lent].left].symbol, I64 });
            } else {
                cell = bindings.len;
                bindings.push(Binding { -1, parameter(ir, f, word_cell(ir, f)).ty });
            }
            let results = bindings.len;
            out.append(str("S.bind(S.first(v", outcome, "), +v", results, " => "));
            bindings.push(Binding { -1, ir.nodes[n.right].ty });
            out.append(str("S.bind(S.first(v", results, "), +v", bindings.len, " => "));
            bindings.push(Binding { a.symbol, a.ty });
            out.append(str("S.bind(S.second(v", results, "), +v", bindings.len, " => "));
            bindings.push(Binding { b.symbol, b.ty });
            close += 4;
        } else if n.kind == N_VARIABLE && (n.flags & F_MULTI) != 0 && n.right >= 0 && !effect_call(ir, n.right) {
            // Keep the pair in a binding of its own, so that the call runs once.
            let a, b = pair_bindings(ir, n);
            let outcome = bindings.len;
            out.append("S.bind(");
            expr(c, n.right, work, out);
            bindings.push(Binding { -1, ir.nodes[n.right].ty });
            out.append(str(", +v", outcome, " => S.bind(S.first(v", outcome, "), +v", bindings.len, " => "));
            bindings.push(Binding { a.symbol, a.ty });
            out.append(str("S.bind(S.second(v", outcome, "), +v", bindings.len, " => "));
            bindings.push(Binding { b.symbol, b.ty });
            close += 2;
        } else if n.kind == N_ASSIGN && cell_name(c, n.left) {
            out.append("S.bind(");
            cell_update(c, n, work, out);
            cell = bindings.len;
            out.append(str(", +v", cell, " => "));
            bindings.push(Binding { -1, ir.nodes[n.left].ty });
        } else if n.kind == N_ASSIGN && n.left >= 0 && ir.nodes[n.left].kind == N_NAME {
            let carry = work.revising && returns_receiver(ir, f, n.right);
            out.append(if carry { "S.chain(" } else { "S.bind(" });
            let next = local_assignment(c, n, -1, work, out, carry);
            if carry { save_query(bindings, ir.nodes[f.first], out); close += 2; }
            else { out.append(str(", +v", bindings.len, " => ")); }
            bindings.push(next);
        } else if cell >= 0 && n.kind == N_ASSIGN {
            if n.ty != 0 || n.integer != 26 || n.right < 0 ||
               ir.nodes[n.right].ty != I64 || cursor_field(c, ir.nodes[n.left]) != 1 {
                reject(ir, n, "expected a cursor increment");
            }
            out.append(str("S.bind(S.apply(~S.advance, v", cell, ", "));
            expr(c, n.right, work, out);
            cell = bindings.len;
            out.append(str("), +v", cell, " => "));
            bindings.push(Binding { -1, ir.nodes[f.first].ty });
        } else if repeats(ir, n) > 0 && !work.revising && cell < 0 && field < 0 {
            let trips = repeats(ir, n);
            for i in trips {
                out.append(str("S.bind(S.word(", i, "n), +v", bindings.len, " => "));
                bindings.push(Binding { ir.nodes[n.first].symbol, I64 });
                close += 1;
                var item = ir.nodes[n.right].first;
                while item >= 0 {
                    out.append("S.bind(");
                    let next = local_assignment(Context { ir, bindings, f, cell }, ir.nodes[item], -1, work, out);
                    out.append(str(", +v", bindings.len, " => "));
                    bindings.push(next);
                    close += 1;
                    item = ir.nodes[item].next;
                }
            }
            close -= 1;
        } else if !nested && n.kind == N_WHILE && cell >= 0 && word_cell(ir, f) >= 0 {
            emit_cursor_loop(c, n, start, close, work, out);
            return;
        } else if child < 0 && n.kind == N_VARIABLE && ((n.flags & F_VAR) == 0 || word_cell(ir, f) >= 0 ||
                  (n.next >= 0 && (ir.nodes[n.next].kind != N_FOR || repeats(ir, ir.nodes[n.next]) > 0) &&
                   ir.nodes[n.next].kind != N_WHILE &&
                   ir.nodes[n.next].kind != N_LOOP && !counted(ir, n))) {
            if (n.flags & F_MULTI) != 0 || n.symbol < 0 || n.right < 0 || n.ty != ir.nodes[n.right].ty {
                reject(ir, n, "expected a single local without conversion");
            }
            if work.revising && returns_receiver(ir, f, n.right) {
                out.append("S.chain(");
                emit_query(c, n.right, work, out);
                save_query(bindings, ir.nodes[f.first], out);
                close += 2;
            } else {
                out.append("S.bind(");
                expr(c, n.right, work, out);
                out.append(str(", +v", bindings.len, " => "));
            }
            bindings.push(Binding { n.symbol, n.ty });
        } else if work.deep && (child >= 0 || id == work.marked_loop) {
            if n.kind == N_FOR { emit_marked_rows(c, n, work, out); } else { emit_deep_walk(c, n, child, work, out); }
            if opened >= marks.len { reject(ir, n, "expected fewer walks in a row"); }
            marks[opened] = close;
            opened += 1;
            bindings.push(Binding { if n.kind == N_FOR { ir.nodes[n.first].symbol } else { n.symbol }, I64 });
            id = if n.kind == N_FOR { n.next } else { ir.nodes[child].next };
            if id < 0 {
                id = rest;
                rest = -1;
            }
            continue;
        } else if !nested && work.nest >= 0 && n.kind == N_VARIABLE && n.next >= 0 && ir.nodes[n.next].kind == N_WHILE {
            emit_nested(c, n, start, close, work, out);
            return;
        } else if !nested && n.kind == N_WHILE && work.search >= 0 {
            emit_search(c, n, start, close, work, out);
            return;
        } else if (nested && close == 0 && n.kind == N_FOR && n.left >= 0 && ir.nodes[n.left].kind == N_RANGE) ||
                  (!nested && searching(ir, n)) {
            emit_rounds(c, id, start, close, work, out);
            return;
        } else if nested && close == 1 && n.kind == N_VARIABLE && n.next >= 0 && ir.nodes[n.next].kind == N_FOR {
            emit_counted_link(c, first, id, start, work, out);
            return;
        } else if nested && !work.revising && field < 0 && cell < 0 && n.kind == N_VARIABLE && n.next >= 0 &&
                  ir.nodes[n.next].kind == N_WHILE && record_parameters(ir, f) > 0 && (f.flags & 16) == 0 {
            var back = at;
            if rest >= 0 {
                back = work.resumes.len;
                work.resumes.push(Resume { rest, -1 });
            }
            let saved = bindings.len;
            emit_walk(c, n, start, close, work, out, true, back);
            if back >= 0 {
                let next = work.resumes[back];
                out.push(1);
                emit_statements(ir, index, next.id, bindings, cell, start, true, work, out, -1, next.next);
                while bindings.len > saved { bindings.pop(); }
                fill_walk(back, start, out);
                if out.len - start > 65536 { reject(ir, n, "too many paths behind a walk"); }
            }
            return;
        } else if nested {
            // Terminal loop emitters rewrite the enclosing function.
            // A nested block must instead end in a local return.
            break;
        } else if n.kind == N_VARIABLE && n.ty == I64 && n.next >= 0 && ir.nodes[n.next].kind == N_FOR &&
                  ir.nodes[n.next].left >= 0 && ir.nodes[ir.nodes[n.next].left].kind == N_RANGE {
            if n.symbol < 0 || (n.flags & F_MULTI) != 0 || n.right < 0 || ir.nodes[n.right].ty != I64 {
                reject(ir, n, "expected an i64 accumulator");
            }
            out.append("S.bind(");
            expr(c, n.right, work, out);
            out.append(str(", +v", bindings.len, " => "));
            bindings.push(Binding { n.symbol, n.ty });
            emit_fold(Context { ir, bindings, f, cell }, ir.nodes[n.next], start, close + 1, work, out);
            return;
        } else if n.kind == N_VARIABLE && n.next >= 0 && ir.nodes[n.next].kind == N_FOR {
            if n.symbol < 0 || (n.flags & F_MULTI) != 0 || n.right < 0 || n.ty < U8 ||
               n.ty > U64 || ir.nodes[n.right].ty != n.ty {
                reject(ir, n, "expected an unsigned accumulator");
            }
            let carry = bindings.len;
            out.append("S.bind(");
            expr(c, n.right, work, out);
            out.append(str(", +v", carry, " => "));
            bindings.push(Binding { n.symbol, n.ty });
            emit_each(Context { ir, bindings, f, cell }, ir.nodes[n.next], carry, start, close + 1, work, out);
            return;
        } else if n.kind == N_FOR {
            if n.left >= 0 && (ir.nodes[n.left].kind == N_RANGE || ir.nodes[n.left].kind == N_MEMBER) {
                emit_row_search(c, n, -1, start, close, work, out);
            } else { emit_each(c, n, -1, start, close, work, out); }
            return;
        } else if counted(ir, n) {
            emit_counted(c, index, n, start, close, work, out);
            return;
        } else if n.kind == N_VARIABLE && n.next >= 0 && has_table(ir, f) {
            let loop_node = ir.nodes[n.next];
            let body = if loop_node.kind == N_WHILE && loop_node.right >= 0 { ir.nodes[loop_node.right].first } else { -1 };
            if loop_node.kind == N_LOOP && n.ty == U64 {
                emit_word_scan(c, n, start, close, work, out);
            } else if body >= 0 && ir.nodes[body].kind == N_ASSIGN && ir.nodes[body].integer == 27 {
                emit_row_search(c, loop_node, id, start, close, work, out);
            } else { emit_walk(c, n, start, close, work, out); }
            return;
        } else if n.kind == N_VARIABLE && n.next >= 0 {
            emit_scan(c, n, ir.nodes[n.next], work, out);
            bindings.push(Binding { n.symbol, n.ty });
            id = n.next;
        } else { break; }
        id = ir.nodes[id].next;
        close += 1;
        if id < 0 && work.deep {
            id = rest;
            rest = -1;
        }
    }
    if id < 0 && at >= 0 {
        if field >= 0 { reject(ir, f, "append beside a branch that falls through"); }
        let next = work.resumes[at];
        emit_statements(ir, index, next.id, bindings, cell, start, true, work, out, -1, next.next);
        close_statements(close, opened, marks[..], out);
        return;
    }
    if id < 0 && rest >= 0 {
        if field >= 0 { reject(ir, f, "append before a shared return"); }
        id = rest;
    }
    let context = Context { ir, bindings, f, cell };
    if work.revising {
        if field >= 0 || cell >= 0 { reject(ir, f, "mixed table effects"); }
        emit_result(context, id, work, out);
    } else if id >= 0 && push_builtin(ir, ir.nodes[id]) {
        emit_push(context, id, work, out);
    } else if field >= 0 && id >= 0 && append_field(ir, ir.nodes[id].first) < 0 {
        var slot = bindings.len - 1;
        while slot > 0 && bindings[slot].symbol != ir.nodes[f.first].symbol { slot--; }
        out.append("S.apply(~S.pair, ");
        emit_result(context, id, work, out);
        out.append(str(", S.member(v", slot, ", ", field, "n))"));
    } else {
        emit_result(context, id, work, out);
    }
    close_statements(close, opened, marks[..], out);
}

// Proofs can refer to the direct callees in order of first use. These
// aliases survive renumbering of unrelated nodes in the input module.
fn emit_alias(ir: IR, shared: const i64[:], index: i64, position: i64, out: u8[>..]&) {
    out.append(str("def callee", position, "("));
    var args: u8[>..] = [];
    var id = ir.nodes[index].first;
    var i = 0;
    let same = if ir.steps { same_position(ir, ir.nodes[index]) } else { -1 };
    while id >= 0 {
        if i == same { id = ir.nodes[id].next; i += 1; continue; }
        if i > 0 { out.append(", "); args.append(", "); }
        out.append(str("+v", i, ": S.Value"));
        args.append(str("v", i));
        id = ir.nodes[id].next;
        i += 1;
    }
    flag_args(shared, i > 0, true, out);
    flag_args(shared, i > 0, false, args);
    out.append(str(") -> S.Value:\n  fn", index, "("));
    out.append(args);
    out.append(")\n\n");
}

// Bend checks definitions in file order. Emit each dependency first
// and reject recursive call graphs instead of unfolding them.
struct Definition { start: i64 = -1, end: i64 = -1, emitted: bool = false }

fn lower(ir: IR, target: i64, selected: const u8[:], general: bool, out: u8[>..]&) {
    let root = find_function(ir, target, selected);
    // Most graphs read no flags. Re-emit only when the discovery pass
    // found implicit arguments in this definition or a transitive callee.
    var facts = Facts { flags: [], fields: [], cleared_bytes: [], known: [], .. };
    var draft: u8[>..] = [];
    var uses: Detail[>..] = [];
    for callee, position in ir.known {
        // The callee's own model says which fields and flags it uses. Its proof can use
        // the proofs of functions that stand before it in the list.
        var own = Facts { flags: [], fields: [], cleared_bytes: [], known: [], .. };
        var model: u8[>..] = [];
        let view = IR { nodes: ir.nodes, tokens: ir.tokens, symbols: ir.symbols, types: ir.types, literals: ir.literals, reports: ir.reports,
                        steps: callee.steps, known: ir.known[..position], same: ir.same };
        if same_position(view, ir.nodes[callee.function]) >= 0 {
            reject(ir, ir.nodes[callee.function], "a called function has a form without an answer");
        }
        emit_graph(view, callee.function, [], callee.general, uses, own, model);
        for value in own.flags { uses.push(Detail { callee.function, READS_FLAG, value }); }
        for value in own.fields { uses.push(Detail { callee.function, USES_FIELD, value }); }
        for value in own.cleared_bytes { uses.push(Detail { callee.function, CLEARS_BYTES, value }); }
        if own.byte_field >= 0 { uses.push(Detail { callee.function, WRITES_BYTES, own.byte_field }); }
        if own.stored_bytes >= 0 { uses.push(Detail { callee.function, STORES_BYTES, own.stored_bytes }); }
    }
    emit_graph(ir, root, [], general, uses, facts, draft);
    if facts.flags.len == 0 && facts.known.len == 0 { out.append(draft); return; }
    var shared: i64[>..] = [];
    for callee in facts.known { shared.push(-1 - callee); }
    shared.append(facts.flags);
    var observed = Facts { flags: [], fields: [], cleared_bytes: [], known: [], .. };
    emit_graph(ir, root, shared, general, uses, observed, out);
}

// Parameter order follows the declaration, including when different
// callees use different subsets of the fields. An embedded record
// contributes its own fields in place. The trace of the outer record is
// one more field after the declared ones. Signed arithmetic of a field
// writer reads an i64 field as its 64-bit pattern.
recursive fn record_inputs(ir: IR, ty: i64, fields: const i64[:], byte_field: i64, stored_bytes: i64, cleared_bytes: const i64[:], memory: bool,
                           first: i64, out: u8[>..]&, args: u8[>..]&, trace: i64 = -1, masked: bool = false) -> i64 {
    var i = first;
    if ir.types[ty].kind == 5 {
        if i != 0 { out.append(", "); }
        let bytes = ir.types[ty].element == U8;
        out.append(str("+p", i, if bytes { ": List<&2, Nat>" } else { ": List<&2, List<&2, Nat>>" }));
        args.append(str("S.put(0n, S.", if bytes { "view" } else { "table" }, "(p", i, "), S.blank())"));
        return i + 1;
    }
    if ty == BOOL || scalar_element(ty) {
        if i != 0 { out.append(", "); }
        out.append(str("+p", i, ": ", bend_type(ty, memory)));
        let convert = if ty == BOOL { "bit" } else if masked && (ty == I64 || ty == U64) { "word64" } else { "word" };
        args.append(str("S.put(0n, S.", convert, "(p", i, "), S.blank())"));
        return i + 1;
    }
    var close = 0;
    var ordinal = 0;
    var id = ir.types[ty].first;
    while id >= 0 {
        var used = false;
        for referenced in fields { if referenced == id { used = true; } }
        let field = ir.nodes[id];
        if used {
            args.append(str("S.put(", ordinal, "n, "));
            if ir.types[field.ty].kind == 8 {
                i = record_inputs(ir, field.ty, fields, byte_field, stored_bytes, cleared_bytes, memory, i, out, args, -1, masked);
            } else {
                if i != 0 { out.append(", "); }
                let row = row_type(ir, field.ty);
                var view = (row == U8 || field.ty == BYTES) && id != stored_bytes;
                // The rows of a byte array that is cleared take the place of its view.
                for cleared in cleared_bytes { if cleared == id { view = false; } }
                let kind = if view { "List<&2, Nat>" }
                           else if row >= 0 { "List<&2, List<&2, Nat>>" }
                           else { bend_type(field.ty, memory) };
                out.append(str("+p", i, ": ", kind));
                let convert = if id == byte_field { "buffer" } else if view { "view" } else if row >= 0 { "table" }
                              else if field.ty == BOOL { "bit" }
                              else if masked && (field.ty == I64 || field.ty == U64) { "word64" } else { "word" };
                args.append(str("S.", convert, "(p", i, ")"));
                i += 1;
            }
            args.append(", ");
            close += 1;
        }
        id = field.next;
        ordinal += 1;
    }
    id = ir.types[ty].first;
    while id >= 0 {
        let holder = ir.nodes[id];
        let stored = if ir.types[holder.ty].kind == 7 { ir.types[holder.ty].element } else { holder.ty };
        var inner = if ir.types[stored].kind == 8 { ir.types[stored].first } else { -1 };
        var key = ordinal;
        while inner >= 0 {
            var used = false;
            for referenced in fields { if referenced == -2 - inner - id * ir.nodes.len { used = true; } }
            if used {
                if i != 0 { out.append(", "); }
                let row = row_type(ir, ir.nodes[inner].ty);
                let kind = if row == U8 { "List<&2, Nat>" }
                           else if row >= 0 { "List<&2, List<&2, Nat>>" }
                           else { bend_type(ir.nodes[inner].ty, memory) };
                out.append(str("+p", i, ": ", kind));
                let convert = if row == U8 { "view" } else if row >= 0 { "table" }
                              else if ir.nodes[inner].ty == BOOL { "bit" } else { "word" };
                args.append(str("S.put(", key, "n, S.", convert, "(p", i, "), "));
                i += 1;
                close += 1;
            }
            key += 1;
            inner = ir.nodes[inner].next;
        }
        id = holder.next;
    }
    args.append(if trace < 0 { "S.blank()" } else { str("S.put(", trace, "n, S.bit(True{}), S.blank())") });
    for k in close { args.push(')'); }
    return i;
}

// The position of a parameter given by its node.
fn position(ir: IR, f: Node, wanted: i64) -> i64 {
    var id = f.first;
    var at = 0;
    while id >= 0 && id != wanted { id = ir.nodes[id].next; at++; }
    return at;
}

// The helper of a mutually recursive query, with the child query as its
// argument. It has no loop of its own.
fn emit_helper(ir: IR, index: i64, start: i64, work: Work&, out: u8[>..]&) {
    var query: u8[>..] = [];
    query.append(out[start..]);
    out.resize(start, 0);
    var inner = Work { constants: [], scans: [], ordinal: work.ordinal, stages: work.stages, indexed: [], inner: [], back: index, frames: [], text: [],
                       pending: [], fields: [], flags: [], shared: [], byte_reads: [], passes: [], resumes: [], lifted: [], given: [], .. };
    emit_function(ir, work.helper, inner, out);
    if inner.scans.len != 0 || inner.indexed.len != 0 || inner.frames.len != 0 || inner.fold >= 0 ||
       inner.search >= 0 || inner.nested_child >= 0 || inner.constants.len != 0 ||
       inner.flags.len != 0 || inner.byte_reads.len != 0 || inner.stages != work.stages {
        reject(ir, ir.nodes[work.helper], "expected a plain helper of a recursive query");
    }
    out.append(query);
    if inner.arithmetic { work.arithmetic = true; }
    if inner.memory { work.memory = true; }
    work.fields.append(inner.fields);
    for callee in inner.pending {
        var seen = false;
        for old in work.pending { if old == callee { seen = true; } }
        if !seen { work.pending.push(callee); }
    }
}

// What a call graph reads and writes: module flags, fields of its records,
// how it uses their bytes, and the callees with their own proof.
// One fact about a callee with its own proof.
struct Detail { owner: i64, kind: i64, value: i64 }
let READS_FLAG = 0;
let USES_FIELD = 1;
let WRITES_BYTES = 2;
let STORES_BYTES = 3;
let CLEARS_BYTES = 4;

root struct Facts {
    flags: i64[>..], fields: i64[>..], byte_field: i64 = -1, stored_bytes: i64 = -1, cleared_bytes: i64[>..], known: i64[>..]
}

fn emit_graph(ir: IR, root: i64, shared: const i64[:], general: bool, uses: const Detail[:], facts: Facts&, out: u8[>..]&) {
    let f = ir.nodes[root];
    var defs: Definition[>..] = [];
    for i in ir.nodes.len { defs.push(Definition { .. }); }
    var stack: i64[>..] = [root];
    var ordinal = 0;
    var stages = 0;
    var bodies: u8[>..] = [];
    var aliases: u8[>..] = [];
    var memory = false;
    var arithmetic = false;
    var field_writer = false;
    var row_argument = -1;
    var byte_field = -1;
    var stored_bytes = -1;
    var byte_reads: i64[>..] = [];
    var cleared_bytes: i64[>..] = [];
    var sequence = false;
    var procedure = false;
    var trace = -1;
    var imports_rows = false;
    var initial_groups = false;
    var initial_power = false;
    var initial_magnitude = false;
    var given: Same[>..] = [];
    var order: i64[>..] = [];
    var fields: i64[>..] = [];
    var passes: i64[>..] = [];
    out.append("import Base\nimport ./Semantics.bend as S\n\n");
    while stack.len > 0 {
        let index = stack.pop();
        if index < 0 {
            order.push(-1 - index);
            defs[-1 - index].emitted = true;
            continue;
        }
        if defs[index].emitted { continue; }
        if defs[index].start >= 0 { reject(ir, ir.nodes[index], "recursive call graph"); }
        let own = if index == root { -1 } else { known_reading(ir, index) };
        if own >= 0 {
            defs[index].start = bodies.len;
            emit_known(ir, ir.known[own], uses, shared, bodies);
            defs[index].end = bodies.len;
            for u in uses {
                if u.owner != index { continue; }
                if u.kind == READS_FLAG { collect_flag(facts.flags, u.value); }
                else if u.kind == USES_FIELD { fields.push(u.value); }
                else if u.kind == CLEARS_BYTES { cleared_bytes.push(u.value); }
                else if u.kind == WRITES_BYTES {
                    if byte_field >= 0 && byte_field != u.value { reject(ir, ir.nodes[index], "different output field"); }
                    byte_field = u.value;
                } else {
                    if stored_bytes >= 0 && stored_bytes != u.value { reject(ir, ir.nodes[index], "stores to different byte tables"); }
                    stored_bytes = u.value;
                }
            }
            if takes_bytes(ir, ir.nodes[index]) { memory = true; }
            collect_flag(facts.known, index);
            stack.push(-1 - index);
            continue;
        }
        // A record procedure reads the loops of its queries like any general loop.
        let queried = ir.steps && index != root && ir.nodes[index].left >= 0 && general_loop(ir, ir.nodes[index]) && written_slot(ir, ir.nodes[index]) < 0;
        var work = Work { constants: [], scans: [], ordinal: ordinal, stages: stages, indexed: [], inner: [], frames: [], general: general || queried, text: [], pending: [], fields: [], cleared_bytes: [], flags: [], shared: [], byte_reads: [], passes: [], resumes: [], lifted: [], given: [], .. };
        for callee in passes { if callee == index { work.passed = true; } }
        if ir.steps { for s in ir.same { if s.function == index { work.same_field = if index == root { s.field } else { -1 }; } } }
        for s in given { if s.function == index { work.same_field = s.field; } }
        if work.general && index != root {
            work.root = root;
            work.loop_caller = root;
            var call = call_of(ir, f.right, ir.nodes[index].symbol);
            if call < 0 {
                // A helper can pass its own slice to a comparison. The
                // nearest closing marker on the stack names that helper.
                var at = stack.len;
                while at > 0 {
                    at -= 1;
                    if stack[at] >= 0 { continue; }
                    work.loop_caller = -1 - stack[at];
                    call = call_of(ir, ir.nodes[work.loop_caller].right, ir.nodes[index].symbol);
                    break;
                }
            }
            work.given_first = if call >= 0 { ir.nodes[call].first } else { -1 };
        }
        ordinal++;
        work.shared.append(shared);
        work.sequence = sequence;
        work.procedure = procedure;
        defs[index].start = bodies.len;
        emit_function(ir, index, work, bodies);
        stages = work.stages;
        if work.framed { emit_helper(ir, index, defs[index].start, work, bodies); }
        if index == root { row_argument = work.row_argument; byte_field = work.byte_field; sequence = work.sequence; procedure = work.procedure; trace = work.trace; field_writer = work.field_writer; }
        // A callee can hold the only writes to the byte field of the record.
        if ir.steps && work.byte_field >= 0 {
            if byte_field >= 0 && byte_field != work.byte_field { reject(ir, ir.nodes[index], "different output field"); }
            byte_field = work.byte_field;
        }
        if work.stored_bytes >= 0 {
            if stored_bytes >= 0 && stored_bytes != work.stored_bytes { reject(ir, ir.nodes[index], "stores to different byte tables"); }
            stored_bytes = work.stored_bytes;
        }
        byte_reads.append(work.byte_reads);
        cleared_bytes.append(work.cleared_bytes);
        passes.append(work.passes);
        if work.row_push { imports_rows = true; }
        if work.initial_groups { initial_groups = true; }
        if work.initial_power { initial_power = true; }
        if work.initial_magnitude { initial_magnitude = true; }
        defs[index].end = bodies.len;
        if work.memory { memory = true; }
        if work.arithmetic { arithmetic = true; }
        fields.append(work.fields);
        for sym in work.flags { collect_flag(facts.flags, sym); }
        stack.push(-1 - index);
        for s in work.given {
            for old in given {
                if old.function == s.function && old.field != s.field { reject(ir, ir.nodes[index], "calls that pass different tables of a record"); }
            }
            given.push(s);
        }
        for callee, i in work.pending {
            stack.push(callee);
            if index == root { emit_alias(ir, shared, callee, i, aliases); }
        }
    }

    for field in byte_reads {
        if field == stored_bytes && field >= 0 { reject(ir, ir.nodes[root], "expected a byte table that is only stored"); }
        for cleared in cleared_bytes { if field == cleared { reject(ir, ir.nodes[root], "expected a byte table that is only cleared"); } }
    }
    facts.fields.append(fields);
    facts.byte_field = byte_field;
    facts.stored_bytes = stored_bytes;
    facts.cleared_bytes.append(cleared_bytes);
    if imports_rows { out.append("import ./RowPush.bend as R\n\n"); }
    if initial_power {
        out.append("def initial_power(n: Nat, power: Nat) -> Nat:\n  match n:\n    case 0n: power\n    case 1n+k: power\n\n");
    }
    if initial_magnitude {
        out.append("def initial_magnitude(n: Nat, group: Nat) -> Nat:\n  match n:\n    case 0n: group\n    case 1n+k: group\n\n");
    }
    if initial_groups {
        out.append("def initial_groups(n: Nat, groups: List<&2,Nat>) -> List<&2,Nat>:\n  match n:\n    case 0n: groups\n    case 1n+k: groups\n\n");
    }
    for index in order {
        let item = defs[index];
        out.append(bodies[item.start..item.end]);
    }
    out.append(aliases);
    out.append("def run(");
    var args: u8[>..] = [];
    var i = 0;
    var id = f.first;
    // The inputs list the fields of every record before the other
    // parameters, wherever the records stand in the declaration.
    var records: u8[>..] = [];
    var ends: i64[>..] = [];
    while id >= 0 {
        let ty = ir.nodes[id].ty;
        if ir.steps && position(ir, f, id) == same_position(ir, f) { id = ir.nodes[id].next; continue; }
        if projected(ir, ty) && !growth_loop(ir, f) || read_value(ir, f, ir.nodes[id]) {
            i = record_inputs(ir, if value_record(ir, ty) { ty } else { ir.types[ty].element }, fields, byte_field, stored_bytes, cleared_bytes, memory, i, out, records, trace,
                              arithmetic && field_writer);
            ends.push(records.len);
        }
        id = ir.nodes[id].next;
    }
    var taken = 0;
    var copied = 0;
    id = f.first;
    while id >= 0 {
        let ty = ir.nodes[id].ty;
        if ir.steps && position(ir, f, id) == same_position(ir, f) { id = ir.nodes[id].next; continue; }
        if id != f.first { args.append(", "); }
        if projected(ir, ty) && !growth_loop(ir, f) || read_value(ir, f, ir.nodes[id]) {
            args.append(records[copied..ends[taken]]);
            copied = ends[taken];
            taken += 1;
            id = ir.nodes[id].next;
            continue;
        }
        if i > 0 { out.append(", "); }
        if id == row_argument {
            var field = ir.types[ty].first;
            var count = 0;
            while field >= 0 {
                if ir.nodes[field].kind != N_FIELD { reject(ir, f, "invalid row argument field"); }
                count++;
                field = ir.nodes[field].next;
            }
            out.append(str("+p", i, ": List<&2, Nat>"));
            args.append(str("S.by_value(", count, "n, p", i, ")"));
            i += 1;
            id = ir.nodes[id].next;
            continue;
        }
        if buffer_type(ir, ty) && reads_records(ir, f) {
            out.append(str("+p", i, ": List<&2, Nat>"));
            args.append(str("S.buffer(p", i, ")"));
            i += 1;
            id = ir.nodes[id].next;
            continue;
        }
        if buffer_type(ir, ty) || growth_loop(ir, f) && id == f.first {
            if i != 0 { reject(ir, f, "only one leading reference is supported"); }
            let member = if projected(ir, ty) { growth_member(ir, f) } else { -1 };
            let array = if member >= 0 { ir.nodes[member].ty } else { ty };
            let elem = ir.types[ir.types[array].element].element;
            if ir.types[elem].kind == 8 {
                out.append("+p0: List<&2, List<&2, Nat>>");
                args.append("S.table(p0)");
            } else {
                out.append("+p0: List<&2, Nat>");
                args.append("S.buffer(p0)");
            }
            i = 1;
            id = ir.nodes[id].next;
            continue;
        }
        if cursor_type(ir, ty) {
            if i != 0 { reject(ir, f, "only one leading reference is supported"); }
            out.append("+p0: List<&2, Nat>, +p1: Nat");
            args.append("S.cursor(p0, p1)");
            i = 2;
            id = ir.nodes[id].next;
            continue;
        }
        if integer_slice(ir.types[ty]) || row_slice(ir, ty) || (word_loan(ir.types[ty]) && writes_loan(ir, f)) ||
           (id == f.first && text_query(ir, f)) {
            out.append(str("+p", i, ": List<&2, List<&2, Nat>>"));
            args.append(str("S.table(p", i, ")"));
            i += 1;
            id = ir.nodes[id].next;
            continue;
        }
        if (writer(ir, f) || ty != BYTES) && byte_slice(ir.types[ty]) {
            out.append(str("+p", i, ": List<&2, Nat>"));
            args.append(str("S.view(p", i, ")"));
            i += 1;
            id = ir.nodes[id].next;
            continue;
        }
        let cell = word_reference(ir, ty) && word_cell(ir, f) >= 0;
        let value_type = if cell { I64 } else if (link_mode(ir, f) == 1 || slice_groups(ir, f)) && ir.types[ty].kind == 7 { I64 } else { ty };
        out.append(str("+p", i, ": ", bend_type(value_type, memory)));
        let convert = if ty == BOOL { "bit" } else if ty == I8 { "i8" } else if ty == I16 { "i16" }
            else if ty == F32 { "f32" } else if ty == F64 { "f64" } else if ty == BYTES {
            if memory { "view" } else { "extent" }
        } else if (cell || ty == I64 || ty == U64) && (has_loop(ir, f) || arithmetic || growth_loop(ir, f)) {
            "word64"
        } else if (ty == I32 || ty == U32) && (mixed_record(ir, f) ||
                   (general || ir.steps) && f.left < 0 && contains_loop(ir, f.right) || general && writes_in_loops(ir, f)) {
            // A stored 32-bit argument has to be the word that reaches memory.
            "word32"
        } else { "word" };
        args.append(str("S.", convert, "(p", i, ")"));
        i += 1;
        id = ir.nodes[id].next;
    }
    for sym, j in shared {
        if i > 0 { out.append(", "); }
        if f.first >= 0 || j > 0 { args.append(", "); }
        out.append(str("+p", i, if sym < 0 { ": S.Atom" } else { ": Bool" }));
        args.append(str("p", i));
        i += 1;
    }
    let predicate = f.left >= 0 && !procedure && !(general && writes_in_loops(ir, f)) && !stateful(ir, f) && !returns_receiver(ir, f) && answer_slot(ir, f) < 0 &&
                    ir.nodes[f.left].ty == BOOL && ir.nodes[f.left].next < 0;
    out.append(if predicate { ") -> Maybe<&2, Bool>:\n  S.predicate(" } else { ") -> S.Value:\n  " });
    out.append(str("fn", root, "(")); out.append(args); out.push(')');
    if predicate { out.push(')'); }
    out.push(10);
}

fn known_reading(ir: IR, function: i64) -> i64 {
    for k, i in ir.known { if k.function == function { return i; } }
    return -1;
}

fn has_use(uses: const Detail[:], owner: i64, kind: i64, value: i64) -> bool {
    for u in uses { if u.owner == owner && u.kind == kind && u.value == value { return true; } }
    return false;
}

fn takes_bytes(ir: IR, f: Node) -> bool {
    var id = f.first;
    while id >= 0 {
        if ir.nodes[id].ty == BYTES { return true; }
        id = ir.nodes[id].next;
    }
    return false;
}

// Read `12:+34:=56`: the selected function, then each callee with its own proof.
fn read_known(names: const u8[:], known: Known[>..]&) -> const u8[:] {
    var first = names.len;
    var start = 0;
    for i in names.len + 1 {
        if i < names.len && names[i] != ':' { continue; }
        if first == names.len && start == 0 {
            first = i;
        } else {
            var at = start;
            let general = at < i && names[at] == '+';
            let steps = at < i && names[at] == '=';
            if general || steps { at += 1; }
            var id = 0;
            if at == i || i - at > 12 { fail("invalid callee"); }
            while at < i {
                if names[at] < '0' || names[at] > '9' { fail("invalid callee"); }
                id = id * 10 + (names[at] - '0') as i64;
                at += 1;
            }
            known.push(Known { id, general, steps });
        }
        start = i + 1;
    }
    return names[..first];
}

fn exclusive_reference(ir: IR, ty: i64) -> bool {
    return ty >= 0 && ir.types[ty].kind == 7 && (ir.types[ty].flags & 4) == 0;
}

// A parameter whose changes are collected, and the field of the first
// function's record that it borrows. It is -1 for the record itself.
struct Lent { body: i64, param: i64, field: i64 }

// The field behind a place inside a parameter, or -2 for another place.
// It is -1 for the whole parameter.
fn changed_field(ir: IR, place: i64, lent: Lent) -> i64 {
    let param = ir.nodes[lent.param];
    var id = place;
    var held = -1;
    while id >= 0 && (ir.nodes[id].kind == N_UNARY || ir.nodes[id].kind == N_MEMBER || ir.nodes[id].kind == N_INDEX ||
                      ir.nodes[id].kind == N_SLICE) && ir.nodes[id].left >= 0 {
        if ir.nodes[id].kind == N_MEMBER { held = ir.nodes[id].symbol; }
        id = ir.nodes[id].left;
    }
    if id < 0 || ir.nodes[id].kind != N_NAME || ir.nodes[id].symbol != param.symbol { return -2; }
    if lent.field >= 0 { return lent.field; }
    let item = ir.types[ir.types[param.ty].element];
    // A borrowed array or number is a record with one field.
    if item.kind != 8 { return 0; }
    if held < 0 { return -1; }
    var field = item.first;
    var ordinal = 0;
    while field >= 0 && field != held { field = ir.nodes[field].next; ordinal++; }
    if field < 0 { reject(ir, ir.nodes[place], "a called function changes an unknown field"); }
    return ordinal;
}

// The fields of one parameter that a function may change, by its syntax:
// those with a place inside that is assigned, or passed to a function that
// may write it, also through further calls.
fn written_fields(ir: IR, f: Node, param: i64, found: i64[>..]&) {
    var paths: Lent[>..] = [];
    paths.push(Lent { f.right, param, -1 });
    var next = 0;
    while next < paths.len {
        let lent = paths[next];
        next++;
        var todo: i64[>..] = [lent.body];
        while todo.len > 0 {
            let id = todo.pop();
            if id < 0 { continue; }
            let n = ir.nodes[id];
            for part in [n.next, n.left, n.right, n.third, n.first] { todo.push(part); }
            var place = -1;
            if n.kind == N_ASSIGN { place = n.left; }
            // A name for a place that can be written later.
            if n.kind == N_VARIABLE && exclusive_reference(ir, n.ty) { place = n.right; }
            if n.kind == N_FOR {
                var name = n.first;
                while name >= 0 {
                    if exclusive_reference(ir, ir.nodes[name].ty) { place = n.left; }
                    name = ir.nodes[name].next;
                }
            }
            let target = if n.kind == N_CALL && n.symbol >= 0 { ir.symbols[n.symbol].declaration } else { -1 };
            if n.kind == N_CALL && target < 0 && !length_builtin(ir, n) { place = n.first; }
            if place >= 0 {
                let field = changed_field(ir, place, lent);
                if field == -1 { reject(ir, n, "a called function replaces a whole record"); }
                if field >= 0 { collect_flag(found, field); }
            }
            if target < 0 { continue; }
            var arg = n.first;
            var formal = if ir.nodes[target].kind == N_FUNCTION { ir.nodes[target].first } else { -1 };
            while arg >= 0 {
                if exclusive_reference(ir, if formal >= 0 { ir.nodes[formal].ty } else { ir.nodes[arg].ty }) {
                    let field = changed_field(ir, arg, lent);
                    if field != -2 {
                        if formal < 0 || ir.nodes[target].right < 0 { reject(ir, n, "a called function has a form without an answer"); }
                        let path = Lent { ir.nodes[target].right, formal, field };
                        var seen = false;
                        for old in paths { if old.body == path.body && old.param == path.param && old.field == path.field { seen = true; } }
                        if !seen { paths.push(path); }
                    }
                }
                arg = ir.nodes[arg].next;
                if formal >= 0 { formal = ir.nodes[formal].next; }
            }
        }
    }
}

// A call of a function with its own proof. The caller's model looks the
// answer up in a list that is an input of the whole program, and puts the
// changed fields into the record that it lent.
fn emit_known(ir: IR, callee: Known, uses: const Detail[:], shared: const i64[:], out: u8[>..]&) {
    let f = ir.nodes[callee.function];
    if f.left >= 0 && (ir.nodes[f.left].next >= 0 || !answer_number(ir.nodes[f.left].ty)) {
        reject(ir, f, "a called function has a form without an answer");
    }
    out.append(str("def fn", callee.function, "("));
    var given: u8[>..] = [];
    var changed: i64[>..] = [];
    var written = -1;
    var buffer = false;
    var count = 0;
    var id = f.first;
    while id >= 0 {
        let p = ir.nodes[id];
        if count > 0 { out.append(", "); }
        out.append(str("+v", count, ": S.Value"));
        given.append("S.apply(~S.pair, ");
        if projected(ir, p.ty) {
            var used: i64[>..] = [];
            let item = ir.types[ir.types[p.ty].element];
            if item.kind == 8 {
                var field = item.first;
                var ordinal = 0;
                while field >= 0 {
                    if has_use(uses, callee.function, USES_FIELD, field) { collect_flag(used, ordinal); }
                    field = ir.nodes[field].next;
                    ordinal++;
                }
            } else { used.push(0); }
            for k in used { given.append(str("S.put(", k, "n, S.argument(S.member(v", count, ", ", k, "n)), ")); }
            given.append("S.blank()");
            for k in used.len { given.push(')'); }
            if ir.types[p.ty].flags == 0 {
                var found: i64[>..] = [];
                written_fields(ir, f, id, found);
                var seen: i64[>..] = [];
                for k in found {
                    // One statement at a time, a proof doesn't look at a field that only changes
                    // behind an error report. Such an input has no answer.
                    if callee.steps && item.kind == 8 && !has_use(uses, callee.function, USES_FIELD, member_at(ir, item, k)) { continue; }
                    seen.push(k);
                }
                if seen.len > 0 {
                    if written >= 0 { reject(ir, f, "a called function changes no single record"); }
                    written = count;
                    for k in seen { changed.push(k); }
                }
            }
        } else {
            // A writer of one buffer gets the bytes so far and numbers. Its answer is the whole buffer.
            if count == 0 && buffer_type(ir, p.ty) { buffer = true; }
            else if !answer_number(p.ty) && (buffer || p.ty != BYTES && !(p.ty == I8 && ir.steps)) { reject(ir, p, "a called function has a form without an answer"); }
            given.append(str(if count == 0 && buffer { "S.contents(v" } else { "S.argument(v" }, count, ")"));
        }
        given.append(", ");
        id = p.next;
        count++;
    }
    for u in uses {
        if u.owner == callee.function && u.kind == USES_FIELD && u.value < 0 {
            reject(ir, f, "a called function uses a part that an answer has no form for");
        }
    }
    flag_args(shared, count > 0, true, out);
    var pairs = count;
    for u in uses {
        if u.owner == callee.function && u.kind == READS_FLAG {
            given.append(str("S.apply(~S.pair, S.argument(S.bit(g", u.value, ")), "));
            pairs++;
        }
    }
    given.append("S.blank()");
    for i in pairs { given.push(')'); }
    if buffer && (f.left >= 0 || written >= 0) { reject(ir, f, "a called function has a form without an answer"); }
    let number = if buffer { "S.Octets{}" } else if f.left < 0 { "" } else if ir.nodes[f.left].ty == BOOL { "S.Truth{}" } else { "S.Numeral{}" };
    if written < 0 {
        if f.left < 0 && !buffer { reject(ir, f, "a called function changes no single record"); }
        out.append(") -> S.Value:\n  ");
        for i in count { out.append(str("S.seq(v", i, ", ")); }
        out.append(str("S.answered(", number, ", S.Good{a", callee.function, "}, "));
        out.append(given);
        out.push(')');
        for i in count { out.push(')'); }
        out.append("\n\n");
        return;
    }
    out.append(") -> S.Value:\n  ");
    // Every argument is computed before the call, also one that nothing reads.
    for i in count { out.append(str("S.seq(v", i, ", ")); }
    out.append("S.chain(S.answered(");
    if f.left >= 0 { out.append(str("S.Joint{", number, ", ")); }
    let record = ir.types[parameter(ir, f, written).ty].element;
    for k in changed { out.append(str("S.Part{", k, "n, ", answer_shape(ir, f, record, k, uses), ", ")); }
    out.append("S.Nothing{}");
    for k in changed.len { out.push('}'); }
    if f.left >= 0 { out.push('}'); }
    out.append(str(", S.Good{a", callee.function, "}, "));
    out.append(given);
    let whole = count;
    out.append(str("), +v", whole, " => "));
    var close = 1;
    if f.left >= 0 {
        out.append(str("S.chain(S.second(v", whole, "), +v", whole + 1, " => "));
        close++;
    }
    for k in changed {
        out.append(str("S.chain(S.update(S.member(v", if f.left >= 0 { whole + 1 } else { whole }, ", ", k, "n), v", written, ", ", k, "n), +v",
                       written, " => "));
        close++;
    }
    out.append(if f.left >= 0 { str("S.apply(~S.pair, S.first(v", whole, "), v", written, ")") } else { str("v", written) });
    for i in close + count { out.push(')'); }
    out.append("\n\n");
}

// The numbers that such a function may take and return.
fn answer_number(ty: i64) -> bool { return ty == BOOL || (ty >= I32 && ty <= U64); }

// The declaration of a record's field at a position.
fn member_at(ir: IR, item: Type, wanted: i64) -> i64 {
    var field = item.first;
    for k in wanted { field = ir.nodes[field].next; }
    return field;
}

// The form of one changed field in an answer.
fn answer_shape(ir: IR, f: Node, record: i64, wanted: i64, uses: const Detail[:]) -> const u8[:] {
    let item = ir.types[record];
    if item.kind != 8 { return if item.kind == 5 { "S.Listing{}" } else if record == BOOL { "S.Truth{}" } else { "S.Numeral{}" }; }
    let field = member_at(ir, item, wanted);
    let root = ir.symbols[f.symbol].declaration;
    if !has_use(uses, root, USES_FIELD, field) { reject(ir, f, "a called function changes an unknown field"); }
    if has_use(uses, root, WRITES_BYTES, field) { return "S.Octets{}"; }
    if row_type(ir, ir.nodes[field].ty) >= 0 { return "S.Listing{}"; }
    return if ir.nodes[field].ty == BOOL { "S.Truth{}" } else { "S.Numeral{}" };
}
