import ir;
import variables;
import names;

// Read the fields of a record that is stored inside another one as fields of
// the outer record. `m.batch.active` lies at a fixed place of `m`, since
// records have no gaps between their fields. This puts the inner fields in
// place of `batch` and turns each use into a member of the outer record.
// Only the functions that `root` can reach change.

struct TypeEdit { at: i64, old: Ty }

// Whether a type is a record without arrays of its own, so that its fields lie one after the other.
fn plain_record(nodes: const Node[:], types: const Ty[:], ty: i64) -> bool {
    return types[ty].kind == K_RECORD && (nodes[types[ty].declaration].flags & F_ROOT) == 0;
}

// Put copies of the fields of the record in `field` in its place. The answer
// has the copy of each, in their order.
fn spread_field(nodes: Node[>..]&, symbols: Symbol[>..]&, types: Ty[>..]&, holder: i64, field: i64,
                edits: NodeEdit[>..]&, type_edits: TypeEdit[>..]&) -> i64 {
    let old = nodes[field];
    let first = nodes.len;
    var part = nodes[types[old.ty].declaration].first;
    while part >= 0 {
        var copy = nodes[part];
        part = copy.next;
        symbols.push(Symbol { flags: symbols[copy.symbol].flags, declaration: nodes.len, name: symbols[copy.symbol].name });
        copy.symbol = symbols.len - 1;
        copy.integer += old.integer;
        copy.next = if part >= 0 { nodes.len + 1 } else { old.next };
        nodes.push(copy);
    }
    let declaration = types[holder].declaration;
    var outer = nodes[declaration];
    if outer.first == field {
        outer.first = first;
        change(nodes, edits, declaration, outer);
        type_edits.push(TypeEdit { at: holder, old: types[holder] });
        types[holder].first = first;
        return first;
    }
    var at = outer.first;
    while nodes[at].next != field { at = nodes[at].next; }
    var before = nodes[at];
    before.next = first;
    change(nodes, edits, at, before);
    return first;
}

// Without such a use nothing changes and the answer is false.
fn add_inner_fields(nodes: Node[>..]&, symbols: Symbol[>..]&, types: Ty[>..]&, root: i64,
                    edits: NodeEdit[>..]&, type_edits: TypeEdit[>..]&) -> bool {
    var reached: FunctionNode[>..] = [];
    reached_nodes(nodes, symbols, root, reached);
    // The member that reads a field of each member, and the fields with a use as a whole.
    var reader: i64[>..] = []; var whole: bool[>..] = []; var used: bool[>..] = [];
    let count = nodes.len;
    for i in 0..count { reader.push(-1); whole.push(false); used.push(false); }
    for r in reached {
        let n = nodes[r.id];
        if n.kind == N_MEMBER && nodes[n.left].kind == N_MEMBER { reader[n.left] = r.id; }
    }
    for r in reached {
        let n = nodes[r.id];
        if n.kind != N_MEMBER || types[n.ty].kind != K_RECORD { continue; }
        used[n.symbol] = true;
        // In a chain only the outermost record goes.
        if reader[r.id] < 0 || n.coerced >= 0 || nodes[n.left].kind == N_MEMBER || !plain_record(nodes, types, n.ty) || !plain_record(nodes, types, nodes[n.left].ty) {
            whole[n.symbol] = true;
        }
    }
    var found = false;
    for field in 0..count {
        if !used[field] || whole[field] { continue; }
        found = true;
        var first = -1;
        for r in reached {
            let n = nodes[r.id];
            if n.kind != N_MEMBER || n.symbol != field || r.id >= count { continue; }
            if first < 0 { first = spread_field(nodes, symbols, types, nodes[n.left].ty, field, edits, type_edits); }
            var use = nodes[reader[r.id]];
            var part = nodes[types[n.ty].declaration].first;
            var copy = first;
            while part != use.symbol { part = nodes[part].next; copy += 1; }
            use.symbol = copy;
            use.left = n.left;
            change(nodes, edits, reader[r.id], use);
        }
    }
    return found;
}

fn restore_types(types: Ty[>..]&, type_edits: TypeEdit[>..]&) {
    while type_edits.len > 0 {
        let e = type_edits.pop();
        types[e.at] = e.old;
    }
}
