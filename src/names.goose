import ir;
import variables;

// Read a name for a slice of a record as the slice itself. In
// `let tokens = c.tokens;` each use of the name means the same as `c.tokens`,
// as long as nothing stores to that field or to its whole record. The
// declaration goes, and each use becomes the field with nodes of its own.
// Only the functions that `root` can reach change.

let K_SLICE = 6;
let K_REFERENCE = 7;
let K_RECORD = 8;
let N_MULTIPLE = 51;

struct FunctionNode { function: i64, id: i64 }

// Whether a declaration gives an unchanging name to a slice in a field of a record parameter.
fn names_field(nodes: const Node[:], symbols: const Symbol[:], types: const Ty[:], d: Node) -> bool {
    if d.kind != N_VARIABLE || (d.flags & (F_VAR | F_MULTI)) != 0 || d.left >= 0 || d.right < 0 { return false; }
    let field = nodes[d.right];
    if field.kind != N_MEMBER || field.coerced >= 0 || field.ty != d.ty || types[d.ty].kind != K_SLICE { return false; }
    let base = nodes[field.left];
    if base.kind != N_UNARY || base.integer != DEREF { return false; }
    let name = nodes[base.left];
    return name.kind == N_NAME && name.symbol >= 0 && nodes[symbols[name.symbol].declaration].kind == N_PARAM;
}

// Whether a reached function stores to the field, through a reference to a slice, or to any
// whole record, since each can hold the one whose slice has a name.
fn field_changes(nodes: const Node[:], types: const Ty[:], reached: const FunctionNode[:], field: Node) -> bool {
    for r in reached {
        let n = nodes[r.id];
        if n.kind == N_MULTIPLE { return true; }
        if n.kind != N_ASSIGN { continue; }
        let to = nodes[n.left];
        let behind = if types[to.ty].kind == K_REFERENCE { types[to.ty].element } else { -1 };
        if types[if behind >= 0 { behind } else { to.ty }].kind == K_RECORD || behind == field.ty { return true; }
        if to.kind == N_MEMBER && to.symbol == field.symbol { return true; }
    }
    return false;
}

// The nodes of the body of each function that `root` can reach, itself included.
fn reached_nodes(nodes: const Node[:], symbols: const Symbol[:], root: i64, reached: FunctionNode[>..]&) {
    var functions: i64[>..] = [];
    functions.push(root);
    var at = 0;
    while at < functions.len {
        let f = functions[at];
        at += 1;
        var todo: i64[>..] = [];
        todo.push(nodes[f].right);
        while todo.len > 0 {
            let id = todo.pop();
            let n = nodes[id];
            reached.push(FunctionNode { function: f, id: id });
            // A block that the compiler has not parsed keeps a token on its left.
            if n.left >= 0 && n.kind != N_BLOCK { todo.push(n.left); }
            if n.right >= 0 { todo.push(n.right); }
            if n.third >= 0 { todo.push(n.third); }
            if n.first >= 0 { todo.push(n.first); }
            if n.next >= 0 { todo.push(n.next); }
            if n.kind != N_CALL || n.symbol < 0 { continue; }
            let target = symbols[n.symbol].declaration;
            if target < 0 || nodes[target].kind != N_FUNCTION || nodes[target].right < 0 { continue; }
            var seen = false;
            for g in functions { if g == target { seen = true; } }
            if !seen { functions.push(target); }
        }
    }
}

// Without such a name nothing changes and the answer is false.
fn replace_names(nodes: Node[>..]&, symbols: const Symbol[:], types: const Ty[:], root: i64, edits: NodeEdit[>..]&) -> bool {
    var reached: FunctionNode[>..] = [];
    reached_nodes(nodes, symbols, root, reached);
    var found = false;
    for r in reached {
        let d = nodes[r.id];
        if !names_field(nodes, symbols, types, d) || field_changes(nodes, types, reached, nodes[d.right]) { continue; }
        found = true;
        let field = nodes[d.right];
        for u in reached {
            if u.function != r.function { continue; }
            var n = nodes[u.id];
            if n.kind == N_NAME && n.symbol == d.symbol {
                nodes.push(nodes[nodes[field.left].left]);
                var base = nodes[field.left];
                base.left = nodes.len - 1;
                nodes.push(base);
                n.kind = N_MEMBER; n.token = field.token; n.symbol = field.symbol;
                n.integer = field.integer; n.aux = field.aux; n.left = nodes.len - 1;
                change(nodes, edits, u.id, n);
            }
            if n.first == r.id || n.next == r.id {
                if n.first == r.id { n.first = d.next; }
                if n.next == r.id { n.next = d.next; }
                change(nodes, edits, u.id, n);
            }
        }
    }
    return found;
}
