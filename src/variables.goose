import ir;

// Read the module variables as the fields of one root record. The compiler
// gives each a fixed address, and the code reaches it like a field. A function
// that uses one, itself or through a call, gets the record as a first
// parameter that its source does not show. This adds the record, the
// parameters and the arguments to the tables and turns each use into a member
// of the parameter. Only the functions that `root` can reach change.

let S_VARIABLE = 10;
let N_RECORD = 5;
let K_REF = 7;
let CONST_REF = 4;
let DEREF: i64 = 23;

struct NodeEdit { at: i64, old: Node }
struct TableSizes { nodes: i64, symbols: i64, types: i64 }
struct SharedCall { caller: i64, call: i64, target: i64 }
struct VariableUse { function: i64, name: i64 }

fn is_variable(nodes: const Node[:], symbols: const Symbol[:], id: i64) -> bool {
    if id < 0 || symbols[id].flags != S_VARIABLE || symbols[id].declaration < 0 { return false; }
    let d = nodes[symbols[id].declaration];
    return d.kind == N_VARIABLE && (d.flags & 257) == 257;
}

// The name at the start of a chain of members, elements and dereferences.
fn names_variable(nodes: const Node[:], symbols: const Symbol[:], id: i64) -> bool {
    var i = id;
    while nodes[i].kind == N_MEMBER || nodes[i].kind == N_INDEX || nodes[i].kind == N_UNARY { i = nodes[i].left; }
    return nodes[i].kind == N_NAME && is_variable(nodes, symbols, nodes[i].symbol);
}

fn writable(types: const Ty[:], ty: i64) -> bool {
    return ty >= 0 && types[ty].kind == K_REF && (types[ty].flags & CONST_REF) == 0;
}

fn call_writes(nodes: const Node[:], tokens: const Token[:], symbols: const Symbol[:], types: const Ty[:], call: Node, target: i64) -> bool {
    var formal = if target >= 0 { nodes[target].first } else { -1 };
    var arg = call.first;
    var position = 0;
    while arg >= 0 {
        // Without a body only the receiver of a method such as push changes.
        let writes = if formal >= 0 { writable(types, nodes[formal].ty) }
                     else { target < 0 && position == 0 && !tokens[call.token].len_name };
        if writes && names_variable(nodes, symbols, arg) { return true; }
        arg = nodes[arg].next;
        if formal >= 0 { formal = nodes[formal].next; }
        position += 1;
    }
    return false;
}

fn spread(sites: const SharedCall[:], found: bool[>..]&) {
    var more = true;
    while more {
        more = false;
        for s in sites {
            if found[s.target] && !found[s.caller] { found[s.caller] = true; more = true; }
        }
    }
}

fn change(nodes: Node[>..]&, edits: NodeEdit[>..]&, id: i64, node: Node) {
    edits.push(NodeEdit { at: id, old: nodes[id] });
    nodes[id] = node;
}

// Add the record to the tables. Without a use of a variable nothing changes
// and the answer is false.
fn add_variables(nodes: Node[>..]&, tokens: const Token[:], symbols: Symbol[>..]&, types: Ty[>..]&, root: i64, edits: NodeEdit[>..]&) -> bool {
    var seen: bool[>..] = []; var users: bool[>..] = []; var writers: bool[>..] = [];
    var i = 0;
    while i < nodes.len { seen.push(false); users.push(false); writers.push(false); i += 1; }
    var functions: i64[>..] = [];
    var sites: SharedCall[>..] = [];
    var uses: VariableUse[>..] = [];
    functions.push(root);
    seen[root] = true;
    var at = 0;
    while at < functions.len {
        let f = functions[at];
        at += 1;
        var todo: i64[>..] = [];
        todo.push(nodes[f].right);
        while todo.len > 0 {
            let id = todo.pop();
            let n = nodes[id];
            if n.left >= 0 && n.kind != N_BLOCK { todo.push(n.left); }
            if n.right >= 0 { todo.push(n.right); }
            if n.third >= 0 { todo.push(n.third); }
            if n.first >= 0 { todo.push(n.first); }
            if n.next >= 0 { todo.push(n.next); }
            if n.kind == N_NAME && is_variable(nodes, symbols, n.symbol) {
                uses.push(VariableUse { function: f, name: id });
                users[f] = true;
            } else if n.kind == N_ASSIGN {
                if names_variable(nodes, symbols, n.left) { writers[f] = true; }
            } else if n.kind == N_VARIABLE && n.right >= 0 && writable(types, n.ty) {
                if names_variable(nodes, symbols, n.right) { writers[f] = true; }
            } else if n.kind == N_CALL && n.symbol >= 0 {
                var target = symbols[n.symbol].declaration;
                if target >= 0 && (nodes[target].kind != N_FUNCTION || nodes[target].right < 0) { target = -1; }
                if target >= 0 {
                    sites.push(SharedCall { caller: f, call: id, target: target });
                    if !seen[target] { seen[target] = true; functions.push(target); }
                }
                if call_writes(nodes, tokens, symbols, types, n, target) { writers[f] = true; }
            }
        }
    }
    spread(sites, users);
    spread(sites, writers);
    if !users[root] { return false; }

    var fields: i64[>..] = [];
    let declaration = nodes.len;
    let record = types.len;
    let count = symbols.len;
    nodes.push(Node { kind: N_RECORD, token: nodes[root].token, ty: record, first: declaration + 1, flags: F_ROOT, .. });
    var s = 0;
    var total = 0;
    while s < count {
        fields.push(-1);
        if is_variable(nodes, symbols, s) {
            let d = nodes[symbols[s].declaration];
            fields[s] = nodes.len;
            symbols.push(Symbol { flags: 0, declaration: nodes.len, name: symbols[s].name });
            nodes.push(Node { kind: N_FIELD, token: d.token, ty: d.ty, symbol: symbols.len - 1, left: d.left, right: d.right,
                              next: nodes.len + 1, integer: 4 * total, .. });
            total += 1;
        }
        s += 1;
    }
    nodes[nodes.len - 1].next = -1;
    types.push(Ty { size: 4 * total, count: 0, declaration: declaration, array_kind: 0, storage: 0, kind: 8, first: declaration + 1, .. });
    types.push(Ty { size: 4, count: 0, array_kind: 0, storage: 0, kind: K_REF, element: record, flags: CONST_REF, .. });
    types.push(Ty { size: 4, count: 0, array_kind: 0, storage: 0, kind: K_REF, element: record, .. });

    var formals: i64[>..] = [];
    for f, k in functions {
        formals.push(-1);
        if !users[f] { continue; }
        let ty = if writers[f] { record + 2 } else { record + 1 };
        formals[k] = symbols.len;
        symbols.push(Symbol { flags: 4, declaration: nodes.len, name: nodes[f].token });
        nodes.push(Node { kind: N_PARAM, token: nodes[f].token, ty: ty, symbol: symbols.len - 1, next: nodes[f].first, .. });
        var changed = nodes[f];
        changed.first = nodes.len - 1;
        change(nodes, edits, f, changed);
    }
    for f, k in functions {
        if !users[f] { continue; }
        let ty = if writers[f] { record + 2 } else { record + 1 };
        let name = Node { kind: N_NAME, token: nodes[f].token, ty: ty, symbol: formals[k], aux: 1, integer: nodes[f].token, flags: 8448, .. };
        for u in uses {
            if u.function != f { continue; }
            nodes.push(name);
            nodes.push(Node { kind: N_UNARY, token: nodes[f].token, ty: record, left: nodes.len - 1, aux: record, integer: DEREF,
                              flags: (1 << 34) | 256, .. });
            var member = nodes[u.name];
            member.kind = N_MEMBER; member.symbol = fields[member.symbol]; member.left = nodes.len - 1;
            member.aux = -1; member.integer = 0;
            change(nodes, edits, u.name, member);
        }
        for c in sites {
            if c.caller != f || !users[c.target] { continue; }
            var argument = name;
            argument.flags = (1 << 35) | 8448;
            argument.next = nodes[c.call].first;
            nodes.push(argument);
            var call = nodes[c.call];
            call.first = nodes.len - 1;
            change(nodes, edits, c.call, call);
        }
    }
    return true;
}

// Restore the tables, since the next function starts from the checked ones.
fn remove_variables(nodes: Node[>..]&, symbols: Symbol[>..]&, types: Ty[>..]&, before: TableSizes, edits: NodeEdit[>..]&) {
    while edits.len > 0 {
        let e = edits.pop();
        nodes[e.at] = e.old;
    }
    nodes.resize(before.nodes);
    symbols.resize(before.symbols);
    types.resize(before.types);
}
