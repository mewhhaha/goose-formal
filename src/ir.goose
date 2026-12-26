// Fields consumed from goosew v2026.6-2 --dump-ir. The compiler owns the
// input format. Node links are indices, and -1 means no link.
import os;
import json;

let N_MODULE = 0;
let N_FUNCTION = 3;
let N_PARAM = 4;
let N_FIELD = 6;
let N_VARIABLE = 10;
let N_BLOCK = 11;
let N_INTEGER = 12;
let N_STRING = 14;
let N_BOOL = 15;
let N_NAME = 17;
let N_UNARY = 18;
let N_BINARY = 19;
let N_CALL = 20;
let N_MEMBER = 21;
let N_INDEX = 22;
let N_SLICE = 23;
let N_ARRAY = 24;
let N_ARRAY_REPEAT = 25;
let N_PRODUCT = 26;
let N_IF = 27;
let N_WHILE = 28;
let N_FOR = 29;
let N_LOOP = 30;
let N_RETURN = 33;
let N_BREAK = 34;
let N_CONTINUE = 35;
let N_ASSIGN = 36;
let N_TYPE_NAME = 38;
let N_GUARD = 44;
let N_CAST = 45;
let N_RANGE = 46;
let N_BINDING = 48;
let N_RESULT = 58;
let N_DEFER = 59;
let N_YIELD = 62;

let BOOL = 1;
let I8 = 2;
let I16 = 3;
let I32 = 4;
let I64 = 5;
let U8 = 6;
let U16 = 7;
let U32 = 8;
let U64 = 9;
let F32 = 10;
let F64 = 11;
let BYTES = 12;
let F_VAR = 1;
let F_GENERIC = 128;
let F_ROOT: i64 = 8796093022208;
let F_CHECKED = 256;
let F_WRAPPING_CAST = 512;
let F_MULTI = 8388608;
let F_FROM_END: i64 = 536870912;
let F_TO_END: i64 = 1073741824;
let F_INCLUSIVE = 1024;
let F_DISPATCH: i64 = 8589934592;
let S_FUNCTION = 1;
let S_BUILTIN = 64;

struct Node {
    kind: i64 = -1, token: i64 = -1, ty: i64 = -1, symbol: i64 = -1,
    left: i64 = -1, right: i64 = -1, third: i64 = -1,
    first: i64 = -1, next: i64 = -1, aux: i64 = -1,
    integer: i64 = 0, flags: i64 = 0, coerced: i64 = -1, captures: i64 = -1,
}
struct Token {
    source: i64 = -1, line: i64 = -1, target: i64 = -1, len_name: bool = false, bytes_name: bool = false, push_name: bool = false, pop_name: bool = false, resize_name: bool = false,
    clear_name: bool = false,
    append_name: bool = false, format_name: bool = false, literal_len: i64 = -1, literal_at: i64 = 0, stream: i64 = -1,
    from_bits: i64 = -1, to_bits: i64 = -1, ctz: bool = false, discard: bool = false, reporter: bool = false, stops: bool = false,
}
struct Symbol { flags: i64 = 0, declaration: i64 = -1, name: i64 = -1 }
struct Ty { size: i64 = -1, count: i64 = -1, declaration: i64 = -1, array_kind: i64 = -1, storage: i64 = -1, kind: i64 = -1, element: i64 = -1, first: i64 = -1, flags: i64 = 0 }
struct IR { nodes: const Node[:], tokens: const Token[:], symbols: const Symbol[:], types: const Ty[:], literals: const u16[:], reports: const bool[:],
            // Read the selected function one statement at a time, whatever its shape.
            steps: bool = false,
            // The callees that have their own proof.
            known: const Known[:] = [],
            same: const Same[:] = [] }
// A function with its own proof, and how that proof reads it. Alone, it reads the bodies of all functions that it calls.
struct Known { function: i64, general: bool, steps: bool, alone: bool }
// A parameter that gets a field of the record passed beside it, as the first
// call of its function in the program says.
struct Same { function: i64, position: i64, field: i64 }

fn fail(message: const u8[:]) {
    write_stderr("gooxedo: "); write_stderr(message); write_stderr("\n");
    exit(1);
}

fn read_node(r: json::Reader&) -> Node {
    var n = Node { .. };
    json::each_member(r) { k =>
        let v = json::read_int(r);
        if k == "kind" { n.kind = v; }
        else if k == "token" { n.token = v; }
        else if k == "type_id" { n.ty = v; }
        else if k == "symbol" { n.symbol = v; }
        else if k == "left" { n.left = v; }
        else if k == "right" { n.right = v; }
        else if k == "third" { n.third = v; }
        else if k == "first" { n.first = v; }
        else if k == "next" { n.next = v; }
        else if k == "aux" { n.aux = v; }
        else if k == "integer" { n.integer = v; }
        else if k == "flags" { n.flags = v; }
        else if k == "coerced_type" { n.coerced = v; }
        else if k == "captures" { n.captures = v; }
    };
    return n;
}

// Equal names in different overloads share the same name index. The
// independently selected declaration ID disambiguates them in lower.
fn target_index(requests: u8[:][:], name: const u8[:]) -> i64 {
    var i = 0;
    while i < requests.len {
        if name == requests[i] { return i; }
        i += 2;
    }
    return -1;
}

// Pool spelling bytes once. Many tokens are not literals. The
// slices into the JSON reader's scratch space expire after this call.
fn save_literal(s: const u8[:], literals: u16[>..]&) -> i64 {
    let start = literals.len;
    var i = 1;
    while i < s.len - 1 {
        var b = s[i];
        i++;
        if b == 92 {
            if i >= s.len - 1 { return -1; }
            b = s[i];
            i++;
            if b == 'n' { b = 10; }
            else if b == 'r' { b = 13; }
            else if b == 't' { b = 9; }
            else if b != 34 && b != 92 { return -1; }
        } else if b < 32 || b == 34 { return -1; }
        literals.push(b as u16);
    }
    return literals.len - start;
}

fn read_token(r: json::Reader&, requests: u8[:][:], literals: u16[>..]&) -> Token {
    var t = Token { .. };
    json::each_member(r) { k =>
        if k == "source" { t.source = json::read_int(r); }
        else if k == "line" { t.line = json::read_int(r); }
        else if k == "text" {
            var scratch: u8[>..] = [];
            let s = json::read_string(r, scratch);
            t.target = target_index(requests, s);
            t.len_name = s == "len";
            t.bytes_name = s == "bytes_of";
            t.push_name = s == "push";
            t.pop_name = s == "pop";
            t.resize_name = s == "resize";
            t.clear_name = s == "clear";
            t.append_name = s == "append";
            t.format_name = s == "format";
            t.discard = s == "_";
            // Functions that store an error message and have no proof yet.
            t.reporter = s == "diagnose";
            t.stops = t.reporter || s == "diagnose_at";
            if s.len >= 2 && s[0] == 34 && s[s.len - 1] == 34 {
                t.literal_at = literals.len;
                t.literal_len = save_literal(s, literals);
                if s == "\"gs_os_write_stdout\"" { t.stream = 0; }
                if s == "\"gs_os_write_stderr\"" { t.stream = 1; }
            }
            if s == "\"gs_ctz\"" { t.ctz = true; }
            if s == "\"gs_f32_from_bits\"" { t.from_bits = F32; }
            if s == "\"gs_f64_from_bits\"" { t.from_bits = F64; }
            if s == "\"gs_f32_to_bits\"" { t.to_bits = F32; }
            if s == "\"gs_f64_to_bits\"" { t.to_bits = F64; }
        } else { json::skip(r); }
    };
    return t;
}

fn read_symbol(r: json::Reader&) -> Symbol {
    var s = Symbol { .. };
    json::each_member(r) { k =>
        if k == "flags" { s.flags = json::read_int(r); }
        else if k == "node" { s.declaration = json::read_int(r); }
        else if k == "name_token" { s.name = json::read_int(r); }
        else { json::skip(r); }
    };
    return s;
}

fn read_type(r: json::Reader&) -> Ty {
    var t = Ty { .. };
    json::each_member(r) { k =>
        if k == "kind" { t.kind = json::read_int(r); }
        else if k == "declaration" { t.declaration = json::read_int(r); }
        else if k == "size" { t.size = json::read_int(r); }
        else if k == "count" { t.count = json::read_int(r); }
        else if k == "array_kind" { t.array_kind = json::read_int(r); }
        else if k == "storage" { t.storage = json::read_int(r); }
        else if k == "element" { t.element = json::read_int(r); }
        else if k == "first" { t.first = json::read_int(r); }
        else if k == "flags" { t.flags = json::read_int(r); }
        else { json::skip(r); }
    };
    return t;
}

// The function that a call names directly, or -1.
fn direct_callee(nodes: const Node[:], symbols: const Symbol[:], call: Node) -> i64 {
    if call.kind != N_CALL || call.symbol < 0 || (symbols[call.symbol].flags & S_FUNCTION) == 0 { return -1; }
    let decl = symbols[call.symbol].declaration;
    return if decl >= 0 && nodes[decl].kind == N_FUNCTION && (nodes[decl].flags & 8) == 0 { decl } else { -1 };
}

// Mark every function that can reach a reporter through direct calls.
fn mark_reports(nodes: const Node[:], tokens: const Token[:], symbols: const Symbol[:], reports: bool[>..]&) {
    var callers: i64[>..] = [];
    var callees: i64[>..] = [];
    var todo: i64[>..] = [];
    for f in nodes { reports.push(false); }
    for f, root in nodes {
        if f.kind != N_FUNCTION || f.right < 0 { continue; }
        todo.push(f.right);
        while todo.len > 0 {
            var id = todo.pop();
            while id >= 0 {
                let n = nodes[id];
                // A body that the compiler has not parsed keeps a token there.
                if n.left >= 0 && n.kind != N_BLOCK { todo.push(n.left); }
                if n.right >= 0 { todo.push(n.right); }
                if n.third >= 0 { todo.push(n.third); }
                if n.first >= 0 { todo.push(n.first); }
                let callee = direct_callee(nodes, symbols, n);
                if callee >= 0 {
                    if tokens[nodes[callee].token].reporter { reports[root] = true; }
                    else { callers.push(root); callees.push(callee); }
                }
                id = n.next;
            }
        }
    }
    var changed = true;
    while changed {
        changed = false;
        for caller, i in callers {
            if !reports[caller] && reports[callees[i]] { reports[caller] = true; changed = true; }
        }
    }
}

fn read_ir(text: const u8[:], requests: u8[:][:], nodes: Node[>..]&, tokens: Token[>..]&,
           symbols: Symbol[>..]&, types: Ty[>..]&, literals: u16[>..]&) {
    var r = json::reader(text);
    json::each_member(r) { key =>
        if key == "nodes" {
            json::each_element(r) { nodes.push(read_node(r)); };
        } else if key == "tokens" {
            json::each_element(r) { tokens.push(read_token(r, requests, literals)); };
        } else if key == "symbols" {
            json::each_element(r) { symbols.push(read_symbol(r)); };
        } else if key == "types" {
            json::each_element(r) { types.push(read_type(r)); };
        } else { json::skip(r); }
    };
    if !json::finish(r) { fail(json::message(r)); }
    if nodes.len == 0 || nodes[0].kind != N_MODULE || tokens.len == 0 || symbols.len == 0 || types.len == 0 {
        fail("expected goosew checked IR");
    }
}
