let MARK: i64 = 4;
struct Span { start: i64, end: i64 }
struct Node { kind: i32, next: i64, flag: i64, value: i64 }
root struct Program { text: u8[>..], spans: Span[>..], nodes: Node[>..], other: Node[>..] }

fn same_bytes(a: const u8[:], b: const u8[:]) -> bool {
    if a.len != b.len { return false; }
    for c, i in a { if c != b[i] { return false; } }
    return true;
}

fn same_span(p: const Program&, a: i64, b: i64) -> bool {
    let left: const Span& = p.spans[a];
    let right: const Span& = p.spans[b];
    return same_bytes(p.text[left.start..left.end], p.text[right.start..right.end]);
}

// The compared length changes from row to row. The writes after the
// loop see the row where it stopped.
fn bind_name(p: Program&, id: i64) -> bool {
    var at = p.other[id].next;
    while at >= 0 {
        if p.nodes[at].flag != 1 && same_span(p, p.nodes[at].value, p.other[id].value) { break; }
        at = p.nodes[at].next;
    }
    if at < 0 { return false; }
    p.other[id].next = at;
    p.other[id].flag = p.nodes[at].flag;
    if p.nodes[at].kind == 2 { p.other[id].flag &= ~MARK; p.other[id].kind = 3; }
    return true;
}

// Every path through the loop reaches the same write, and a later write
// reads the column changed before it.
fn stop_and_copy(p: Program&, id: i64) -> bool {
    var at = id;
    while at >= 0 && p.nodes[at].flag != 1 {
        if p.nodes[at].flag == 2 { break; }
        at = p.nodes[at].next;
    }
    p.other[id].value = at;
    p.other[id].next = p.other[id].value;
    return at >= 0;
}

fn reaches(p: const Program&, start: i64, goal: i64) -> bool {
    var i = start;
    while i >= 0 { if p.nodes[i].flag == goal { return true; } i = p.nodes[i].next; }
    return false;
}

// The exit test is a walk of its own.
fn nested_walk(p: Program&, id: i64) -> bool {
    var at = p.other[id].next;
    while at >= 0 {
        if reaches(p, p.nodes[at].value, 7) { break; }
        at = p.nodes[at].next;
    }
    p.other[id].value = at;
    return at >= 0;
}

fn score(p: const Program&, a: i64, b: i64) -> i64 {
    if same_span(p, a, b) { return 1; }
    return 0;
}

// A byte loop below arithmetic, and another one after the walk.
fn scored(p: const Program&, id: i64) -> i64 {
    var at = id;
    while at >= 0 {
        if score(p, p.nodes[at].value, 1) + 1 == 2 { break; }
        at = p.nodes[at].next;
    }
    if at < 0 { return -1; }
    return at + score(p, p.nodes[at].flag, 2) * 8;
}

// The byte loop is in the loop condition.
fn unequal(p: const Program&, id: i64) -> i64 {
    var at = id;
    while at >= 0 && !same_span(p, p.nodes[at].value, 1) { at = p.nodes[at].next; }
    return at;
}

fn two_tables(p: Program&, id: i64) -> bool {
    var at = id;
    while at >= 0 { if p.nodes[at].flag == 2 { break; } at = p.nodes[at].next; }
    p.other[id].value = at;
    p.nodes[id].value = at;
    return true;
}

fn wrong_mask(p: Program&, id: i64) -> bool {
    var at = id;
    while at >= 0 { if p.nodes[at].flag == 2 { break; } at = p.nodes[at].next; }
    p.other[id].flag ^= 4;
    return true;
}

fn write_or_return(p: Program&, id: i64) -> bool {
    var at = id;
    while at >= 0 { if p.nodes[at].flag == 2 { break; } at = p.nodes[at].next; }
    if at >= 0 { p.other[id].flag = 4; return false; }
    return true;
}

fn early_write(p: Program&, id: i64) -> bool {
    p.other[id].flag = 4;
    var at = id;
    while at >= 0 { if p.nodes[at].flag == 2 { break; } at = p.nodes[at].next; }
    p.other[id].value = at;
    return true;
}

fn main() {
    let p = Program { text: [], spans: [], nodes: [], other: [] };
    print(bind_name(p, 0)); print(stop_and_copy(p, 0)); print(two_tables(p, 0));
    print(wrong_mask(p, 0)); print(write_or_return(p, 0)); print(nested_walk(p, 0));
    print(scored(p, 0)); print(unequal(p, 0)); print(early_write(p, 0));
}
