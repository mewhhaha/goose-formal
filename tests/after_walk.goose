struct Node { kind: i32, next: i64, flag: i64, value: i64 }
root struct Program { nodes: Node[>..], other: Node[>..] }

// Two breaks and a continue reach the same statements after the loop.
fn several_breaks(p: Program&, node: i64) -> i64 {
    var at = node;
    while at >= 0 {
        let k: const Node& = p.nodes[at];
        if k.flag == 3 {
            if k.value == 1 { break; }
            at = k.value;
            continue;
        }
        if k.flag == 5 { break; }
        if k.flag == 6 { return 9; }
        at = k.next;
    }
    if at < 0 { return 7; }
    let k = p.other[at].value;
    let shifted = k + 1;
    if k == 1 { return at; }
    return shifted;
}

// The borrow after the loop still faults if the cursor has no row.
fn final_row(p: Program&, node: i64) -> i64 {
    var at = node;
    while at >= 0 && p.nodes[at].flag == 1 { at = p.nodes[at].next; }
    let row: const Node& = p.nodes[at];
    if row.value == 1 { return row.next; }
    return row.flag;
}

fn mutable_local(p: Program&, node: i64) -> i64 {
    var at = node;
    while at >= 0 && p.nodes[at].flag == 1 { at = p.nodes[at].next; }
    var other = at;
    if other == 3 { return 1; }
    return other;
}

fn changed_cursor(p: Program&, node: i64) -> i64 {
    var at = node;
    while at >= 0 && p.nodes[at].flag == 1 { at = p.nodes[at].next; }
    at = p.nodes[0].next;
    return at;
}

fn nested_guard(p: Program&, node: i64) -> i64 {
    var at = node;
    while at >= 0 && p.nodes[at].flag == 1 { at = p.nodes[at].next; }
    if at == 3 { if node == 4 { return 7; } }
    return 1;
}

fn second_loop(p: Program&, node: i64) -> i64 {
    var at = node;
    while at >= 0 && p.nodes[at].flag == 1 { at = p.nodes[at].next; }
    while at >= 0 && p.other[at].flag == 1 { at = p.other[at].next; }
    return at;
}

fn main() {
    let p = Program { nodes: [], other: [] };
    print(several_breaks(p, 0) + final_row(p, 0) + mutable_local(p, 0)
        + changed_cursor(p, 0) + nested_guard(p, 0) + second_loop(p, 0));
}
