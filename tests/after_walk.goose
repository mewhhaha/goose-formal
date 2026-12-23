extern fn ctz(x: u64) -> i64 = "gs_ctz";
struct Node { kind: i32, next: i64, flag: i64, value: i64 }
root struct Program { nodes: Node[>..], other: Node[>..], words: u64[>..] }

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
    let p = Program { nodes: [], other: [], words: [] };
    print(several_breaks(p, 0) + final_row(p, 0) + mutable_local(p, 0)
        + changed_cursor(p, 0) + nested_guard(p, 0) + second_loop(p, 0));
}

// Both walks sit in a block. The first can fall off the end of its
// block, and the second follows it in another table.
fn two_walks(p: Program&, node: i64) -> i64 {
    let k: const Node& = p.nodes[node];
    if k.flag == 1 {
        var at = k.next;
        while at >= 0 && p.nodes[at].flag == 7 { at = p.nodes[at].next; }
        if at >= 0 { return at; }
    }
    if k.value == 2 {
        var at = k.next;
        while at >= 0 && p.other[at].flag == 7 { at = p.other[at].next; }
        return at;
    }
    return node;
}

// Each way out of the loop but one falls off the block.
fn branch_breaks(p: Program&, node: i64) -> i64 {
    if node > 0 {
        var at = node;
        while at >= 0 {
            let k: const Node& = p.nodes[at];
            if k.flag == 3 { break; }
            if k.flag == 4 { return 9; }
            at = k.next;
        }
        if at >= 0 { return at; }
    }
    return 7;
}

recursive fn calls_itself(p: Program&, node: i64, depth: i64) -> bool {
    if node < 0 || depth > 9 { return true; }
    if p.nodes[node].flag == 1 {
        var at = p.nodes[node].next;
        while at >= 0 { if calls_itself(p, at, depth + 1) { return true; } at = p.nodes[at].next; }
        return false;
    }
    return calls_itself(p, p.nodes[node].value, depth + 1);
}

// The second walk would only get as many visits as the first table has rows.
fn breaks_twice(p: Program&, node: i64) -> i64 {
    if node > 0 {
        var at = node;
        while at >= 0 {
            let k: const Node& = p.nodes[at];
            if k.flag == 3 { break; }
            if k.flag == 4 { return 9; }
            at = k.next;
        }
    }
    if node == 2 {
        var at = node;
        while at >= 0 && p.other[at].flag == 7 { at = p.other[at].next; }
        return at;
    }
    return 7;
}

fn walks_inside(p: Program&, node: i64) -> i64 {
    if node > 5 {
        var at = node;
        while at >= 0 {
            let k: const Node& = p.nodes[at];
            if k.flag == 3 {
                var other = k.value;
                while other >= 0 {
                    if p.other[other].flag == 1 { return 5; }
                    other = p.other[other].next;
                }
            }
            at = k.next;
        }
        return 1;
    }
    if node == 2 {
        var at = node;
        while at >= 0 && p.nodes[at].flag == 7 { at = p.nodes[at].next; }
        return at;
    }
    return 7;
}

fn scans_words(p: Program&, node: i64) -> i64 {
    if node < 0 {
        var at = p.nodes[0].next;
        while at >= 0 && p.nodes[at].flag == 7 { at = p.nodes[at].next; }
        return at;
    }
    var group = node >> 6;
    var word: u64 = p.words[group];
    loop {
        if word != 0 { let found = (group << 6) + ctz(word); return found; }
        group += 1;
        if group >= p.words.len { return -1; }
        word = p.words[group];
    }
    return -1;
}
