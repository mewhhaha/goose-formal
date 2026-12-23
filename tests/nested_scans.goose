struct Node { kind: i32, first: i64, next: i64, other: i64 }
root struct Program { nodes: Node[>..], links: Node[>..] }

// The cursor moves before the row is tested. The row stays the old one,
// and each later read of the cursor is the new one.
fn ahead(p: Program&, start: i64, goal: i64) -> bool {
    var at = start;
    while at >= 0 {
        let n: const Node& = p.nodes[at];
        at = n.next;
        if n.kind == goal { continue; }
        if n.other == at { return true; }
    }
    return false;
}

// The inner walk starts from the outer row and has its own bound.
fn crosses(p: Program&, start: i64, goal: i64) -> bool {
    var at = start;
    while at >= 0 {
        let n: const Node& = p.nodes[at];
        if n.kind != 0 {
            var j = n.first;
            while j >= 0 {
                let m: const Node& = p.links[j];
                if m.kind == n.kind && m.other == goal { return true; }
                j = m.next;
            }
        }
        at = n.next;
    }
    return false;
}

// A range and a search by halves, both over integers.
fn counts(p: Program&, low: i64, high: i64, goal: i64) -> i64 {
    if goal < 0 {
        for i in low..high { if p.nodes[i].next == goal { return i; } }
        return -1;
    }
    var lo = low; var hi = high;
    while lo < hi {
        let mid = lo + ((hi - lo) >> 1);
        let x = p.nodes[mid].next;
        if x == goal { return mid; }
        if x < goal { lo = mid + 1; } else { hi = mid; }
    }
    return -1;
}

// Refused: a third loop, two inner answers, an inner loop that moves the
// outer cursor, and a search with a third mutable local.
fn deeper(p: Program&, start: i64, goal: i64) -> bool {
    var at = start;
    while at >= 0 {
        var j = p.nodes[at].first;
        while j >= 0 {
            var k = p.links[j].first;
            while k >= 0 {
                if p.links[k].kind == goal { return true; }
                k = p.links[k].next;
            }
            j = p.links[j].next;
        }
        at = p.nodes[at].next;
    }
    return false;
}

fn two_answers(p: Program&, start: i64, goal: i64) -> bool {
    var at = start;
    while at >= 0 {
        var j = p.nodes[at].first;
        while j >= 0 {
            if p.links[j].kind == goal { return true; }
            if p.links[j].kind == 9 { return false; }
            j = p.links[j].next;
        }
        at = p.nodes[at].next;
    }
    return false;
}

fn shared_cursor(p: Program&, start: i64, goal: i64) -> bool {
    var at = start;
    while at >= 0 {
        var j = p.nodes[at].first;
        while j >= 0 {
            if p.links[j].kind == goal { return true; }
            at = p.links[j].other;
            j = p.links[j].next;
        }
        at = p.nodes[at].next;
    }
    return false;
}

fn three_locals(p: Program&, low: i64, high: i64, goal: i64) -> i64 {
    var lo = low; var hi = high; var last = 0;
    while lo < hi {
        last = lo;
        if p.nodes[lo].next == goal { return last; }
        lo = lo + 1;
    }
    return last;
}
