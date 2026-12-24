struct Row { kind: i64, next: i32, seen: bool }
struct Table { rows: Row[>..]&, limit: i64 }
struct Other { count: i64 }

// One output beside a record that is only read.
export fn find_kind(t: Table&, at: i64, out: i64&) -> bool {
    if at < 0 || at >= t.rows.len { return false; }
    let row: const Row& = t.rows[at];
    if row.seen { out = row.kind; return true; }
    return false;
}

// A changeable local that both paths read after the branch.
export fn magnitude(t: Table&, value: i64, wide: i64, out: u64&) -> bool {
    var left = value;
    var flipped = false;
    if value < 3 {
        if wide == 1 && t.limit == 0 { return false; }
        flipped = true;
        left = t.limit;
    }
    let bits = left as! u64;
    out = if flipped { bits ^ 1 } else { bits };
    return true;
}

// The output may be read before and after the store.
export fn raise(t: Table&, value: i64, out: i64&) -> i64 {
    let before = out;
    if before < value { out = value; }
    return out;
}

export fn mark(out: bool&, value: i64) -> bool {
    let before = out;
    out = value == 3;
    return before;
}

export fn small(t: Table&, at: i64, out: i32&) {
    if at < 0 || at >= t.rows.len { return; }
    out = t.rows[at].next;
}

// Refused: two written references, a store that converts, an update in
// place and a reference that is only read.
export fn both(t: Table&, first: i64&, second: i64&) -> bool {
    first = t.limit;
    second = 1;
    return true;
}

export fn beside(t: Table&, other: Other&, out: i64&) -> bool {
    other.count = 1;
    out = 2;
    return true;
}

export fn converts(t: Table&, at: i64, out: i64&) { out = t.rows[at].next; }

export fn adds(t: Table&, out: i64&) { out += t.limit; }

export fn apart(t: Table&, first: i64&, second: u64&) {
    first = t.limit;
    second = 1;
}

export fn unread(t: Table&, out: const i64&) -> i64 { return t.limit + out; }

// The caller widens the answer of its callee, which has no node in the IR.
export fn leaf(out: i64&, value: i32) -> i32 { out = 1; return value; }

export fn widened(out: i64&, value: i32) -> i64 { return leaf(out, value); }
