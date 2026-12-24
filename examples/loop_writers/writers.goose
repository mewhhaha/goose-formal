struct Row { kind: i32, next: i64, mark: bool }
root struct Stack { rows: Row[>..], used: i64, open: i64, last: i64, seen: bool }

// The index counts down, and another counter follows it in some rounds.
fn drain(s: Stack&, end: i64) {
    while s.used > end {
        s.used -= 1;
        if s.rows[s.used].kind == 3 { s.open -= 1; }
        else if s.rows[s.used].kind == 4 { s.seen = true; }
    }
}

// The last matching row wins, and the loop goes on behind it.
fn latest(s: Stack&, kind: i32) {
    for i in 0..s.rows.len {
        if s.rows[i].kind == kind { s.last = i; s.seen = true; }
    }
}

// A round can leave the function with the record as it is.
fn first(s: Stack&, kind: i32) {
    s.open = 0;
    for i in 0..s.rows.len {
        if s.rows[i].kind == kind { s.last = i; return; }
    }
    s.seen = false;
}

fn reset(s: Stack&) { s.last = 0; s.seen = false; }

// The loop ends at a constant, and an early return can hold an action.
fn unwind(s: Stack&, kind: i32) {
    if kind == 0 { return reset(s); }
    s.last = 5;
    while s.used > 0 {
        s.used -= 1;
        if s.rows[s.used].kind == kind { s.last -= 1; }
    }
}

root struct Grid { rows: Row[>..], bits: u64[>..], last: i64, seen: bool }

// Rounds store into the rows that they go over.
fn mark_kind(g: Grid&, kind: i32) {
    for i in 0..g.rows.len {
        if g.rows[i].kind == kind { g.rows[i].next = i; g.rows[i].mark = true; }
    }
}

// One round reads what it stored, and another field of the row stays.
fn shift(g: Grid&, kind: i32) {
    for i in 0..g.rows.len {
        if g.rows[i].mark { g.rows[i].kind = kind; g.seen = true; }
        else { g.rows[i].next = 0; g.rows[i].mark = g.rows[i].next == 0; }
    }
}

// The last store can end the function.
fn take(g: Grid&, kind: i32) {
    for i in 0..g.rows.len {
        if g.rows[i].kind == kind { g.rows[i].mark = true; g.last = i; return; }
    }
    g.last = -1;
}

// Every round changes the same word of another table.
fn cover(g: Grid&, at: i64) {
    for i in 0..g.rows.len {
        if g.rows[i].mark { g.bits[at] |= (1 as u64) << (i & 63); }
    }
}
