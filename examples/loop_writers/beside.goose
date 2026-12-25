struct Row { kind: i32, next: i64, mark: bool }
root struct Grid { rows: Row[>..], last: i64 }
root struct Marks { ids: i64[>..], base: i64 }

// The rounds go over the numbers of a record that stays as it is.
fn number_rows(g: Grid&, m: const Marks&) {
    for i in 0..m.ids.len {
        let id = m.ids[i];
        if id >= 0 && id < g.rows.len { g.rows[id].next = i; }
    }
}

// The written record can stand behind the one that is read.
fn mark_rows(m: const Marks&, g: Grid&) {
    for i in 0..m.ids.len { if m.ids[i] == m.base { if i < g.rows.len { g.rows[i].mark = true; } } }
}

// The answer comes with the record that the last round left.
fn mark_last(g: Grid&, kind: i32) -> i64 {
    var found = -1;
    for i in 0..g.rows.len { if g.rows[i].kind == kind { g.rows[i].mark = true; found = i; } }
    return found;
}

// The rows have a name only in the loop that changes nothing. A round of the other one can return.
fn mark_first(g: Grid&, kind: i32) -> bool {
    var found = g.rows.len;
    for i in 0..g.rows.len {
        let row: const Row& = g.rows[i];
        if row.kind == kind && !row.mark { found = i; break; }
    }
    for i in 0..g.rows.len {
        if i == found { g.last = i; return true; }
        g.rows[i].next = i;
    }
    return false;
}
