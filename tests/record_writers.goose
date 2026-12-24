struct Row { key: i64, small: i32, on: bool }
root struct Book { n: i64, m: i64, seen: bool, rows: Row[>..], others: Row[>..] }

// A later statement reads what an earlier one stored.
fn twice(b: Book&, by: i64) { b.n += by; b.m = b.n; b.n += by; }
fn row_twice(b: Book&, i: i64, v: i64) { b.rows[i].key = v; b.rows[i].key += 1; b.n = b.rows[i].key; }

// The two indices may be equal.
fn alias(b: Book&, i: i64, j: i64) { b.rows[i].key = 1; b.rows[j].key = 2; b.n = b.rows[i].key; }

// A name keeps the value from before the store.
fn before(b: Book&, v: i64) -> i64 { let old = b.n; b.n = v; return old; }
fn row_before(b: Book&, i: i64) { let old = b.rows[i].key; b.rows[i].key = 7; b.m = old; }

// Statements after a branch run on both paths.
fn joined(b: Book&, i: i64, on: bool) {
    if on { b.rows[i].key = -1; } else if b.seen { b.n = -2; }
    b.m = b.n;
}
fn early(b: Book&, i: i64) {
    b.seen = true;
    if i < 0 || i >= b.rows.len { return; }
    b.rows[i].small = 5;
    b.rows[i].on = !b.rows[i].on;
}
fn two_tables(b: Book&, i: i64) { b.rows[i].small = -1; b.others[i].key = b.rows[i].key; }

// Not accepted: another writable record, a loop without the general rule
// for loops, a stored row pointer, or a result beside a row store.
fn two_books(a: Book&, b: Book&) { a.n = 1; b.n = 2; }
fn looped(b: Book&, n: i64) { for i in 0..n { b.rows[i].key = b.n; b.n += 1; } }
fn held(b: Book&, i: i64) { let row = &b.rows[i]; b.n = 1; row.key = b.n; }
fn answered(b: Book&, i: i64) -> i64 { b.rows[i].key = 1; return b.n; }
