// Updates of one record that replace whole rows, one statement at a time.
struct Row { key: i64, small: i32, on: bool }
root struct Book { count: i64, last: i64, rows: Row[>..], marks: i64[>..], flags: bool[>..] }

// A row that arrives by value takes the place of another one.
fn exchange(b: Book&, v: Row, i: i64) { b.count = b.rows[i].key; b.rows[i] = v; }

// A row from single values takes the place of another one.
fn restart(b: Book&, i: i64, key: i64) {
    if b.flags[i] { return; }
    b.rows[i] = Row { key: key, small: 0, on: true };
    b.flags[i] = true;
}

// A row that is copied to a local variable keeps its values when the table changes.
fn hand_over(b: Book&, i: i64) {
    let old = b.rows[i];
    b.rows[i].key = b.last;
    b.rows[i].on = false;
    b.count = old.key;
    if old.on { b.last = old.key; }
}
