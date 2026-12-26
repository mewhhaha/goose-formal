struct Row { next: i64, key: i64 }
struct Book { count: i64, last: i64, rows: Row[>..]&, old: i64[>..]&, open: bool }

fn note(b: Book&, v: i64, w: i64) { b.rows.push(Row { next: v, key: w }); b.count += 1; }

// The round that finds the key adds a row, changes another one and returns.
fn find(b: Book&, key: i64) -> bool {
    var at = b.rows.len;
    while at > 0 {
        at--;
        if b.rows[at].key == key { note(b, at, key); b.rows[at].next = b.count; return true; }
    }
    b.open = false;
    return false;
}

// Every round follows a link and changes a field, and the last one adds a row.
fn chase(b: Book&, first: i64, key: i64) {
    var at = first;
    while at >= 0 {
        b.count = at;
        if b.rows[at].key < 0 { b.open = true; note(b, at, key); return; }
        at = b.rows[at].next;
    }
}

// Each round changes a table and a field.
fn renew(b: Book&, v: i64, w: i64) {
    for i in 0..b.rows.len {
        b.rows[i].next = v;
        if b.rows[i].key == v { b.count += 1; b.open = true; }
    }
    note(b, v, w);
}
// A local record that every round changes.
struct Steps { taken: i64, last: i64 }
fn paces(b: Book&, first: i64, key: i64) {
    var steps = Steps { taken: 0, last: 0 };
    var at = first;
    while at >= 0 {
        steps.taken += 1;
        if b.rows[at].key < 0 { note(b, at, key); b.last = steps.taken; return; }
        at = b.rows[at].next;
    }
    b.last = steps.taken;
}

// A loop in one arm changes a local that the code behind the arms reads.
fn either(b: Book&, on: bool) {
    var sum = 0;
    if on { note(b, 1, 2); for i in 0..b.old.len { sum += b.old[i]; } }
    b.last = sum;
}
fn main() {
    var rows: Row[>..] = []; var old: i64[>..] = [];
    var b = Book { count: 0, last: 0, rows: rows, old: old, open: true };
    print(find(b, 2)); chase(b, -1, 5); renew(b, 3, 4); paces(b, -1, 5); either(b, true);
}
