struct Row { next: i64, key: i64 }
struct Book { count: i64, last: i64, rows: Row[>..]&, open: bool }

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
fn main() {
    var rows: Row[>..] = []; var b = Book { count: 0, last: 0, rows: rows, open: true };
    print(find(b, 2)); chase(b, -1, 5); renew(b, 3, 4);
}
