// Names for rows of a table that changes while the name is in use.
struct Row { key: i64, next: i64, uses: i32, on: bool }
struct Fact { tag: i8, on: bool, key: i64 }
struct Entry { key: i64, tag: i8, on: bool }
root struct Book { count: i64, last: i64, rows: Row[>..], notes: i64[>..], facts: Fact[>..], log: Entry[>..] }

// Writes a row, so the name of its caller can lead to another number afterwards.
fn stamp(b: Book&, i: i64, key: i64) {
    b.rows[i].key = key;
    b.notes.push(key);
}

// Reads the row after its table has changed.
fn follow(b: Book&, i: i64, key: i64) -> i64 {
    let r: const Row& = b.rows[i];
    b.last = r.key;
    stamp(b, r.next, key);
    b.count = r.key + key;
    return r.next;
}

// Writes through one name. The other one leads to the same row if i is j.
fn share(b: Book&, i: i64, j: i64, n: i64) -> i64 {
    let r: Row& = b.rows[i];
    let s: Row& = b.rows[j];
    if r.on { s.key = n; b.notes.push(n); }
    s.on = r.key == n;
    b.last = s.next;
    return r.key;
}

// Adds a row to one table while the name leads to a row of another table.
fn record(b: Book&, i: i64) -> i64 {
    let f: const Fact& = b.facts[i];
    if f.key > b.last { b.log.push(Entry { key: f.key, tag: f.tag, on: f.on }); }
    b.facts[i].key = 0;
    return b.log.len;
}

// Changes a signed byte and a flag of a row.
fn retag(b: Book&, i: i64, tag: i8, on: bool) {
    let f: const Fact& = b.facts[i];
    if f.tag == tag { return; }
    if f.on { b.notes.push(f.key); }
    b.facts[i].tag = tag;
    b.facts[i].on = on;
}

// Passes the signed byte on, and uses the proof of the function above.
fn retag_both(b: Book&, i: i64, j: i64, tag: i8) {
    retag(b, i, tag, true);
    retag(b, j, tag, false);
    b.last = j;
}

fn main() {
    var b = Book { count: 0, last: 0, rows: [], notes: [], facts: [], log: [] };
    b.rows.push(Row { key: 1, next: 1, uses: 2, on: false });
    b.rows.push(Row { key: 5, next: 1, uses: 2, on: true });
    b.rows.push(Row { key: 6, next: 0, uses: 2, on: true });
    print(follow(b, 0, 7), follow(b, 1, 9), share(b, 1, 1, 4), share(b, 2, 0, 3), b.count, b.last);
    b.facts.push(Fact { tag: -3, on: true, key: 8 });
    print(record(b, 0), b.log[0].tag);
    b.facts.push(Fact { tag: 4, on: false, key: 9 });
    retag(b, 0, 5, true);
    retag_both(b, 1, 0, -7);
    print(b.facts[0].tag, b.facts[1].on, b.notes.len, b.last);
}
