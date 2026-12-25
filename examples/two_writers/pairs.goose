// Functions that write several records, one statement at a time.
struct Row { next: i64, key: i64, on: bool }
struct Mark { base: i64, on: bool }
struct Ends { first: i64, last: i64, count: i64 }
root struct Book { count: i64, open: bool, rows: Row[>..] }
root struct Log { last: i64, marks: Row[>..] }

// The new row goes to one record and its place to another one.
fn link(b: Book&, e: Ends&, v: Row) {
    let id = b.rows.len;
    b.rows.push(v);
    b.rows[id].next = -1;
    if e.last < 0 { e.first = id; } else { b.rows[e.last].next = id; }
    e.last = id;
}

// The array that grows belongs to the second record. The answer comes with both.
fn enter(e: Ends&, b: Book&, v: Row) -> i64 {
    let id = b.rows.len;
    b.rows.push(v);
    if e.count == id { b.open = true; } else { e.last = b.count; }
    e.count = id;
    return id;
}

// Three written records, and one that is only read.
fn trade(b: Book&, m: const Mark&, e: Ends&, g: Log&, i: i64) {
    let old = b.rows[i].next;
    b.rows[i].next = g.marks[i].next;
    g.marks[i].next = old;
    if m.on { b.rows[e.first].next = b.count; g.last = m.base; }
    e.count = e.last;
    e.last = i;
}

fn main() {
    var b = Book { count: 0, open: false, rows: [] };
    var g = Log { last: 0, marks: [] };
    var e = Ends { first: -1, last: -1, count: 0 };
    let m = Mark { base: 2, on: true };
    let v = Row { next: 4, key: 3, on: true };
    link(b, e, v); link(b, e, Row { next: 6, key: 5, on: false });
    if enter(e, b, v) + enter(e, b, v) != 5 { print(-1); }
    g.marks.push(v); g.marks.push(v);
    trade(b, m, e, g, 0); trade(b, m, e, g, 1);
    print(b.count + e.first + e.last + e.count + g.last + g.marks[1].key + b.rows[0].next);
}
