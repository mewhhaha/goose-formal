// Functions that write several records, one statement at a time.
struct Row { next: i64, key: i64, on: bool }
struct Mark { base: i64, on: bool }
struct Ends { first: i64, last: i64, count: i64 }
root struct Book { count: i64, open: bool, rows: Row[>..] }
root struct Log { last: i64, marks: Row[>..] }
struct Page { lines: i64, text: u8[>..]& }
struct Sheet { width: i64, text: u8[>..]& }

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

// Calls of functions that write some of these records.
fn append(b: Book&, key: i64) -> i64 {
    let id = b.rows.len;
    b.rows.push(Row { next: -1, key: key, on: false });
    b.count += 1;
    return id;
}
fn close(e: Ends&, last: i64) { if e.last < last { e.last = last; e.count += 1; } }
fn attach(b: Book&, e: Ends&, key: i64) -> i64 {
    let id = append(b, key);
    b.rows[id].key = b.count;
    e.first = id;
    close(e, id);
    return id;
}
fn append_first(b: Book&, e: Ends&, key: i64) { e.first = append(b, key); e.last = e.first; }
fn pass_on(e: Ends&, g: Log&, b: Book&, key: i64) { g.last = e.first; append_first(b, e, key); g.last += e.last; }

// Look for a key, and append a row if there is none.
fn seek(b: Book&, e: Ends&, key: i64) -> i64 {
    var at = 0;
    while at < b.rows.len { if b.rows[at].key == key { break; } at++; }
    if at == b.rows.len { at = append(b, key); }
    e.last = at;
    return at;
}

// Too large to be compiled into its callers.
fn count_in(b: Book&, k: i64) {
    if k > b.count { b.count = k; b.open = true; }
    if k == b.rows.len { b.count = b.count * 2 - 5; }
    b.count += 1;
    if b.count > 30 { b.count = 0; b.open = !b.open; return; }
    b.count = b.count * 2 + k;
}
fn tally(b: Book&, e: Ends&, k: i64) { e.last = k; count_in(b, k); e.first = b.count; }
fn enlist(e: Ends&, b: Book&, k: i64) { e.last = k; count_in(b, k); e.first = b.count; }

// The text belongs to the second record.
inline fn put(out: u8[>..]&, words: const u8[:]) { out.append(words); }
fn put_sign(out: u8[>..]&, k: i64) { if k < 0 { out.push('-'); } else { put(out, " no "); } }
fn add_line(b: Book&, t: Page&, k: i64) {
    let line = t.lines;
    t.lines = line + 1;
    put(t.text, "row ");
    put_sign(t.text, k);
    if k == b.count { b.open = true; put(t.text, " last"); }
    b.count = line;
    put(t.text, ";");
}

// Both records have a text, and one of them grows.
fn add_first(s: Sheet&, t: Page&, k: i64) {
    var y = 0;
    if k >= 0 && k < t.text.len { y = t.text[k] as i64; }
    s.width = k;
    put_sign(s.text, k);
    t.lines = y;
}
fn add_second(s: Sheet&, t: Page&, k: i64) {
    var y = 0;
    if k >= 0 && k < s.text.len { y = s.text[k] as i64; }
    s.width = k;
    put_sign(t.text, k);
    t.lines = y;
}

fn note(e: Ends&, v: i64) {
    if v > e.last { e.last = v; }
    e.count = v;
}

fn save(v: i64, b: Book&) -> i64 {
    let old = b.count;
    b.count = v;
    return old;
}

// Keep the other record through a branch, a binding and a tail call.
fn called(b: Book&, e: Ends&, i: i64) -> i64 {
    b.rows[i].next = e.last;
    if b.open { note(e, i); }
    let old = save(e.count, b);
    note(e, old);
    return save(e.last, b);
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
    tally(b, e, 4); enlist(e, b, 7); count_in(b, 3); count_in(b, 9);
    trade(b, m, e, g, 0); trade(b, m, e, g, 1);
    print(called(b, e, 0) + called(b, e, 1));
    print(b.count + e.first + e.last + e.count + g.last + g.marks[1].key + b.rows[0].next);
    let n = attach(b, e, 9);
    pass_on(e, g, b, n);
    e.count = seek(b, e, 2);
    var text: u8[>..] = [];
    var t = Page { lines: 3, text: text };
    add_line(b, t, b.count); add_line(b, t, 12);
    var other: u8[>..] = [];
    var h = Sheet { width: 0, text: other };
    add_first(h, t, 2); add_second(h, t, 1);
    print(h.text, " ", h.width, "\n");
    print(t.text, " ", t.lines, " ", b.count, "\n");
    print(e.first, " ", e.last, " ", e.count, " ", b.count, " ", g.last, "\n");
}
