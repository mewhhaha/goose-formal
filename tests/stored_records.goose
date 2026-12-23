struct Item { flag: bool, value: i64 }
struct Deep { code: i64 }
root struct Inner { used: i32, items: Item[>..], keys: i32[>..], on: bool, total: i64, deep: Deep& }
root struct Outer { n: i64, items: Item[>..], inner: Inner&, last: i64, other: Inner& }
struct Small { a: i64, b: Deep& }

fn key_at(o: Outer&, i: i64) -> i64 {
    if i < 0 || i >= o.inner.keys.len { return o.n; }
    return o.inner.keys[i] as i64;
}

// Both records have a field called items.
fn item_at(o: const Outer&, i: i64) -> i64 {
    if i < 0 || i >= o.inner.items.len || i >= o.items.len { return 0; }
    if o.inner.items[i].flag { return o.items[i].value; }
    return o.inner.items[i].value;
}

fn total(o: Outer&) -> i64 {
    if o.inner.on { return o.inner.total; }
    return o.inner.used as i64;
}

// The inner record has the type of a parameter, which reads other fields.
struct Node { next: Node&, v: i64, w: i64 }
fn next_value(n: const Node&) -> i64 { if n.w == 0 { return n.next.v; } return n.w; }
fn beside(o: const Outer&, i: const Inner&) -> i64 { if i.on { return o.inner.total; } return o.n; }

// Each parent stores a reference of its own.
fn parents(s: const Small&, o: const Outer&, at: i64) -> i64 {
    if at < 0 || at >= o.inner.keys.len { return s.b.code; }
    return s.a;
}

fn code(s: const Small&) -> i64 { return s.b.code; }

// Two records can be the same one, and a write could reach either.
fn two(o: Outer&) -> i64 { if o.inner.on { return 1; } return o.other.used as i64; }
fn deeper(o: Outer&) -> i64 { return o.inner.deep.code; }
fn stored(o: Outer&) -> i64 { o.last = 1; return o.inner.total; }
fn stored_inner(o: Outer&) -> i64 { o.inner.total = 1; return o.n; }
fn stored_row(o: Outer&) -> i64 { o.inner.items[0].value = 1; return o.n; }
fn copied(o: Outer&) { o.last = o.inner.total; }
fn set_last(o: Outer&, v: i64) { o.last = v; }
fn relayed(o: Outer&) { set_last(o, o.inner.total); }
fn lent(o: Outer&, n: i64&) -> i64 { n = 3; return o.inner.total; }
