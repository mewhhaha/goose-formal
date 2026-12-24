// A function that returns a record gets the address for it as one more
// argument. It writes every field there and returns that address.
struct Span { from: i32 = -1, size: i32 = 0, tag: i64, open: bool = false, last: bool = false }

fn make(from: i32, open: bool, tag: i64) -> Span {
    return Span { from: from, open: open, tag: tag };
}

fn either(a: i32, b: i32, tag: i64) -> Span {
    return Span { from: 7, size: if a > b { a } else { b }, tag: tag, last: a == b };
}

// A changeable copy lives in the stack frame until it is returned.
fn merge(a: Span, b: Span) -> Span {
    var out = a;
    out.open = a.open && b.open;
    out.last = a.last || b.last;
    if b.size > a.size { out.size = b.size; }
    if a.from != b.from { out.from = -1; }
    if a.tag != b.tag { out.tag = 0; }
    return out;
}

// Each branch reads the record that the earlier ones changed.
fn settle(a: Span, limit: i32) -> Span {
    var out = a;
    if out.size > limit { out.size = limit; out.last = false; }
    if out.last { out.from = limit; } else { out.open = true; }
    return out;
}
