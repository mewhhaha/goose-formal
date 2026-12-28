// Records that are stored inside another record.
struct Row { key: i64, next: i64 = -1, on: bool = false }
struct Part { rows: Row[>..]&, count: i64, small: i32, open: bool, last: i64 }
struct Outer { total: i64, part: Part, first: i64, count: i64, tail: Part }

// Both records have a field `count`, and so does the second inner record.
fn inner_sum(o: const Outer&) -> i64 {
    if o.part.open { return o.part.count + o.count; }
    return o.tail.count - o.total;
}

fn inner_key(o: const Outer&, i: i64) -> i64 {
    if i < 0 || i >= o.part.rows.len { return -1; }
    return o.part.rows[i].key;
}

fn inner_note(o: Outer&, key: i64) {
    let at = o.part.rows.len;
    if o.part.open { o.part.rows.push(Row { key: key }); }
    o.part.last = at;
    o.count = o.part.count;
}

fn main() {
    var rows: Row[>..] = [];
    var more: Row[>..] = [];
    var outer = Outer { total: 1, part: Part { rows: rows, count: 2, small: 3, open: true, last: 0 }, first: 4, count: 5,
        tail: Part { rows: more, count: 6, small: 7, open: false, last: 8 } };
    inner_note(outer, 9);
    if inner_sum(outer) + inner_key(outer, 0) == 0 { abort("impossible sum"); }
}
