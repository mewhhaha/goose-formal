import body_names;
let LIMIT: i64 = 40;
var used: i32[4] = [LIMIT as i32, 1, 2, -3];
let MASK: i64 = 0xff;

struct Row { id: i32, big: i64, tag: u8 = 3, on: bool = false }

root struct Store { rows: Row[>..], names: u8[>..], ids: i32[>..], sums: i64[>..] }

fn row_at(s: Store&, i: i32) -> Row& { return s.rows[i]; }

fn find(s: const Store&, id: i32) -> const Row&? {
    for r, i in s.rows { if r.id == id && i < LIMIT { return s.rows[i]; } }
    return null;
}

fn sum(xs: const i64[:], start: i64 = -1) -> i64 {
    var total = start;
    for x in xs { total += x; }
    return total;
}

fn first(xs: i64[:]) -> i64 { return xs[0]; }

fn split(x: i64) -> i64, i32 { return x >> 3, (x & 7) as i32; }

fn pick<T>(a: T, b: T, left: bool) -> T { if left { return a; } return b; }

fn last_of(xs: i64[:]) -> i64 { return xs[xs.len - 1]; }

fn next(id: i32) -> i32 { let after = id + 1; return after; }

fn copied(s: Store&) -> i64 { let kept = row_at(s, 0); s.rows.clear(); return kept.big; }

fn tag_name(name: const u8[:]) -> bool { return name == "tag"; }

fn half(x: f64) -> f64 { return x / 2.0; }

fn fill(s: Store&, id: i32, view: const i64[:]) -> i64 {
    s.rows.push(Row { id: id, big: id, tag: 7 });
    s.rows.push(Row { id: 5, big: LIMIT });
    s.names.append("abc");
    s.names.append(s.names[1..2]);
    s.names.format(" ", id, " ", view.len, "\n");
    s.ids.push(-4);
    s.ids.resize(20, -1);
    s.ids[2] = 40;
    s.ids[id] |= 1 << 2;
    s.sums.append(view);
    s.sums.clear();
    s.sums.resize(3);
    s.sums[1] = s.ids[2];
    s.sums[2] = first(view);
    let last = s.rows.pop();
    let r = row_at(s, 0);
    r.big = last.big + r.id;
    r.tag = 9;
    r.on = !last.on || id != 0;
    let found = find(s, id);
    var small: u8 = 0;
    if found != null { small = found.tag; }
    var bits = 1 as u32;
    bits <<= 3;
    bits |= 2;
    let quotient, rest = split(r.big % 100);
    let wide: i64 = rest;
    let some: i32[3] = [1, 40, -2];
    let none: i64[>..] = [];
    let value = if small > 5 { wide } else { some[1] };
    let ratio = half(value as f64) * 1.5;
    var count: i64 = none.len;
    while count < MASK { count = count * 2 + 1; if ratio > 3.0 { break; } }
    let mask = (bits as i64) & MASK;
    return sum(s.sums[..]) + sum(view, 3) + pick(quotient, mask, r.on) + pick(rest, id, true) + count + ~small + last_of(view) + next(id) + copied(s)
        + (if tag_name(s.names[..]) { 1 } else { 0 }) + external_a(id) + external_b(id);
}
