import body_names;
let LIMIT = 6;
struct Point { x: i64, y: i64 = 2, z: i64 = -3 }

root struct Table { rows: i64[>..], name: u8[>..], used: bool }

fn scaled(x: i64, by: i64 = 4, up: bool = true) -> i64 {
    if up { return x * by; }
    return x / by;
}

fn pair(x: i64) -> i64, i64 { return x, x + 1; }

fn largest<T>(xs: const T[:], start: T) -> T {
    var best = start;
    for x in xs { if x > best { best = x; } }
    return best;
}

fn push_all(t: Table&, xs: const i64[:]) {
    for x, i in xs {
        if x == 3 { continue; }
        if i > 8 { break; }
        t.rows.push(x);
    }
}

fn mark(t: Table&, on: bool) {
    if on { t.used = true; } else { t.used = false; }
}

fn offset<T>(x: T, less: i64 = 3, more: i64 = 7) -> i64 { return more - less; }

fn nested(limit: i64) -> i64 {
    var n = 0;
    while true {
        for i in 0..limit { if i > 4 { break; } if i == 2 { continue; } n += i; }
        n += 1;
        if n > limit { break; }
    }
    return n;
}

fn headers(limit: i64) -> i64 {
    var n = 0;
    loop { for i in 0..(if n > 9 { break } else { limit }) { n += i + 1; } }
    n += 5;
    loop {
        n += 1;
        while (if n > limit { break } else { n < 100 }) { n += 2; }
        if n > 200 { break; }
    }
    return n;
}

fn halve(x: i64) -> i64 {
    var left = x;
    loop {
        if left < 2 { return left; }
        left /= 2;
    }
    return -9223372036854775808;
}

fn values(t: Table&, flag: bool) -> i64 {
    let limit: i64 = 0x10;
    var total = 0;
    var i = 0;
    while i < limit && !(flag || t.used) { total += i; i++; }
    for k in 1..limit { total -= k % 3; }
    loop { total <<= 1; if total > 100 || total == 0 { break; } }
    let a, b = pair(total);
    var c = 0; var d = 0;
    c, d = pair(a);
    let p = Point { z: a, x: b };
    let q = Point { x: c };
    let grid = [1, 2, 3];
    var zeros: i64[4] = [0; 4];
    zeros[1] = grid[2];
    push_all(t, zeros[1..]);
    push_all(t, zeros[..2]);
    let small = total as! u8;
    let word = total as! i32;
    let mask = (word & ~3) as i64;
    let ratio = 1.5e1;
    let pick = if ratio > 2.0 { p.x } else { q.y };
    let view: const u8[:] = t.name[..];
    let same = view == "abc";
    if same { total = largest(grid[..], 7); }
    total = halve(total) + offset(total) + nested(total) + headers(total) + (0xffffffffffffffff as! i64);
    return scaled(pick, 5) + scaled(total + mask) - (small as i64) + d + t.rows.len;
}
