// An access on a line marked "yes" is in bounds whenever it runs. On a
// line marked "no" the reason is missing. "kept" means the access still
// has its check. The other lines index nothing.
struct Rows { count: i64, xs: i64[>..] }
struct Two { a: i64[:], b: i64[:] }
fn clamp(x: i64) -> i64 { return x; }
fn bump(x: i64&) { x += 1; }
fn cut(xs: i64[>..]&) { if xs.len > 0 { xs.pop(); } }
fn cut_again(xs: i64[>..]&) { cut(xs); }
fn cut_later(xs: i64[>..]&) { defer cut(xs); }
fn add(xs: i64[>..]&) { xs.push(1); }
fn total(xs: const i64[:]) -> i64 { return xs.len; }
fn twice<F>() { F(); F(); }

fn tested(a: const i64[:], b: const i64[:], i: i64) -> i64 {
    var t = 0;
    if i >= 0 && i < a.len {
        t += a[i]; // yes
        t += b[i]; // no
    } else {
        t += a[i]; // no
    }
    t += a[i]; // no
    if i >= 0 && i <= a.len {
        t += a[i]; // no
    }
    if i < a.len {
        t += a[i]; // no
    }
    if i >= 0 || i < a.len {
        t += a[i]; // no
    }
    if b.len == 0 || i >= 0 && i < a.len {
        t += a[i]; // no
    }
    if !(i < 0 || i > a.len) {
        t += a[i]; // no
    }
    if !(i < 0 || i >= a.len) {
        t += a[i - 1]; // no
        t += a[i]; // yes
    }
    if i > 0 && i <= a.len {
        t += a[i - 1]; // yes
        t += a[i]; // no
    }
    if 0 <= i && a.len > i {
        t += a[i]; // yes
    }
    return t;
}
fn leaves(a: const i64[:], i: i64, k: i64) -> i64 {
    if i < 0 || i >= a.len { return 0; }
    var t = a[i]; // yes
    if k < 0 { return 0; }
    if k >= a.len { t = 1; }
    t += a[k]; // no
    return t;
}
fn copies(a: const i64[:], i: i64) -> i64 {
    var t = 0;
    if i >= 0 && i < a.len {
        let j = i;
        t += a[j]; // yes
        let k = clamp(i);
        t += a[k]; // no
        var m = i;
        m += 2;
        t += a[m]; // no
        m = i;
        t += a[m]; // yes
        m = -m;
        t += a[m]; // no
    }
    let n = a.len;
    if i >= 0 && i < n {
        t += a[i]; // yes
    }
    return t;
}
fn steps(a: const i64[:], from: i64) -> i64 {
    var t = 0; var i = from;
    if i < 0 { return 0; }
    while i < a.len {
        t += a[i]; // yes
        i += 1;
        t += a[i]; // no
    }
    i = 0;
    while i < a.len {
        i++;
        if i < a.len {
            t += a[i]; // yes
        }
    }
    t += a[i]; // no
    i = a.len;
    while i > 0 {
        i -= 1;
        t += a[i]; // yes
    }
    i = a.len - 1;
    while i >= 0 {
        t += a[i]; // yes
        i -= 1;
        t += a[i]; // no
    }
    return t;
}
fn turns(a: const i64[:], i: i64, n: i64) -> i64 {
    var t = 0; var k = i;
    if k >= 0 && k < a.len {
        for x in 0..n {
            t += a[k]; // no
            k += 1;
        }
    }
    return t;
}
fn jumps(a: const i64[:], n: i64) -> i64 {
    var t = 0; var i = 0;
    while i < a.len {
        t += a[i]; // yes
        if t > n { i = n; break; }
        i += 1;
    }
    if i < a.len {
        t += a[i]; // no
    }
    if n >= 0 && n < a.len {
        i = n;
        for x in 0..n {
            t += a[i]; // no
            if t > n { i = t; continue; }
        }
    }
    return t;
}
fn leftover(a: const i64[:], n: i64) -> i64 {
    var t = 0; var i = n;
    while true {
        if t > n { break; }
        if i >= 0 && i < a.len { return a[i]; } // yes
        t += 1;
    }
    t += a[i]; // no
    i = 0;
    while i >= a.len {
        if n > t { break; }
    }
    return t + a[i]; // no
}
fn ranges(a: const i64[:], lo: i64, hi: i64) -> i64 {
    var t = 0;
    for i in 0..a.len {
        t += a[i]; // yes
    }
    for i in lo..a.len {
        t += a[i]; // no
    }
    for i in 0..hi {
        t += a[i]; // no
    }
    if hi <= a.len {
        for i in 0..hi {
            t += a[i]; // yes
        }
    }
    for i in 0..a.len + 1 {
        t += a[i]; // no
    }
    for e, i in a {
        t += e + a[i]; // yes
    }
    return t;
}
fn pops(r: Rows&, i: i64) -> i64 {
    var t = 0;
    if i < 0 || i >= r.xs.len { return 0; }
    r.xs.push(4);
    t += r.xs[i]; // yes
    add(r.xs);
    t += r.xs[i]; // yes
    r.count += 1;
    t += r.xs[i]; // yes
    r.xs.pop();
    t += r.xs[i]; // no
    if i >= r.xs.len { return 0; }
    cut_again(r.xs);
    t += r.xs[i]; // no
    if i >= r.xs.len { return 0; }
    r.xs = [];
    t += r.xs[i]; // no
    return t;
}
fn defers(xs: i64[>..]&, i: i64) -> i64 {
    if i < 0 || i >= xs.len { return 0; }
    cut_later(xs);
    return xs[i]; // no
}
fn grows(r: Rows&) -> i64 {
    var t = 0;
    for e, i in r.xs {
        t += e + r.xs[i]; // yes
    }
    for e, i in r.xs {
        if t < 9 { r.xs.push(1); }
        t += r.xs[i]; // no
    }
    return t;
}
fn swaps(two: Two, i: i64) -> i64 {
    var s = two.a; var t = 0;
    if i < 0 || i >= s.len { return 0; }
    t += s[i]; // yes
    t += two.a[i]; // no
    s = two.b;
    t += s[i]; // no
    s = { if i >= s.len { return 0; } two.a };
    t += s[i]; // no
    return t;
}
fn borrows(a: const i64[:], from: i64) -> i64 {
    var i = from; var t = 0;
    if i >= 0 && i < a.len {
        bump(i);
        t += a[i]; // no
    }
    var j = from;
    if j >= 0 && j < a.len {
        twice() { j += 1; };
        t += a[j]; // no
    }
    return t;
}
fn traps(a: const i64[:], b: const i64[:], i: i64, k: i64) -> i64 {
    var t = a[i]; // kept
    t += a[i]; // yes
    t += b[i]; // no
    if t > 0 { t += b[k]; } // kept
    t += b[k]; // no
    return t;
}
fn order(xs: i64[>..]&, i: i64) {
    if i >= 0 && i < xs.len {
        xs[i] = total(xs); // yes
        xs[i] = { cut(xs); 1 }; // no
    }
}
fn narrow(a: const i64[:], i: i32, u: u8) -> i64 {
    var t = 0;
    if i >= 0 && i as i64 < a.len {
        t += a[i]; // yes
    }
    if u as i64 < a.len {
        t += a[u]; // yes
    }
    if i >= 0 && i as u8 as i64 < a.len {
        t += a[i]; // no
    }
    return t;
}
fn arms(a: const i64[:], i: i64, n: i64) -> i64 {
    var t = 0; var j = 0;
    match n {
        0 => { t += a[i]; }, // kept
        _ => { t += a[i]; } // no
    }
    t += a[i]; // no
    while j < a.len {
        t += a[j]; // no
        match t { 7 => { j = n; }, _ => { return t; } }
    }
    return t;
}
fn halfway(a: i64[>..]&, i: i64) -> i64 {
    if i < 0 || i >= a.len { return 0; }
    while true {
        a = [7, { if i > 0 { break; } 2 }, 3];
        return 0;
    }
    return a[i]; // no
}
fn halfway_field(r: Rows&, i: i64, n: i64) -> i64 {
    if i < 0 || i >= r.xs.len { return 0; }
    for x in 0..n {
        if x > 0 { return r.xs[i]; } // no
        r = Rows { count: 2, xs: [7, { if i > 0 { continue; } 2 }] };
        return 0;
    }
    return 0;
}
fn wraps(a: const i64[:], u: u8, i: i32) -> i64 {
    var t = 0; var x = u; var y = i;
    if x as i64 < a.len {
        x -= 1;
        t += a[x]; // no
    }
    x = u;
    if x as i64 < a.len {
        x += 1;
        if x != 0 {
            t += a[x - 1]; // no
        }
    }
    if y >= 0 && y as i64 < a.len {
        y += 1;
        if y as i64 <= a.len {
            t += a[y - 1]; // no
        }
    }
    let n = i;
    y = 0;
    while y < n && n as i64 <= a.len {
        t += a[y]; // yes
        y += 1;
    }
    return t;
}
fn masks(a: const i64[:], i: i64, m: i64) -> i64 {
    var t = 0;
    if m >= 0 && m as i32 as i64 < a.len {
        t += a[m]; // no
    }
    let k = i & 7;
    if k < a.len {
        t += a[k]; // yes
    }
    let j = i & m;
    if j < a.len {
        t += a[j]; // no
    }
    return t;
}
fn changes(a: const i64[:], from: i64) -> i64 {
    var j = from;
    let k = j & ({ j = 5; -1 });
    if k < a.len { return a[k]; } // no
    return 0;
}
fn main() {}
