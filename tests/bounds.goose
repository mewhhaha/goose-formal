// An access on a line marked "yes" is in bounds whenever it runs. On a
// line marked "no" the reason is missing. "kept" means the access still
// has its check. The other lines index nothing, but some take slices.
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
struct Spot { x: i64, small: i32, at: i64[:] }
struct Parts { first: i64, count: i64, xs: i64[>..] }
struct Window { first: i64, at: i64[:], xs: i64[>..] }
struct Glass { at: const i64[:], xs: i64[>..] }
struct Pair { z: i64, spot: Spot }
var shared: i64[>..] = [1, 2, 3];
let PRIMES: i64[4] = [2, 3, 5, 7];
var big: Glass = Glass { at: PRIMES[..], xs: [1] };
fn popped(x: i64) -> i64 { shared.pop(); return x; }
struct Drain { x: i64 = popped(shared[1]) } // no
struct Drains { all: Drain[3] }
var window: const i64[:] = PRIMES[..];
fn narrow() { window = PRIMES[..1]; }
fn shorten() { if shared.len > 0 { shared.pop(); } }
fn lengthen() { shared.push(1); }
fn shift(s: Spot&) { s.x += 3; }
fn read(s: const Spot&) -> i64 { return s.x; }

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
    t += two.a[i]; // yes
    t += two.b[i]; // no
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

fn casts(a: const i64[:], i: i64) -> i64 {
    // An unchecked cast has no effect, but it can change the number.
    let low = i as! u8;
    if low < a.len { return a[low]; } // yes
    let half = i as! i32;
    if i >= 0 && half < a.len { return a[half]; } // no
    if i >= 0 && i < a.len { return a[i as! i32]; } // no
    return 0;
}
fn globals(i: i64) -> i64 {
    var t = 0;
    if i < 0 || i >= shared.len { return 0; }
    t += shared[i]; // yes
    lengthen();
    t += shared[i]; // yes
    shorten();
    t += shared[i]; // no
    if i < shared.len { shared = [4]; t += shared[i]; } // no
    return t;
}
fn sizes(a: const i64[:], b: i64[>..]&, n: i64) -> i64 {
    var t = 0;
    if a.len > 2 {
        t += a[2]; // yes
        t += a[3]; // no
        t += a[a.len - 3]; // yes
        t += a[a.len - 4]; // no
    }
    if a.len != 0 { t += a[0]; } // yes
    if a.len == 4 { t += a[3]; } // yes
    if a.len != 4 { t += a[0]; } // no
    if a.len <= 0 { t += a[0]; } // no
    if a.len >= n { t += a[0]; } // no
    if n > 0 && n <= a.len { t += a[0]; } // yes
    b.push(n);
    t += b[0]; // yes
    t += b[b.len - 1]; // yes
    t += b[1]; // no
    b.push(n);
    t += b[1]; // yes
    if n > 5 { b.push(n); } else { b.push(1); b.push(2); }
    t += b[2]; // yes
    t += b[3]; // no
    cut(b);
    t += b[0]; // no
    return t;
}
fn kept_sizes(a: const i64[:]) -> i64 {
    var t = a[2]; // kept
    t += a[1]; // yes
    t += a[2]; // yes
    t += a[3]; // no
    return t;
}
fn same_length(a: const i64[:], b: i64[>..]&) -> i64 {
    var t = 0;
    if a.len != b.len { return 0; }
    for i in 0..a.len { t += b[i]; } // yes
    for i in 0..a.len {
        t += b[i]; // no
        cut(b);
    }
    return t;
}
fn grown_length(a: const i64[:], b: i64[>..]&) -> i64 {
    if a.len < b.len { return 0; }
    b.push(1);
    for i in 0..b.len { return a[i]; } // no
    return 0;
}
fn assumes(a: const i64[:], b: const i64[:]) -> i64 {
    var t = 0;
    assert(a.len <= b.len);
    for i in a.len { t += b[i]; } // yes
    for i in b.len { t += a[i]; } // no
    return t;
}
fn counts(a: i64[>..]&, n: i64) -> i64 {
    var t = 0;
    for i in a.len { t += a[i]; } // yes
    for i in a.len {
        t += a[i]; // no
        cut(a);
    }
    for i in n { t += a[i]; } // no
    for i in 4 { t += PRIMES[i]; } // yes
    for i in 5 { t += PRIMES[i]; } // no
    return t;
}
fn masks(a: const i64[:], i: i64, j: i64) -> i64 {
    var t = 0;
    t += PRIMES[i & 3]; // yes
    t += PRIMES[i & 4]; // no
    t += PRIMES[i & j]; // no
    t += PRIMES[((i as! u64) & 3) as! i64]; // yes
    t += PRIMES[i % 4]; // no
    if i >= 0 {
        t += PRIMES[i % 4]; // yes
        t += PRIMES[i % 5]; // no
        t += PRIMES[(i & 1) * 2 + 1]; // yes
        t += PRIMES[(i & 1) * 2 + 2]; // no
    }
    if i < 0 || i >= a.len { return t; }
    t += a[i >> 1]; // yes
    t += a[i & j]; // yes
    t += a[i % j]; // yes
    if i > 3 { return t; }
    t += PRIMES[i]; // yes
    t += PRIMES[3 - i]; // no
    t += PRIMES[i + 1]; // no
    if i < 3 { t += PRIMES[i + 1]; } // yes
    return t;
}
fn climbs(n: i64) -> i64 {
    var t = 0; var k = 0;
    while k < 4 { t += PRIMES[k]; k += 1; } // yes
    k = 0;
    while t < n { t += PRIMES[k]; k += 1; } // no
    var m = 3;
    while t < n { t += PRIMES[m]; m = (m + 1) & 3; } // yes
    return t;
}
fn kept_fixed(i: i64) -> i64 {
    var t = PRIMES[i]; // kept
    t += PRIMES[i]; // yes
    t += PRIMES[i + 1]; // no
    return t;
}
fn views(a: i64[>..]&, i: i64) -> i64 {
    let v: i64[:] = a;
    if i < 0 || i >= a.len { return 0; }
    var t = v[i]; // yes
    a.push(1);
    t += v[i]; // yes
    let late = a[1..];
    t += late[i]; // no
    return t;
}
fn views_later(a: i64[>..]&, b: const i64[:], i: i64) -> i64 {
    var v = b;
    if i < 0 || i >= b.len { return 0; }
    var t = v[i]; // yes
    if t > 3 { v = b[..1]; }
    t += v[i]; // no
    a.push(1);
    return t;
}
fn bits(x: f64) -> i64 {
    let one: f64[1] = [x];
    let raw = bytes_of(one);
    var t = raw[7] as i64; // yes
    for i in 0..8 { t += raw[i]; } // yes
    for i in 0..9 { t += raw[i]; } // no
    return t;
}
fn fields(a: const i64[:], spot: Spot, other: Spot) -> i64 {
    var s = spot; var t = 0;
    if s.x < 0 || s.x >= a.len { return 0; }
    t += a[s.x]; // yes
    t += a[s.small]; // no
    t += a[other.x]; // no
    s.small = 3;
    t += a[s.x]; // yes
    s.x -= 1;
    t += a[s.x]; // no
    if s.x < 0 { return 0; }
    t += a[s.x]; // yes
    s.x++;
    t += a[s.x]; // no
    s.x = 0;
    if a.len > 0 { t += a[s.x]; } // yes
    s = other;
    if a.len > 0 { t += a[s.x]; } // no
    return t;
}
fn inner_fields(a: const i64[:], pair: Pair) -> i64 {
    var p = pair; var t = 0;
    if p.z < 0 || p.z >= a.len { return 0; }
    p.spot.x = 9;
    t += a[p.z]; // yes
    p = pair;
    t += a[p.z]; // no
    return t;
}
fn kept_fields(a: const i64[:], s: Spot) -> i64 {
    var t = a[s.x]; // kept
    t += a[s.x]; // yes
    return t;
}
fn lent_fields(a: const i64[:], spot: Spot) -> i64 {
    var s = spot; var t = 0;
    if s.x < 0 || s.x >= a.len { return 0; }
    shift(s);
    t += a[s.x]; // no
    return t;
}
fn lent_number(a: const i64[:], spot: Spot) -> i64 {
    var s = spot; var t = 0;
    if s.x < 0 || s.x >= a.len { return 0; }
    bump(s.x);
    t += a[s.x]; // no
    return t;
}
fn named_number(a: const i64[:], spot: Spot) -> i64 {
    var s = spot; var t = 0;
    let x: i64& = s.x;
    if s.x < 0 || s.x >= a.len { return 0; }
    x += 1;
    t += a[s.x]; // no
    return t;
}
fn shared_fields(a: const i64[:], s: const Spot&, i: i64) -> i64 {
    if s.x < 0 || s.x >= a.len { return 0; }
    return a[s.x]; // no
}
fn closed_fields(a: const i64[:], spot: Spot) -> i64 {
    var s = spot;
    if s.x < 0 || s.x >= a.len { return 0; }
    twice() { s.x += 1; };
    return a[s.x]; // no
}
fn parts(a: const i64[:], i: i64, j: i64) -> i64 {
    var t = 0;
    t += total(a[0..0]); // yes
    t += total(a[..1]); // no
    t += total(PRIMES[1..4]); // yes
    t += total(PRIMES[1..i & 7]); // no
    t += total(PRIMES[i & 1..(i & 1) + 3]); // no
    t += total(PRIMES[..i & 3]); // yes
    if a.len >= 5 {
        t += total(a[2..5]); // yes
        t += total(a[5..]); // yes
        t += total(a[..5]); // yes
        t += total(a[..6]); // no
        t += total(a[..^1]); // no
        t += total(a[^1..]); // no
    }
    if i >= 0 && i <= a.len {
        t += total(a[i..]); // yes
        t += total(a[..i]); // yes
        t += total(a[1..i]); // no
        t += total(a[j..i]); // no
        t += total(a[i..a.len]); // yes
        if j >= 0 && j <= i { t += total(a[j..i]); } // yes
        if j <= i { t += total(a[j..i]); } // no
        if j >= i { t += total(a[i..j]); } // no
        if i > 0 { t += total(a[1..i]); } // yes
        if i > 0 { t += total(a[2..i]); } // no
    }
    return t;
}
fn global_views(i: i64) -> i64 {
    if i < 0 || i >= window.len { return 0; }
    var t = window[i]; // yes
    narrow();
    t += window[i]; // no
    return t;
}
fn signs(a: const i64[:], i: i64, j: i64) -> i64 {
    var t = 0;
    if i <= 3 && j >= 0 {
        t += PRIMES[i & j]; // no
        let gap = i - j;
        if gap >= 0 { t += PRIMES[gap]; } // no
    }
    if i < a.len && j >= 0 { t += a[i & j]; } // no
    if i >= 0 && i <= 3 {
        let gap = i - j;
        if gap >= 0 { t += PRIMES[gap]; } // no
    }
    if i >= 0 && i <= 4 {
        let less = i - 1;
        if less >= 0 { t += PRIMES[less]; } // yes
    }
    if i >= 0 && i <= 5 {
        let less = i - 1;
        if less >= 0 { t += PRIMES[less]; } // no
    }
    return t;
}
fn wraps(i: i64) -> i64 {
    var t = 0;
    let product = (i & 4611686018427387904) * 2;
    if product <= 3 { t += PRIMES[product]; } // no
    let sum = (i & 4611686018427387904) + (i & 4611686018427387904);
    if sum <= 3 { t += PRIMES[sum]; } // no
    let high = ((i as! u64) & 18446744073709551600) as! i64;
    if high <= 3 { t += PRIMES[high]; } // no
    return t;
}
fn late_count(a: const i64[:], from: i64) -> i64 {
    var i = from; var t = 0;
    let half = i >> ({ i = 5; 1 });
    if half < a.len { t += a[half]; } // no
    i = from;
    let rest = i % ({ i = 5; 3 });
    if rest < a.len { t += a[rest]; } // no
    return t;
}
fn rebuilt(a: const i64[:], c: i64) -> i64 {
    var r = Rows { count: 1, xs: [1, 2] };
    if r.count < 0 || r.count >= a.len { return 0; }
    while true {
        r = Rows { count: 100, xs: [7, { if c > 0 { break; } 2 }, 3] };
        return 0;
    }
    return a[r.count]; // no
}
fn rebuilt_again(a: const i64[:], c: i64) -> i64 {
    var r = Rows { count: 1, xs: [1, 2] }; var t = 0;
    if r.count < 0 || r.count >= a.len { return 0; }
    for i in 0..2 {
        t += a[r.count]; // no
        r = Rows { count: 100, xs: [7, { if c > 0 { continue; } 2 }, 3] };
    }
    return t;
}
fn read_early(a: const i64[:]) -> i64 {
    var r = Rows { count: 1, xs: [1, 2] };
    if r.count < 0 || r.count >= a.len { return 0; }
    r = Rows { count: 100, xs: [7, a[r.count], 3] }; // no
    return r.xs[0]; // no
}
fn whole_view(a: i64[>..]&, i: i64) -> i64 {
    let v = a[..];
    if i < 0 || i >= a.len { return 0; }
    return v[i]; // yes
}
fn learned_early(a: const i64[:]) -> i64 {
    var r = Parts { first: 0, count: 1, xs: [1] };
    r = Parts { first: ({ if r.count < 0 || r.count >= a.len { return 0; } 1 }), count: 100000000,
                xs: [a[r.count]] }; // no
    return r.xs.len;
}
fn learned_and_left(a: const i64[:], c: i64) -> i64 {
    var r = Parts { first: 0, count: 1, xs: [1] };
    while true {
        r = Parts { first: ({ if r.count < 0 || r.count >= a.len { return 0; } 1 }), count: 100000000,
                    xs: [7, ({ if c > 0 { break; } 2 })] };
        return 0;
    }
    return a[r.count]; // no
}
fn learned_length(a: i64[:], b: i64[:]) -> i64 {
    var r = Window { first: 0, at: b, xs: [1] };
    r = Window { first: ({ if r.at.len < 200 { return 0; } 1 }), at: a,
                 xs: [r.at[150]] }; // no
    if r.at.len < 200 { return 0; }
    return r.at[150]; // yes
}
fn learned_elsewhere(a: const i64[:], b: const i64[:]) -> i64 {
    var r = Parts { first: 0, count: 1, xs: [1] };
    r = Parts { first: ({ if b.len < 2 { return 0; } 1 }), count: 3,
                xs: [b[1]] }; // yes
    return r.count;
}
fn index_changes_array(a: const i64[:], b: const i64[:], x: u8) -> i64 {
    var s = a;
    return s[({ s = b; if s.len < 256 { return 0; } x })]; // no
}
// A result is built where the caller keeps it, part by part.
recursive fn result(n: i64) -> Glass {
    if n > 0 { return result(n - 1); }
    if big.at.len < 3 { return Glass { at: PRIMES[..1], xs: [1] }; }
    return Glass { at: PRIMES[..1],
                   xs: [big.at[2]] }; // no
}
recursive fn result_by_name(r: const i64[:]&, n: i64) -> Glass {
    if n > 0 { return result_by_name(r, n - 1); }
    if r.len < 3 { return Glass { at: PRIMES[..1], xs: [1] }; }
    return Glass { at: PRIMES[..1],
                   xs: [r[2]] }; // no
}
fn result_at_end() -> Glass {
    if big.at.len < 3 { return Glass { at: PRIMES[..1], xs: [1] }; }
    Glass { at: PRIMES[..1],
            xs: [big.at[2]] } // no
}
fn result_learned() -> Glass {
    return Glass { at: ({ if big.at.len < 3 { return Glass { at: PRIMES[..1], xs: [1] }; } PRIMES[..1] }),
                   xs: [big.at[2]] }; // no
}
fn passes<F>() -> Glass { return F(); }
fn result_of_block() {
    big = passes() {
        if big.at.len < 3 { return; }
        Glass { at: PRIMES[..1],
                xs: [big.at[2]] } // no
    };
}
fn result_from_own(a: const i64[:]) -> Glass {
    if a.len < 3 { return Glass { at: PRIMES[..1], xs: [1] }; }
    return Glass { at: PRIMES[..1],
                   xs: [a[2]] }; // yes
}
fn use_results() {
    big = result(1); big = result_by_name(big.at, 1); big = result_at_end(); big = result_learned();
}
// Every element of this array computes its default again.
fn defaults() -> i64 {
    if shared.len < 3 { return 0; }
    let d = Drains { .. };
    return d.all[2].x; // yes
}
// The first of several results can share the local that is returned.
struct First { first: i64, xs: i64[] }
fn two_results(c: i64) -> First, i64 {
    var r = First { first: 1, xs: [1, 2, 3] };
    if r.xs.len < 3 || r.first < 0 || r.first >= PRIMES.len { return r, 0; }
    if c > 1 { return First { first: 200, xs: [9] },
        r.xs[2]; } // no
    if c > 0 { return First { first: 200, xs: [9] },
        PRIMES[r.first]; } // no
    return r, r.xs[2]; // no
}
fn use_two() -> i64 { let x, y = two_results(2); return x.first + y; }
fn two_numbers(a: const i64[:]) -> i64, i64 {
    if a.len < 2 { return 0, 0; }
    return a[0], a[1]; // yes
}
fn three_results(c: i64) -> i64, First, i64 {
    var r = First { first: 1, xs: [1, 2, 3] };
    if r.xs.len < 3 { return 0, r, 0; }
    if c > 0 { return r.xs[1], // yes
        First { first: 200, xs: [9] },
        r.xs[2]; } // no
    return 1, r, 1;
}
