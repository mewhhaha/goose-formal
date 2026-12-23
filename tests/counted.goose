// The first four loops keep every index below the length. In the others
// the length or index can change, or the bound belongs to something else.
struct Rows { count: i64, xs: i64[>..] }
fn plain(a: const i64[:]) -> i64 {
    var t = 0;
    for i in 0..a.len { t += a[i]; }
    return t;
}
fn later(a: i64[:]) -> i64 {
    var t = 0;
    for i in 1..a.len { if t > 9 { break; } a[i] = t; t += a[i]; }
    return t;
}
fn field(r: Rows&) -> i64 {
    var t = 0;
    for i in 0..r.xs.len { t += r.xs[i]; }
    return t;
}
fn beside(a: const i64[:]) -> i64[>..] {
    var out: i64[>..] = [];
    for i in 0..a.len { out.push(a[i]); }
    return out;
}
fn shrinks(r: Rows&) -> i64 {
    var t = 0;
    for i in 0..r.xs.len { t += r.xs[i]; r.xs.pop(); }
    return t;
}
fn rebinds(x: const i64[:], y: const i64[:]) -> i64 {
    var a = x; var t = 0;
    for i in 0..a.len { t += a[i]; a = y; }
    return t;
}
fn another(a: const i64[:], b: const i64[:]) -> i64 {
    var t = 0;
    for i in 0..a.len { t += b[i]; }
    return t;
}
fn unknown(a: const i64[:], lo: i64) -> i64 {
    var t = 0;
    for i in lo..a.len { t += a[i]; }
    return t;
}
fn after(a: const i64[:], j: i64) -> i64 {
    var t = 0;
    for i in 0..a.len { t += a[i + 1] + a[j]; }
    return t;
}
fn deferred(a: const i64[:]) -> i64 {
    var t = 0;
    for i in 0..a.len { defer { t += a[i]; } t += 1; }
    return t;
}
fn bump(x: i64&) { x += 1; }
fn borrowed(a: const i64[:]) -> i64 {
    var t = 0;
    for i in 0..a.len { bump(i); t += a[i]; }
    return t;
}
fn apply<F>() { F(); }
fn captured(a: const i64[:]) -> i64 {
    var t = 0;
    for i in 0..a.len { apply() { bump(i); }; t += a[i]; }
    return t;
}
fn main() {}
