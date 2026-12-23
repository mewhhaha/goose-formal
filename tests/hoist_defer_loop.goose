// The deferred loop uses the length cached by the loop that returns.
// On the normal exit it caches its own copy, which is up to date.
fn g(a: i64[>..]&) -> i64 {
    var t = 0;
    defer { var s = 0; for j in 0..2 { s += a.len; } print(s); }
    defer a.push(1);
    for i in 0..3 { t += a.len; if i == 2 { return t; } }
    return t;
}
fn main() { var a: i64[>..] = [1]; print(g(a)); }
