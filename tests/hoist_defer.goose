// Returning from the loop runs the deferred push and then the print.
// The pinned compiler prints the length cached before the loop at -O2.
fn g(a: i64[>..]&) -> i64 {
    var t = 0;
    defer print(a.len);
    defer a.push(1);
    for i in 0..3 { t += a.len; if i == 2 { return t; } }
    return t;
}
fn main() { var a: i64[>..] = [1]; print(g(a)); }
