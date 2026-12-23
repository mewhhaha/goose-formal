// The deferred loop loads the new length but takes over the pointer that
// the returning loop cached before the assignment.
fn g(x: i64[:], y: i64[:]) -> i64 {
    var a = x; var t = 0;
    defer { for j in 0..2 { print(a[j]); } }
    defer a = y;
    for i in 0..a.len { t += a[i] + a[i]; if i == 1 { return t; } }
    return t;
}
fn main() { let x = [1, 2]; let y = [7, 8]; print(g(x[..], y[..])); }
