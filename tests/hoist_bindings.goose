// The pinned compiler looks for writes in only the first initializer of
// a declaration. It reuses the old length at -O2.
fn f(b: i64[>..<]&) -> i64 {
    var t = 0;
    for i in 0..3 { t += b.len * 100; let x, y = 1, b.pop(); t += x + y; }
    return t;
}
fn main() { var b: i64[>..<] = [5, 6, 7, 8]; print(f(b)); }
