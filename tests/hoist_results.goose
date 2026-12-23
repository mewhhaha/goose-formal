// The pinned compiler inlines `two` as a break carrying two results and
// looks for writes in only the first. It reuses the old length at -O2.
fn two(b: i64[>..<]&) -> i64, i64 { return 1, b.pop(); }
fn f(b: i64[>..<]&) -> i64 {
    var t = 0;
    for i in 0..3 { t += b.len * 100; let x, y = two(b); t += x + y; }
    return t;
}
fn main() { var b: i64[>..<] = [5, 6, 7, 8]; print(f(b)); }
