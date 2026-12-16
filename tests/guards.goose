fn use_it(x: i64) -> i64 { return x; }
fn repeated(a: const i64[:], i: i64) -> i64 {
    let n = a[i];
    return n + a[i];
}
fn rebound(a: const i64[:], i: i64, j: i64) -> i64 {
    var k = i;
    let n = a[k];
    k = j;
    return n + a[k];
}
fn called(a: const i64[:], i: i64) -> i64 {
    let n = use_it(a[i]);
    return n + a[i];
}
fn arm(a: const i64[:], i: i64) -> i64 {
    if i > 0 { return a[i]; }
    return a[i];
}
fn partial(a: const i64[:], i: i64) -> i64 { return a[..i].len; }
fn full(a: const i64[:]) -> i64 { return a[..].len; }
fn different(a: const i64[:], i: i64, j: i64) -> i64 {
    let n = a[i];
    return n + a[j];
}
fn across_write(a: i64[:], i: i64) -> i64 {
    a[i] = 4;
    return a[i];
}
