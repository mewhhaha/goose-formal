fn identity(n: i64) -> i64 { return n; }

fn both(a: const i64[:], i: i64, x: bool, y: bool) -> bool {
    let n = a[i];
    return x || y || a[i] == n;
}

fn bypass(a: const i64[:], i: i64, x: bool) -> bool {
    return (x || a[i] == 1) && a[i] == 2;
}

fn only_one_arm(a: const i64[:], i: i64, x: bool) -> i64 {
    var n = 0;
    if x { n = a[i]; }
    return n + a[i];
}

fn replaced(a: const i64[:], i: i64, j: i64, x: bool) -> i64 {
    var k = i;
    let n = a[k];
    if x { k = j; }
    return n + a[k];
}

fn one_call(a: const i64[:], i: i64, x: bool) -> bool {
    let n = a[i];
    return x || identity(i) == n || a[i] == n;
}

fn converted(a: const u8[:], i: i64) -> i64 {
    if i < 0 || i >= a.len { return 0; }
    let count = a.len;
    return count + (a[i] as i64);
}

fn replaced_after_guard(a: const i64[:], i: i64, j: i64) -> i64 {
    var k = i;
    if k < 0 || k >= a.len { return 0; }
    k = j;
    return a[k];
}

fn store_in_arm(a: i64[:], i: i64, x: bool) -> i64 {
    let n = a[i];
    if x { a[i] = 4; }
    return n + a[i];
}

fn local_read(a: const i64[:], i: i64, x: bool) -> i64 {
    let n = a[i];
    if x { let _size = a.len; }
    return n + a[i];
}
