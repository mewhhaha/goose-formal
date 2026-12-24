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
fn in_range(a: const i64[:], i: i64) -> i64 {
    if i < 0 || i >= a.len { return 0; }
    return a[i];
}
fn off_by_one(a: const i64[:], i: i64) -> i64 {
    if i < 0 || i > a.len { return 0; }
    return a[i];
}
fn compare(a: u8[:], b: const u8[:]) -> bool {
    if a.len != b.len { return false; }
    for c, i in a { if c != b[i] { return false; } }
    return true;
}
fn wrong_index(a: u8[:], b: const u8[:], j: i64) -> bool {
    if a.len != b.len { return false; }
    for c, i in a { if c != b[j] { return false; } }
    return true;
}
fn last_slot(a: const i64[4]&) -> i64 { return a[3]; }
fn byte_slot(a: const i64[256]&, i: u8) -> i64 { return a[i]; }
fn short_table(a: const i64[255]&, i: u8) -> i64 { return a[i]; }
fn chunks(data: const u8[:]) -> i64 {
    let count = data.len / 8;
    return count / 2;
}
fn tens(x: i64) -> i64 {
    var rest = x;
    var digit = 0;
    while rest > 0 { digit = rest % 10; rest = rest / 10; }
    return digit;
}
fn stale_sign(x: i64, y: i64) -> i64 {
    var rest = x;
    if rest > 0 { rest = y; rest = rest / 10; }
    return rest;
}
fn signed_quotient(x: i64) -> i64 { return x / 8; }
fn guarded(a: const i64[:], i: i64) -> bool {
    return i >= 0 && i < a.len && a[i] != 0;
}
fn nested(a: const u8[:], b: const i64[:], i: i32) -> bool {
    return i >= 0 && i < a.len && b[a[i]] != 0;
}
fn wrong_array(a: const i64[:], b: const i64[:], i: i64) -> bool {
    return i >= 0 && i < a.len && b[i] != 0;
}
fn wrong_slot(a: const i64[:], i: i64, j: i64) -> bool {
    return i >= 0 && i < a.len && a[j] != 0;
}
fn inclusive(a: const i64[:], i: i64) -> bool {
    return i >= 0 && i <= a.len && a[i] != 0;
}
fn intervening(a: const i64[:], i: i64) -> bool {
    return i >= 0 && i < a.len && use_it(i) == a[i];
}
struct Slot { at: i64 }
fn field_index(a: i64[:], s: const Slot&) -> i64 { a[s.at] = 1; return a[s.at]; }
