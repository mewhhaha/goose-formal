// Each loop reads a length or an element across a write that cannot
// change the array's own pointer or length. main prints every result.
struct Table { n: i64, items: i64[>..] }

fn locals() -> i64 {
    var a: i64[>..] = [1, 2]; var b: i64[>..] = [];
    var t = 0;
    for i in 0..3 { t += a.len + a[1]; b.push(i); }
    return t + a.len + b.len;
}
fn older(a: i64[>..]&) -> i64 {
    var b: i64[>..] = [];
    var t = 0;
    for i in 0..3 { t += a.len; b.push(i); }
    return t + b.len;
}
fn kinds(a: i64[>..]&, bytes: u8[>..]&) -> i64 {
    var t = 0; var i = 0;
    while i < 3 { t += a.len + a[0]; bytes.push(65); a[0] = i; i += 1; }
    return t + bytes.len;
}
// Growing the container leaves the view that `view` names in place.
fn spare(views: i64[:][>..]&, more: i64[:]) -> i64 {
    let view: i64[:]& = views[0];
    var t = 0;
    for i in 0..3 { t += view.len + view[0]; views.push(more); }
    return t + views.len;
}
recursive fn opaque(a: i64[>..]&, n: i64) -> i64 { if n > 0 { a.push(n); return opaque(a, n - 1) + 1; } return a.len; }
// A call can grow the array but not the caller's own view of it.
fn private(a: i64[>..]&) -> i64 {
    let view = a[..];
    var t = 0;
    for x in view { t += x + opaque(a, 2); }
    return t;
}
fn inner(table: Table&) -> i64 {
    var t = 0;
    for i in 0..3 { for j in 0..2 { t += table.items[j]; } table.n += t; }
    return t + table.n;
}
fn main() {
    var a: i64[>..] = [3, 4]; var bytes: u8[>..] = [];
    var views: i64[:][>..] = []; views.push(a[..]);
    let one: i64[1] = [9];
    var table = Table { n: 0, items: [5, 6] };
    print(locals()); print(older(a)); print(kinds(a, bytes)); print(spare(views, one[..]));
    print(private(a)); print(inner(table));
}
