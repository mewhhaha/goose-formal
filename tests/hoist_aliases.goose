// Here the write does reach the pointer or length read by the loop. The
// ordinary compiler must reload it. Each broken compiler in the test
// moves some of these loads and prints a different answer.
struct Row { n: i64, view: i64[:] }
struct Table { n: i64, items: i64[>..] }
struct Outer { n: i64, table: Table }

fn same(a: i64[>..]&, b: i64[>..]&) -> i64 {
    var t = 0;
    for i in 0..3 { t += a.len; b.push(i); }
    return t;
}
fn reborrow(outer: Outer&) -> i64 {
    let table: Table& = outer.table;
    var t = 0;
    for i in 0..3 { t += table.items.len; outer.table.items.push(i); }
    return t;
}
fn field(a: Table&, b: Table&) -> i64 {
    var t = 0;
    for i in 0..3 { t += a.items.len; b.items.push(i); }
    return t;
}
fn element(a: i64[:]&, rows: Row[:], view: i64[:]) -> i64 {
    var t = 0;
    for i in 0..3 { t += a.len + a[0]; rows[0] = Row { n: i, view: view }; }
    return t;
}
fn fresh(rows: Row[:]) -> i64 {
    var t = 0;
    for i in 0..rows.len { let view = rows[i].view; t += view.len * 10 + view[0]; }
    return t;
}
recursive fn grow(a: i64[>..]&, n: i64) -> i64 {
    var t = 0;
    for i in 0..n { if i % 2 == 0 { a.push(i); t += 1; } else { a.push(t); } }
    if t > 90 { return grow(a, t - 90); }
    return t;
}
fn call(a: i64[>..]&) -> i64 {
    var t = 0;
    for i in 0..3 { t += a.len; t += grow(a, 1); }
    return t;
}
fn main() {
    let three: i64[3] = [1, 2, 3]; let one: i64[1] = [9];
    var a: i64[>..] = [1]; print(same(a, a));
    var outer = Outer { n: 0, table: Table { n: 0, items: [1] } }; print(reborrow(outer));
    var rows: Row[2] = [Row { n: 0, view: three[..] }, Row { n: 1, view: one[..] }];
    print(fresh(rows[..]));
    print(field(outer.table, outer.table));
    print(element(rows[0].view, rows[..], one[..]));
    print(call(a));
}
