struct Pair { left: i32, right: i32, done: bool = false }
struct Row { value: i32, next: i32 }
root struct Prog { nodes: Row[>..] }

fn hide(rows: Pair[>..]&, left: i64) { rows.push(Pair { left: left as i32, right: -1 }); }

fn unique(rows: Pair[>..]&, left: i32, right: i32) {
    if left < 0 { return; }
    for row in rows { if row.left == left && row.right == right { return; } }
    rows.push(Pair { left: left, right: right });
}

fn from_start(xs: i64[>..]&, start: i64, x: i64) {
    for i in start..xs.len { if xs[i] > x { return; } }
    xs.push(x);
}

fn twice(xs: i64[>..]&, x: i64) {
    for y in xs { if y == x { return; } }
    for y in xs { if y == x + 1 { return; } }
    xs.push(x);
}
fn after_push(xs: i64[>..]&, x: i64) {
    xs.push(x);
    for y in xs { if y == x { return; } }
    xs.push(x);
}
fn short_range(xs: i64[>..]&, x: i64) {
    for i in 0..xs.len - 1 { if xs[i] == x { return; } }
    xs.push(x);
}
fn pushed_first(xs: i64[>..]&, x: i64) {
    for y in xs { if y == x { xs.push(y); return; } }
    xs.push(x);
}
fn stops(xs: i64[>..]&, x: i64) {
    for y in xs { if y == x { break; } }
    xs.push(x);
}
fn both(xs: i64[>..]&, ys: const i64[>..]&, x: i64) {
    for y in ys { if y == x { return; } }
    xs.push(x);
}
fn stored(xs: i64[>..]&, x: i64) {
    for y in xs { if y == x { return; } }
    xs[0] = x;
}
fn popped(xs: i64[>..]&, x: i64) {
    for y in xs { if y == x { return; } }
    xs.push(x);
    xs.pop();
}
fn counted(xs: i64[>..]&, x: i64) {
    var n = 0;
    for y in xs { n = n + 1; if y == x { return; } }
    xs.push(n);
}
fn text(xs: u8[>..]&, x: u8) {
    for y in xs { if y == x { return; } }
    xs.push(x);
}
fn helper(xs: i64[>..]&, x: i64) {
    for y in xs { if y == x { return; } }
    xs.push(x);
}
fn nested(xs: i64[>..]&, x: i64) { helper(xs, x); }

// The guard and the pushed value read another record.
fn beside(p: const Prog&, xs: i64[>..]&, id: i64) {
    if p.nodes[id].next < 0 { return; }
    for y in xs { if y == p.nodes[id].value { return; } }
    xs.push(p.nodes[id].value);
}
