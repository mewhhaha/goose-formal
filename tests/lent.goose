// A caller owns a position and lends it to a callee for one call.
fn step(p: i64&) -> i64, bool {
    if p >= 100 { return p, false; }
    p += 1;
    return p, true;
}

fn one(p: i64&) -> i64 { p += 1; return p; }

export fn lent(n: i64) -> i64, i64 {
    var pos: i64 = n;
    let old = pos;
    let a, ok = step(pos);
    let b, more = step(pos);
    if ok && more { return old, pos; }
    return a, b;
}

// These results would carry the private position with them.
export fn returned(n: i64) -> i64 { var pos: i64 = n; return one(pos); }
export fn pair_returned(n: i64) -> i64, bool { var pos: i64 = n; return step(pos); }
export fn second_returned(n: i64) -> i64, i64 { var pos: i64 = n; return pos, one(pos); }
export fn nested(n: i64) -> i64 { var pos: i64 = n; return one(pos) + 1; }
