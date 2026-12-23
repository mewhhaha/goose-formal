struct P { x: i64 }
fn inc(x: i64&) { x += 1; }
fn a() -> i64 { let p = 3; inc(p); return p; }
