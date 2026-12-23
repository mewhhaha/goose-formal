struct P { x: i64 }
fn reads(p: P&) -> i64 { return p.x; }
fn sets(p: P&) { p.x = 1; }
fn reads2(p: i64[:]) -> i64 { return p[0]; }
fn sets2(p: i64[:]) { p[0] = 1; }
fn a() -> i64 { let p = P { x: 3 }; return reads(p); }
fn b() -> i64 { let p = P { x: 3 }; sets(p); return p.x; }
fn c() -> i64 { let p = [1, 2]; sets2(p[..]); return reads2(p[..]) + p[0]; }
fn d() -> i64 { let p = [1, 2]; p[0] = 9; return p[0]; }
struct Q { xs: i64[2] }
fn e() -> i64 { var q = Q { xs: [1, 2] }; let t = q.xs; t[0] = 7; return q.xs[0] * 100 + t[0]; }
fn f() -> i64 { let p = P { x: 3 }; p.x = 4; return p.x; }
