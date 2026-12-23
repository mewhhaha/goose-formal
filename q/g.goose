struct P { x: i64 }
let g = P { x: 1 };
fn b() { g.x = 2; }
fn c() { let xs: const i64[2] = [1, 2]; }
