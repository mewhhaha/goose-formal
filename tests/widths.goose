// Each function computes one value whose width must follow from its parts.
fn arms(c: bool, a: i32) -> i64 { let x = if c { a } else { a }; return x * x; }
fn literal_arms(c: bool) -> i64 { let x = if c { 200 } else { 100 }; return x + x; }
fn mixed_arms(c: bool, a: i32, n: i64) -> i64 { let x = if c { a } else { 1 << n }; return x; }
fn braces(a: i32) -> i64 { let x = { a }; return x * x; }
fn difference(c: bool) -> i64 { return (if c { 1 } else { 0 }) - 1; }
fn shifted(c: bool, a: i32) -> i64 { return (if c { a } else { a }) << 20; }
fn negated(c: bool, a: i32) -> i64 { return -(if c { a } else { a }); }
fn factor(c: bool, a: i32) -> i64 { return a * (if c { a } else { a }); }
fn iterated(n: i32) -> i64 { var t = 0; for i in 0..n { t += i * i; } return t; }
fn listed() -> i64 { let x = [200, 100]; return x[0] + x[1]; }
fn filled() -> i64 { let x = [200; 2]; return x[0] + x[1]; }
fn compared(a: i32, n: i64) -> bool { return a == 1 << n; }
fn masked(a: i32, n: i64) -> i64 { let x = a & ~(1 << n); return x * x; }
fn wanted(n: i64) -> i64 { let x: u32 = (1 << n) - 1; return x; }
fn wanted_arms(c: bool, n: i64) -> i64 { let x: u8 = if c { 1 << n } else { 2 }; return x; }

struct Pair { x: i64, y: i64 }
struct Other { x: i64, y: i64 = 2 }
fn labels(a: i64, b: i64) -> i64 { let p = Pair { y: a, x: b }; let q = Other { x: a, y: b };
    let small: u8[2] = [1, 2]; let middle: i32[2] = [1, 2]; return p.x + q.y; }
fn change(p: Pair&?) { if p != null { p.x = 7; } }
fn alias(p: Pair&) -> i64 { let kept = p; change(kept); return p.x; }
fn stored(p: Pair&) -> i64 { let list = [p]; list[0].x = 5; return p.x; }
fn chosen(a: i32) -> i32 { return a; }
fn chosen(a: i64) -> i64 { return a * a; }
fn twice<T>(a: T) -> T { return a + a; }
fn calls(a: u8) -> i64 { return chosen(5) + twice(200) + twice(a) + chosen(a as i32); }
let first = 1;
let second = 2;
