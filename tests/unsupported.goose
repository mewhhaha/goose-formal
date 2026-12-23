// Valid functions that the type check must refuse. A wrong type could pass
// for each of them, because the rules do not follow the compiler this far.
struct P { x: i64 }
struct Q { u: i32 }
let G = 7;
fn overloaded(a: i64, b: i64) -> i64 { return 1; }
fn overloaded<T, U>(a: T, b: U) -> i64 { return 2; }
fn twice<T>(a: T) -> T { return a + a; }

fn nested_arms(c: bool) -> i64 { let x = if c { [200, 100] } else { [1, 2] }; return x[0] + x[1]; }
fn nested_block() -> i64 { let x = { [200, 100] }; return x[0] + x[1]; }
fn nested_array() -> i64 { let x = [[200, 100], [1, 2]]; return x[0][0] + x[0][1]; }
fn nested_fill() -> i64 { let x = [[200, 100]; 2]; return x[0][0] + x[0][1]; }
fn nested_record(p: P&) -> i64 { let x = { [p] }; x[0].x = 5; return p.x; }
fn literal_first(a: i32) -> i64 { let x = [7, a as i64]; return x[1] * x[1]; }
fn shift_first(c: bool, a: i32, n: i64) -> i64 { let x = if c { 1 << n } else { a }; return x * x; }
fn shift_last(c: bool, a: i32, n: i64) -> i64 { let x = if c { a } else { 1 << n }; return x * x; }
fn shift_factor(c: bool, a: u8, b: u8, n: i64) -> i64 { return (if c { a } else { 3 << n }) * b; }
fn shift_bound(a: i32, n: i64) -> i64 { var t = 0; for i in a..(1 << n) { t += i * i; } return t; }
fn large_literal(c: bool, a: i32, b: u8) -> i64 { return a & (if c { b } else { 70000 }); }
fn quotient(a: i32) -> i64 { return a * (10 / 3); }
fn constant_factor(a: i32) -> i64 { return a * G; }
fn constant_shift(a: i32, n: i64) -> i64 { return a + (G << n); }
fn constant_bound(a: i32) -> i64 { var t = 0; for i in a..G { t += i * i; } return t; }
fn constant_arm(c: bool, a: i32) -> i64 { let x = if c { a } else { G }; return x * x; }
fn overload(a: i64, b: i32) -> i64 { return overloaded(a, b); }
fn literal_argument() -> i64 { return twice(200); }
fn constant_count() -> i32 { let x: i32 = (1 << G) >> 20; return x; }
fn returned_count() -> i32 { return (1 << G) >> 20; }
fn added_count(a: i32) -> i32 { return a + ((1 << G) >> 20); }
fn listed_count(a: i32) -> i32 { let x = [a, (1 << G) >> 20]; return x[1]; }
fn declared_quotient() -> i32 { let x: i32 = 5 / 2; return x; }
fn shifted_quotient() -> i32 { let x: i32 = ((5 / 1) << 40) >> 20; return x; }
fn listed_quotient(a: i32) -> i32 { let x = [a, 5 / 2]; return x[1]; }
fn stored_quotient() -> i32 { let r = Q { u: ((5 / 1) << 40) >> 20 }; return r.u; }
