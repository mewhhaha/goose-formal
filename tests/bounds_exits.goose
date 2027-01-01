// A return from a calling function builds its result where that function's
// caller wants it, maybe over a record that is read meanwhile. This is a whole
// program, because a library can't name the function that it returns from.
struct Spot { x: i64, small: i64 }
struct Glass { n: i64, spot: Spot, at: const i64[:], xs: i64[>..] }
let SHORT: i64[4] = [1, 2, 3, 4];
let LONG: i64[6] = [1, 2, 3, 4, 5, 6];
var glass: Glass = Glass { n: 1, spot: Spot { x: 1, small: 1 }, at: LONG[..], xs: [1] };
// The names here only move the numbers of the symbols that follow.
fn padding(a: const i64[:], b: i64, c: i64, d: i64, e: i64, f: i64, h: i64, j: i64) -> i64 { let q = a.len; let w = q; return w; }
fn leave_number(a: const i64[:]) {
    let r: const Spot& = glass.spot;
    if r.x < 0 || r.x >= a.len { return; }
    let before = a[r.x]; // yes
    return Glass { n: ({ if r.x < 0 || r.x >= a.len { return; } before }), spot: Spot { x: 900, small: 1 }, at: a, xs: [a[r.x]] } from make_number; // no
}
fn make_number() -> Glass {
    leave_number(SHORT[..]);
    return Glass { n: 1, spot: Spot { x: 1, small: 1 }, at: SHORT[..], xs: [2] };
}
fn leave_length() {
    return Glass { n: ({ if glass.at.len < 6 { return; } 900 }), spot: Spot { x: 1, small: 1 }, at: SHORT[..1],
        xs: [glass.at[5]] } from make_length; // no
}
fn make_length() -> Glass {
    leave_length();
    return Glass { n: 1, spot: Spot { x: 1, small: 1 }, at: SHORT[..], xs: [2] };
}
fn main() {
    print(padding(SHORT[..], 1, 1, 1, 1, 1, 1, 1));
    glass = make_number();
    glass = make_length();
}
