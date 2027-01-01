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
struct Pane { n: i64, at: const i64[:], xs: i64[>..] }
var pane: Pane = Pane { n: 1, at: LONG[..], xs: [1] };
fn leave_length() {
    return Pane { n: ({ if pane.at.len < 6 { return; } 900 }), at: SHORT[..1],
        xs: [pane.at[5]] } from make_length; // no
}
fn make_length() -> Pane { leave_length(); return Pane { n: 1, at: SHORT[..], xs: [2] }; }
// An exit that is given up leaves a part of its value behind.
fn give_up(a: const i64[:], c: i64) {
    loop { return Glass { n: 900, spot: Spot { x: 900, small: 1 }, at: a, xs: [({ if c > 0 { break; } 1 })] } from hold; }
}
fn across(a: const i64[:]) -> i64 {
    let r: const Spot& = glass.spot;
    if r.x < 0 || r.x >= a.len { return 0; }
    give_up(a, a.len);
    return a[r.x]; // no
}
fn hold() -> Glass {
    let m = across(SHORT[..]);
    return Glass { n: 1, spot: Spot { x: 1, small: 1 }, at: SHORT[..], xs: [m] };
}
fn main() {
    print(padding(SHORT[..], 1, 1, 1, 1, 1, 1, 1));
    glass = make_number();
    pane = make_length();
    glass = hold();
}
