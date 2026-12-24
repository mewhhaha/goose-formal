// Two nested loops, the inner one left by a break.
fn subset(old: const i32[:], new: const i32[:]) -> bool {
    for sym in old {
        var found = false;
        for ns in new { if ns == sym { found = true; break; } }
        if !found { return false; }
    }
    return true;
}

// One loop after another.
fn both(a: const i32[:], b: const i32[:], x: i32) -> bool {
    var seen = false;
    for v in a { if v == x { seen = true; break; } }
    if !seen { return false; }
    for v in b { if v == x { return true; } }
    return false;
}

// A loop with several ways into the next round, and with two loops inside.
fn paired(a: const i32[:], b: const i32[:], c: const i32[:]) -> bool {
    for x in a {
        if x == 0 { continue; }
        var left = false;
        for y in b { if y == x { left = true; break; } }
        if !left { continue; }
        for z in c { if z == x { return true; } }
    }
    return false;
}

// More locals than the first sixteen carry their value over a round.
fn blend(a: const i32[:]) -> i64 {
    var p = 1; var q = 2; var r = 3; var s = 4; var t = 5; var u = 6; var v = 7;
    var w = 8; var x = 9; var y = 10; var z = 11; var o = 12; var n = 13;
    for item in a {
        let old = p;
        p = q; q = r; r = s; s = t; t = u; u = v; v = w; w = x; x = y; y = z; z = o; o = n;
        n = old + (item as i64);
    }
    return p * 3 + q * 5 + n * 7 + o;
}

// A shift loop has no table that bounds it.
fn shifts(a: u64, b: u64) -> u64 {
    var x = a; var carry = b;
    while carry != 0 { let next = (x & carry) << 1; x = x ^ carry; carry = next; }
    return x;
}

fn only(a: const i32[:], from: i64) -> bool {
    for v, i in a { if i >= from && v != 3 { return false; } }
    return true;
}

// Both copies of the loop are part of this function in the compiled code.
fn alike(a: const i32[:], b: const i32[:]) -> bool { return only(a, 0) && only(b, 1); }

fn mostly(a: const i32[:], from: i64) -> bool {
    var few = 0; var many = 0; var low = 0;
    for v, i in a {
        if i < from { continue; }
        if v > 3 { many += 1; } else { few += 1; }
        if v < 4 { low += 1; }
        if few > 9 || many > 9 || low > 9 { return false; }
    }
    return few > many && low < many + 3;
}

// The loop stays in the function that this one calls.
fn apart(a: const i32[:], b: const i32[:]) -> bool { return mostly(a, 0) && mostly(b, 1) || mostly(b, 2); }
