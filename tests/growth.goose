import parallel;

// Exercise the real Wasm fallback with an independent live allocation.
// A smaller request must not shorten the buffer or clear any old byte.
export fn check(start: i64, target: i64) -> i64 {
    var sentinel: u8[>..] = [];
    for i in 0..257 { sentinel.push(((i * 13 + 19) & 255) as u8); }
    var data: u8[>..] = [];
    for i in 0..start { data.push(((i * 17 + 3) & 255) as u8); }
    gp_grow_u8(data, target);
    let count = if target > start { target } else { start };
    if data.len != count { return 1; }
    for i in 0..start {
        if data[i] != (((i * 17 + 3) & 255) as u8) { return 2; }
    }
    for i in start..count {
        if data[i] != 0 { return 3; }
        data[i] = 217;
    }
    gp_grow_u8(data, count);
    gp_grow_u8(data, start);
    if data.len != count { return 4; }
    for i in start..count { if data[i] != 217 { return 5; } }
    if sentinel.len != 257 { return 6; }
    for i in 0..257 {
        if sentinel[i] != (((i * 13 + 19) & 255) as u8) { return 7; }
    }
    return 0;
}
