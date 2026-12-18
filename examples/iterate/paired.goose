fn equal_order(left: const i32[:], right: const i32[:]) -> bool {
    if left.len != right.len { return false; }
    for k in 0..left.len {
        if left[k] != right[k] { return false; }
    }
    return true;
}

fn at_position(data: const u8[:], start: i64, end: i64, needle: const u8[:]) -> bool {
    if start + needle.len > end { return false; }
    for k in 0..needle.len {
        if data[start + k] != needle[k] { return false; }
    }
    return true;
}
