export fn advance(start: i64, delta: i64) -> i64 {
    var cursor = start;
    cursor += delta;
    return cursor;
}

export fn rewind(start: i64, delta: i64) -> i64 {
    var cursor = start;
    cursor -= delta;
    return cursor;
}

export fn include_flag(flags: i64, mask: i64) -> i64 {
    var result = flags;
    result |= mask;
    return result;
}

export fn optional_advance(start: i64, delta: i64, active: bool) -> i64 {
    var cursor = start;
    if active { cursor += delta; }
    return cursor;
}

export fn pack_flags(a: bool, b: bool, c: bool) -> i64 {
    var flags = 0;
    if a { flags += 1; }
    if b { flags += 2; }
    if c { flags += 4; }
    return flags;
}
