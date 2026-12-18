export fn digit_sum(value: i64) -> i64 {
    if value >= 10 && value < 100 { return value / 10 + value % 10; }
    return 0;
}

export fn ascii_single(value: i64) -> u8 {
    if value >= 0 && value < 10 { return ('0' + value) as u8; }
    return 0;
}

export fn ascii_tens(value: i64) -> u8 {
    if value >= 10 && value < 100 { return ('0' + value / 10) as u8; }
    return 0;
}

export fn ascii_units(value: i64) -> u8 {
    if value >= 10 && value < 100 { return ('0' + value % 10) as u8; }
    return 0;
}
