export fn ratio(value: u64, divisor: u64) -> u64 {
    return value / divisor;
}

export fn residue(value: u64, divisor: u64) -> u64 {
    return value % divisor;
}

export fn tens(value: u64) -> u64 {
    return value / 10;
}

export fn units(value: u64) -> u64 {
    return value % 10;
}

export fn decimal_tens(value: i64) -> i64 {
    if value >= 10 && value < 100 { return value / 10; }
    return 0;
}

export fn decimal_digit(value: i64) -> i64 {
    if value >= 10 && value < 100 { return value % 10; }
    return 0;
}

export fn repeated_digit(value: i64) -> bool {
    if value >= 10 && value < 100 { return value / 10 == value % 10; }
    return false;
}
