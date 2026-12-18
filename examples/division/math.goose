export fn divide(value: i64, divisor: i64) -> i64 {
    return value / divisor;
}

export fn remainder(value: i64, divisor: i64) -> i64 {
    return value % divisor;
}

export fn decimal(value: i64) -> i64 {
    return value % 10;
}

export fn letter(value: i64) -> i64 {
    return value % 26;
}
