fn shift_i64(x: i64, count: i64) -> i64 {
    return x << count;
}

fn flip_u64(x: u64) -> u64 {
    return ~x;
}

fn join_flags(a: u8, b: u8) -> u8 {
    return a | b;
}

fn same_flag(a: bool, b: bool) -> bool {
    return a == b;
}

fn different_flag(a: bool, b: bool) -> bool {
    return a != b;
}
