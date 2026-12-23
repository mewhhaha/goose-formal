fn shift_i64(x: i64, count: i64) -> i64 {
    return x << count;
}

fn flip_u64(x: u64) -> u64 {
    return ~x;
}

fn join_flags(a: u8, b: u8) -> u8 {
    return a | b;
}

fn add_u32(a: u32, b: u32) -> u32 {
    return a + b;
}

fn add_u64(a: u64, b: u64) -> u64 {
    return a + b;
}

fn add_byte64(a: u64, b: u8) -> u64 {
    return a + b;
}

fn same_flag(a: bool, b: bool) -> bool {
    return a == b;
}

fn different_flag(a: bool, b: bool) -> bool {
    return a != b;
}

fn is_sentinel(x: i32) -> bool {
    return x == -3;
}

fn is_set(x: i32) -> bool {
    return x != -1;
}

fn is_lowest(x: i32) -> bool {
    return x == -2147483648;
}

fn or_unset(x: i32) -> i32 {
    if x == 7 { return -1; }
    return x;
}
