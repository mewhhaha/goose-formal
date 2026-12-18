export fn multiply(a: i64, b: i64) -> i64 {
    return a * b;
}

export fn left_stride(a: i64) -> i64 {
    return 4294967296 * a;
}

export fn right_stride(a: i64) -> i64 {
    return a * 4294967296;
}

export fn chunk_offset(a: i64) -> i64 {
    return a * 16;
}

export fn four_bytes(a: i64) -> i64 {
    return a * 4;
}

export fn eight_bytes(a: i64) -> i64 {
    return a * 8;
}

export fn double_left(a: i64) -> i64 {
    return 2 * a;
}

export fn double_right(a: i64) -> i64 {
    return a * 2;
}

export fn unit_stride(a: i64) -> i64 {
    return a * 1;
}

export fn zero_stride(a: i64) -> i64 {
    return a * 0;
}
