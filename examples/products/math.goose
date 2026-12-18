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
