extern fn ctz(x: u64) -> i64 = "gs_ctz";

export fn clear_low(word: u64, cell: i64) -> u64 {
    var all: u64 = 0; all = ~all;
    return word & (all << (cell & 63));
}

export fn bit_scan(word: u64) -> i64 {
    return ctz(word);
}

export fn first_from(word: u64, cell: i64) -> i64 {
    var all: u64 = 0; all = ~all;
    let bits = word & (all << (cell & 63));
    if bits != 0 { return ctz(bits); }
    return -1;
}

export fn offset_mask(word: u64, cell: i64) -> u64 {
    return word << (cell & 63);
}

export fn logical_offset(word: u64, cell: i64) -> u64 {
    return word >> (cell & 63);
}
