// Operations on integers narrower than i64, and between widths.
fn add_u8(a: u8, b: u8) -> u8 { return a + b; }
fn add_letter(a: u8) -> u8 { return a + 32; }
fn mul_i32(a: i32, b: i32) -> i32 { return a * b; }
fn negate_i32(a: i32) -> i32 { return -a; }
fn flip_i32(a: i32) -> i32 { return ~a; }
fn sign_i32(a: i32) -> i32 { return a >> 31; }
fn shift_i32(a: i32) -> i32 { return a << 4; }
fn shift_i32_32(a: i32, n: i32) -> i32 { return a << n; }
fn shift_u8(a: u8, n: u8) -> u8 { return a << n; }
fn shift_u8_32(a: u8, n: i32) -> u8 { return a << n; }
fn shift_u8_4(a: u8) -> u8 { return a << 4; }
fn shift_i64_32(a: i64, n: i32) -> i64 { return a << n; }
fn to_i8(a: i64) -> i8 { return a as i8; }
fn to_i16(a: i64) -> i16 { return a as i16; }
fn i32_to_i8(a: i32) -> i8 { return a as i8; }
fn i32_to_i16(a: i32) -> i16 { return a as i16; }
fn i32_wrap_i8(a: i32) -> i8 { return a as! i8; }
fn i32_wrap_i16(a: i32) -> i16 { return a as! i16; }
fn or_i32(a: i32, b: i32) -> i32 { return a | b; }
fn xor_i32(a: i32, b: i32) -> i32 { return a ^ b; }
fn xor_i64(a: i64, b: i64) -> i64 { return a ^ b; }
fn and_u16(a: u16, b: u16) -> u16 { return a & b; }
fn or_u16(a: u16, b: u16) -> u16 { return a | b; }
fn xor_u16(a: u16, b: u16) -> u16 { return a ^ b; }
fn flip_u8(a: u8) -> u8 { return ~a; }
fn flip_u16(a: u16) -> u16 { return ~a; }
fn add_mixed(a: i64, b: u8) -> i64 { return a + b; }
fn sub_mixed(a: i64, b: u8) -> i64 { return a - b; }
fn wide_bits(a: i32) -> u64 { return a as! u64; }
fn wrap_i32(a: i64) -> i32 { return a as! i32; }
fn from_i8(a: i8) -> i64 { return a as i64; }
fn from_u16(a: u16) -> i32 { return a as i32; }
fn from_u64(a: u64) -> i32 { return a as i32; }
fn to_u64(a: i32) -> u64 { return a as u64; }
fn to_u32(a: i32) -> u32 { return a as u32; }
fn from_u32(a: u32) -> i32 { return a as i32; }
fn bits_u32(a: i32) -> u32 { return a as! u32; }
fn bits_i32(a: u32) -> i32 { return a as! i32; }
fn same_i8(a: i8, b: i8) -> bool { return a == b; }
fn is_two(a: i8) -> bool { return a == 2; }
fn same_i16(a: i16, b: i16) -> bool { return a == b; }
fn below_i16(a: i16, b: i16) -> bool { return a < b; }
fn reach_i16(a: i16, b: i16) -> bool { return a >= b; }
fn negative_i16(a: i16) -> bool { return a < 0; }
fn other_u16(a: u16, b: u16) -> bool { return a != b; }
fn below_u16(a: u16, b: u16) -> bool { return a < b; }
fn above_mixed(a: i16, b: i64) -> bool { return a > b; }
fn below_mixed(a: i32, b: i64) -> bool { return a < b; }
fn equal_mixed(a: i64, b: u16) -> bool { return a == b; }
fn at_most_minus(a: i32) -> bool { return a <= -2; }
fn below_minus(a: i32) -> bool { return a < -2147483648; }
fn above_minus(a: i32) -> bool { return a > -70000; }
fn over_minus_one(a: i32) -> bool { return a > -1; }
fn to_minus_one(a: i32) -> bool { return a <= -1; }
fn under_minus_one(a: i32) -> bool { return a < -1; }
fn at_least_minus(a: i32) -> bool { return a >= -5; }
fn at_least_minus_one(a: i32) -> bool { return a >= -1; }
fn at_least_minus_64(a: i32) -> bool { return a >= -64; }
fn at_least_lowest(a: i32) -> bool { return a >= -2147483648; }

// The low word is 4. It must survive each checked unsigned conversion.
let WIDE_FOUR: i64 = 4294967300;
fn packed_u32(a: u32) -> bool { return ((WIDE_FOUR as! i32) as u32) == a; }
fn packed_u8(a: u8) -> bool { return a == ((WIDE_FOUR as! i32) as u8); }
fn packed_u16(a: u16) -> bool { return a == ((WIDE_FOUR as! i32) as u16); }

// The low word is 32769. Check both its set bits and the zero upper half.
let WIDE_HALF: i64 = 4295000065;
fn packed_high_u16(a: u16) -> bool { return a == ((WIDE_HALF as! i32) as u16); }

// The low five input bits survive this negative i32 count.
let NEGATIVE_COUNT: i32 = -5;
fn packed_shift_u8(a: u8) -> u8 { return a << NEGATIVE_COUNT; }
fn packed_shift_u32(a: u32) -> u32 { return a << (NEGATIVE_COUNT as! u32); }
fn packed_shift_i64(a: i64) -> i64 { return a << NEGATIVE_COUNT; }
