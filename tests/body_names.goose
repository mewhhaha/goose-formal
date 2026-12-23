fn is_name(x: const u8[:]) -> bool { return x == "name"; }

// Two external functions with the same signature.
extern fn external_a(x: i64) -> i64 = "external_a";
extern fn external_b(x: i64) -> i64 = "external_b";
