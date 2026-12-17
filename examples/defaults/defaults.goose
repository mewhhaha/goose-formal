fn fallback(value: i64, missing: i64 = -1, enabled: bool = true) -> i64 {
    if enabled { return missing; }
    return value;
}

fn absent(value: i64) -> i64 { return fallback(value); }

fn override(value: i64, alternate: i64) -> i64 {
    return fallback(value, alternate);
}

fn width(data: const u8[:], sample: const u8[:] = "key") -> bool {
    return len(data) == len(sample);
}

fn key_width(data: const u8[:]) -> bool { return width(data); }

fn small(enabled: bool, bound: i32 = 3, bypass: bool = false) -> bool {
    return enabled && (bypass || bound == 3);
}

fn ordinary(enabled: bool) -> bool { return small(enabled); }

fn bounded(value: i32) -> bool {
    return 2 < value && value < 300;
}

fn after(value: i32) -> bool { return 300 <= value; }
