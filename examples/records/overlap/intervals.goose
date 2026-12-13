struct Interval { start: i64, end: i64 }

fn before(a: const Interval&, b: const Interval&) -> bool {
    return a.start < b.end;
}

fn overlap(a: const Interval&, b: const Interval&) -> bool {
    return before(a, b) && before(b, a);
}

export fn test_intervals(a: i64, b: i64, c: i64, d: i64) -> bool {
    let first = Interval { a, b };
    let second = Interval { c, d };
    return overlap(first, second);
}
