struct Counter { seen: bool, last: i64, steps: u64 }
struct Owner { tag: u8, total: i64, name: i32, counter: Counter, tail: i64 }

fn note(c: Counter&, value: i64) {
    c.last = value;
    c.steps += 1;
}

fn twice(o: Owner&, first: i64, second: i64) {
    note(o.counter, first);
    note(o.counter, second);
}

fn unless(o: Owner&, stop: bool, value: i64) {
    if stop {
        note(o.counter, 7);
        return;
    }
    note(o.counter, value);
}
