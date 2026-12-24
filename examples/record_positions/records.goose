// Record references stand between and behind other parameters. The model
// lists the fields of all records first, but each value keeps its slot.
struct Log { last: i64, full: bool }
struct State { current: i64, extra: i64 }

fn total(scale: i64, log: const Log&, extra: bool, state: const State&) -> i64 {
    return if extra { state.extra } else if log.full { log.last } else { scale };
}

fn note(value: i64, log: const Log&, state: State&) {
    if log.full { state.current = value; }
    state.extra = log.last;
}

// The callee declares its parameters in another order.
fn relay(state: State&, value: i64, log: const Log&) {
    note(value, log, state);
}

fn both(value: i64, log: Log&, stop: bool, state: State&) {
    log.last = value;
    if stop { return; }
    state.current = log.last;
    log.full = false;
}

fn settle(value: i64, log: const Log&, state: State&) -> bool {
    if log.full { return false; }
    state.current = value;
    return true;
}
