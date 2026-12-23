struct Log { last: i64, full: bool }
struct State { current: i64, extra: i64 }

fn mark(log: Log&, state: State&) {
    log.last = 1;
    state.current = 3;
}

fn finish(log: Log&, state: State&, stop: bool) {
    if stop {
        let prior = log.last;
        state.current = prior;
        return;
    }
    log.last = state.extra;
    state.current = 4;
}

// Several array readers keep the address resolver out of line. The two
// functions above then call it before each access.
struct Row { first: i64, second: i64 }
struct Table { rows: Row[>..]& }
fn first(table: const Table&, i: i64) -> i64 { return table.rows[i].first; }
fn second(table: const Table&, i: i64) -> i64 { return table.rows[i].second; }

// A written record can also hold the table that a branch reads.
struct Item { on: bool, value: i64 }
struct Items { items: Item[>..]&, used: i64 }
fn choose(log: Log&, state: Items&, i: i64) {
    if state.items[i].on { log.last = 1; } else if log.full { state.used = 1; }
    state.items[i].value = 2;
}

// A stored byte array is a table of rows. An array of the same type that
// is only read stays one view.
struct Memo { bytes: u8[>..]&, used: i64 }
struct Source { bytes: u8[>..]&, used: i64 }
fn clear(log: Log&, memo: Memo&, i: i64) { memo.bytes[i] = 0; log.last = i; }
fn fill(log: Log&, memo: Memo&, i: i64) { memo.bytes[i] = 255; log.last = i; }
fn copy(log: Log&, memo: Memo&, source: const Source&, i: i64) { memo.bytes[i] = source.bytes[i]; log.last = i; }
