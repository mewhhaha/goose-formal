struct Item { flag: bool, value: i64 }
struct State { base: i64, items: Item[>..]&, extra: i64 }

let NONE: i32 = -3;

// The state stands on either side of the slices.
fn flagged(marks: const bool[:], s: const State&, at: i64) -> i64 {
    if at < 0 || at >= marks.len { return s.extra; }
    if marks[at] { return s.base; }
    return 7;
}

fn narrow(s: const State&, keys: const i32[:], at: i64) -> i32 {
    if at < 0 || at >= keys.len { return NONE; }
    return keys[at];
}

fn unsigned(s: const State&, low: const u32[:], high: const u64[:], at: i64) -> u64 {
    if at < 0 || at >= low.len || at >= high.len { return 0; }
    return low[at] as u64 + high[at];
}

fn swapped(s: const State&, a: const i64[:], b: const i64[:], at: i64) -> i64 {
    if at < 0 || at >= a.len || at >= b.len { return s.base; }
    if a[at] == 0 { return b[at]; }
    return a[at];
}

fn records(s: const State&, xs: const Item[:], at: i64) -> i64 {
    if at < 0 || at >= xs.len { return s.items[at].value; }
    if xs[at].flag { return xs[at].value; }
    return s.base;
}

// A write to the state could change what the slice shows.
fn stored(s: State&, xs: const i64[:]) { s.base = xs[0]; }
fn stored_after(xs: const i64[:], s: State&) { s.base = xs[0]; }
fn updated(s: State&, xs: const Item[:]) { s.items[0].value = xs[0].value; }
fn set_base(s: State&, v: i64) -> i64 { s.base = v; return v; }
fn delegated(s: State&, xs: const i64[:]) -> i64 { return set_base(s, xs[0]); }
fn put(s: State&, v: i64) { s.base = v; }
fn relayed(s: State&, xs: const i64[:]) { put(s, xs[0]); }
fn text_stored(s: State&, xs: const u32[:], text: const u8[:]) { s.base = text.len; }

// The reference can be an element of the slice.
fn lent(n: i64&, xs: const i64[:], at: i64) -> i64 { n = 3; return xs[at]; }
fn lent_after(xs: const Item[:], n: i64&) -> i64 { n = 3; return xs[0].value; }
