struct Limits { stop: i64 }
struct Key { symbol: i64, ref: bool, field: i64 }

// Every return pairs its answer with the fields stored so far. The
// second guard reads the new symbol. The third falls through, so its
// store is visible to the last return.
fn publish_key(limits: const Limits&, key: Key&, id: i64, flag: bool) -> bool {
    if id < 0 { key.symbol = -1; return false; }
    key.symbol = id;
    if key.symbol >= limits.stop { return false; }
    if flag { key.field = id; }
    key.ref = flag;
    return key.field == id;
}

fn relay_key(limits: const Limits&, key: Key&, id: i64) -> bool {
    key.field = 0;
    if id == 0 { return false; }
    return publish_key(limits, key, id, true);
}
