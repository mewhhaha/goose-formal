// A record passed by value reaches the machine as the address of a whole
// record. The function reads its fields in place and writes nothing.
struct Item { on: bool, row: i64, weight: i64 }
struct Row { depth: i16, weight: i64 }
struct Table { rows: Row[>..]&, base: i64 }

fn weight(it: Item, extra: i64) -> i64 {
    return if it.on { it.weight } else { extra };
}

fn tail(extra: i64, it: Item) -> i64 {
    return if it.on { it.weight } else { extra };
}

// The value stands before the reference here and behind it below.
fn first(it: Item, t: const Table&) -> i64 {
    return if it.on { it.weight } else { t.base };
}

fn level(t: const Table&, it: Item) -> bool {
    return it.on && t.rows[it.row].depth == 1;
}

// The compiler inlines the row lookup if only one function needs it, and
// the profile covers the call.
fn heavy(t: const Table&, it: Item) -> i64 {
    return if it.on { t.rows[it.row].weight } else { it.weight };
}

fn same(a: Item, b: Item) -> bool {
    return a.row == b.row && a.weight == b.weight;
}
