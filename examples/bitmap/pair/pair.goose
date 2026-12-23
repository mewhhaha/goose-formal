struct Key { root: i32, depth: i32, global: bool }

// A summary table holds one bit for every word that is not zero.
// life_set_live maintains its bitmaps in the same way.
root struct Marks { words: u64[>..], groups: u64[>..], keys: Key[>..], last: i64 }

fn mark(m: Marks&, word: i64, bit: u64, group_bit: u64) {
    m.words[word] |= bit;
    m.groups[word >> 6] |= group_bit;
}

fn erase(m: Marks&, word: i64, bit: u64, group_bit: u64) {
    m.words[word] &= ~bit;
    if m.words[word] == 0 { m.groups[word >> 6] &= ~group_bit; }
}

// Hold a key row while other fields of the same record change. A bit of
// a global key stays in the summary.
fn release(m: Marks&, cell: i64, word: i64, bit: u64, group_bit: u64) {
    let key: const Key& = m.keys[cell];
    m.last = word;
    m.words[word] &= ~bit;
    if m.words[word] == 0 && !key.global { m.groups[word >> 6] &= ~group_bit; }
}
