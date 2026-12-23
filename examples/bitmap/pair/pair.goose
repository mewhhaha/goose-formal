// A summary table holds one bit for every word that is not zero.
// life_set_live maintains its bitmaps in the same way.
root struct Marks { words: u64[>..], groups: u64[>..], epoch: i64 }

fn mark(m: Marks&, word: i64, bit: u64, group_bit: u64) {
    m.words[word] |= bit;
    m.groups[word >> 6] |= group_bit;
}

fn erase(m: Marks&, word: i64, bit: u64, group_bit: u64) {
    m.words[word] &= ~bit;
    if m.words[word] == 0 { m.groups[word >> 6] &= ~group_bit; }
}
