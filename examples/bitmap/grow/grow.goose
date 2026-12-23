root struct Marks { words: u64[>..], groups: u64[>..] }

// Grow both arrays to hold a word, then set its bit and its summary bit.
// The proof covers calls that find both arrays large enough.
fn reserve(m: Marks&, word: i64, bit: u64, group_bit: u64) {
    while m.words.len <= word { m.words.push(0); }
    while 64 * m.groups.len < m.words.len { m.groups.push(0); }
    m.words[word] |= bit;
    m.groups[word >> 6] |= group_bit;
}
