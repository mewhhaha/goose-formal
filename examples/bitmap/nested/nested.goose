struct Fixed { depths: const i64[>..]&, slots: const i32[>..]& }
root struct Holders { fixed: Fixed, bits: u64[>..], last: i64 }

// Set or clear the holder bit of a symbol. The slot table belongs to
// the caller and is reached through a record stored inside Holders.
fn hold(h: Holders&, symbol: i64, live: bool) {
    h.last = symbol;
    if symbol >= 0 && symbol < h.fixed.slots.len {
        let at = h.fixed.slots[symbol] as i64;
        if at >= 0 {
            let bit: u64 = (1 as u64) << (at & 63);
            if live { h.bits[at >> 6] |= bit; } else { h.bits[at >> 6] &= ~bit; }
        }
    }
}
