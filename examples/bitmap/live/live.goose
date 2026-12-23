struct Cell { root: i32, frame: i32, live: bool, parameter: bool }

// The live cells, as a flag in each row, a bit in a word and a summary
// bit of each nonempty word.
root struct Live { words: u64[>..], groups: u64[>..], cells: Cell[>..], clock: i64 }

fn set_live(l: Live&, cell: i64, word: i64, bit: u64, group_bit: u64, live: bool) {
    if l.cells[cell].live == live { return; }
    l.clock += 1;
    l.cells[cell].live = live;
    if live {
        l.words[word] |= bit;
        l.groups[word >> 6] |= group_bit;
    } else {
        l.words[word] &= ~bit;
        if l.words[word] == 0 { l.groups[word >> 6] &= ~group_bit; }
    }
}

// The same update with both masks computed from the cell.
fn set_cell(l: Live&, cell: i64, live: bool) {
    if l.cells[cell].live == live { return; }
    l.clock += 1;
    l.cells[cell].live = live;
    let word = cell >> 6;
    let one: u64 = 1;
    let bit = one << (cell & 63);
    if live {
        let group = word >> 6;
        l.words[word] |= bit;
        l.groups[group] |= one << (word & 63);
    } else {
        l.words[word] &= ~bit;
        if l.words[word] == 0 {
            let group = word >> 6;
            l.groups[group] &= ~(one << (word & 63));
        }
    }
}
