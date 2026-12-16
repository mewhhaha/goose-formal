struct Entry { tag: i32, index: i32, spare: i64 = 0 }
struct Owner { entries: Entry[>..]&, other: Entry[>..]& }

export fn insert(p: Owner&, tag: i64, index: i64) -> i64 {
    let saved = p.entries.len;
    p.entries.push(Entry { tag: tag as i32, index: index as i32 });
    return saved;
}

export fn wrong_table(p: Owner&, tag: i64, index: i64) -> i64 {
    let saved = p.other.len;
    p.entries.push(Entry { tag: tag as i32, index: index as i32 });
    return saved;
}

export fn new_length(p: Owner&, tag: i64, index: i64) -> i64 {
    let saved = p.entries.len;
    p.entries.push(Entry { tag: tag as i32, index: index as i32 });
    return p.entries.len;
}

export fn two_rows(p: Owner&, change: bool) -> i64 {
    let first = insert(p, 1, 6);
    p.entries[first].index = insert(p, 3, 4) as i32;
    if change { p.entries[first].spare = 5; }
    return first;
}

export fn beyond_end(p: Owner&) -> i64 {
    let first = insert(p, 1, 2);
    p.entries[p.entries.len].spare = 5;
    return first;
}

export fn wrong_write(p: Owner&) -> i64 {
    let first = insert(p, 1, 2);
    p.other[first].spare = 5;
    return first;
}

export fn hidden(p: Owner&) -> i64 {
    return 1 + insert(p, 1, 2);
}

export fn unstable(p: Owner&) -> i64 {
    let first = insert(p, 1, 2);
    p.entries[p.entries.len].index = insert(p, 3, 4) as i32;
    return first;
}

export fn other_owner(p: Owner&, q: Owner&) -> i64 {
    let first = insert(q, 1, 2);
    p.entries[first].spare = 5;
    return first;
}
