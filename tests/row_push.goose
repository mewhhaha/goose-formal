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
