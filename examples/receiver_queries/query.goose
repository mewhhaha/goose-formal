struct Row { tag: i64 }
struct Cache { rows: Row[>..]& }

fn put(c: Cache&, key: i64, tag: i64) {
    c.rows[key].tag = tag;
}

fn remember(c: Cache&, key: i64, tag: i64, answer: bool) -> bool {
    put(c, key, tag);
    return answer;
}

// A hit on the first key must not access the second. The keys may alias.
fn select_key(c: Cache&, first: i64, second: i64, hit: bool) -> bool {
    if remember(c, first, 1, hit) || remember(c, second, 2, false) { return true; }
    return false;
}

fn classify(c: Cache&, key: i64, tag: i64) -> i64 {
    put(c, key, tag);
    return tag;
}

// The classification write must survive the final update of the other key.
fn update_key(c: Cache&, key: i64, other: i64, tag: i64, enabled: bool) -> bool {
    var answer = false;
    if enabled { answer = classify(c, key, tag) == 1; }
    else { answer = false; }
    if answer { put(c, other, 2); } else { put(c, other, 3); }
    return answer;
}
