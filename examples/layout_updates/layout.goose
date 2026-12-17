// A negative width denotes a miss. An update changes only the width
// of one existing row. The second word is a read-only neighbor.
struct Type { width: i64, data: i64 }
struct Cache { types: Type[>..]& }

fn save_width(p: Cache&, id: i64, value: i64) {
    p.types[id].width = value;
}

fn cached_width(p: Cache&, id: i64, image: bool, run: bool) -> i64 {
    let old = p.types[id].width;
    if old >= 0 { return old; }
    var size: i64 = 8;
    if image { size = 24; }
    else if run { size = 32; }
    save_width(p, id, size);
    return size;
}

fn read_back(p: Cache&, id: i64, width: i64) -> i64 {
    save_width(p, id, width);
    return p.types[id].width;
}

fn repeated(p: Cache&, id: i64, padding: bool, image: bool, run: bool) -> i64 {
    if padding { return 0; }
    let first = cached_width(p, id, image, run);
    let next = cached_width(p, id, false, false);
    return next;
}

fn read_live(p: Cache&, id: i64, width: i64) -> i64 {
    let before: const Type& = p.types[id];
    save_width(p, id, width);
    return before.width;
}

fn read_copy(p: Cache&, id: i64, width: i64) -> i64 {
    let before = p.types[id];
    save_width(p, id, width);
    return before.width;
}
