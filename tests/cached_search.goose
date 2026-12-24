// Two cached queries over a type graph. The tests edit copies of them.
struct Node { flags: i64 = 0, next: i32 = -1, type_id: i32 = -1 }
struct Type { kind: i64 = 0, element: i64 = -1, first: i64 = -1, memo_id: i32 = -1, memo_flags: u32 = 0 }
root struct Program { nodes: Node[>..], types: Type[>..] }

inline fn prepare(p: Program&, id: i64) {
    if p.types[id].memo_id != (id as i32) { p.types[id].memo_id = id as i32; p.types[id].memo_flags = 0; }
}
inline fn load(p: Program&, id: i64, shift: u32) -> u32 {
    if p.types[id].memo_id != (id as i32) { return 0; }
    return (p.types[id].memo_flags >> shift) & 3;
}
inline fn save(p: Program&, id: i64, shift: u32, val: u32) {
    prepare(p, id);
    p.types[id].memo_flags = (p.types[id].memo_flags & ~(3 << shift)) | (val << shift);
}
inline fn save_bool(p: Program&, id: i64, shift: u32, val: bool) { save(p, id, shift, if val { 2 } else { 1 }); }

recursive fn fixed(p: Program&, id: i64, deep: bool) -> bool {
    if id < 0 || id >= p.types.len { return true; }
    let cached = load(p, id, 12);
    if cached != 0 { return cached == 2; }
    let t: const Type& = p.types[id];
    var res = true;
    if t.kind == 3 { res = false; }
    else if t.kind == 5 { res = t.element >= 0 && fixed(p, t.element, deep); }
    else {
        var field = t.first;
        while field >= 0 {
            let n: const Node& = p.nodes[field];
            if n.flags == 0 && !fixed(p, n.type_id, deep) { res = false; break; }
            field = n.next;
        }
    }
    save_bool(p, id, 12, res);
    return res;
}

recursive fn width(p: Program&, id: i64) -> i64 {
    if id < 0 { return 0; }
    let cached = load(p, id, 0);
    if cached != 0 { return (cached - 1) as i64; }
    let t: const Type& = p.types[id];
    var result: i64 = 0;
    if t.kind == 3 { result = 1; }
    else {
        var field = t.first;
        while field >= 0 {
            let n: const Node& = p.nodes[field];
            if n.flags == 0 { let c = width(p, n.type_id); if c > result { result = c; } }
            field = n.next;
        }
    }
    save(p, id, 0, (result + 1) as u32);
    return result;
}

// A frame query as in cc_frame_size: field loops, a tail call and a helper
// that calls the query back.
recursive fn frame(p: Program&, id: i64) -> i64 {
    if id < 0 || id >= p.types.len { return 0; }
    if p.types[id].memo_id == (id as i32) && (p.types[id].memo_flags & (1 << 21)) != 0 { return p.types[id].element; }
    var size: i64 = 0;
    if width(p, id) == 90 { size = 24; }
    else {
        let t: const Type& = p.types[id];
        if t.kind == 2 {
            size = 8 + frame(p, p.nodes[t.first].type_id);
        } else if t.kind == 3 {
            var field = t.first;
            while field >= 0 {
                if p.nodes[field].flags == 0 { size += component(p, p.nodes[field].type_id); }
                field = p.nodes[field].next;
            }
        } else if t.kind == 4 {
            size = t.first; var field = t.first;
            while field >= 0 {
                let n: const Node& = p.nodes[field];
                if n.flags == 0 { size += frame(p, n.type_id) - p.types[n.type_id].first; }
                field = n.next;
            }
        } else {
            var most: i64 = 0; var field = t.first;
            while field >= 0 {
                let one = frame(p, p.nodes[field].type_id);
                if one > most { most = one; }
                field = p.nodes[field].next;
            }
            size = t.first + most;
        }
    }
    prepare(p, id);
    p.types[id].element = size;
    p.types[id].memo_flags |= (1 << 21);
    return size;
}
recursive fn component(p: Program&, id: i64) -> i64 {
    if id >= 0 && p.types[id].kind == 6 { return 10; }
    return frame(p, id);
}
