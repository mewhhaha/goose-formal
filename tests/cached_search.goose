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
