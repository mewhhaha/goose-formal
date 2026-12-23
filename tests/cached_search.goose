// Three recursive searches that cache their answer. Only the first is supported.
// The second reads its cursor after the loop, and the third has no field loop.
struct Ty { kind: i64, first: i32, memo: i32 }
struct Nd { flags: i64, next: i32, type_id: i32 }
root struct Prog { types: Ty[>..], nodes: Nd[>..] }
fn put(p: Prog&, id: i64, v: bool) { p.types[id].memo = if v { 2 } else { 1 }; }
recursive fn plain(p: Prog&, id: i64) -> bool {
    if id < 0 || id >= p.types.len { return false; }
    if p.types[id].memo != 0 { return p.types[id].memo == 2; }
    var res = false;
    if p.types[id].kind == 5 {
        let t: const Ty& = p.types[id];
        var field = t.first;
        while field >= 0 {
            let n: const Nd& = p.nodes[field];
            if (n.flags & 1) == 0 && plain(p, n.type_id) { res = true; break; }
            field = n.next;
        }
    }
    put(p, id, res);
    return res;
}
recursive fn escape(p: Prog&, id: i64) -> bool {
    if id < 0 || id >= p.types.len { return false; }
    if p.types[id].memo != 0 { return p.types[id].memo == 2; }
    var res = false;
    var field = p.types[id].first;
    if p.types[id].kind == 5 {
        let t: const Ty& = p.types[id];
        while field >= 0 {
            let n: const Nd& = p.nodes[field];
            if (n.flags & 1) == 0 && escape(p, n.type_id) { res = true; break; }
            field = n.next;
        }
    }
    put(p, id, res);
    return res && field == 3;
}
recursive fn noloop(p: Prog&, id: i64) -> bool {
    if id < 0 || id >= p.types.len { return false; }
    if p.types[id].memo != 0 { return p.types[id].memo == 2; }
    let t: const Ty& = p.types[id];
    var res = false;
    if t.kind == 5 && noloop(p, t.first) { res = true; }
    put(p, id, res);
    return res;
}
