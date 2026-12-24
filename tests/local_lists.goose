struct Kind { first: i64, element: i64, kind: i64, storage: i64 }
struct Node { type_id: i32, next: i32 }
root struct Program { types: Kind[>..], nodes: Node[>..] }

// Follow the elements of a type, with every type that was seen in one list.
fn reaches(p: const Program&, ty: i64) -> bool {
    var work: i64[>..] = [ty]; var at = 0;
    while at < work.len {
        let t: const Kind& = p.types[work[at]]; at += 1;
        if t.kind == 6 { return true; }
        if t.element >= 0 {
            var seen = false; for old in work { if old == t.element { seen = true; } }
            if !seen { work.push(t.element); }
        }
    }
    return false;
}

// A second push of a number, so that the compiler keeps the shared function for it.
fn collect(p: const Program&, ty: i64) -> i64 {
    var work: i64[>..] = [ty]; var at = 0;
    while at < work.len { let t: const Kind& = p.types[work[at]]; at += 1; if t.kind > 0 { work.push(t.element); } }
    return work.len;
}

// Known answers come first. The compiler copies the walk into this function.
fn guarded(p: const Program&, ty: i64) -> bool {
    if ty < p.nodes.len { let known = p.nodes[ty].next; if known != 0 { return known == 2; } }
    return reaches(p, ty);
}
