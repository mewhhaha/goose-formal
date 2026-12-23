struct Row { key: i64, width: i64 }
struct Program { nodes: Row[>..]&, types: Row[>..]& }

fn put(p: Program&, id: i64, width: i64) {
    p.types[id].width = width;
}

// Mark a type and report whether an earlier visit marked it.
fn mark(p: Program&, id: i64) -> bool {
    let old = p.types[id].width;
    put(p, id, 1);
    return old == 1;
}

// Follow the nodes and mark the type at every step. The link is read
// after the write, and a marked type returns before that read.
fn mark_chain(p: Program&, id: i64) -> bool {
    var cur = id;
    while cur >= 0 {
        if mark(p, cur) { return false; }
        cur = p.nodes[cur].width;
    }
    return true;
}
