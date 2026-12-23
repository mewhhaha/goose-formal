struct Row { key: i64, width: i64 }
struct Program { nodes: Row[>..]&, types: Row[>..]& }
struct Body { serial: i64, live: i64 }

fn put(p: Program&, id: i64, width: i64) { p.types[id].width = width; }

fn mark(p: Program&, id: i64) -> bool {
    let old = p.types[id].width;
    put(p, id, 1);
    return old == 1;
}

fn link(p: const Program&, id: i64) -> i64 { return p.types[id].key; }

// The condition reads a link and then marks that row. Both branches see
// the mark, and only one of them reads the table again.
fn enter(p: Program&, b: Body&, id: i64) {
    if mark(p, link(p, id)) { b.live = 1; return; }
    b.serial = p.types[id].width;
}
