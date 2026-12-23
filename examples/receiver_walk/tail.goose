// A record caches the answer of its tail. Finding that answer can
// cache other rows first, so the last write must use the receiver
// that the recursive call returned.
struct Row { key: i64, width: i64 }
struct Program { nodes: Row[>..]&, types: Row[>..]& }

fn put(p: Program&, id: i64, width: i64) { p.types[id].width = width; }

fn remember(p: Program&, id: i64, yes: bool) -> bool {
    var width = 1;
    if yes { width = 2; }
    put(p, id, width);
    return yes;
}

recursive fn closed(p: Program&, id: i64) -> bool {
    let old = p.types[id].width;
    if old != 0 { return old == 2; }
    let node = p.types[id].key;
    if node < 0 { return remember(p, id, true); }
    let child = p.nodes[node].width;
    return remember(p, id, child < 0 || closed(p, child));
}

// Another function asks twice. The second question reads the cache
// that the first one filled.
fn either(p: Program&, first: i64, second: i64) -> bool {
    return closed(p, first) || closed(p, second);
}
