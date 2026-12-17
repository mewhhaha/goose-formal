// Both fields have the same stride. Swapping their roles still looks
// well-typed to Wasm and must fail the memory-frame proof.
struct Row { key: i64, width: i64 }
struct Program { nodes: Row[>..]&, types: Row[>..]& }

fn copy_width(p: Program&, id: i64) {
    let width = p.nodes[id].key;
    p.types[id].width = width;
}

fn read_node(p: Program&, id: i64) -> i64 {
    copy_width(p, id);
    return p.nodes[id].width;
}

fn read_if(p: Program&, id: i64, active: bool) -> i64 {
    if active { return read_node(p, id); }
    return 0;
}

fn read_else(p: Program&, id: i64, skip: bool) -> i64 {
    if skip { return id; }
    return read_if(p, id, true);
}

// Scan nodes, then update the original type on a hit. Nodes and
// types can be different lengths. Only a hit needs the type row.
fn visit_nodes(p: Program&, id: i64) -> i64 {
    var cur = id;
    while cur >= 0 {
        if p.nodes[cur].key == 1 { return read_node(p, id); }
        cur = p.nodes[cur].width;
    }
    return 0;
}

fn visit_from(p: Program&, id: i64) -> i64 {
    return visit_nodes(p, id);
}
