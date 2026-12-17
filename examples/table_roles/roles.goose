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
