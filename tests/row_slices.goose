struct Edge { next: i32, open: bool, weight: i64 }
struct Node { parent: i64, tag: u8, edge: i32 }

// Two slices of different types, a length and a read of each.
fn edge_weight(nodes: const Node[:], edges: const Edge[:], node: i64) -> i64 {
    if node < 0 || node >= nodes.len { return -1; }
    let edge = nodes[node].edge as i64;
    if edge < 0 || edge >= edges.len { return 0; }
    return edges[edge].weight;
}

// Both slices have the same type, and the callee gets them the other way around.
fn parent(nodes: const Node[:], other: const Node[:], at: i64) -> i64 {
    if at < 0 || at >= other.len { return -1; }
    return other[at].parent;
}

fn swapped_parent(nodes: const Node[:], other: const Node[:], at: i64) -> i64 {
    return parent(other, nodes, at);
}
