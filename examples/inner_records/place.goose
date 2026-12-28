// New rows take the place of old ones. In this small program the compiled code
// builds each row on the stack and copies it. In a larger one it can store both numbers in place.
struct Edge { from: i64, to: i64 }
struct Links { edges: Edge[>..]&, count: i64 }
struct Graph { total: i64, links: Links }

fn inner_mark(g: Graph&, i: i64, to: i64) {
    if to > 3 { g.links.edges[i] = Edge { from: to, to: 0 }; }
    g.total = 1;
}

fn inner_place(g: Graph&, i: i64, to: i64) { g.links.edges[i] = Edge { from: to, to: to }; }

fn main() {}
