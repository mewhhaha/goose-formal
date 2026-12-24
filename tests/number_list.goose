struct Row { value: i32, next: i32 }
root struct Prog { nodes: Row[>..] }

// The walk is not inside a branch.
fn all_rows(p: Prog&, id: i64, out: i64[>..]&) {
    var at = id;
    while at >= 0 { out.push(at); at = p.nodes[at].next; }
}

// The second push reads the array that the first one enlarged.
fn first_again(p: Prog&, id: i64, out: i64[>..]&) {
    out.push(p.nodes[id].value);
    out.push(out[0]);
}

fn after_move(p: Prog&, id: i64, out: i64[>..]&) {
    var at = id;
    while at >= 0 { at = p.nodes[at].next; out.push(at); }
}

fn helper(p: Prog&, id: i64, out: i64[>..]&) { out.push(id); }
fn nested(p: Prog&, id: i64, out: i64[>..]&) { helper(p, id, out); }
fn two_arrays(p: Prog&, id: i64, out: i64[>..]&, other: i64[>..]&) { out.push(id); other.push(id); }
// The pushes also show which array is written.
fn read_only(p: const Prog&, id: i64, out: i64[>..]&) { out.push(p.nodes[id].value); }
