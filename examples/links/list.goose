// The same two laws as the compiler, with smaller, differently laid out
// receivers and a 32-byte node. The seventh field is the link.
struct Node {
    kind: i32, token: i32, left: i32, right: i32,
    start: i32, end: i32, next: i32, tag: i32,
}
struct Parser { tag: i64, nodes: Node[>..]& }

fn parse_link(p: Parser&, first: i64&, last: i64&, node: i64) {
    if node < 0 { return; }
    if first < 0 { first = node; }
    else { p.nodes[last].next = node as i32; }
    last = node;
}

struct Item { value: i64, next: i64 = -1 }
struct List { first: i64, last: i64, count: i64 }
struct Store { tag: i64, integer_work: Item[>..] }

// A module-owned array makes goosew select its region allocator, the
// same allocation model as the selfhost compiler.
var work: Store = Store { tag: 0, integer_work: [] };

fn check_list_push(c: Store&, list: List&, value: i64) {
    let id = c.integer_work.len;
    c.integer_work.push(Item { value: value });
    if list.last < 0 { list.first = id; }
    else { c.integer_work[list.last].next = id; }
    list.last = id;
    list.count += 1;
}

fn grow_indices(indices: i32[>..]&, size: i64) {
    while indices.len < size { indices.push(0); }
}
