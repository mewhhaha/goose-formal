// Two walks over tables of different lengths. Each search may visit
// every row of its own table, whichever order the caller uses.
struct Row { value: i64, kind: i64, link: i32 }
root struct Tree { rows: Row[>..], extra: i64[>..] }

fn endpoint(t: const Tree&, start: i64) -> i64 {
    var cur = start;
    while cur >= 0 && t.rows[cur].kind == 18 { cur = t.rows[cur].link; }
    return cur;
}

// The endpoint in the first tree is the start in the second.
fn across(a: const Tree&, b: const Tree&, start: i64) -> i64 {
    let middle = endpoint(a, start);
    if middle < 0 { return -1; }
    return endpoint(b, middle);
}

fn main() { }
