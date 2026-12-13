struct State { unchanged: bool, depth: i64, tag: u8, previous: i64 }

fn remember(p: State&) { p.previous = p.depth; }

fn set_depth(p: State&, next: i64) {
    remember(p);
    p.depth = next;
    p.unchanged = p.previous == p.depth;
}
