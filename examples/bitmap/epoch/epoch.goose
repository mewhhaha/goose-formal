struct Root { contents: i64, frame: i32 }
struct Frame { parent: i32, epoch: i64 }
root struct Lives { roots: Root[>..], frames: Frame[>..], grown: i64, killed: i64, island: i64 }

// Replace the live contents of a root. New contents count once for all
// frames and once in the frame of the current island, if there is one.
fn set_contents(l: Lives&, root: i64, value: i64) {
    if l.roots[root].contents == value { return; }
    l.roots[root].contents = value;
    if value != 0 {
        l.grown += 1;
        if l.island > 0 { l.frames[l.island].epoch += 1; }
    } else { l.killed += 1; }
}
