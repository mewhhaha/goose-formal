struct Input { tag: u8, value: i64 }
struct State { saved: i64, untouched: u8, current: i64 }

fn transfer(src: Input&, dst: State&) {
    dst.saved = dst.current;
    dst.current = src.value;
}

fn reverse(dst: State&, src: Input&) {
    transfer(src, dst);
}

fn copy_current(from: State&, to: State&) {
    to.current = from.current;
}

fn forward(from: Input&, to: State&) {
    reverse(to, from);
    to.saved = to.current;
}
