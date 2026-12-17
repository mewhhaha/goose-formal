struct Row { value: i64 }
struct Cells { rows: const Row[:] }
struct State { saved: i64, untouched: u8, current: i64 }

fn remember(src: Cells&, dst: State&, index: i64, skip: bool) {
    let prior = dst.current;
    dst.current = dst.saved;
    if skip {
        dst.saved = prior;
        return;
    }
    let chosen = src.rows[index].value;
    dst.saved = chosen;
    dst.current = prior;
}
