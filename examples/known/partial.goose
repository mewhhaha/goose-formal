// Callers whose proofs use other proofs that leave open when there is an answer.
struct Row { key: i64, small: i32, on: bool }
root struct Book { count: i64, last: i64, failed: bool, rows: Row[>..], spare: i64 }

// Runs out of the table for some inputs. Its proof doesn't say for which.
fn stamp(b: Book&, i: i64, key: i64) {
    if key == 5 { b.rows[i].small = 7; b.last = 3; }
    if key == 6 { b.rows[i].small = 9; b.last = 4; }
    if key == 7 { b.rows[i].small = 11; b.last = 5; }
    if b.last > key { b.count = i; }
}

fn stamp_both(b: Book&, i: i64, first: i64, second: i64) {
    stamp(b, i, first);
    b.spare = second;
    stamp(b, i, second);
    if b.rows[i].on { b.count = first; } else { b.last = b.rows[i].key; }
}

// Its call leads to a proof that itself uses another one.
fn stamp_four(b: Book&, i: i64, first: i64, second: i64) {
    stamp_both(b, i, first, second);
    b.rows[i].on = b.count > b.last;
    stamp_both(b, i + 1, second, first);
}

// Always reports, so a proof claims nothing from this call on.
fn diagnose(b: Book&, place: i64) {
    b.failed = true;
    b.spare = place;
}

fn claim(b: Book&, i: i64, key: i64) -> i64 {
    if b.rows[i].key != key { diagnose(b, i); }
    b.count = i + 1;
    if key == 5 { b.rows[i].small = 7; b.last = 3; return 1; }
    if key == 6 { b.rows[i].small = 9; b.last = 4; return 2; }
    return b.last;
}

// Has no answer where the called function reports an error.
fn claim_both(b: Book&, i: i64, first: i64, second: i64) -> i64 {
    let one = claim(b, i, first);
    b.spare = one;
    return claim(b, i + 1, second);
}

fn main() {
    var b = Book { count: 0, last: 0, failed: false, rows: [], spare: 0 };
    b.rows.push(Row { key: 1, small: 2, on: false });
    b.rows.push(Row { key: 5, small: 2, on: false });
    b.rows.push(Row { key: 6, small: 2, on: true });
    stamp(b, 0, 3); stamp_both(b, 1, 5, 6); stamp_four(b, 0, 7, 5);
    print(claim(b, 0, 1), claim_both(b, 1, 5, 6), b.count, b.spare);
}
