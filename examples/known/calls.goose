// Callers whose proofs use the proofs of the functions that they call.
struct Row { key: i64, small: i32, on: bool }
root struct Book { count: i64, last: i64, open: bool, rows: Row[>..], spare: i64 }

// Large enough that the compiler keeps each call.
fn mark(b: Book&, i: i64, key: i64) {
    if key == 5 { b.rows[i].small = 7; b.last = 3; }
    if key == 6 { b.rows[i].small = 9; b.last = 4; }
    if key == 7 { b.rows[i].small = 11; b.last = 5; }
    if b.open { b.count = i; }
}

fn weight(b: const Book&, i: i64) -> i64 {
    if i < 0 || i >= b.rows.len { return 0; }
    let row: const Row& = b.rows[i];
    if row.key < 0 { return 1; }
    if row.key > b.last { return 3; }
    if row.small == 7 { return 2; }
    if row.small == 9 { return 4; }
    if row.small == 11 { return 6; }
    if row.on { return row.key; }
    return row.key & 63;
}

// Two calls that change the record, with a change of its own between them.
fn mark_both(b: Book&, i: i64, first: i64, second: i64) {
    mark(b, i, first);
    b.spare = second;
    mark(b, i, second);
}

// Changes the record and gives an answer.
fn open_row(b: Book&, i: i64, key: i64) -> bool {
    if key == 5 { b.rows[i].small = 7; b.last = 3; return true; }
    if key == 6 { b.rows[i].small = 9; b.last = 4; return true; }
    if b.rows[i].key == key { b.rows[i].small = 11; b.last = 5; return true; }
    b.count = i;
    return false;
}

// The second call runs only if the first one gives false. The compiler
// makes this a condition with a value, and each arm has a plan of its own.
fn open_either(b: Book&, i: i64, first: i64, second: i64) -> bool {
    return open_row(b, i, first) || open_row(b, i, second);
}

// The answers of a query decide the result.
fn heavier(b: const Book&, left: i64, right: i64) -> bool {
    return weight(b, left) > weight(b, right);
}

// The sum of two answers can overflow. The entry condition excludes that.
fn heaviness(b: const Book&, left: i64, right: i64) -> i64 {
    return weight(b, left) + weight(b, right);
}

fn main() {
    var b = Book { count: 0, last: 0, open: false, rows: [], spare: 0 };
    b.rows.push(Row { key: 1, small: 2, on: false });
    b.rows.push(Row { key: 4, small: 2, on: false });
    mark_both(b, 0, 3, 5); mark(b, 1, 4);
    if open_either(b, 0, 3, 1) { print(3); }
    if open_either(b, 1, 3, 5) { print(4); }
    if heavier(b, 0, 1) { print(1); }
    if heaviness(b, 0, 1) > 3 { print(2); }
    print(weight(b, 1));
}
