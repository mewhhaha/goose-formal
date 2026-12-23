// A block that does not end in a return continues with the statements behind it.
// It keeps the values it assigned, and its own names end with it.
struct Row { kind: i64, next: i64, wide: bool }
struct Table { rows: Row[>..]&, used: i64 }

fn plain(a: i64, b: bool, c: bool) -> i64 {
    var x = a; var y = 2;
    if b { x = 5; y = 6; }
    if c { return y; }
    return x;
}

fn local(t: const Table&, i: i64) -> i64 {
    if i < 0 { return 0; }
    let r = t.rows[i].kind;
    if r == 3 {
        let next = t.rows[i].next;
        if next >= 0 { return next; }
        if t.rows[i].wide { return 9; }
    }
    if r == 4 { let k = t.used; if k == 7 { return 5; } }
    return r;
}

fn deep(a: i64, b: bool, c: bool, d: bool, e: bool) -> i64 {
    var x = a; var y = 1;
    if b { x = 2; if c { y = 3; x = y; if d { return y; } } y = 8; }
    if e { return x; }
    return y;
}

fn last(a: i64, b: bool, c: bool) -> i64 {
    if b { if c { return 1; } }
    return a;
}
