// Functions that end in an error report for some inputs.
struct Token { kind: i64, flags: i64 }
root struct Cursor { at: i64, kind: i64, failed: bool, quiet: bool, tokens: Token[>..] }
struct Messages { count: i64, place: i64 }

fn diagnose(m: Messages&, place: i64) {
    m.place = place;
    m.count++;
}

// Always reports, so a caller claims nothing from this call on.
fn fail(m: Messages&, c: Cursor&) {
    c.failed = true;
    diagnose(m, c.at);
}

// May return without a report. A caller has to follow it.
fn complain(m: Messages&, c: Cursor&) {
    c.failed = true;
    if c.quiet { return; }
    diagnose(m, c.at);
}

fn expect(m: Messages&, c: Cursor&, kind: i64) -> i64 {
    let place = c.at;
    if c.kind != kind { fail(m, c); }
    c.at = place + 1;
    return place;
}

fn close(m: Messages&, c: Cursor&, kind: i64) {
    if c.kind != kind { complain(m, c); }
    c.at += 2;
}

fn main() {
    var m = Messages { count: 0, place: 0 };
    var c = Cursor { at: 0, kind: 1, failed: false, quiet: true, tokens: [] };
    close(m, c, 1);
    print(expect(m, c, 1), c.at, m.count);
}
