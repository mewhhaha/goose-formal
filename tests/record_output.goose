struct Item { kind: i64, size: i64 }
root struct Book { count: i64, items: Item[>..], notes: u8[>..] }

fn text(out: u8[>..]&, words: const u8[:]) { out.append(words); }

fn kind_of(b: Book&, id: i64) -> i64 {
    if id < 0 || id >= b.items.len { return 0; }
    return b.items[id].kind;
}

// The records are read, and every byte goes to the one buffer.
fn label(b: Book&, out: u8[>..]&, id: i64) {
    let kind = kind_of(b, id);
    if kind == 1 { text(out, "one"); } else { out.push('?'); }
}

fn trailing(id: i64, b: const Book&, out: u8[>..]&) {
    if kind_of(b, id) == b.count { text(out, "same"); }
}

fn note(b: Book&) { b.count = 1; }

fn numbered(b: Book&, out: u8[>..]&, id: i64) {
    text(out, ";");
    if id > 0 { label(b, out, id); } else { text(out, "-"); }
}

fn sample(b: Book&, out: u8[>..]&, other: u8[>..]&, id: i64) {
    label(b, out, id); staged(b, out, id); printed(b, out, id); trailing(id, b, out); numbered(b, out, id); note(b); other.push('!');
}

// A condition may write and then continue, with or without an else.
fn staged(b: Book&, out: u8[>..]&, id: i64) {
    if id < 0 { out.append("low\n"); }
    if kind_of(b, id) == 1 { if id > 4 { out.push('+'); } else { text(out, "-"); } out.push('='); } else { label(b, out, id); out.push('~'); }
    out.append(";");
}

fn printed(b: Book&, out: u8[>..]&, id: i64) {
    out.format("item ", id, "=", kind_of(b, id));
    if id > b.count { return; }
    out.push('.');
}
