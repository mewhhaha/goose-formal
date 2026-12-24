// A log of messages. tests/slice_appends.py edits the last function.
struct Entry { start: i64, len: i64, kind: i64 }
struct Log { count: i64, text: u8[>..]&, spare: u8[>..]&, entries: Entry[>..]&, names: u8[>..]& }

fn note(p: Log&, kind: i64, message: const u8[:], second: const u8[:]) {
    let at = p.text.len;
    p.text.append(message);
    p.entries.push(Entry { start: at, len: message.len, kind: kind });
    p.count = p.count + 1;
}
