// A small emitter. tests/procedures.py edits the last function.
struct Event { start: i32, operand: i32, opcode: u8 }
struct Body { events: Event[>..]&, record_events: bool, code: u8[>..]&, spare: u8[>..]&, labels: i64[>..]&, depth: i64 }
struct Prog { limit: i64, sizes: i64[>..]& }

inline fn byte(out: u8[>..]&, value: i64) { out.push((value & 255) as u8); }
inline fn record(f: Body&, opcode: i64, operand: i64) {
    if f.record_events { f.events.push(Event { start: f.code.len as i32, operand: operand as i32, opcode: opcode as u8 }); }
}
inline fn control(f: Body&, opcode: i64) {
    record(f, opcode, 0);
    byte(f.code, opcode);
}
inline fn deeper(f: Body&, value: i64) -> i64 { f.depth = f.depth + value; control(f, 13); return f.depth; }
inline fn sized(p: const Prog&, f: Body&, value: i64) -> i64 { control(f, value); return p.sizes[0]; }

fn target(f: Body&, kind: i64) {
    control(f, 11);
    f.labels.push(kind);
    f.depth = f.depth + 1;
    if kind == 3 { control(f, 5); }
    f.labels.pop();
}
