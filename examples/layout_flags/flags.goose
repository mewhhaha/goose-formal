// The cache validity operations in cc_region_width and cc_frame_size.
// Keep both sides of the compiler's implicit conversion in the source.
struct Type { tag: i32, cc_memo_flags: u32, other: i64 }
struct Program { types: Type[>..]& }

fn region_valid(p: Program&, id: i64) -> bool {
    return p.types[id].tag == (id as i32) && (p.types[id].cc_memo_flags & (1 << 20)) != 0;
}
fn frame_valid(p: Program&, id: i64) -> bool {
    return p.types[id].tag == (id as i32) && (p.types[id].cc_memo_flags & (1 << 21)) != 0;
}
fn remember_region(p: Program&, id: i64) { p.types[id].cc_memo_flags |= (1 << 20); }
fn remember_frame(p: Program&, id: i64) { p.types[id].cc_memo_flags |= (1 << 21); }

// Still gets the page cleanup prologue in an array-using library.
fn high_valid(flags: u32) -> bool { return (flags & (1 << 31)) != 0; }
