struct Cell { frame: i32, refs: i32, live: i32, dirty: bool }
struct Root { frame: i32, held: i32, live: i32, flags: u8 }
root struct Lives { cells: Cell[>..], roots: Root[>..], dirty_cells: i32[>..], dirty_roots: i32[>..], discovery: bool }

let DIRTY: u8 = 2;

// List a global cell or root whose live state differs from the last one.
// The flag of the row keeps it from being listed twice.
fn mark_cell(l: Lives&, cell: i64) {
    if !l.discovery && l.cells[cell].frame == 0 && !l.cells[cell].dirty && l.cells[cell].live != l.cells[cell].refs {
        l.cells[cell].dirty = true;
        l.dirty_cells.push(cell as i32);
    }
}

fn mark_root(l: Lives&, root: i64) {
    if !l.discovery && l.roots[root].frame == 0 && (l.roots[root].flags & DIRTY) == 0 && l.roots[root].live != l.roots[root].held {
        l.roots[root].flags |= DIRTY;
        l.dirty_roots.push(root as i32);
    }
}
