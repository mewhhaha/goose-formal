import model;
import checker;
import codegen;

fn read_batch(m: const CgModule&, i: i64) -> i32 { return m.batch.ext_line_toks[i]; }
fn read_state(c: const Checker&, i: i64) -> i8 { return c.variables[i].lin_state; }
fn read_kind(p: const Program&, i: i64) -> i32 { return p.nodes[i].kind; }
fn read_hash(c: const Checker&, i: i64, j: i64) -> i32 { return c.scopes[i].small_hashes[j]; }
fn read_pair(p: const Program&, m: const CgModule&, i: i64, j: i64) -> bool {
    return p.nodes[i].kind == m.batch.ext_line_toks[j];
}
fn write_batch(m: CgModule&, i: i64, v: i32) { m.batch.ext_line_toks[i] = v; }
fn write_state(c: Checker&, i: i64, v: i8) { c.variables[i].lin_state = v; }
fn write_hash(c: Checker&, i: i64, j: i64, v: i32) { c.scopes[i].small_hashes[j] = v; }
fn copy_kind(p: Program&, i: i64, j: i64) { p.nodes[i].kind = p.nodes[j].kind; }
fn add_kind(p: Program&, i: i64) { p.nodes[i].kind += 1; }
