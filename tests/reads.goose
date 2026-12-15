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
