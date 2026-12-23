// The test is read once, and each update sees the ones before it.
fn pair(out: u8[>..]&, wide: bool) {
    var flag = wide; var mask = 1; var shift = 2;
    if flag { flag = false; mask = 6; shift = mask + 1; }
    if flag { out.push(9); return; }
    out.push((mask & 255) as u8); out.push((shift & 255) as u8);
}
fn main() { var out: u8[>..] = []; pair(out, true); print(out.len); }
