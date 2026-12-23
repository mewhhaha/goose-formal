fn unsigned(out: u8[>..]&, value: u64) {
    if value < 10 { out.push(('0' + value) as u8); return; }
    var digits: u8[20] = [0; 20]; var start = digits.len; var rest = value;
    while rest > 0 { start--; digits[start] = ('0' + rest % 10) as u8; rest /= 10; }
    out.append(digits[start..]);
}
fn main() { var out: u8[>..] = []; unsigned(out, 12); print(out.len); }
