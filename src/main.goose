import lower;

fn main() {
    let argv = args();
    if argv.len < 2 || argv.len > 3 { fail("expected function name and optional node ID"); }
    var text: u8[>..] = [];
    read_stdin(text);
    var nodes: Node[>..] = [];
    var tokens: Token[>..] = [];
    var symbols: Symbol[>..] = [];
    var types: Ty[>..] = [];
    read_ir(text, argv[1], nodes, tokens, symbols, types);
    let ir = IR { nodes, tokens, symbols, types };
    var out: u8[>..] = [];
    lower(ir, if argv.len == 3 { argv[2] } else { "" }, out);
    write_stdout(out);
}
