import lower;

// Parse the checked tables once for a list of name and node-ID pairs.
// A single name without its ID still selects from the entry module.
fn main() {
    let argv = args();
    if argv.len < 2 || (argv.len > 2 && argv.len % 2 == 0) {
        fail("expected a function name or a list of function name and node ID pairs");
    }
    let requests = argv[1..];
    var text: u8[>..] = [];
    read_stdin(text);
    var nodes: Node[>..] = [];
    var tokens: Token[>..] = [];
    var symbols: Symbol[>..] = [];
    var types: Ty[>..] = [];
    read_ir(text, requests, nodes, tokens, symbols, types);
    let ir = IR { nodes, tokens, symbols, types };
    var out: u8[>..] = [];
    var i = 0;
    while i < requests.len {
        if i > 0 { out.push(0); }
        let selected = if requests.len == 1 { "" } else { requests[i + 1] };
        lower(ir, target_index(requests, requests[i]), selected, out);
        i += 2;
    }
    write_stdout(out);
}
