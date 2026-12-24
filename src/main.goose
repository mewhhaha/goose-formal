import lower;

// Parse the checked tables once for a list of name and node-ID pairs.
// A single name without its ID still selects from the entry module.
// A plus sign before the ID asks for the reading one statement at a time.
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
    // A distinct element type keeps this input arena independent of
    // the resizable u8 output when emitters rewind their buffers.
    var literals: u16[>..] = [];
    read_ir(text, requests, nodes, tokens, symbols, types, literals);
    var reports: bool[>..] = [];
    mark_reports(nodes, tokens, symbols, reports);
    var out: u8[>..] = [];
    var i = 0;
    while i < requests.len {
        if i > 0 { out.push(0); }
        let id = if requests.len == 1 { "" } else { requests[i + 1] };
        let steps = id.len > 0 && id[0] == '+';
        let selected = if steps { id[1..] } else { id };
        var same: Same[>..] = [];
        if steps { find_same(IR { nodes, tokens, symbols, types, literals, reports, steps }, same); }
        let ir = IR { nodes, tokens, symbols, types, literals, reports, steps, same };
        lower(ir, target_index(requests, requests[i]), selected, out);
        i += 2;
    }
    write_stdout(out);
}
