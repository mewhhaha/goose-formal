import lower;
import variables;

// Parse the checked tables once for a list of name and node-ID pairs.
// A single name without its ID still selects from the entry module.
// Marks before the ID choose the reading.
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
        // A plus sign in front of the ID selects the general capture of loops,
        // an equals sign the capture of one statement at a time.
        // A dollar sign before that reads module variables as fields of a record.
        let shared = id.len > 0 && id[0] == '$';
        let mode = if shared { id[1..] } else { id };
        let general = mode.len > 0 && mode[0] == '+';
        let steps = mode.len > 0 && mode[0] == '=';
        // A colon comes before each callee that has its own proof, with the marks of that proof.
        let names = if general || steps { mode[1..] } else { mode };
        var known: Known[>..] = [];
        let selected = read_known(names, known);
        let before = TableSizes { nodes: nodes.len, symbols: symbols.len, types: types.len };
        var edits: NodeEdit[>..] = [];
        if shared {
            let root = find_function(IR { nodes, tokens, symbols, types, literals, reports, steps, known }, target_index(requests, requests[i]), selected);
            if !add_variables(nodes, tokens, symbols, types, root, edits) { fail("expected a use of a module variable"); }
            while reports.len < nodes.len { reports.push(false); }
        }
        var same: Same[>..] = [];
        var stepped = steps;
        for k in known { if k.steps { stepped = true; } }
        if stepped { find_same(IR { nodes, tokens, symbols, types, literals, reports, steps, known }, same); }
        let ir = IR { nodes, tokens, symbols, types, literals, reports, steps, known, same };
        lower(ir, target_index(requests, requests[i]), selected, general, out);
        if shared { remove_variables(nodes, symbols, types, before, edits); reports.resize(nodes.len); }
        i += 2;
    }
    write_stdout(out);
}
