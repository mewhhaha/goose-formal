import lower;
import names;
import records;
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
        // A percent sign in front of all reads the fields of a record inside another one
        // as fields of the outer one. A dollar sign after it reads module variables as fields of a record,
        // an at sign after it names for slices as the slices themselves.
        let inner = id.len > 0 && id[0] == '%';
        let marked = id[if inner { 1 } else { 0 }..];
        let shared = marked.len > 0 && marked[0] == '$';
        let named = marked.len > 0 && marked[if shared { 1 } else { 0 }] == '@';
        let mode = marked[(if shared { 1 } else { 0 }) + (if named { 1 } else { 0 })..];
        let general = mode.len > 0 && mode[0] == '+';
        let steps = mode.len > 0 && mode[0] == '=';
        // A colon comes before each callee that has its own proof, with the marks of that proof.
        let names = if general || steps { mode[1..] } else { mode };
        var known: Known[>..] = [];
        let selected = read_known(names, known);
        let before = TableSizes { nodes: nodes.len, symbols: symbols.len, types: types.len };
        var edits: NodeEdit[>..] = [];
        var type_edits: TypeEdit[>..] = [];
        if inner || shared || named {
            let root = find_function(IR { nodes, tokens, symbols, types, literals, reports, steps, known }, target_index(requests, requests[i]), selected);
            if inner && !add_inner_fields(nodes, symbols, types, root, edits, type_edits) { fail("expected a field of a record inside another one"); }
            if shared && !add_variables(nodes, tokens, symbols, types, root, edits) { fail("expected a use of a module variable"); }
            if named && !replace_names(nodes, symbols, types, root, edits) { fail("expected a name for a slice"); }
            while reports.len < nodes.len { reports.push(false); }
        }
        var same: Same[>..] = [];
        var stepped = steps;
        for k in known { if k.steps { stepped = true; } }
        if stepped { find_same(IR { nodes, tokens, symbols, types, literals, reports, steps, known }, same); }
        let ir = IR { nodes, tokens, symbols, types, literals, reports, steps, known, same };
        lower(ir, target_index(requests, requests[i]), selected, general, out);
        restore_types(types, type_edits);
        if inner || shared || named { remove_variables(nodes, symbols, types, before, edits); reports.resize(nodes.len); }
        i += 2;
    }
    write_stdout(out);
}
