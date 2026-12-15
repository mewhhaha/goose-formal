import model;

// Compile this harness alongside the selfhost compiler's model.goose.
// The first ten names share bucket 63 mod 64. The final two have
// different bytes but the same full 32-bit FNV-1a hash (397100206).
fn spelling(i: i64) -> const u8[:] {
    if i == 0 { return "x000017"; }
    if i == 1 { return "x00005c"; }
    if i == 2 { return "x0000c9"; }
    if i == 3 { return "x000109"; }
    if i == 4 { return "x000130"; }
    if i == 5 { return "x000145"; }
    if i == 6 { return "x00019b"; }
    if i == 7 { return "x0001b7"; }
    if i == 8 { return "x0001fc"; }
    if i == 9 { return "x000228"; }
    if i == 10 { return "x063938"; }
    return "x0288eb";
}

fn exercise(p: Program&, initial: i64) -> i64 {
    // At capacity four the third request (a duplicate) forces a resize.
    let order: i64[20] = [0,1,0,10,11,2,11,3,4,0,5,6,7,8,9,10,11,9,1,0];
    var first: i64[12] = [0,0,0,0,0,0,0,0,0,0,0,0];
    var capacity = initial;
    var count: i64 = 0;
    if initial > 0 { p.ident_table.resize(initial, 0); }
    for name, i in order {
        if 2 * (count + 1) > capacity {
            capacity = if capacity == 0 { 16384 } else { capacity * 2 };
        }
        let id = coro_synth_ident(p, -1, spelling(name));
        if id != i { return 100 + i; }
        if first[name] == 0 { first[name] = i + 1; count += 1; }
        if p.ident_table.len != capacity || p.ident_count != count { return 200 + i; }
        // The modeled threshold uses occupied slots. Counting every
        // nonzero entry also catches stale copies after relocation.
        var occupied: i64 = 0;
        for entry in p.ident_table {
            if entry != 0 { occupied += 1; }
        }
        if occupied != p.ident_count { return 1000 + i; }
        if name >= 10 && p.tokens[i].integer != 397100206 { return 300 + i; }
        if name < 10 && (p.tokens[i].integer & 63) != 63 { return 400 + i; }
        if i == 1 && initial == 4 {
            if p.ident_table[3] != 1 || p.ident_table[0] != 2 { return 500 + i; }
        }
        // Grow the text independently of the table after both full-hash
        // colliders are present. Subsequent duplicate probes cross this gap.
        if i == 4 { p.text.resize(p.text.len + 65537, 173); }
        // Check every old key and spelling again after each insertion.
        for j in 0..(i + 1) {
            if p.tokens[j].text_start as i64 != first[order[j]] { return 600 + i; }
            if !same_bytes(token_text_ro(p,j),spelling(order[j])) { return 700 + i; }
            if same_name(p,i,j) != (name == order[j]) { return 800 + i; }
            // Looking up the bytes again must find the representative
            // before a vacancy. A stale token field alone could still pass.
            var slot = p.tokens[j].integer & (capacity - 1);
            var remaining = capacity;
            while p.ident_table[slot] as i64 != first[order[j]] {
                if remaining == 0 || p.ident_table[slot] == 0 { return 900 + i; }
                remaining -= 1;
                slot = (slot + 1) & (capacity - 1);
            }
        }
    }
    return 0;
}

export fn check(initial: i64) -> i64 {
    var text: u8[>..] = []; var messages: u8[>..] = []; var sources: Source[>..] = [];
    var tokens: Token[>..] = []; var nodes: Node[>..] = []; var types: Type[>..] = [];
    var diagnostics: Diagnostic[>..] = []; var warnings: Diagnostic[>..] = [];
    var symbols: Symbol[>..] = []; var properties: i8[>..] = []; var builtins: i64[>..] = [];
    var buckets: TypeBucket[>..] = []; var links: TypeLink[>..] = [];
    var marks: i64[>..] = []; var holds: i64[>..] = []; var cache: i8[>..] = [];
    var sites: InlineSite[>..] = []; var stack: InstantiationSite[>..] = [];
    var profile: i64[>..] = []; var table: i32[>..] = [];
    var slots: i32[>..] = []; var direct: i32[>..] = []; var extras: NodeExtra[>..] = [];
    var columns: TokenColumn[>..] = []; var probes: CacheProbe[>..] = [];
    var probe_text: u8[>..] = []; var coro = CoroData {};
    var p = Program {
        text: text, messages: messages, sources: sources, tokens: tokens, nodes: nodes, types: types,
        node_extra_slots: slots, node_extra_direct: direct, node_extras: extras, token_columns: columns,
        symbols: symbols, diagnostics: diagnostics, warnings: warnings, type_properties: properties,
        builtin_symbols: builtins, type_buckets: buckets, type_links: links, type_scan_marks: marks,
        type_holds: holds, enum_fixed_cache: cache, inline_sites: sites, instantiation_stack: stack,
        region_profile: profile, ident_table: table, cache_probes: probes, cache_probe_text: probe_text,
        coro: coro,
    };
    return exercise(p, initial);
}
