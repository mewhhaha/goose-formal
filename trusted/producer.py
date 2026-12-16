"""Recognize the pinned interner. The mapping to Producer.run is trusted.

Check the complete source token stream, then check the reachable checked
tree separately, including local bindings, typed operations and stores.
"""
from hashlib import sha256

from . import access, syntax, updates
from .capture import chain, row
from .frontend import require

FORMAT = "gooxedo-interner-1"
LIBRARIES = (
    "Producer.bend", "Bits.bend", "Signed.bend", "Bounds.bend", "Semantics.bend",
    "Refine.bend", "Goose.bend", "Buckets.bend", "Capacity.bend", "Intern.bend",
    "Complement.bend", "Groups.bend", "Leb.bend", "Slices.bend", "Mask.bend",
    "SignedOrder.bend", "Residue.bend", "Arithmetic.bend", "Hash.bend", "Names.bend",
    "ByteScan.bend", "Sequence.bend", "Token.bend", "TokenWindow.bend", "Window.bend",
    "Links.bend", "Threshold.bend", "PathBound.bend", "Chains.bend", "PathComplete.bend",
    "Rehash.bend", "BucketIndex.bend", "Bucket.bend", "Positive.bend", "SignedMath.bend",
    "Relocation.bend", "ProbeStep.bend", "ProbeTable.bend", "Ring.bend", "Vacancy.bend",
    "Occupancy.bend",
)

PROGRAM = b"""\
fn intern_ident(p: Program&, token_id: i64, hash: u32) {
    let h = hash as i64;
    let tok: const Token& = p.tokens[token_id];
    let start = tok.start; let end = tok.end; let length = end - start;
    if 2 * (p.ident_count + 1) > p.ident_table.len {
        var new_size: i64 = 16384;
        if p.ident_table.len > 0 { new_size = p.ident_table.len * 2; }
        var old_reps: i32[>..] = [];
        for entry in p.ident_table { if entry > 0 { old_reps.push(entry); } }
        p.ident_table.clear();
        p.ident_table.resize(new_size, 0);
        let new_mask = new_size - 1;
        for rep_plus_one in old_reps {
            let rep = (rep_plus_one as i64) - 1;
            var slot = p.tokens[rep].integer & new_mask;
            while p.ident_table[slot] != 0 { slot = (slot + 1) & new_mask; }
            p.ident_table[slot] = rep_plus_one;
        }
    }
    let mask = p.ident_table.len - 1;
    var slot = h & mask;
    let text: const u8[:] = p.text;
    loop {
        let entry = p.ident_table[slot];
        if entry == 0 {
            let canonical = (token_id + 1) as i32;
            p.ident_table[slot] = canonical;
            p.ident_count += 1;
            p.tokens[token_id].integer = h;
            p.tokens[token_id].text_start = canonical;
            return;
        }
        let rep = (entry as i64) - 1;
        let rt: const Token& = p.tokens[rep];
        if rt.integer == h && rt.end - rt.start == length {
            var same = true;
            var rstart = rt.start;
            for i in 0..length {
                if text[rstart + i] != text[start + i] { same = false; break; }
            }
            if same {
                p.tokens[token_id].integer = h;
                p.tokens[token_id].text_start = entry;
                return;
            }
        }
        slot = (slot + 1) & mask;
    }
}
"""

OPS = {21: "+", 22: "-", 23: "*", 26: "+=", 36: "=", 37: "==", 38: "!=",
       40: ">", 49: "&", 52: "&&"}


def collect(a):
    roots = [r for r, (name, _, _) in a.functions.items() if name == "intern_ident"]
    require(len(roots) == 1, "expected one intern_ident")
    root, = roots
    source, _, end = a.bodies[root]
    fn = a.nodes[root]
    tokens = a.sources[source].tokens
    begin = a.position(fn, source) - 1
    require([t for _, t in tokens[begin:end+1]] == [t for _, t in syntax.tokenize(PROGRAM) if t],
            "intern_ident differs from the verified source template")
    layouts = access.records(a)
    for record, names in (("Token", ("integer", "start", "end", "text_start")),
                          ("Program", ("tokens", "text", "ident_count", "ident_table"))):
        fields = a.members[a.records[record]["id"]]
        require(all(name in fields for name in names), "missing interner storage")
        if record == "Token":
            require(tuple(fields)[:4] == names, "unexpected token columns")

    def typename(i):
        if i in (-1, 0, 1, 4, 5, 6, 8):
            return {-1: "_", 0: "void", 1: "bool", 4: "i32", 5: "i64", 6: "u8", 8: "u32"}[i]
        t = row(a.types, i)
        if t["kind"] == 8:
            return layouts[i]["name"]
        require(t["kind"] in (5, 6, 7) and t["storage"] == 0 and t["flags"] in (0, 4),
                "unexpected interner type")
        suffix = {5: "[>..]", 6: "[:]", 7: "&"}[t["kind"]]
        if t["kind"] == 5:
            require(t["array_kind"] == 3, "expected growable array")
        return ("const " if t["flags"] else "") + typename(t["element"]) + suffix

    seen, stores = set(), []

    def name(n):
        return tokens[a.position(n, source)][1]

    def bind(n, env):
        sym = row(a.symbols, n["symbol"])
        require(sym["node"] == n["id"] and sym["owner"] == root
                and sym["name_token"] == n["token"] and sym["type_id"] == n["type_id"],
                "wrong interner declaration")
        env[name(n)] = sym["id"]

    def visit(n, env, loop=-1):
        k, op = n["kind"], n["integer"]
        require(n["id"] not in seen, "shared interner expression")
        seen.add(n["id"])
        label = name(n)
        children = []
        inner = env.copy() if k in (11, 29) else env
        if k == 48:
            bind(n, inner)
        if k == 17:
            if label in ("push", "clear", "resize", "len"):
                s = row(a.symbols, n["symbol"])
                require(s["flags"] == 65 and s["node"] == -1 and
                        row(a.tokens, s["name_token"])["text"] == label, "wrong interner builtin")
            else:
                require(env.get(label) == n["symbol"] and row(a.symbols, n["symbol"])["type_id"] == n["type_id"],
                        "wrong interner binding")
        if k == 20:
            require(n["symbol"] == row(a.nodes, n["left"])["symbol"], "wrong builtin dispatch")
        if k in (19, 36):
            require(OPS.get(op) == label, "wrong interner operation")
        if k in (12, 15):
            require(op == (int(label) if k == 12 else int(label == "true")), "wrong interner constant")
        if k == 18:
            label = {23: "deref", 49: "borrow"}.get(op, "unknown")
        if k == 34:
            require(n["symbol"] == loop, "wrong interner break target")
        if k == 33:
            require(n["symbol"] == fn["symbol"], "wrong interner return")
        if k == 36:
            target = row(a.nodes, n["left"])
            if target["kind"] != 17:
                path = access.spine(a, target)
                require(path, "unexpected interner store")
                key, use = updates.assignment(a, layouts, n, *path)
                stores.append(dict(path=key, use=use))
        for edge in ("first", "left", "right", "third"):
            for child in chain(a.nodes, n[edge]):
                target = n["id"] if k in (28, 29, 30) else loop
                children.append(edge[0] + "=" + visit(child, inner, target))
        if k == 10:
            bind(n, env)
            label = ("var " if n["flags"] & 1 else "let ") + label
        if k == 11:
            return "{\n" + "\n".join(children) + "\n}"
        # Positions distinguish even repeated uses of the same symbol. For
        # type and name nodes the integer payload can be a global token ID.
        payload = op if k not in (17, 38) else None
        head = repr((k, label, a.position(n, source) - begin, payload,
                     typename(n["type_id"]), typename(n["coerced_type"])))
        return head + ("(" + " ".join(children) + ")" if children else "")

    env = {}
    for arg in chain(a.nodes, fn["first"]):
        bind(arg, env)
    tree = visit(row(a.nodes, fn["right"]), env)
    require(sha256(tree.encode()).hexdigest() == CHECKED, "intern_ident differs from the verified checked tree")
    require(len(stores) == 7, "unexpected interner store count")
    a.counts.update(interner_stores=len(stores), interner_nodes=len(seen))
    return dict(root=root, stores=stores, shapes=[16384])


def proofs(shapes):
    size, = shapes
    # The source constant is a power of two. Keep its exact bits instead
    # of making the elaborator build a stack of 16,384 successors.
    exponent = size.bit_length() - 1
    require(size == 1 << exponent, "non-binary initial capacity")
    return f"""import Base
import ./Bits.bend as B
import ./Producer.bend as P
import ./Capacity.bend as D
import ./Signed.bend as Z

def bootstrap() -> {{B.shift({exponent}n,1n) == Z.weight({exponent}n) : Nat}}:
  D.first_size()
"""


# Fingerprint of the reviewed typed tree above, independent of global IDs.
CHECKED = "7a3bf58c31d09e8cdd46f1c9960fe223793698ca40f994b5ad6dd66f317bcd37"


def kernel_contract(proof):
    # Include the definitions behind the theorem statements. In particular
    # a weakening of Behavior to Unit would leave execute's type unchanged.
    definitions = proof.read_text().split("\n\n")
    selected = [d for d in definitions if d.startswith((
        "Producer_3a_", "Buckets_3a_", "bootstrap : ", "Intern_3a_spelling__frame : ",
        "Intern_3a_issued__i32 : "))]
    return sha256("\n\n".join(selected).encode()).hexdigest()


def audit(shapes, proof):
    require(shapes == [16384] and kernel_contract(proof) ==
            "be6f8ac1df7f2668b69356375584c01fc2a46b27c5875352c873e4b0f970deca", "unexpected interner kernel contract")
