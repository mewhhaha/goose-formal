"""Bind record_diagnostic's optimized body to a proof of its source rule.

The proof covers the whole body, but it runs the parts one after another. The
compiler plan has a generated proof of the same function. Pass a directory containing Module.wasm,
Checked.json and Stats.json for an -O2 library build of the pinned compiler.
"""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import proof_machine
from diagnostic_call import RESOLVER, altered
from line_count import FUNCTIONS, INCLUSIVE, SLOTS
from trusted import kernel, reference, wasm
from trusted.layout import Reader, checked_indices, layout

NAME = "record_diagnostic"
# They record a warning, at a place or at a token.
CALLERS = ("warn_at", "warn")
# Copies a changed header to its aliases. Without aliases it does nothing.
FORWARD = 3068
THEOREMS = ("split", "recorded")
# The laws that run the quoted parts. A changed instruction fails in one.
LAWS = ("starts", "turn", "found", "placed", "adds", "pushes")

# Record.source states this function. An @ gives the byte offset of a field,
# and a # the size of a row.
SOURCE = """
record_diagnostic(p: &Program, dest: &[..]Diagnostic#64, source: i64, start: i64, end: i64, message: []u8#1, severity: i64)
for d in dest {
  if (((d.source@0 == source) && (d.start@8 == start)) && same_bytes(p.messages@4:&[..]u8#1[d.message_start@40..(d.message_start@40 + d.message_len@48)], message)) {
    return
  }
}
line := 1
column := 1
if ((source >= 0) && (source < len(p.sources@8:&[..]Source#65))) {
  origin := p.sources@8:&[..]Source#65[source]#65.text_start@16
  for i in (origin..start) {
    if (p.text@0:&[..]u8#1[i]#1 ==:u8 10:u8) {
      line += 1
      column = 1
    } else {
      column += 1
    }
  }
}
at := len(p.messages@4:&[..]u8#1)
append(p.messages@4:&[..]u8#1, message)
push(dest, Diagnostic{source@0: source, start@8: start, end@16: end, line@24: line, column@32: column, message_start@40: at, message_len@48: len(message), severity@56: severity})
same_bytes(a: []u8#1, b: []u8#1)
if (len(a) != len(b)) {
  return false
}
for c, i in a {
  if (c !=:u8 b[i]#1) {
    return false
  }
}
return true
""".strip()

# NodeFlags.F_FROM_END and F_TO_END, for slice bounds counted from the end
FROM_BACK = 0x60000000
OPERATORS = {21: "+", 37: "==", 38: "!=", 39: "<", 42: ">=", 52: "&&"}
WORDS = {1: "bool", 5: "i64", 6: "u8"}


class Printer:
    """Print a function from the checked IR, with the facts that select code."""

    def __init__(self, ir):
        self.nodes, self.types, self.tokens = ir["nodes"], ir["types"], ir["tokens"]
        self.symbols = {s["id"]: s for s in ir["symbols"]}
        self.called = []

    def text(self, node):
        return self.tokens[node["token"]]["text"]

    def chain(self, i):
        items = []
        while i != -1:
            items.append(self.nodes[i])
            i = items[-1]["next"]
        return items

    def function(self, root):
        node = self.nodes[root]
        self.names = {}
        params = [f"{self.declare(p)}: {self.type(p['type_id'])}" for p in self.chain(node["first"])]
        return [f"{self.text(node)}({', '.join(params)})", *self.block(node["right"], "")]

    def type(self, i):
        ty = self.types[i]
        if i in WORDS:
            return WORDS[i]
        if ty["kind"] == 7:
            return "&" + self.type(ty["element"])
        if ty["kind"] == 8:
            return self.text(self.nodes[ty["declaration"]])
        shape = {(5, 3): "[..]", (6, 0): "[]", (6, 5): "[]"}.get((ty["kind"], ty["array_kind"]))
        if shape is None:
            raise ValueError(f"record source: unknown type {i}")
        return f"{shape}{self.type(ty['element'])}#{self.types[ty['element']]['size']}"

    def declare(self, node):
        name = self.text(node)
        if name in self.names.values():
            raise ValueError("record source: reused name")
        self.names[node["symbol"]] = name
        return name

    def block(self, i, indent):
        return [indent + line for node in self.chain(self.nodes[i]["first"]) for line in self.statement(node)]

    def statement(self, node):
        kind, value = node["kind"], self.value
        if kind == 10:
            bound = value(node["right"])
            return [f"{self.declare(node)} := {bound}"]
        if kind == 20:
            return [self.call(node)]
        if kind == 27:
            lines = [f"if {value(node['left'])} {{", *self.block(node["right"], "  ")]
            if node["third"] != -1:
                lines += ["} else {", *self.block(node["third"], "  ")]
            return [*lines, "}"]
        if kind == 29:
            over = value(node["left"])
            names = ", ".join(map(self.declare, self.chain(node["first"])))
            return [f"for {names} in {over} {{", *self.block(node["right"], "  "), "}"]
        if kind == 33:
            return [" ".join(["return", *(value(x["id"]) for x in self.chain(node["first"]))])]
        if kind == 36 and node["integer"] in (26, 36):
            return [f"{value(node['left'])} {'+=' if node['integer'] == 26 else '='} {value(node['right'])}"]
        raise ValueError(f"record source: unknown statement {kind}")

    def call(self, node):
        symbol = self.symbols[node["symbol"]]
        name = self.text(self.nodes[node["left"]])
        if symbol["node"] != -1:
            if self.text(self.nodes[symbol["node"]]) != name:
                raise ValueError("record source: wrong callee")
            self.called.append(symbol["node"])
        elif self.tokens[symbol["name_token"]]["text"] != name:
            raise ValueError("record source: wrong builtin")
        return f"{name}({', '.join(self.value(x['id']) for x in self.chain(node['first']))})"

    def field(self, symbol):
        node = self.nodes[symbol]
        ty = "" if node["type_id"] == 5 else f":{self.type(node['type_id'])}"
        return f"{self.text(node)}@{node['integer']}{ty}"

    def value(self, i):
        node, value = self.nodes[i], self.value
        kind = node["kind"]
        dots = "..=" if node["flags"] & INCLUSIVE else ".."
        word = lambda ty: "" if ty == 5 else f":{WORDS[ty]}"
        if kind == 12:
            return f"{node['integer']}{word(node['type_id'])}"
        if kind == 15:
            return "true" if node["integer"] else "false"
        if kind == 17:
            return self.names[node["symbol"]]
        if kind == 18:
            # The implicit load of a record or table reference.
            return value(node["left"])
        if kind == 19:
            ty = node["type_id"] if node["aux"] == -1 else node["aux"]
            mark = "" if node["integer"] == 52 else word(ty)
            return f"({value(node['left'])} {OPERATORS[node['integer']]}{mark} {value(node['right'])})"
        if kind == 20:
            return self.call(node)
        if kind == 21:
            return f"{value(node['left'])}.{self.field(node['symbol'])}"
        if kind == 22:
            return f"{value(node['left'])}[{value(node['right'])}]#{self.types[node['type_id']]['size']}"
        if kind == 23:
            if node["flags"] & FROM_BACK:
                raise ValueError("record source: bound counted from the end")
            return f"{value(node['left'])}[{value(node['right'])}{dots}{value(node['third'])}]"
        if kind == 26:
            cells = ", ".join(f"{self.field(x['symbol'])}: {value(x['right'])}" for x in self.chain(node["first"]))
            return f"{self.type(node['type_id'])}{{{cells}}}"
        if kind == 46:
            return f"({value(node['left'])}{dots}{value(node['right'])})"
        raise ValueError(f"record source: unknown expression {kind}")


def printed(ir, root):
    printer = Printer(ir)
    lines = printer.function(root)
    callee, = set(printer.called)
    return "\n".join(lines + printer.function(callee))


def heads(items, head):
    return [i for i, (name, _) in enumerate(items) if name == head]


def parts(term):
    """Cut the body where the proof moves from one step to the next."""
    def inside(items, i, arm=0):
        return proof_machine.sequence(items[i][1][arm])

    def step(items, text):
        """The first instruction with this text."""
        return next(i for i, (head, args) in enumerate(items)
                    if head == "W.Step" and proof_machine.show(args[0]) == text)

    top = proof_machine.sequence(term)
    at, = heads(top, "W.Block")
    inner = inside(top, at)
    search, lines, *_ = heads(inner, "W.Block")
    loop = inside(inner, search)
    visit = inside(loop, 0)
    # One visit tests a row inside two labels, then steps to the next row.
    skip, = heads(visit, "W.Block")
    row = inside(inside(visit, skip), 0)
    begins, compares = heads(row, "W.If32")
    arm = inside(row, compares)
    called, = heads(arm, "W.Block")
    same = inside(arm, called)
    _, compare = heads(same, "W.Block")
    place = inside(inner, lines)
    count = inside(place, heads(place, "W.Block")[-1])
    writes = inner[lines + 1:]
    size, push = step(writes, "W.Set{16n}") + 1, step(writes, "W.Get{1n}")
    return {
        "frame": top[:at], "close": top[at + 1:], "before": inner[:search], "visit": visit,
        "bytes": inside(inside(same, compare), 0), "matched": same[compare + 1:], "result": arm[called + 1:],
        "tested": row[compares + 1:], "advance": visit[skip + 1:],
        "place": inner[search + 1:lines + 1], "body": inside(count, 0),
        "size": writes[:size], "append": writes[size:push], "push": writes[push:],
    }


def sections(declaration, index=None):
    """Name the same steps in a standalone or linked record_diagnostic."""
    name = "code" if index is None else f"callee{index}"
    definitions = {m[1]: proof_machine.parse(m[2]) for m in re.finditer(
        rf"^def ({name}\w*)\((?:last: W\.Code)?\) -> W\.Code:\n((?:  .*\n)+)", declaration, re.M)}
    pieces = parts(proof_machine.expand(definitions[name], definitions))
    text = "".join(f"\ndef {name}() -> W.Code:\n  {proof_machine.body(items, 'W.End{}').replace('Target.', '')}\n"
                   for name, items in pieces.items())
    slots = dict(zip(SLOTS, FUNCTIONS[NAME]), kept=FUNCTIONS[NAME][-1])
    text += "".join(f"\ndef {name}() -> Nat:\n  {value}n\n" for name, value in slots.items())
    return text + f"\ndef record_body() -> W.Code:\n  {name}()\n"


def quote(data, callees, calls):
    """Quote the body, its parts and the two functions that it calls."""
    def link(index):
        # The segmented lookup and the aborts trap in the interpreter.
        if index not in callees:
            return None
        calls.append([index, 2])
        return 2

    declaration = wasm.Body.read(Reader(data), link, calls).declaration(None)
    text = sections(declaration)
    links = ", ".join(f"E.Link{{{wasm.groups(i)},{arity}n,callee{i}()}}" for i, arity in calls)
    quoted = "\n\n".join(body.declaration(i) for i, body in callees.items())
    return f"""import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Encode.bend as E

{quoted}

{declaration}
{text}
law linkage:
  {{E.calls(code()) == [{links}] : List<&2,E.Binding>}}

def linkage():
  {{==}}
"""


def changes(data):
    """Edit immediates and opcodes, keeping their length and types."""
    check = bytes([0x10, RESOLVER & 127 | 128, RESOLVER >> 7])
    word = b"\x41\x08" + check

    def at(pattern, count=1, pick=0):
        found = [m.start() for m in re.finditer(re.escape(pattern), data)]
        assert len(found) == count, (pattern.hex(), len(found))
        return found[pick]

    def column(offset):
        """The place where the new row gets its address at this offset."""
        return at(bytes([0x20, 9, 0x41, offset, 0x6a, 0x21, 10])) + 3

    yield "first row", at(b"\x42\0\x21\x0f") + 1, 1
    yield "row step", at(b"\x20\x0f\x42\x01\x7c\x21\x0f\x0c\0") + 3, 2
    yield "included end row", at(b"\x20\x0f\x20\x10\x5a") + 4, 0x56
    yield "copied row", at(b"\x20\x0c\x41\xc0\0" + check + b"\x41\xc0\0\xfc\x0a") + 1, 10
    yield "compared start", at(b"\x41\x08\x6a" + word + word + b"\x29\x03\0\x20\x03") + 1, 16
    yield "message start field", at(b"\x41\x28\x6a" + word * 2 + b"\x29\x03\0\x21\x11") + 1, 32
    yield "message length field", at(b"\x41\x30\x6a" + word * 2) + 1, 56
    yield "message end test", at(b"\x20\x12\x20\x0e\x42\x20\x88\x56") + 7, 0x54
    yield "length comparison", at(b"\x20\x11\x42\x20\x88\x51") + 5, 0x52
    yield "byte comparison", at(b"\x2d\0\0\x46\x0d") + 3, 0x47
    yield "equal messages", at(b"\x41\x01\x21\x07\x20\x0b") + 1, 0
    yield "different messages", at(b"\x0b\x0b\x20\x12\x42\x01\x7c\x21\x12") + 5, 2
    yield "search exit", at(b"\x45\x0d\0\x0c\x04") + 4, 3
    yield "first line", at(b"\x42\x01\x21\x0e\x42\x01\x21\x0f\x02") + 1, 0
    yield "negative source", at(b"\x20\x02\x42\0\x59") + 4, 0x55
    yield "text start field", at(b"\x41\x10\x6a" + word * 2) + 1, 24
    yield "message table", at(b"\x41\x04\x6a\x41\x04" + check + b"\x41\x04" + check + b"\x28\x02\0\x41\x18" + check
                              + b"\x21\x07") + 1, 0
    yield "appended length", at(b"\x20\x11\xa7\x20\x09\xfc\x0a") + 4, 10
    yield "published length", at(b"\x20\x07\x20\x0a\x36\x02\x04", 2) + 3, 9
    yield "end stored as start", at(b"\x20\x04\x21\x11") + 1, 3
    yield "column stored as line", at(b"\x20\x0f\x21\x0e") + 1, 14
    yield "severity stored from end", at(b"\x20\x06\x21\x0e") + 1, 4
    yield "end column", column(16), 24
    yield "severity column", column(56), 48
    yield "added rows", at(b"\x41\x01\x6a\x21\x0a\x42\xc0\0") + 1, 2
    yield "restored frame", at(b"\x20\x08\x24\0\x0b") + 1, 9


def caller_changes(raw, module, callers):
    """Edit the two callers. The places are offsets in the module."""
    def edit(label, name, pattern, offset, value, count=1):
        _, _, entry = module.body(callers[name])
        start = entry["instruction_offset"]
        found = [m.start() for m in re.finditer(re.escape(pattern), raw[start:entry["end_offset"]])]
        assert len(found) == count, (label, len(found))
        return label, start + found[-1] + offset, value, name

    # The table goes to record_diagnostic as the address of a field.
    field = lambda offset: bytes([0x41, offset, 0x6a])
    yield edit("warn_at table", "warn_at", field(56), 1, 12)
    yield edit("warn_at start", "warn_at", b"\x20\x01\x20\x02\x20\x03", 3, 3)
    yield edit("warn_at end", "warn_at", b"\x20\x01\x20\x02\x20\x03", 5, 2)
    yield edit("warn_at severity", "warn_at", b"\x20\x04\x42\0", 3, 1)
    yield edit("token source", "warn", field(28), 1, 12)
    yield edit("token start", "warn", field(8), 1, 12)
    yield edit("token end", "warn", b"\xac\x21\x08\x20\x04\x41\x20" + bytes([0x10, RESOLVER & 127 | 128, RESOLVER >> 7])
               + field(12), 11, 8)
    yield edit("copied token", "warn", b"\x41\x20\xfc\x0a", 1, 8)
    yield edit("place without a token", "warn", b"\x42\0\x42\0\x42\0\x20\x07\x42\0", 3, 1)


def inside(nodes, i):
    while i != -1:
        yield nodes[i]
        for key in ("left", "right", "third", "first"):
            yield from inside(nodes, nodes[i][key])
        i = nodes[i]["next"]


def rejected_sources(ir, root):
    """Change every literal, name, field, operator, range and row size."""
    nodes, types = ir["nodes"], ir["types"]
    printer = Printer(ir)
    printer.function(root)
    count = 0
    for function in (root, *set(printer.called)):
        first, second, *_ = printer.chain(nodes[function]["first"])
        for node in list(inside(nodes, nodes[function]["right"])):
            kind, edits = node["kind"], []
            if kind in (12, 15):
                edits = [(node, "integer", 1 - node["integer"])]
            elif kind == 17 and node["type_id"] != -1:
                other = second if node["symbol"] == first["symbol"] else first
                edits = [(node, "symbol", other["symbol"])]
            elif kind == 19:
                edits = [(node, "integer", 38 if node["integer"] == 37 else 37)]
            elif kind == 21:
                field = nodes[node["symbol"]]
                edits = [(node, "symbol", field["next"]), (field, "integer", field["integer"] + 4),
                         (field, "type_id", 6)]
            elif kind == 22:
                row = types[node["type_id"]]
                edits = [(row, "size", row["size"] + 1)]
            elif kind == 36:
                edits = [(node, "integer", 62 - node["integer"])]
            elif kind in (23, 46):
                edits = [(node, "flags", node["flags"] | INCLUSIVE)]
                if kind == 23:
                    edits += [(node, "flags", node["flags"] | bit) for bit in (1 << 29, 1 << 30)]
            elif kind == 27:
                edits = [(node, "right", node["third"])] if node["third"] != -1 else []
            # Leave out the next statement or cell.
            if node["next"] != -1:
                edits.append((node, "next", nodes[node["next"]]["next"]))
            for item, key, value in edits:
                with altered(item, key, value):
                    try:
                        text = printed(ir, root)
                    except (KeyError, ValueError):
                        text = None
                    assert text != SOURCE, f"accepted changed source at {item['id']}.{key}"
                count += 1
    return count


def prove(folder, target):
    (folder / "Target.bend").write_text(target)
    return subprocess.run(["bend", "Verify.bend", "-o", "Proof.bendtt"], cwd=folder, capture_output=True, text=True)


def warning_search():
    """Share equal terms and abstract only genuinely common loop budgets."""
    import proof_unfolding as unfold
    from proof_loops import Loop, LoopBook, Plan, Rounds
    from proof_terms import Outgrown, Term

    book = LoopBook("")
    book.shared_quotes = {}
    book.nodes = 4
    first = book.quote(Term("Semantics_3a_bits64", (Term("$before"),)))
    assert book.quote(Term("Semantics_3a_bits64", (Term("$before"),))) is first
    assert book.quote(Term("Semantics_3a_bits64", (Term("$after"),))) != first
    assert book.quote(Term("Semantics_3a_bits32", (Term("$before"),))) != first
    assert len(book.shared_quotes) == 3 and LoopBook("").shared_quotes is None
    try:
        book.quote(first)
    except Outgrown:
        pass
    else:
        raise AssertionError("a shared quotation bypassed the term limit")

    class Pieces(Rounds):
        pieces = {
            0: ("piece0()", "def piece0() -> Nat:\n  0n\n"),
            1: ("piece1()", "def piece1() -> Nat:\n  1n\n"),
            2: ("1n", None),
            10: ("piece10()", "def piece10() -> Nat:\n  piece0()\n"),
        }

    # Keep a transitive dependency across roots. An unused prefix of a
    # name doesn't also denote a dependency.
    assert Pieces.written("", "piece10()") == "\n\n".join(Pieces.pieces[i][1] for i in (0, 10))
    assert Pieces.written() == "\n\n".join(Pieces.pieces[i][1] for i in (0, 1, 10))

    # A guard and the original source may use an identical expansion.
    # A different local, binder type or failed expansion must not reuse it.
    zero = Term("#", (0,))
    body = Term(".Goose_3a_Name", (zero,))
    tree = Term(".Goose_3a_Across", (zero, body))

    def expansion(name, local, shared, *, kind="S.Value", bad=False):
        types = {local: kind}
        value = Term("$" + local)
        env = Term(unfold.BIND, (zero, value, Term(".Goose_3a_EmptyEnv")))
        source = tree
        count = Term("Semantics_3a_visits", (value,))
        target = Term(".Goose_3a_Expanded", (Term("Goose_3a_descend", (count, zero, body)),))
        if bad:
            # A failed second arm discards even the valid first one.
            wrong = Term(".Goose_3a_Expanded", (Term("Goose_3a_descend", (zero, zero, body)),))
            source = Term(".Goose_3a_If", (body, tree, tree))
            target = Term(".Goose_3a_If", (body, target, wrong))
        return unfold.expanded(name, types, source, env, target, lambda t: t, Rounds(types, "").show, shared=shared)

    shared = {}
    assert expansion("before", "x", shared) == expansion("before", "x", None)
    reused = expansion("next", "x", shared.copy())
    assert len(reused) == 1 and "before_unfold1(x)" in reused[0]
    for local, kind in (("y", "S.Value"), ("x", "Nat")):
        assert expansion("next", local, shared.copy(), kind=kind) == expansion("next", local, None, kind=kind)
    prior = shared.copy()
    try:
        expansion("bad", "y", shared, bad=True)
    except unfold.ChangedLimit:
        assert shared == prior
    else:
        raise AssertionError("an expansion reused a different limit")

    # Only the matching budget may be quantified. Neither an equal
    # value used as data nor a different loop's limit should change.
    budget = Term(".Succ", (Term("$bytes"),))
    scan = Term("Goose_3a_descend", (budget, zero, body))
    model = Term("Model_3a_loop1", (budget, budget))
    run = Term("Goose_3a_execute", (scan, Term(".Goose_3a_EmptyEnv"), Term(".Semantics_3a_Exact")))
    seq = Term("Semantics_3a_seq", (Term("$read"), run))
    assert Loop.paired_loop(model, seq) == scan
    assert Loop.any_rounds(model) == Term(model.name, (Term("$turns"), budget))
    assert Loop.any_rounds(scan) == Term(scan.name, (Term("$turns"), zero, body))
    assert Loop.paired_loop(model, run) is None
    other = Term(".Succ", (Term("$rows"),))
    assert Loop.paired_loop(Term(model.name, (other, budget)), seq) is None
    assert Loop.paired_loop(Term(model.name, (zero, budget)), seq) is None

    # A branch with another budget or a proof besides the call needs
    # ordinary case analysis, before any terms are rendered.
    search = Loop(Plan(LoopBook(""), None), {}, "start", "S.Value", {})
    entries = [((".True", ".EQ", ".LT"), "hit"), ((".False", ".LT", ".LT"), "miss")]
    search.entry_calls["hit"] = "loop0", Term(".Succ", (Term("$rows"),)), ()
    assert search.entry_bounds((), (), entries) is None
    search.entry_calls["miss"] = "loop1", Term(".Succ", (Term("$bytes"),)), ()
    assert search.entry_bounds((), (), entries) is None
    assert not search.helpers


def warning(folder, receipt):
    """Check both token branches, including the three fallback operands."""
    import step_entries
    from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm
    from tools.check_calls import canonical

    assert {"satisfiable", "total", "calls", "execution"} <= receipt["checks"].keys()
    assert "partial" not in receipt and receipt["contracts"]["entry"]
    rule, = receipt["contracts"]["calls"]
    entry, = json.loads((ROOT / "examples/loops/warn_at.json").read_bytes())
    assert rule["function"] == "warn_at" and canonical(rule["requires"]) == canonical(entry["requires"])
    warning_search()
    step_entries.check("warn", folder)
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    wrapper = nodes[nodes[root]["right"]]
    branch = nodes[nodes[wrapper["first"]]["first"]]
    guard = nodes[branch["left"]]
    binding = nodes[nodes[branch["right"]]["first"]]
    yes, no = nodes[binding["next"]], nodes[nodes[branch["third"]]["first"]]

    def positions(call):
        src = nodes[nodes[call["first"]]["next"]]
        start = nodes[src["next"]]
        return src, start, nodes[start["next"]]

    _, first, last = positions(yes)
    reject_ir(ir, root, [
        (nodes[guard["left"]], "integer", 40), (nodes[guard["right"]], "integer", 41),
        (first, "symbol", last["symbol"]), (last, "symbol", first["symbol"]),
        *((arg, "integer", 1) for arg in positions(no)),
    ])
    # The reader can describe these shorter procedures. They cannot
    # reuse the checked source of the two calls and the complete guard.
    reject_stale_source(folder, ir, root, original, [
        (branch, "left", guard["left"]), (branch, "left", guard["right"]),
        (branch, "third", -1), (binding, "next", -1),
    ])
    reject_wasm(folder, receipt, [
        ("guard admits count", "42208853054100", "42208857054100"),
        ("short copy", "4120fc0a00002000", "4110fc0a00002000"),
        ("signed source", "2f0100ad2107", "2e0100ad2107"),
        ("start as end", "200720082009200a", "200720082008200a"),
        ("fallback start", "4200420042002007", "4200420142002007"),
    ], goal="BACKEND.runs_compiled")


def runtime(folder):
    """Run the body of one receipt of the compiler plan."""
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name, index = receipt["function"], receipt["wasm"]["function_index"]
    where = {"index": index, "callers": {}} if name == NAME else {"callers": {name: index}}
    subprocess.run(["node", ROOT / "tests/record_diagnostic.mjs", folder / "Module.wasm"], check=True, timeout=120,
                   input=json.dumps({**where, "changes": []}).encode())
    if name == "warn":
        warning(folder, receipt)


def check(folder):
    raw = (folder / "Module.wasm").read_bytes()
    ir, stats = (json.loads((folder / name).read_bytes()) for name in ("Checked.json", "Stats.json"))
    module = layout(raw)
    root, = [f["id"] for f in stats["function_names"] if f["name"] == NAME]
    assert printed(ir, root) == SOURCE, "changed source"
    index = checked_indices(ir, module, stats)[root]
    _, abi, entry = module.body(index)
    assert abi == (b"\x7f\x7f" + b"\x7e" * 5, b"") and entry["local_groups"] == [[7, "i32"], [6, "i64"]]
    callees, children = {}, []
    for i, result in ((RESOLVER, b"\x7f"), (FORWARD, b"")):
        body, abi, child = module.body(i)
        assert abi == (b"\x7f\x7f", result)
        callees[i] = wasm.Body.read(body, None, [])
        children.append(dict(child, parameters=["i32", "i32"]))
    start, end = entry["instruction_offset"], entry["end_offset"]
    data = raw[start:end]
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory) / "work"
        work.mkdir()
        for path in (*(ROOT / "src").glob("*.bend"), *(ROOT / "tests/record").glob("*.bend"), ROOT / "tests/LineCount.bend"):
            shutil.copyfile(path, work / path.name)
        # Keep the module names that the auditors look up.
        (work / "Verify.bend").write_text("import Base\nimport ./Record.bend as R\n")
        calls = []
        run = prove(work, quote(data, callees, calls))
        assert run.returncode == 0, (run.stdout + run.stderr)[-2000:]
        kernel.kernel_check(work)
        book = (work / "Proof.bendtt").read_text()
        reference.audit(work, book, target=True, contracts=False)
        kernel.audit_encoding(book, raw, entry)
        kernel.audit_links(book, raw, dict(entry, calls=calls, index_encoding="uleb2", callees=children))
        assert {"Record_3a_" + name for name in THEOREMS} <= reference.declarations(book).keys()
        print(f"{NAME}: checked the whole body, rejected", rejected_sources(ir, root), "source changes")

        def rejects(case):
            label, position, value = case
            assert data[position] != value, label
            changed = bytearray(data)
            changed[position] = value
            try:
                kernel.audit_encoding(book, raw[:start] + changed + raw[end:], entry)
            except ValueError as error:
                assert str(error) == "Wasm instructions differ from the BendTT encoding theorem"
            else:
                raise AssertionError(f"accepted changed bytes: {label}")
            copy = Path(directory) / f"changed{position}"
            shutil.copytree(work, copy)
            run = prove(copy, quote(bytes(changed), callees, []))
            found = re.search(r"Location: (\w+)\n", run.stdout + run.stderr)
            assert run.returncode and found and found[1] in LAWS, (label, (run.stdout + run.stderr)[-2000:])
            shutil.rmtree(copy)

        cases = list(changes(data))
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            list(pool.map(rejects, cases))
        print(f"{NAME}: rejected", len(cases), "requoted instruction changes")
    # The two callers have generated proofs in the compiler plan only.
    callers = {}
    for name in CALLERS:
        node, = [f["id"] for f in stats["function_names"] if f["name"] == name]
        callers[name] = checked_indices(ir, module, stats)[node]
    # Bound the run if a changed loop stops advancing.
    subprocess.run(["node", ROOT / "tests/record_diagnostic.mjs", folder / "Module.wasm"], check=True, timeout=120,
                   input=json.dumps({"index": index, "start": start, "callers": callers,
                                     "changes": [*cases, *caller_changes(raw, module, callers)]}).encode())


if __name__ == "__main__":
    check(Path(sys.argv[1]))
