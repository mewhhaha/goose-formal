"""Check no-note paths and an emitted note of diagnose_at in the pinned -O2 library."""
from dataclasses import replace
from functools import cache
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import diagnostic_call as caller
import diagnostic_failure as failure
import diagnostic_body as body_caller
import diagnostic_parser as parser
import diagnostic_ns as namespace
import diagnostic_angle as angle
import diagnostic_expect as expectation
import diagnostic_memory
import diagnostic_thread as thread
import diagnostic_branch as branches
import diagnostic_break as exits
import diagnostic_pending as pending
import diagnostic_reindex as indexer
import diagnostic_separator as separators
import diagnostic_writable as writables
import diagnostic_reference as references
import diagnostic_slot as slots
import diagnostic_address as addresses
import diagnostic_rely as comparisons
import diagnostic_yield as yields
import diagnostic_signature as signatures
import diagnostic_print as printing
import diagnostic_values as values
import proof_machine as pm
import record_diagnostic as record
from changes import reached
from diagnostic_call import RESOLVER, altered
from trusted import bend, capture, contracts, kernel, reference, syntax, wasm
from trusted.layout import Reader, checked_indices, layout

APPENDER = 3070


def spelling_parts(code):
    """The inline token_text body chooses an empty or a checked subview."""
    block, _ = record.heads(code, "W.Block")
    checked = pm.sequence(code[block][1][0])
    assert checked[0][0] == "W.Block"
    bounds = pm.sequence(checked[0][1][0])
    low, = record.heads(bounds, "W.If32")
    address, span = record.heads(checked, "W.IfVoid")
    pointer = address + 9
    assert checked[pointer - 1][0] == "W.Step" and pm.show(checked[pointer - 1][1][0]) == "W.Set{27n}"
    start = span - 9
    assert checked[start][0] == "W.Step" and pm.show(checked[start][1][0]) == "W.Get{11n}"
    return dict(prepare_id=code[:block], neg_id=bounds[:low], past_id=bounds[low:low + 1],
                empty_id=bounds[low + 1:], row_id=checked[1:pointer], text_id=checked[pointer:start],
                span_id=checked[start:span + 1], pack_id=checked[span + 1:], add_id=code[block + 1:])


def quotes(label):
    """Cut the two single-byte pushes around a call to token_text."""
    first, second = label
    assert first[0] == second[0] == "W.Block"
    value, name = pm.sequence(second[1][0])
    assert value[0] == name[0] == "W.Block"
    body = pm.sequence(name[1][0])
    a, b = [i - 3 for i, (op, args) in enumerate(body)
            if op == "W.Step" and pm.show(args[0]) == "W.Set{23n}"
            and i + 1 < len(body) and body[i + 1][0] == "W.Step"
            and pm.show(body[i + 1][1][0]).startswith("W.Small32{")]
    x, y = [i + 1 for i, (op, args) in enumerate(body) if op == "W.Step" and pm.show(args[0]) == "W.Drop{}"]
    assert 0 < a < x < b < y < len(body)
    lower, upper = record.heads(body[:a], "W.If32")
    return dict(**spelling_parts(body[x:b]), lower_token=body[:lower], upper_token=body[lower:upper], ident_token=body[upper:a],
                type_test=[first], literal=pm.sequence(value[1][0]), identifier=body[:a], tick_left=body[a:x],
                ident_text=body[x:b], tick_right=body[b:y], labelled=body[y:])


def declaration_parts(items):
    """Stop the first test before its short-circuit RHS can read the node table."""
    _, declaration, _, _ = record.heads(items, "W.Block")
    inner = pm.sequence(items[declaration][1][0])
    sign, *_ = record.heads(inner, "W.If32")
    skip = next(i + 1 for i, (head, args) in enumerate(inner)
                if head == "W.Step" and pm.show(args[0]).startswith("W.BrIf{"))
    loads, _ = record.heads(inner[skip:], "W.Block")
    return {**quotes(inner[skip + loads:]), "read_decl": inner[skip:skip + loads], "label": inner[skip + loads:],
            "intro": items[:declaration], "sign": inner[:sign], "available": inner[sign:skip],
            "name": inner[skip:], "suffixes": items[declaration + 1:]}


def note_parts(code):
    """Split the countdown loop at the two continues and their queries."""
    block, = record.heads(code, "W.Block")
    loop, = pm.sequence(code[block][1][0])
    body = pm.sequence(loop[1][0])
    first, second, *_ = record.heads(body, "W.Block")
    bounds = [i + 1 for i, (head, args) in enumerate(body[:first])
              if head == "W.Step" and pm.show(args[0]).startswith("W.BrIf{")]
    _, read = bounds
    emit = body[second + 1:]
    at, = [i for i, (head, args) in enumerate(emit) if head == "W.Call" and args[1] == "3n"]
    return {"begin": code[:block], "countdown": body[:read], "read_site": body[read:first],
            "unused": pm.sequence(body[first][1][0]), "read_token": body[first + 1:second],
            "same_place": pm.sequence(body[second][1][0]), "emit_note": emit,
            "describe": emit[:at - 3], "location_args": emit[at - 3:at], "displayed": emit[at + 1:],
            **declaration_parts(emit[:at - 3])}


def sections(body):
    """Split at the two blocks, the signed branch and the recording call."""
    top = pm.sequence(pm.parse(body.code))
    at, = record.heads(top, "W.Block")
    inner = pm.sequence(top[at][1][0])
    _, test = record.heads(inner, "W.Block")
    guard = pm.sequence(inner[test][1][0])
    end = next(i + 1 for i, (head, args) in enumerate(guard)
               if head == "W.Step" and pm.show(args[0]).startswith("W.BrIf{"))
    send, = [i for i, (tag, args) in enumerate(inner) if tag == "W.Call" and args[1] == "7n"]
    pieces = {"alloc": top[:at], "init": inner[:test], "guard": guard[:end], "notes": guard[end:],
              "args": inner[test + 1:send], "drop_channel": inner[send + 1:], "restore": top[at + 1:]}
    pieces.update(note_parts(pieces["notes"]))
    return {name: pm.body(items, "W.End{}").replace("Target.", "") for name, items in pieces.items()}


def steps(body, data, calls, callee):
    names = sections(body)
    names.update((f"variant{at}", code) for at, _, code, _ in variants(data, calls, callee))
    return "".join(f"\ndef {name}() -> W.Code:\n  {code}\n" for name, code in names.items())


def linked(reader, bodies, **options):
    """Quote every byte and bind the called code in preorder, including nested helpers."""
    calls = []

    def link(i):
        if i not in bodies:
            return None
        arity, body = bodies[i]
        calls.append([i, arity])
        calls.extend(body.calls)
        return arity

    return wasm.Body.read(reader, link, calls, **options)


def quote(data, body, bodies, callee, index):
    calls = body.calls
    links_text = ", ".join(f"E.Link{{{wasm.groups(i)},{n}n,callee{i}()}}" for i, n in calls)
    declarations = {i: h.declaration(i) for i, (_, h) in bodies.items()}
    quoted = "\n\n".join(declarations.values())
    return f"""{pm.IMPORTS}import ./Encode.bend as E

{quoted}

{record.sections(declarations[callee], callee)}
{body.declaration(None)}
{steps(bodies[index][1], data, bodies[index][1].calls, callee)}
def direct() -> W.Code:
  callee{index}()

def target() -> W.Immediate:
  {wasm.groups(callee)}

law linkage:
  {{E.calls(code()) == [{links_text}] : List<&2,E.Binding>}}

def linkage():
  {{==}}
"""


def need(ok):
    if not ok:
        raise ValueError("changed diagnose_at source")


def note_source(printer, branch, params, local, formatter, spelling_root, same, call, cell, literal):
    """Match initialization, both guards and the two copies leading to continues."""
    nodes, types, chain = printer.nodes, printer.types, printer.chain

    def binding(node):
        need(node["kind"] == 10 and printer.symbols[node["symbol"]]["node"] == node["id"])
        value = nodes[node["right"]]
        need(node["type_id"] == value["type_id"])
        return value

    def binary(node, op, aux=5):
        need(node["kind"] == 19 and node["integer"] == op and node["aux"] == aux and node["type_id"] == 1)
        return nodes[node["left"]], nodes[node["right"]]

    def array(node, name, offset, ty):
        need(node["kind"] == 18 and node["integer"] == 23 and node["aux"] == node["type_id"])
        table = nodes[node["left"]]
        cell(table, name, offset, ty)
        need(types[table["type_id"]]["element"] == node["type_id"])
        return types[node["type_id"]]["element"]

    def row(expr, index, name, offset, ty):
        need(expr["kind"] == 22 and not expr["flags"] & record.FROM_BACK)
        same(nodes[expr["right"]], index)
        elem = array(nodes[expr["left"]], name, offset, ty)
        need(elem == expr["type_id"])
        return types[elem]

    def field(expr, owner, ty, ordinal, name, offset, kind):
        slot = chain(ty["first"])[ordinal]
        need(expr["kind"] == 21 and expr["symbol"] == slot["id"] and printer.text(slot) == name
             and slot["integer"] == offset and expr["type_id"] == slot["type_id"] == kind)
        same(nodes[expr["left"]], owner)
        return slot

    def guard(node):
        body = nodes[node["right"]]
        need(node["kind"] == 27 and node["third"] == -1 and body["kind"] == 11)
        skip, = chain(body["first"])
        need(skip["kind"] == 35 and skip["symbol"] == loop["id"])
        return nodes[node["left"]], skip

    shown, prev, index, loop = chain(nodes[branch["right"]]["first"])
    literal(binding(shown), 0)
    sentinel = binding(prev)
    need(sentinel["kind"] == 18 and sentinel["integer"] == 22 and sentinel["type_id"] == 5)
    literal(nodes[sentinel["left"]], 1)
    cell(binding(index), "instantiation_depth", 221, "i64")

    body = nodes[loop["right"]]
    need(loop["kind"] == 28 and body["kind"] == 11 and loop["third"] == -1)
    positive, below = binary(nodes[loop["left"]], 52, -1)  # &&
    counter, zero = binary(positive, 40)
    count, bound = binary(below, 39)
    same(counter, index)
    literal(zero, 0)
    same(count, shown)
    literal(bound, 8)
    (dec, frame, tok, missing, token, here, update, intro, named, is_type, declaration, unnamed,
     connector, display, advance) = chain(body["first"])
    need(dec["kind"] == 36 and dec["integer"] == 27)
    same(nodes[dec["left"]], index)
    literal(nodes[dec["right"]], 1)

    site = row(binding(frame), index, "instantiation_stack", 217, "&[..]InstantiationSite#16")
    call_token = field(binding(tok), frame, site, 1, "call_token", 8, 5)
    cond, first = guard(missing)
    invalid, repeated = binary(cond, 53, -1)  # ||
    low, high = binary(invalid, 53, -1)
    a, z = binary(low, 39)
    b, length = binary(high, 42)
    c, old = binary(repeated, 37)
    for arg in (a, b, c):
        same(arg, tok)
    literal(z, 0)
    same(old, prev)
    table, = call(length, "len", -1, 5)
    element = array(table, "tokens", 12, "&[..]Token#32")
    ty = row(binding(token), tok, "tokens", 12, "&[..]Token#32")
    need(ty["id"] == element)

    cond, second = guard(here)
    by_source, by_start = binary(cond, 52, -1)
    file, source = binary(by_source, 37)
    pos, start = binary(by_start, 37)
    same(source, params[1])
    same(start, params[2])
    source_slot = field(file, token, ty, 6, "source", 28, 7)
    start_slot = field(pos, token, ty, 1, "start", 8, 4)
    for i, size, unsigned in ((7, 2, 1), (4, 4, 0)):
        numeric = types[i]
        need((numeric["kind"], numeric["size"], numeric["flags"]) == (3, size, unsigned))

    # Both failed bounds skip the naming block. Only the second
    # comparison can read the length of the node table.
    need(update["kind"] == 36 and update["integer"] == 36)
    same(nodes[update["left"]], prev)
    same(nodes[update["right"]], tok)

    def appended(node, expected):
        array, text = call(node, "append", -1)
        same(array, local)
        need(text["kind"] == 14 and text["type_id"] == 12 and printer.text(text) == json.dumps(expected))
        return text

    def only(index):
        block = nodes[index]
        need(block["kind"] == 11)
        statement, = chain(block["first"])
        return statement

    heading = appended(intro, "\n  note: while instantiating ")
    for var in (named, is_type):
        value = binding(var)
        need(value["kind"] == 15 and value["type_id"] == 1 and printer.text(value) == "false")
    need(declaration["kind"] == 27 and declaration["third"] == -1)
    sign, upper = binary(nodes[declaration["left"]], 52, -1)
    node, zero = binary(sign, 42)
    decl_node = field(node, frame, site, 0, "decl_node", 0, 5)
    literal(zero, 0)
    repeated_node, count = binary(upper, 39)
    field(repeated_node, frame, site, 0, "decl_node", 0, 5)
    table, = call(count, "len", -1, 5)
    array(table, "nodes", 16, "&[..]Node#64")
    node_field = nodes[nodes[table["left"]]["symbol"]]
    # Both reads use the declaration index of this very stack frame.
    action = nodes[declaration["right"]]
    need(action["kind"] == 11)
    kind, ref, is_decl, value_case = chain(action["first"])

    def node_column(var, ordinal, name, offset):
        value = binding(var)
        lookup = nodes[value["left"]]
        need(lookup["kind"] == 22 and not lookup["flags"] & record.FROM_BACK)
        field(nodes[lookup["right"]], frame, site, 0, "decl_node", 0, 5)
        elem = array(nodes[lookup["left"]], "nodes", 16, "&[..]Node#64")
        need(elem == lookup["type_id"] and types[elem]["size"] == 64)
        slot = chain(types[elem]["first"])[ordinal]
        need(value["kind"] == 21 and value["symbol"] == slot["id"] and printer.text(slot) == name
             and slot["integer"] == offset and value["type_id"] == slot["type_id"] == 4)
        return slot

    kind_slot = node_column(kind, 2, "kind", 16)
    ref_slot = node_column(ref, 3, "token", 20)

    def category(test, name, number):
        arg, const = binary(test, 37)
        same(arg, kind)
        symbol = printer.symbols[const["symbol"]]
        decl = nodes[symbol["node"]]
        need(symbol["owner"] == -1 and symbol["flags"] == 2 and symbol["name_token"] == decl["token"]
             and decl["flags"] == 256 and decl["type_id"] == 5 and decl["symbol"] == const["symbol"]
             and const["kind"] == 17 and const["type_id"] == 5
             and printer.text(decl) == printer.text(const) == name)
        value = binding(decl)
        literal(value, number)
        need(printer.text(value) == str(number))
        return value

    def enable(stmt, flag):
        need(stmt["kind"] == 36 and stmt["integer"] == 36)
        same(nodes[stmt["left"]], flag)
        yes = nodes[stmt["right"]]
        need(yes["kind"] == 15 and yes["type_id"] == 1 and yes["integer"] == 1 and printer.text(yes) == "true")

    need(is_decl["kind"] == 27 and is_decl["third"] == -1)
    struct, enum = binary(nodes[is_decl["left"]], 53, -1)
    struct_id = category(struct, "N_STRUCT", 5)
    enum_id = category(enum, "N_ENUM", 7)
    enable(only(is_decl["right"]), is_type)
    need(value_case["kind"] == 27 and nodes[value_case["right"]]["kind"] == 11)
    function_id = category(nodes[value_case["left"]], "N_FUNCTION_VALUE", 43)
    write_name, mark = chain(nodes[value_case["right"]]["first"])
    value_name = appended(write_name, "function value")
    enable(mark, named)

    # The two byte writes around token_text are separate calls to push.
    otherwise = nodes[value_case["third"]]
    editor = nodes[otherwise["right"]]
    need(otherwise["kind"] == 27 and otherwise["third"] == -1 and editor["kind"] == 11)
    # The token-number lower test is i32, its upper test widens to i64.
    in_table, is_ident = binary(nodes[otherwise["left"]], 52, -1)
    lower, upper_id = binary(in_table, 52, -1)
    signed, zero32 = binary(lower, 42, 4)
    same(signed, ref)
    need(zero32["kind"] == 12 and zero32["integer"] == 0 and zero32["type_id"] == 4)
    widened, limit = binary(upper_id, 39)
    same(widened, ref)
    tokens, = call(limit, "len", -1, 5)
    need(array(tokens, "tokens", 12, "&[..]Token#32") == element)
    token_kind, ident = binary(is_ident, 37)
    need(row(nodes[token_kind["left"]], ref, "tokens", 12, "&[..]Token#32") == ty)
    kind_byte = chain(ty["first"])[7]
    need(token_kind["kind"] == 21 and token_kind["symbol"] == kind_byte["id"] and printer.text(kind_byte) == "kind"
         and kind_byte["integer"] == 30 and token_kind["type_id"] == kind_byte["type_id"] == 6)
    byte_type = types[6]
    need((byte_type["kind"], byte_type["size"], byte_type["flags"]) == (3, 1, 1))
    const = nodes[printer.symbols[ident["symbol"]]["node"]]
    need(ident["kind"] == 17 and ident["type_id"] == 5 and const["symbol"] == ident["symbol"]
         and printer.text(const) == printer.text(ident) == "T_IDENT")
    literal(binding(const), 1)
    opening, spelling, last, name_done = chain(editor["first"])

    def quote(node):
        result = types[node["type_id"]]
        need(result["kind"] == 7 and result["element"] == 6 and result["size"] == 4)
        buf, byte = call(node, "push", -1, result["id"])
        same(buf, local)
        need(byte["kind"] == 12 and byte["type_id"] == 6 and byte["integer"] == 96
             and printer.text(byte) == "'`'")
        return buf, byte

    left, before = quote(opening)
    right, after = quote(last)
    dst, view = call(spelling, "append", -1)
    same(dst, local)
    fn = nodes[spelling_root]
    need(fn["kind"] == 3 and printer.text(fn) == "token_text")
    token_owner, index_arg = call(view, "token_text", fn["id"], view["type_id"])
    need(printer.type(view["type_id"]) == "[]u8#1")
    same(token_owner, params[0])
    same(index_arg, ref)
    enable(name_done, named)
    need(unnamed["kind"] == 27 and unnamed["third"] == -1)
    negated = nodes[unnamed["left"]]
    need(negated["kind"] == 18 and negated["integer"] == 47 and negated["type_id"] == 1)
    same(nodes[negated["left"]], named)
    fallback = appended(only(unnamed["right"]), "declaration")
    need(connector["kind"] == 27)
    same(nodes[connector["left"]], is_type)
    suffix = appended(only(connector["third"]), " called from ")

    # At the other end of the emission branch a by-reference call
    # updates the same local text, then the compiler increments shown.
    function = nodes[formatter]
    formal = chain(function["first"])
    need(function["kind"] == 3 and printer.text(function) == "format_token_location")
    need([printer.type(arg["type_id"]) for arg in formal] == ["&Program", "i64", "&[..]u8#1"])
    owner, number, out = call(display, "format_token_location", formatter)
    same(owner, params[0])
    same(number, tok)
    need(out["kind"] == 18 and out["integer"] == 49 and out["type_id"] == formal[2]["type_id"]
         and types[out["type_id"]]["element"] == local["type_id"])
    same(nodes[out["left"]], local)
    need(advance["kind"] == 36 and advance["integer"] == 26)
    same(nodes[advance["left"]], shown)
    literal(nodes[advance["right"]], 1)

    return [(binding(shown), "integer", 1), (sentinel, "integer", 23),
            (counter, "symbol", shown["symbol"]), (positive, "integer", 42),
            (bound, "integer", 7), (dec, "integer", 26), (nodes[dec["right"]], "integer", 2),
            (site, "size", 8), (call_token, "integer", 0), (low, "integer", 41), (high, "integer", 40),
            (old, "symbol", shown["symbol"]), (first, "symbol", branch["id"]), (ty, "size", 24),
            (source_slot, "integer", 30), (start_slot, "integer", 12), (types[4], "flags", 1),
            (source, "symbol", start["symbol"]), (by_start, "integer", 38), (second, "kind", 34),
            (nodes[update["left"]], "symbol", tok["symbol"]), (heading, "token", fallback["token"]),
            (binding(named), "token", heading["token"]), (decl_node, "integer", 8),
            (sign, "integer", 40), (nodes[declaration["left"]], "integer", 53),
            (upper, "integer", 41), (repeated_node, "symbol", call_token["id"]),
            (kind_slot, "integer", 20), (ref_slot, "integer", 16),
            (binding(kind), "symbol", ref_slot["id"]), (nodes[binding(ref)["left"]], "flags", record.FROM_BACK),
            (struct_id, "integer", 43), (enum_id, "integer", 43), (function_id, "integer", 44),
            (struct_id, "token", enum_id["token"]), (struct, "aux", 4), (enum, "integer", 38),
            (printer.symbols[nodes[enum["right"]]["symbol"]], "owner", kind["symbol"]),
            (printer.symbols[nodes[struct["right"]]["symbol"]], "flags", 0),
            (nodes[enum["left"]], "symbol", ref["symbol"]),
            (nodes[value_case["left"]], "integer", 38), (value_name, "token", heading["token"]),
            (nodes[mark["left"]], "symbol", is_type["symbol"]), (nodes[mark["right"]], "integer", 0),
            (in_table, "integer", 53), (lower, "integer", 40), (lower, "aux", 5), (signed, "symbol", kind["symbol"]),
            (zero32, "integer", 1), (upper_id, "integer", 41), (widened, "symbol", kind["symbol"]),
            (is_ident, "integer", 38), (token_kind, "symbol", source_slot["id"]), (kind_byte, "integer", 31),
            (binding(const), "integer", 2), (nodes[nodes[token_kind["left"]]["right"]], "symbol", kind["symbol"]),
            (left, "symbol", named["symbol"]), (right, "symbol", ref["symbol"]),
            (before, "integer", 39), (after, "integer", 39), (after, "token", heading["token"]),
            (opening, "symbol", branch["id"]), (printer.symbols[view["symbol"]], "node", formatter),
            (token_owner, "symbol", ref["symbol"]), (index_arg, "symbol", kind["symbol"]),
            (nodes[name_done["left"]], "symbol", is_type["symbol"]),
            (node_field, "integer", 12), (count, "type_id", 4),
            (declaration, "third", declaration["right"]), (negated, "integer", 22),
            (fallback, "token", suffix["token"]), (nodes[connector["left"]], "symbol", named["symbol"]),
            (connector, "third", connector["right"]),
            (display, "symbol", length["symbol"]), (number, "symbol", shown["symbol"]),
            (owner, "symbol", params[1]["symbol"]), (out, "integer", 23),
            (nodes[out["left"]], "symbol", params[4]["symbol"]), (advance, "integer", 27),
            (nodes[advance["left"]], "symbol", tok["symbol"]), (nodes[advance["right"]], "integer", 0)]


def source(printer, root, callee, formatter, spelling_root):
    """Match the checked statements on these paths and return mutations to reject."""
    nodes, types = printer.nodes, printer.types
    chain = printer.chain

    fn = nodes[root]
    params = chain(fn["first"])
    need(fn["kind"] == 3 and printer.text(fn) == "diagnose_at")
    need([printer.text(p) for p in params] == ["p", "source", "start", "end", "message"])
    need([printer.type(p["type_id"]) for p in params] == ["&Program", "i64", "i64", "i64", "[]u8#1"])
    program = types[types[params[0]["type_id"]]["element"]]
    fields = chain(program["first"])
    block = nodes[fn["right"]]
    need(program["size"] == 374 and block["kind"] == 11)
    local, append, branch, send = chain(block["first"])
    array = types[local["type_id"]]
    empty = nodes[local["right"]]
    need(local["kind"] == 10 and array["size"] == 24 and printer.type(array["id"]) == "[..]u8#1"
         and empty["kind"] == 24 and empty["type_id"] == array["id"] and empty["first"] == -1)
    need(printer.symbols[local["symbol"]]["node"] == local["id"])

    def same(node, binding):
        need(node["kind"] == 17 and node["symbol"] == binding["symbol"] and node["type_id"] == binding["type_id"])

    def call(node, name, declared, result=0):
        ident = nodes[node["left"]]
        sym = printer.symbols[node["symbol"]]
        need(node["kind"] == 20 and node["type_id"] == result and ident["kind"] == 17
             and ident["symbol"] == node["symbol"] and printer.text(ident) == name and sym["node"] == declared
             and printer.tokens[sym["name_token"]]["text"] == name)
        return chain(node["first"])

    def cell(node, name, offset, ty):
        field, owner = nodes[node["symbol"]], nodes[node["left"]]
        need(node["kind"] == 21 and field in fields and printer.text(field) == name and field["integer"] == offset
             and node["type_id"] == field["type_id"] and printer.type(field["type_id"]) == ty)
        need(owner["kind"] == 18 and owner["integer"] == 23 and owner["type_id"] == program["id"])
        same(nodes[owner["left"]], params[0])

    def literal(node, value):
        need(node["kind"] == 12 and node["type_id"] == 5 and node["integer"] == value)

    dest, view = call(append, "append", -1)
    same(dest, local)
    same(view, params[4])
    test = nodes[branch["left"]]
    need(branch["kind"] == 27 and branch["third"] == -1 and nodes[branch["right"]]["kind"] == 11
         and test["kind"] == 19 and test["integer"] == 40 and test["aux"] == 5 and test["type_id"] == 1)
    depth = nodes[test["left"]]
    cell(depth, "instantiation_depth", 221, "i64")
    literal(nodes[test["right"]], 0)
    owner, table, a, b, c, msg, level = call(send, record.NAME, callee)
    cell(table, "diagnostics", 52, "&[..]Diagnostic#64")
    for arg, param in zip([owner, a, b, c, msg], [*params[:4], local]):
        same(arg, param)
    literal(level, 1)
    changes = note_source(printer, branch, params, local, formatter, spelling_root, same, call, cell, literal)
    return changes + [(local, "next", branch["id"]), (array, "element", 5), (empty, "first", view["id"]),
            (dest, "symbol", params[0]["symbol"]), (view, "symbol", params[1]["symbol"]),
            (append, "symbol", send["symbol"]), (branch, "third", branch["right"]),
            (test, "aux", 9), (test, "integer", 42), (nodes[test["right"]], "integer", 1),
            (nodes[depth["symbol"]], "integer", 229), (nodes[table["symbol"]], "integer", 56),
            (nodes[nodes[table["left"]]["left"]], "symbol", params[1]["symbol"]),
            (a, "symbol", b["symbol"]), (b, "symbol", c["symbol"]), (c, "symbol", a["symbol"]),
            (msg, "symbol", view["symbol"]), (level, "integer", 0), (send, "symbol", fn["symbol"])]


def roots(folder, module):
    """Match live symbols, layouts, bodies and source mutations before elaboration."""
    ir, stats = (json.loads((folder / name).read_bytes()) for name in ("Checked.json", "Stats.json"))
    indices = checked_indices(ir, module, stats)

    def root(name):
        item, = [f["id"] for f in stats["function_names"] if f["name"] == name]
        return item

    main, callee, formatter = root("diagnose_at"), root(record.NAME), root("format_token_location")
    assert record.printed(ir, callee) == record.SOURCE
    printer = record.Printer(ir)
    spelling = root("token_text")
    changes = source(printer, main, callee, formatter, spelling)
    for node, key, value in changes:
        with altered(node, key, value):
            try:
                source(printer, main, callee, formatter, spelling)
            except ValueError:
                continue
            raise AssertionError(f"accepted source mutation at {node['id']}.{key}")
    print("diagnose_at rejected", len(changes), "changed source operands")
    outer = root("diagnose")
    parent = caller.Source(ir, outer)
    assert ir["symbols"][parent.callee]["node"] == main
    offset = ir["nodes"][parent.table]["integer"]
    # Quote the source of the very same call checked by note_source.
    location = capture.capture_root(ir, formatter)
    syntax.check_syntax(location.evidence, location.checked_rows, syntax.collect(location.checked_rows, ir["sources"]))
    assert location.evidence["function"] == "format_token_location"
    failures = failure.origins(ir, root, indices, outer)
    body = root("cg_body_fail")
    text = capture.capture_root(ir, spelling)
    syntax.check_syntax(text.evidence, text.checked_rows, syntax.collect(text.checked_rows, ir["sources"]))
    assert text.evidence["function"] == "token_text" and text.evidence["functions"][0]["slice_result"] == 420
    caller_data = (indices[body], body_caller.origin(ir, printer, body, root("cg_fail")), text)
    entry = root("parse_error")
    parse = parser.origin(ir, printer, entry, root("parse_at_fatal_eof"), outer)
    ns = root("parse_ns_error")
    namespace.origin(printer, ns, spelling, entry)
    angle_root = root("parse_angle_end")
    kind = angle.origin(ir, printer, angle_root, root("parse_accept"), root("parse_kind"), entry,
                        root("parse_next"), root("parse_refresh"))
    validation = root("validation_thread_call_target")
    thread_source = thread.origin(ir, validation, outer)
    dispatch = root("cg_branch")
    branch_source = branches.origin(ir, dispatch, body)
    jump = root("cg_break")
    exits.origin(printer, jump, body)
    store = root("cg_address")
    addresses.origin(printer, store, body)
    suspended = root("cg_coro_yield")
    yields.origin(printer, suspended, body)
    signature = root("coro_validate_header_type")
    signatures.origin(printer, signature, outer)
    render = root("cg_print")
    printing.origin(printer, render, body)
    control = root("cg_set_values")
    arity = root("cg_result_count")
    values.origin(printer, control, arity, body)
    infer = root("check_complete_pending")
    reindex = root("type_reindex")
    assert indices[reindex] == 184 and module.body(indices[reindex])[1] == (bytes([127, 126]), b"")
    pending.origin(printer, infer, outer, reindex)
    indexer.origin(printer, reindex)
    separator = root("lex_separator")
    hex_root = root("lex_hex")
    assert indices[hex_root] == 272
    separators.origin(printer, separator, outer, hex_root)
    write = root("check_named_writable")
    watcher = root("wchk_note_glob_use")
    assert indices[watcher] == 571
    lookup = root("check_variable_index")
    writables.origin(ir, printer, write, outer, lookup, watcher)
    rely = root("check_nonnegative_rely")
    comparisons.origin(ir, printer, rely, outer, lookup, watcher)
    reference = root("check_require_referenceable")
    address, eligible, prop = root("check_addressable"), root("check_referenceable"), root("check_type_property")
    assert (indices[address], indices[eligible], indices[prop]) == (547, 549, 495)
    references.origin(ir, printer, reference, outer, address, eligible, root("check_size_class"), prop)
    slot = root("check_slot_value")
    owner = root("root_struct_type")
    assert indices[owner] == 145
    slots.origin(ir, printer, slot, outer, address, root("check_size_class"), owner)
    expect_root = root("parse_expect")
    expectation.origin(printer, expect_root, root("parse_accept"), entry)
    return (indices[main], indices[callee], indices[outer], indices[formatter], parent.program(offset, with_kind=True),
            location, failures, caller_data, (indices[entry], parse), indices[ns], (indices[angle_root], kind),
            indices[expect_root], (indices[validation], thread_source), (indices[dispatch], branch_source),
            indices[jump], indices[infer], indices[separator], indices[write], indices[reference], indices[slot],
            indices[store], indices[rely], indices[suspended], indices[signature], indices[render],
            indices[control], indices[arity])


def target(raw, module, index, callee, formatter, outer, callers, caller_index, parse_index,
           ns_index, angle_index, expect_index, validation_index, branch_index, exit_index, infer_index,
           separator_index, write_index, reference_index, slot_index, store_index, rely_index, yield_index,
           signature_index, print_index, values_index, count_index):
    """Build the bound child table and keep the live instruction offsets."""
    module.check_globals(12, (11,))
    reader, abi, entry = module.body(outer)
    assert abi == (b"\x7f\x7e\x7e", b"") and entry["local_groups"] == [[4, "i32"], [2, "i64"]]
    bodies, children = {}, []

    def bind(i, params, result=b"", groups=None, **options):
        reader, abi, child = module.body(i)
        assert abi == (bytes(127 if t == "i32" else 126 for t in params), result)
        assert groups is None or child["local_groups"] == groups
        bodies[i] = len(params), linked(reader, bodies, **options)
        children.append(dict(child, parameters=params))

    bind(RESOLVER, ["i32", "i32"], b"\x7f")
    bind(record.FORWARD, ["i32", "i32"])
    bind(APPENDER, ["i32"] * 4, runtime=True)
    views = wasm.Static(set(), set(), views=set())
    bind(formatter, ["i32", "i64", "i32"], groups=[[9, "i32"], [6, "i64"]], images=views)
    bind(callee, ["i32", "i32"] + ["i64"] * 5, groups=[[7, "i32"], [6, "i64"]])
    literals = wasm.Static(set(), set(), views=set())
    bind(index, ["i32"] + ["i64"] * 4, groups=[[8, "i64"], [17, "i32"]], local_text=True, images=literals)
    body = linked(reader, bodies)
    assert body.calls.count([index, 5]) == 2
    code = quote(bodies[index][1].instructions, body, bodies, callee, index)
    images = [module.image(a, n) for a, n in sorted(views.views)]
    notes = [module.image(a, n) for a, n in sorted(literals.views)]
    assert len(notes) == 5
    code += f"""
def views(i0: Nat,i1: Nat,i2: Nat,i3: Nat,i4: Nat,ls: W.Locals) -> W.Locals:
  {image_slots(notes, "ls")}
"""
    bodies[outer] = 3, body
    extra, parents = failure.quotes(module, callers, outer, bodies, linked)
    extra_body, info = body_caller.quoted(module, caller_index, callers[0], bodies, linked)
    parser_body, parser_entry = parser.quoted(module, parse_index, outer, bodies, linked)
    ns_body, ns_entry = namespace.quoted(module, ns_index, parse_index, bodies, linked)
    angle_body, angle_entry = angle.quoted(module, angle_index, parse_index, bodies, linked)
    expect_body, expect_entry = expectation.quoted(module, expect_index, parse_index, bodies, linked)
    validation_body, validation_entry = thread.quoted(module, validation_index, outer, bodies, linked)
    branch_body, branch_entry = branches.quoted(module, branch_index, callers[0], bodies, linked)
    exit_body, exit_entry = exits.quoted(module, exit_index, callers[0], bodies, linked)
    infer_body, infer_entry = pending.quoted(module, infer_index, outer, bodies, linked)
    separator_body, separator_entry = separators.quoted(module, separator_index, outer, bodies, linked)
    write_body, write_entry, watch = writables.quoted(module, write_index, outer, bodies, linked)
    ref_body, ref_entry = references.quoted(module, reference_index, outer, bodies, linked)
    slot_body, slot_entry = slots.quoted(module, slot_index, outer, bodies, linked)
    store_body, store_entry = addresses.quoted(module, store_index, callers[0], bodies, linked)
    yield_body, yield_entry = yields.quoted(module, yield_index, callers[0], bodies, linked)
    signature_body, signature_entry = signatures.quoted(module, signature_index, outer, bodies, linked)
    print_body, print_entry = printing.quoted(module, print_index, callers[0], bodies, linked)
    values_body, values_entry = values.quoted(module, values_index, count_index, callers[0], bodies, linked)
    rely_body, rely_entry = comparisons.quoted(module, rely_index, outer, {**bodies, 571: (6, watch)}, linked)
    target_info = dict(entry, calls=body.calls, index_encoding="uleb2", callees=children, static_views=images,
                       note_views=notes, callers=parents, body_caller=info, parser_caller=parser_entry,
                       namespace=ns_entry, angle=angle_entry, expectation=expect_entry, thread=validation_entry,
                       branch=branch_entry, exit=exit_entry, pending=infer_entry, separator=separator_entry,
                       writable=write_entry, reference=ref_entry, slot=slot_entry, address=store_entry, rely=rely_entry,
                       suspended=yield_entry, signature=signature_entry, print=print_entry,
                       values=values_entry)
    return (code + extra + extra_body + parser_body + ns_body + angle_body + expect_body
            + validation_body + branch_body + exit_body + infer_body + separator_body + write_body
            + ref_body + slot_body + store_body + rely_body + yield_body + signature_body + print_body
            + values_body), target_info


def image_slots(images, ls):
    for i, item in enumerate(images):
        a, data = item["address"], wasm.byte_list(item["bytes"])
        ls = f"W.ImageAt{{{a & 127}n,{a >> 7 & 127}n,{a >> 14}n,i{i},{data},{ls}}}"
    return ls


def location_target(formatter, images):
    """Supply the existing location proofs with this exact nested body and image."""
    assert len(images) == 2
    ls = image_slots(images, "W.BaseLocals{}")
    return f"""import Base
import ./Target.bend as T
import ./Wasm.bend as W

def code() -> W.Code:
  T.callee{formatter}()

def index() -> W.Immediate:
  {wasm.groups(formatter)}

def images(i0: Nat,i1: Nat) -> W.Locals:
  {ls}
"""


def caller_target(code, source, index):
    return f"""import Base
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as A

def code() -> W.Code:
  A.code()

def invoke(tail: W.Code) -> W.Code:
  W.Call{{{wasm.groups(index)},5n,A.direct(),tail}}
{caller.sections(code, linked=True)}{source}"""


def prepare(work, code, formatter, images, outer, location, rules, failure_source, cap, text, parse, kind, thread_source, branch_source):
    (work / "KindSource.bend").write_text(kind.modules()["Capture.bend"])
    (work / "ThreadSource.bend").write_text(thread_source.modules()["Capture.bend"])
    (work / "BranchSource.bend").write_text(branch_source.modules()["Capture.bend"])
    (work / "ParserSource.bend").write_text(parse.modules()["Capture.bend"])
    (work / "TokenSource.bend").write_text(text.modules()["Capture.bend"])
    (work / "BodySource.bend").write_text(cap.modules()["Capture.bend"])
    (work / "FailureSource.bend").write_text(failure_source)
    modules = location.modules()
    for name in ("Capture.bend", "capture.json"):
        (work / name).write_text(modules[name])
    (work / "CheckedRows.json").write_text(location.rows_json())
    capture.replay_rows(work)
    (work / "Requires.bend").write_text(rules.program())
    for path in (*(ROOT / "src").glob("*.bend"), *(ROOT / "tests/record").glob("*.bend"),
                 ROOT / "tests/LineCount.bend", ROOT / "tests/DiagnosticMessage.bend",
                 ROOT / "tests/DiagnosticSites.bend", ROOT / "tests/DiagnosticLocation.bend",
                 ROOT / "tests/DiagnosticRepeat.bend", ROOT / "tests/DiagnosticRevisit.bend",
                 ROOT / "tests/DiagnosticBoundary.bend", ROOT / "tests/DiagnosticVisits.bend",
                 ROOT / "tests/DiagnosticSeries.bend", ROOT / "tests/DiagnosticRun.bend",
                 ROOT / "tests/DiagnosticNote.bend", ROOT / "tests/DiagnosticFirstNote.bend",
                 ROOT / "tests/DiagnosticAvailable.bend", ROOT / "tests/DiagnosticBody.bend",
                 ROOT / "tests/DiagnosticChoice.bend", ROOT / "tests/DiagnosticIdentifier.bend",
                 ROOT / "tests/DiagnosticToken.bend", ROOT / "tests/DiagnosticSplice.bend",
                 ROOT / "tests/DiagnosticNames.bend", ROOT / "tests/DiagnosticQuote.bend",
                 ROOT / "tests/DiagnosticValue.bend",
                 ROOT / "tests/DiagnosticAngle.bend", ROOT / "tests/DiagnosticAngleLink.bend",
                 ROOT / "tests/DiagnosticExpect.bend", ROOT / "tests/DiagnosticExpectLink.bend",
                 ROOT / "tests/DiagnosticReturn.bend",
                 ROOT / "tests/DiagnosticMatch.bend",
                 ROOT / "tests/DiagnosticExpectEdges.bend", ROOT / "tests/DiagnosticExpectRefresh.bend",
                 ROOT / "tests/DiagnosticExpectStop.bend",
                 ROOT / "tests/DiagnosticThread.bend", ROOT / "tests/DiagnosticThreadLink.bend",
                 ROOT / "tests/DiagnosticThreadExit.bend",
                 ROOT / "tests/DiagnosticBranch.bend", ROOT / "tests/DiagnosticBranchSource.bend",
                 ROOT / "tests/DiagnosticBranchLink.bend", ROOT / "tests/DiagnosticBranchWalk.bend",
                 ROOT / "tests/DiagnosticBreak.bend", ROOT / "tests/DiagnosticBreakLink.bend",
                 ROOT / "tests/DiagnosticBreakStep.bend", ROOT / "tests/DiagnosticBreakGuard.bend",
                 ROOT / "tests/DiagnosticBreakWalk.bend",
                 ROOT / "tests/DiagnosticPending.bend", ROOT / "tests/DiagnosticPendingPath.bend",
                 ROOT / "tests/DiagnosticPendingStore.bend", ROOT / "tests/DiagnosticReindex.bend",
                 ROOT / "tests/DiagnosticReference.bend", ROOT / "tests/DiagnosticReferenceAddress.bend",
                 ROOT / "tests/DiagnosticReferenceType.bend", ROOT / "tests/DiagnosticReferenceCache.bend",
                 ROOT / "tests/DiagnosticReferenceLink.bend",
                 ROOT / "tests/DiagnosticSlot.bend", ROOT / "tests/DiagnosticSlotOwner.bend",
                 ROOT / "tests/DiagnosticSlotEntry.bend", ROOT / "tests/DiagnosticSlotSize.bend",
                 ROOT / "tests/DiagnosticSlotLink.bend",
                 ROOT / "tests/DiagnosticAddress.bend", ROOT / "tests/DiagnosticAddressLink.bend",
                 ROOT / "tests/DiagnosticRely.bend", ROOT / "tests/DiagnosticRelyExit.bend",
                 ROOT / "tests/DiagnosticRelyLink.bend",
                 ROOT / "tests/DiagnosticYield.bend", ROOT / "tests/DiagnosticYieldLink.bend",
                 ROOT / "tests/DiagnosticSignature.bend", ROOT / "tests/DiagnosticSignatureLink.bend",
                 ROOT / "tests/DiagnosticPrint.bend", ROOT / "tests/DiagnosticPrintLink.bend",
                 ROOT / "tests/DiagnosticValues.bend", ROOT / "tests/DiagnosticValuesLink.bend",
                 ROOT / "tests/DiagnosticWritable.bend", ROOT / "tests/DiagnosticWritableLink.bend",
                 ROOT / "tests/DiagnosticSeparator.bend", ROOT / "tests/DiagnosticSeparatorLink.bend",
                 ROOT / "tests/DiagnosticPendingLink.bend", ROOT / "tests/DiagnosticDestination.bend",
                 ROOT / "tests/DiagnosticExpectRetry.bend", ROOT / "tests/DiagnosticExpectShort.bend",
                 ROOT / "tests/DiagnosticAccept.bend", ROOT / "tests/DiagnosticRefresh.bend",
                 ROOT / "tests/DiagnosticAdvanceTrap.bend", ROOT / "tests/DiagnosticLast.bend",
                 ROOT / "tests/DiagnosticLastTrap.bend",
                 ROOT / "tests/DiagnosticRetry.bend", ROOT / "tests/DiagnosticReloadTrap.bend",
                 ROOT / "tests/DiagnosticNamespace.bend", ROOT / "tests/DiagnosticNamespaceLink.bend",
                 ROOT / "tests/DiagnosticMissing.bend",
                 ROOT / "tests/DiagnosticParser.bend", ROOT / "tests/DiagnosticParserLink.bend",
                 ROOT / "tests/DiagnosticBridge.bend", ROOT / "tests/DiagnosticPositive.bend",
                 ROOT / "tests/DiagnosticSpelling.bend", ROOT / "tests/DiagnosticFailure.bend"):
        if path.name.startswith("Location"):
            # Scope the location proof's target to the actual linked child.
            (work / path.name).write_text(path.read_text().replace(
                "import ./Target.bend as T", "import ./LocationTarget.bend as T"))
        else:
            shutil.copyfile(path, work / path.name)
    (work / "Target.bend").write_text(code)
    (work / "CallerTarget.bend").write_text(outer)
    (work / "DiagnosticCall.bend").write_text((ROOT / "tests/DiagnosticCall.bend").read_text().replace(
        "import ./Target.bend as T", "import ./CallerTarget.bend as T"))
    (work / "LocationTarget.bend").write_text(location_target(formatter, images))
    (work / "Verify.bend").write_text("import Base\nimport ./DiagnosticAngleLink.bend as F\n"
                                     "import ./DiagnosticExpectLink.bend as D\n"
                                     "import ./DiagnosticReturn.bend as Return\n"
                                     "import ./DiagnosticMatch.bend as M\n"
                                     "import ./DiagnosticExpectRefresh.bend as G\n"
                                     "import ./DiagnosticExpectStop.bend as O\n"
                                     "import ./DiagnosticThreadLink.bend as J\n"
                                     "import ./DiagnosticThreadExit.bend as Early\n"
                                     "import ./DiagnosticBranchSource.bend as Miss\n"
                                     "import ./DiagnosticBranchLink.bend as Branch\n"
                                     "import ./DiagnosticBreakLink.bend as Exit\n"
                                     "import ./DiagnosticPendingLink.bend as Infer\n"
                                     "import ./DiagnosticPendingStore.bend as Update\n"
                                     "import ./DiagnosticReindex.bend as Reindex\n"
                                     "import ./DiagnosticReferenceLink.bend as Reference\n"
                                     "import ./DiagnosticSlotLink.bend as Slot\n"
                                     "import ./DiagnosticAddressLink.bend as Address\n"
                                     "import ./DiagnosticRelyExit.bend as RelyExit\n"
                                     "import ./DiagnosticRelyLink.bend as Rely\n"
                                     "import ./DiagnosticYieldLink.bend as YieldReport\n"
                                     "import ./DiagnosticSignatureLink.bend as VoidReport\n"
                                     "import ./DiagnosticPrintLink.bend as PrintReport\n"
                                     "import ./DiagnosticValuesLink.bend as MissingResult\n"
                                     "import ./DiagnosticWritableLink.bend as Named\n"
                                     "import ./DiagnosticSeparatorLink.bend as Separator\n"
                                     "import ./DiagnosticDestination.bend as Destination\n"
                                     "import ./DiagnosticExpectRetry.bend as I\n"
                                     "import ./DiagnosticExpectShort.bend as Z\n"
                                     "import ./DiagnosticAccept.bend as A\n"
                                     "import ./DiagnosticRefresh.bend as E\n"
                                     "import ./DiagnosticAdvanceTrap.bend as R\n"
                                     "import ./DiagnosticLast.bend as L\n"
                                     "import ./DiagnosticLastTrap.bend as C\n"
                                     "import ./DiagnosticRetry.bend as Y\n"
                                     "import ./DiagnosticReloadTrap.bend as U\n"
                                     "import ./DiagnosticRun.bend as H\n")


def prove(work):
    env = os.environ.copy()
    command = bend.command("bend", work, env)
    run = subprocess.run([*command, "Verify.bend", "-o", "Proof.bendtt"], cwd=work, env=env,
                         capture_output=True, text=True)
    assert run.returncode == 0, (run.stdout + run.stderr)[-2000:]
    kernel.kernel_check(work)


def diagnostic_images(entry):
    callers = ("angle", "thread", "branch", "exit", "pending", "separator",
               "writable", "reference", "slot", "address", "rely", "suspended", "signature", "print", "values")
    images = [entry[key]["image"] for key in callers]
    return entry["static_views"] + entry["note_views"] + images + [entry["pending"]["later"]]


def check_images(module, images):
    for image in images:
        if module.image(image["address"], len(image["bytes"])) != image:
            raise ValueError("changed diagnostic text in active data")


def audit(work, raw, entry, location, rules, captures, cap, text, parse, kind, thread_source, branch_source):
    check_images(layout(raw), diagnostic_images(entry))
    book = (work / "Proof.bendtt").read_text()
    reference.audit(work, book, target=True, contracts=True)
    modules = location.modules()
    captured = json.loads(modules["capture.json"])
    signature = {name: getattr(location, name)
                 for name in ("parameters", "results", "memory", "reference", "globals", "writer", "projected")}
    kernel.audit_tree(book, modules["Capture.bend"], captured["functions"])
    kernel.audit_inputs(book, signature, captured, "format_token_location", None)
    rules.audit(book, kernel.contract_nat, kernel.constructor)
    kernel.audit_encoding(book, raw, entry)
    kernel.audit_links(book, raw, entry)
    terms = reference.declarations(book)
    failure.audit(terms, book, raw, captures, entry)
    body_caller.audit(terms, book, raw, cap, entry)
    parser.audit(terms, book, raw, parse, entry)
    namespace.audit(terms, book, raw, entry)
    angle.audit(terms, book, raw, entry)
    expectation.audit(terms, book, raw, entry)
    thread.audit(terms, book, raw, thread_source, entry)
    branches.audit(terms, book, raw, branch_source, entry)
    exits.audit(terms, book, raw, entry)
    pending.audit(terms, book, raw, entry)
    indexer.audit(terms, book, raw, entry)
    separators.audit(terms, book, raw, entry)
    writables.audit(terms, book, raw, entry)
    references.audit(terms, book, raw, entry)
    slots.audit(terms, book, raw, entry)
    addresses.audit(terms, book, raw, entry)
    comparisons.audit(terms, book, raw, entry)
    yields.audit(terms, book, raw, entry)
    signatures.audit(terms, book, raw, entry)
    printing.audit(terms, book, raw, entry)
    values.audit(terms, book, raw, entry)
    failure.check_captures(terms, [kind], "KindSource_3a_")
    failure.check_captures(terms, [text], "TokenSource_3a_")
    assert {"DiagnosticQuote_3a_opening", "DiagnosticQuote_3a_closing",
            "DiagnosticSplice_3a_recorded"} <= reached(terms, ["DiagnosticIdentifier_3a_said"])
    assert "DiagnosticToken_3a_split" in terms
    assert {"TokenSource_3a_tree", "TokenSource_3a_inputs", "DiagnosticSplice_3a_origin",
            "DiagnosticToken_3a_formed", "DiagnosticToken_3a_appended"} <= reached(terms, ["DiagnosticSplice_3a_recorded"])
    assert {"Record_3a_" + name for name in record.THEOREMS} <= terms.keys()
    laws = ("split", "frames", "copied", "tested", "entered", "recorded", "exits", "saved")
    assert {"DiagnosticMessage_3a_" + name for name in laws} <= terms.keys()
    stack = ("split", "begins", "limit", "counted", "read", "unused", "read_token", "same_place",
             "counted_down", "finished", "looped", "entered", "recorded")
    assert {"DiagnosticSites_3a_" + name.replace("_", "__") for name in stack} <= terms.keys()
    rendering = ("split", "images", "projected", "handed", "called", "displayed", "continued")
    assert {"DiagnosticLocation_3a_" + name for name in rendering} <= terms.keys()
    note = ("split", "opened", "tested", "missing", "appended", "described")
    assert {"DiagnosticNote_3a_" + name for name in note} <= terms.keys()
    assert {"DiagnosticAvailable_3a_upper", "DiagnosticAvailable_3a_available",
            "DiagnosticNote_3a_described"} <= reached(terms, ["DiagnosticFirstNote_3a_described"])
    assert {"DiagnosticQuote_3a_" + name for name in ("split", "left", "right")} <= terms.keys()
    assert "DiagnosticQuote_3a_left" in reached(terms, ["DiagnosticQuote_3a_opening"])
    assert "DiagnosticQuote_3a_right" in reached(terms, ["DiagnosticQuote_3a_closing"])
    assert {"DiagnosticNames_3a_" + name for name in ("split", "kept", "begins", "absent", "beyond", "choose")} <= terms.keys()
    assert {"DiagnosticNames_3a_" + name for name in ("started", "bound", "read")} <= reached(terms, ["DiagnosticNames_3a_choose"])
    assert "DiagnosticValue_3a_split" in terms
    assert {"DiagnosticValue_3a_fields", "DiagnosticValue_3a_said",
            "DiagnosticValue_3a_function", "DiagnosticValue_3a_identified",
            "DiagnosticValue_3a_connected", "DiagnosticChoice_3a_named", "DiagnosticChoice_3a_complete",
            "DiagnosticNames_3a_absent", "DiagnosticNames_3a_beyond", "DiagnosticNames_3a_begins",
            "DiagnosticNames_3a_KindTests", "DiagnosticValue_3a_classify",
            "DiagnosticIdentifier_3a_said", "DiagnosticNames_3a_choose",
            "DiagnosticSplice_3a_origin"} <= reached(terms, ["DiagnosticFirstNote_3a_described"])
    emitted = ("single", "skipped", "arrived", "selected", "described", "finished", "entered", "recorded")
    assert {"DiagnosticFirstNote_3a_" + name for name in emitted} <= terms.keys()
    # Follow the combined path from each caller through the skipped
    # prefix, the unique note, older frames, then the actual recorder.
    one_note = {"DiagnosticRevisit_3a_arrived", "DiagnosticFirstNote_3a_skipped", "DiagnosticSites_3a_counted__down",
                "DiagnosticRevisit_3a_recorded", "DiagnosticRepeat_3a_walked", "DiagnosticRepeat_3a_previous",
                "DiagnosticRepeat_3a_skip", "DiagnosticRepeat_3a_copied", "DiagnosticRepeat_3a_compared",
                "DiagnosticRepeat_3a_cleared", "DiagnosticRevisit_3a_resumed", "DiagnosticFirstNote_3a_selected",
                "DiagnosticValue_3a_identified", "DiagnosticSpelling_3a_rendered", "Record_3a_recorded"}
    for caller_name in ("DiagnosticPositive", "DiagnosticFailure", "DiagnosticBody", "DiagnosticParserLink",
                        "DiagnosticNamespaceLink", "DiagnosticAngleLink", "DiagnosticExpectLink"):
        handoff = "connected" if caller_name in {
            "DiagnosticNamespaceLink", "DiagnosticAngleLink", "DiagnosticExpectLink"} else "entered"
        assert one_note | {caller_name + "_3a_" + handoff} <= reached(terms, [caller_name + "_3a_repeated"])
    assert "DiagnosticBoundary_3a_seven" in terms
    assert {"DiagnosticBoundary_3a_limit", "DiagnosticBoundary_3a_eight", "DiagnosticBoundary_3a_handed",
            "DiagnosticBoundary_3a_finished", "DiagnosticSpelling_3a_rendered", "DiagnosticLocation_3a_continued",
            "Record_3a_recorded"} <= reached(terms, ["DiagnosticBoundary_3a_recorded"])
    visits = {"DiagnosticRevisit_3a_arrived", "DiagnosticRevisit_3a_displayed", "DiagnosticRun_3a_walked",
              "DiagnosticSeries_3a_frame", "DiagnosticSeries_3a_label", "DiagnosticSeries_3a_displayed",
              "DiagnosticSeries_3a_finish", "DiagnosticVisits_3a_advanced", "DiagnosticVisits_3a_skipped",
              "DiagnosticVisits_3a_continued", "DiagnosticVisits_3a_complete", "DiagnosticRepeat_3a_branch",
              "DiagnosticRepeat_3a_counted", "DiagnosticRepeat_3a_previous", "DiagnosticRepeat_3a_compared",
              "DiagnosticNote_3a_described", "DiagnosticLocation_3a_continued", "DiagnosticSpelling_3a_rendered",
              "DiagnosticBoundary_3a_handed", "DiagnosticBoundary_3a_eight", "Record_3a_recorded"}
    assert visits | {"DiagnosticPositive_3a_entered", "DiagnosticRun_3a_recorded", "DiagnosticRun_3a_counted"
                     } <= reached(terms, ["DiagnosticRun_3a_diagnosed"])
    for caller_name, link in (("Run", "Positive_3a_entered"), ("Failure", "Failure_3a_entered"),
                              ("Body", "Body_3a_entered"), ("ParserLink", "ParserLink_3a_entered"),
                              ("NamespaceLink", "NamespaceLink_3a_connected"), ("AngleLink", "AngleLink_3a_connected"),
                              ("ExpectLink", "ExpectLink_3a_connected")):
        chain = reached(terms, ["Diagnostic" + caller_name + "_3a_interleaved"])
        assert visits | {"DiagnosticRun_3a_mixed", "Diagnostic" + link,
                         "DiagnosticPositive_3a_entered", "DiagnosticCall_3a_passed"} <= chain
        if caller_name in ("NamespaceLink", "AngleLink", "ExpectLink"):
            assert "DiagnosticParserLink_3a_interleaved" in chain
    # Reaching these from the first note alone would miss regressions
    # that reset later labels to the unnamed fallback.
    assert {"DiagnosticValue_3a_describe", "DiagnosticValue_3a_advance", "DiagnosticAvailable_3a_upper",
            "DiagnosticValue_3a_function", "DiagnosticValue_3a_identified", "DiagnosticValue_3a_connected",
            "DiagnosticChoice_3a_complete", "DiagnosticNames_3a_choose", "DiagnosticIdentifier_3a_said",
            "DiagnosticSplice_3a_origin"} <= reached(terms, ["DiagnosticSeries_3a_label"])
    assert "LocationCases_3a_compiled" in terms
    assert {"DiagnosticCall_3a_" + name for name in ("split", "passed", "after")} <= terms.keys()
    assert {"DiagnosticBridge_3a_" + name for name in ("frames", "both", "entered", "recorded")} <= terms.keys()
    common = {"DiagnosticPositive_3a_aligned", "DiagnosticPositive_3a_entered",
              "DiagnosticBridge_3a_entered", "DiagnosticCall_3a_passed", "Record_3a_recorded"}
    assert common | {"DiagnosticSites_3a_recorded"} <= reached(terms, ["DiagnosticPositive_3a_quiet"])
    assert common | {"DiagnosticFirstNote_3a_skipped", "DiagnosticSites_3a_counted__down",
                     "DiagnosticFirstNote_3a_recorded", "DiagnosticLocation_3a_continued",
                     "DiagnosticNote_3a_described"} <= reached(terms, ["DiagnosticPositive_3a_recorded"])
    assert common | {"DiagnosticPositive_3a_recorded", "DiagnosticLocation_3a_continued", "LocationCases_3a_compiled",
                     "LocationTree_3a_source", "LocationEntry_3a_exact", "LocationText_3a_described",
                     "Capture_3a_tree", "Requires_3a_entry", "Refine_3a_returned"} <= reached(
                         terms, ["DiagnosticPositive_3a_formatted"])
    return book


def edits(data, callee):
    """Single-byte changes to the caller, preserving instruction lengths."""
    def edit(pattern, at, new, lemma):
        place, = [m.start() for m in re.finditer(re.escape(bytes.fromhex(pattern)), data)]
        assert data[place + at] != new
        return place + at, new, lemma

    yield edit("20042206422088", 1, 3, "appended")      # end instead of message
    yield edit("41dd016a410810fd17410810fd17290300420057", 1, 0xd5, "tested")  # depth offset
    yield edit("4200570d004200", 2, 0x53, "tested")     # negative only
    yield edit("4200570d004200", 4, 1, "tested")        # exit outer block
    yield edit("41346a410410fd17", 1, 56, "operands")  # p.warnings
    for at, wrong in ((1, 2), (3, 3), (5, 1)):
        yield edit("200120022003200f", at, wrong, "operands")
    call = bytes([0x42, 1, 0x10, callee & 127 | 128, callee >> 7]).hex()
    yield edit(call, 1, 0, "operands")                   # severity
    yield edit("201224030b200e", 1, 14, "exits")
    yield edit("200d24000b", 1, 17, "exits")
    yield edit("42002106427f2107", 5, 0, "begins")       # previous token
    yield edit("20064208590d01", 3, 7, "limit")         # stop after seven
    yield edit("20064208590d01", 4, 0x55, "limit")      # allow a ninth note
    yield edit("20084200570d01", 6, 0, "counted")       # loop exit
    yield edit("200842017d2108", 4, 0x7c, "read")        # increment instead
    yield edit("41d9016a410410fd17", 1, 0xd5, "read")  # stack field
    yield edit("4110fc0a000020104110", 1, 8, "read")   # site copy
    yield edit("2009420053047f", 4, 0x54, "unused")    # unsigned negative test
    yield edit("422088590b047f", 3, 0x55, "unused")    # strict upper test
    yield edit("20092007510b450d00", 4, 0x52, "previous")    # invert prev_tok comparison
    yield edit("240b0c010b20112115", 3, 0, "unused")   # wrong continue
    yield edit("2009210b200aa7200ba74105746a4120", 11, 4, "read_token")
    yield edit("4120fc0a000002402011", 1, 16, "read_token")
    yield edit("2f0100ad200152", 5, 2, "same_place")   # source
    yield edit("280200ac200252", 3, 0xad, "same_place")  # zero extend start
    yield edit("240b0c010b20092107", 3, 0, "same_place")
    yield edit("20092107200f4118", 1, 7, "opened")      # stale prev_tok
    yield edit("42ca8c8280d003", 1, 0xcb, "opened")     # heading address
    yield edit("410041ff0171211602402010", 1, 1, "opened")  # is_type
    yield edit("2010411010fd17410810fd17410810fd17290300420059", 1, 17, "tested")
    yield edit("290300420059047f2010", 5, 0x55, "tested")
    yield edit("530541000b450d00200041f602", 7, 1, "missing")
    yield edit("290300200041f60210fd1741106a410410fd17410410fd17280200411810fd172217", 12, 12, "available")
    yield edit("41910610ff170b422088530541000b450d00", 10, 0x55, "available")
    yield edit("41c00010fd1741106a410410fd17410410fd172802002117", 7, 20, "fields")  # node kind
    yield edit("41c00010fd1741146a410410fd17410410fd172802002118", 7, 16, "fields")  # node token
    yield edit("2017ac422b520d00200f", 4, 44, "said")  # not N_FUNCTION_VALUE
    yield edit("410141ff017121150c01", 1, 0, "said")  # leave named false
    yield edit("2017ac4205510d00", 4, 6, "begins")  # struct tag
    yield edit("2017ac4207520d01", 4, 8, "begins")  # enum tag
    yield edit("2017ac4205510d00", 5, 0x52, "begins")  # mark other kinds as types
    yield edit("2017ac4207520d01", 5, 0x51, "begins")
    yield edit("2017ac422b520d00200f", 5, 0x51, "begins")  # append the value literal on a non-value
    yield edit("201841004e047f", 4, 0x4a, "started")  # reject token zero
    yield edit("41970610ff170b42208853054100", 10, 0x55, "bound")  # upper bound
    yield edit("412010fd17411e6a4101", 6, 31, "read")  # token flags
    yield edit("2d0000ad4201510541000b450d00", 5, 2, "read")  # another kind
    yield edit("200021192018ac210a2303", 5, 23, "prepared")  # another index
    yield edit("23032118230b211a", 7, 27, "prepared")  # alias scratch
    yield edit("200a420053047f4101", 4, 0x57, "signed")
    yield edit("41ce0510ff170b422088590b", 10, 0x55, "tested")
    yield edit("4220885a044041cf05", 3, 0x56, "inside")
    yield edit("201b412010fd1741086a4104", 8, 12, "loaded")  # start -> end
    yield edit("201b412010fd17410c6a4104", 8, 8, "loaded")
    yield edit("200b200c56200c200a4220885672", 4, 0x54, "checked")  # reverse range
    yield edit("200c200b7d422086842105", 3, 12, "formed")  # empty span
    yield edit("201a240b0c000b2005220a", 8, 4, "appended")  # message, not slice
    yield edit("201b1a410141ff017121150b", 4, 0, "said")  # omit final mark
    yield edit("41e00021192017", 1, 0xe1, "left")  # opening quote
    yield edit("41e00021182017", 1, 0xe1, "right")  # closing quote
    yield edit("20193a0000201b201d3602002017201a360204", 8, 28, "left")  # publish stale cursor
    yield edit("20183a0000201a201c36020020172019360204", 18, 0, "right")  # overwrite pointer
    yield edit("42cbdc8180b001", 1, 0xcc, "appended")  # unnamed declaration
    yield edit("2016450d00200f4118", 4, 1, "appended")
    yield edit("42848d8280d001", 1, 0x85, "appended")  # connector address
    for at, wrong in ((1, 15), (3, 7), (5, 16)):
        yield edit("20002009200f10", at, wrong, "handed")
    yield edit("200642017c21060c00", 3, 2, "displayed")
    yield edit("200642017c21060c00", 6, 8, "displayed")
    yield edit("200642017c21060c00", 8, 1, "displayed")
    # Stale evidence is rejected even when the changed child cannot be linked.
    yield edit(call, 3, (callee + 1) & 127 | 128, None)


def variants(data, calls, callee):
    """Requote the edited steps to exercise the execution laws independently."""
    arities = dict(calls)

    def cut(raw):
        return sections(wasm.Body.read(Reader(raw), arities.get, [], images=wasm.Static(set(), set(), views=set()),
                                      local_text=True))

    original = cut(data)
    for position, new, lemma in edits(data, callee):
        changed = bytearray(data)
        changed[position] = new
        if lemma is None:
            continue
        pieces = cut(bytes(changed))
        omitted = {"notes", "emit_note", "describe", "name", "label", "identifier", "ident_text"}
        key, = [k for k in original if k not in omitted and pieces[k] != original[k]]
        yield position, key, pieces[key], lemma


def reject_location(book, raw, entry, formatter):
    """Check the active data for the caller and formatter and both location call targets."""
    module = layout(raw)
    for image in diagnostic_images(entry):
        text = bytes(image["bytes"])
        different = b"!" + text[1:]
        data = module.data.replace(text, different)
        try:
            check_images(replace(module, data=data), [image])
        except ValueError as error:
            assert str(error) == "changed diagnostic text in active data"
        else:
            raise AssertionError(f"accepted edited diagnostic text {text!r}")

    for index in (formatter, APPENDER):
        child, = [f for f in entry["callees"] if f["function_index"] == index]
        changed = bytearray(raw)
        changed[child["instruction_offset"]] ^= 1
        try:
            kernel.audit_links(book, changed, entry)
        except ValueError as error:
            assert str(error) == "Wasm instructions differ from the BendTT encoding theorem"
        else:
            raise AssertionError(f"accepted edited callee {index}")


def reject_changes(work, book, raw, root, index, callee):
    outer, stop = root["instruction_offset"], root["end_offset"]
    for name, changes, _ in caller.changes(raw[outer:stop], index):
        changed = bytearray(raw)
        for pos, byte in changes:
            changed[outer + pos] = byte
        try:
            kernel.audit_encoding(book, changed, root)
        except ValueError as error:
            assert str(error) == "Wasm instructions differ from the BendTT encoding theorem"
        else:
            raise AssertionError(f"accepted edited diagnose: {name}")

    entry, = [f for f in root["callees"] if f["function_index"] == index]
    start, end = entry["instruction_offset"], entry["end_offset"]
    data = raw[start:end]
    for at, new, _ in edits(data, callee):
        changed = bytearray(raw)
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, entry, index)
        except ValueError as error:
            assert str(error) == "Wasm instructions differ from the BendTT encoding theorem"
        else:
            raise AssertionError(f"accepted edited diagnose_at at offset {at}")

    # Keep the checked execution lemma and all of its dependencies.
    # Substitute only the changed handoff or the requoted instructions.
    proof = reference.declarations(book)
    probe = work / "Probe.bendtt"

    def run(terms):
        probe.write_text("\n\n".join(terms.values()) + "\n")
        return subprocess.run([kernel.kernel_path(), probe], capture_output=True, text=True)

    # Each positive control sees this same immutable book. Check repeated
    # goals once, while every changed premise gets its own fresh kernel.
    @cache
    def baseline(*goals):
        original = reached(proof, goals)
        result = run({k: v for k, v in proof.items() if k in original})
        assert result.returncode == 0 and result.stdout.strip() == kernel.VERDICT, result

    def reject(goal, piece, replacement, label, alt=None):
        seen = reached(proof, [goal])
        assert piece in seen and alt not in seen and proof[piece] != replacement
        terms = {k: v for k, v in proof.items() if k in seen}
        terms[piece] = replacement
        result = run(terms)
        assert result.returncode == 1 and result.stdout.startswith(
            f"SOME PROOFS FAIL\nIn {goal}:\nexpected: "), (label, result.stdout[:200], result.stderr[:200])

    # The five locals must agree even with the original caller bytes.
    # Place end in the slot for start and leave the theorem unchanged.
    receiver = "DiagnosticBridge_3a_receive"
    slot = f"(.Wasm_3a_SetAt, ({kernel.nat(3)},"
    assert proof[receiver].count(slot) == 1
    wrong = proof[receiver].replace(slot, f"(.Wasm_3a_SetAt, ({kernel.nat(2)},")
    reject("DiagnosticBridge_3a_both", receiver, wrong, "wrong argument slot")

    # Keep both the caller code and callee entry fixed. Shifting the
    # active stack or the end column breaks the shared program.
    goal = "DiagnosticPositive_3a_aligned"
    baseline(goal)
    for piece, constructor, offset, shifted in (
        ("DiagnosticPositive_3a_caller", "Cell", 217, 216),
        ("CallerTarget_3a_columns", "Column", 12, 16),
        ("CallerTarget_3a_columns", "Column", 30, 31),
    ):
        prefix = f"(.Wasm_3a_{constructor}, ("
        field = prefix + kernel.nat(offset) + ","
        assert proof[piece].count(field) == 1
        wrong = proof[piece].replace(field, prefix + kernel.nat(shifted) + ",")
        reject(goal, piece, wrong, f"shifted {constructor} at {offset}")

    # A slipped loop boundary processes the emitting site as a skip.
    count = "DiagnosticFirstNote_3a_count"
    wrong = proof[count].partition("\n")[0] + "\n  λx0 => x0"
    goal = "DiagnosticFirstNote_3a_arrived"
    baseline(goal)
    reject(goal, count, wrong, "one skip too many")

    # The same token and file tables are required by the captured input
    # and by the proof. A strict token bound changes the entry condition.
    goal, piece = "DiagnosticSpelling_3a_inputs", "Capture_3a_inputs"
    baseline(goal)
    sources, tokens = "(Semantics_3a_table x1)", "(Semantics_3a_table x2)"
    assert proof[piece].count(sources) == proof[piece].count(tokens) == 1
    # Swap the uses, preserving affinity and the type of both tables.
    swapped = proof[piece].replace(tokens, sources).replace(sources, tokens, 1)
    reject(goal, piece, swapped, "exchanged sources and tokens")

    goal, piece = "DiagnosticSpelling_3a_admitted", "Requires_3a_entry"
    baseline(goal)
    wrong = proof[piece].replace(".Semantics_3a_SignedGe", ".Semantics_3a_SignedGt", 1)
    reject(goal, piece, wrong, "strict upper test")

    baseline("DiagnosticAvailable_3a_available")
    baseline("DiagnosticValue_3a_fields")
    # The next iteration needs the token remembered by the note.
    # Reload idx instead of prev_tok when installing the static views.
    goal, piece = "DiagnosticRevisit_3a_resumed", "DiagnosticNote_3a_table"
    baseline(goal)
    saved = f"(Wasm_3a_get x1 +{kernel.nat(7)})"
    assert proof[piece].count(saved) == 1
    wrong = proof[piece].replace(saved, f"(Wasm_3a_get x1 +{kernel.nat(8)})")
    reject(goal, piece, wrong, "lost previous token")
    # The outgoing view must still name the eighth note's revision.
    goal, piece = "DiagnosticBoundary_3a_handed", "DiagnosticBoundary_3a_send"
    baseline(goal)
    saved = "(DiagnosticMessage_3a_handoff__at +x2 "
    assert proof[piece].count(saved) == 1
    wrong = proof[piece].replace(saved, "(DiagnosticMessage_3a_handoff__at +(.Succ, (x2, ())) ")
    reject(goal, piece, wrong, "wrong final revision")
    # The source count itself must reach eight, independently of the
    # optimized increment checked by the displayed instruction edits.
    goal, piece = "DiagnosticRun_3a_counted", "DiagnosticSeries_3a_following"
    baseline(goal)
    step = "(DiagnosticRepeat_3a_shown x2) "
    assert proof[piece].count(step + kernel.nat(1)) == 1
    wrong = proof[piece].replace(step + kernel.nat(1), step + kernel.nat(2))
    reject(goal, piece, wrong, "double-counting an emitted note")
    # A nonempty suffix of unvisited frames cannot be excused after
    # just seven notes. Keep the actual target countdown unchanged.
    goal, piece = "DiagnosticVisits_3a_complete", "DiagnosticVisits_3a_Done"
    baseline(goal)
    assert proof[piece].count(kernel.nat(8)) == 1
    wrong = proof[piece].replace(kernel.nat(8), kernel.nat(7))
    reject(goal, piece, wrong, "unvisited frames before the cutoff")
    # Keep both target continuations intact but send a skip down the
    # path for an emitted note, which accepts a different branch depth.
    goal, piece = "DiagnosticVisits_3a_continued", "DiagnosticSeries_3a_finish"
    baseline(goal)
    assert "DiagnosticRevisit_3a_resume" in reached(proof, [piece])
    wrong = proof[piece].replace("DiagnosticSites_3a_back", "DiagnosticRevisit_3a_resume")
    reject(goal, piece, wrong, "treating a continue as a return from the formatter")
    # The number shown and the message revision are both words. Only
    # the latter includes each append, including the two quotes.
    goal, piece = "DiagnosticSeries_3a_label", "DiagnosticSeries_3a_version"
    baseline(goal)
    assert proof[piece].count("DiagnosticRepeat_3a_version") == 1
    wrong = proof[piece].replace("DiagnosticRepeat_3a_version", "DiagnosticRepeat_3a_shown")
    reject(goal, piece, wrong, "starting a later label from the count instead of the revision")
    baseline("DiagnosticRepeat_3a_previous")
    baseline("DiagnosticValue_3a_said")
    goal, piece = "DiagnosticValue_3a_connected", "Target_3a_suffixes"
    baseline(goal)
    # Shift the static views of "declaration" and " referenced at ".
    prefix = "(.Wasm_3a_StaticView, ("
    for old, label in ((75, "fallback"), (117, "type connector")):
        address = prefix + kernel.nat(old) + ","
        assert proof[piece].count(address) == 1
        wrong = proof[piece].replace(address, prefix + kernel.nat(old - 1) + ",")
        reject(goal, piece, wrong, label)

    for law in ("prepared", "signed", "tested", "inside", "loaded", "checked", "formed", "appended"):
        baseline("DiagnosticToken_3a_" + law)
    goal, piece = "DiagnosticSplice_3a_origin", "TokenSource_3a_tree"
    baseline(goal)
    row = f"(.Goose_3a_Member, ({kernel.nat(2)}, ("
    end = row + kernel.nat(2) + ","
    assert proof[piece].count(end) == 1
    reject(goal, piece, proof[piece].replace(end, row + kernel.nat(1) + ","), "wrong token end in capture")
    for law in ("begins", "started", "bound", "read"):
        baseline("DiagnosticNames_3a_" + law)
    baseline("DiagnosticIdentifier_3a_said")
    baseline("DiagnosticQuote_3a_left")
    baseline("DiagnosticQuote_3a_right")

    # Both callers pop the same operands into cg_fail, but their live
    # frames differ. Exchanging the 48-byte and 96-byte receivers must
    # break the link even with all of the original instructions.
    address_link = "DiagnosticAddressLink_3a_"
    yield_link = "DiagnosticYieldLink_3a_"
    for link, other in ((address_link, yield_link), (yield_link, address_link)):
        piece, wrong = link + "receive", other + "receive"
        goal = link + "linked"
        baseline(goal)
        reject(goal, piece, proof[wrong].replace(wrong, piece), "wrong caller frame", wrong)

    failure.reject_steps(proof, baseline, reject)
    body_caller.reject_steps(proof, baseline, reject)
    parser.reject_steps(proof, baseline, reject)
    namespace.reject_steps(proof, baseline, reject)
    angle.reject_steps(proof, baseline, reject)
    expectation.reject_returns(proof, baseline, reject)
    thread.reject_steps(proof, baseline, reject)
    branches.reject_steps(proof, baseline, reject)
    exits.reject_steps(proof, baseline, reject)
    pending.reject_steps(proof, baseline, reject)
    indexer.reject_steps(proof, baseline, reject)
    separators.reject_steps(proof, baseline, reject)
    writables.reject_steps(proof, baseline, reject)
    references.reject_steps(proof, baseline, reject)
    slots.reject_steps(proof, baseline, reject)
    addresses.reject_steps(proof, baseline, reject)
    comparisons.reject_steps(proof, baseline, reject)
    yields.reject_steps(proof, baseline, reject)
    signatures.reject_steps(proof, baseline, reject)
    printing.reject_steps(proof, baseline, reject)
    values.reject_steps(proof, baseline, reject)
    expectation.reject_steps(proof, baseline, reject, root["parser_caller"]["function_index"])

    baseline("DiagnosticNames_3a_begins")
    after_note = {"unused": "previous", "read_token": "copied", "same_place": "compared"}
    for at, name, _, lemma in variants(data, root["calls"], callee):
        piece = "Target_3a_" + name.replace("_", "__")
        if lemma == "previous":
            law = "DiagnosticRepeat"
        elif name == "labelled":
            law = "DiagnosticIdentifier"
        elif name.endswith("_id"):
            law = "DiagnosticToken"
        elif name in {"type_test", "lower_token", "upper_token", "ident_token"} or (name, lemma) == ("literal", "begins"):
            law = "DiagnosticNames"
        elif name in {"tick_left", "tick_right"}:
            law = "DiagnosticQuote"
        elif name in {"literal", "read_decl"}:
            law = "DiagnosticValue"
        elif lemma == "available":
            law = "DiagnosticAvailable"
        elif name in {"intro", "sign", "available", "suffixes"}:
            law = "DiagnosticNote"
        elif name in {"location_args", "displayed"}:
            law = "DiagnosticLocation"
        elif name in {"begin", "countdown", "read_site", "unused", "read_token", "same_place"}:
            law = "DiagnosticSites"
        else:
            law = "DiagnosticMessage"
        goal = law + "_3a_" + lemma.replace("_", "__")
        alt = f"Target_3a_variant{at}"
        changed = proof[alt].replace(alt, piece)
        reject(goal, piece, changed, at, alt)
        # Recheck the same instruction mutations in the state carrying
        # the rendered text, its revision, and the previous call token.
        if name == "countdown":
            for other in ("DiagnosticBoundary_3a_limit", "DiagnosticRepeat_3a_counted"):
                baseline(other)
                reject(other, piece, changed, at, alt)
        if name in after_note and law != "DiagnosticRepeat":
            other = "DiagnosticRepeat_3a_" + after_note[name]
            baseline(other)
            reject(other, piece, changed, at, alt)


def check(folder):
    raw = (folder / "Module.wasm").read_bytes()
    module = layout(raw)
    (index, callee, outer, formatter, origin, location, failures,
     (caller_index, cap, text), (parse_index, parse), ns_index, (angle_index, kind), expect_index,
     (validation_index, thread_source), (branch_index, branch_source),
     exit_index, infer_index, separator_index, write_index,
     reference_index, slot_index, store_index, rely_index, yield_index, signature_index, print_index,
     values_index, count_index) = roots(folder, module)
    common, callers, captures = failures
    rules = contracts.read_contracts(ROOT / "examples/driver/location/conditions.json", location.evidence)
    code, entry = target(raw, module, index, callee, formatter, outer, callers,
                         caller_index, parse_index, ns_index, angle_index, expect_index, validation_index,
                         branch_index, exit_index, infer_index, separator_index, write_index,
                         reference_index, slot_index, store_index, rely_index, yield_index, signature_index,
                         print_index, values_index, count_index)
    diagnostic_memory.check(module.checked, [expect_index, parse_index, outer, index, callee])
    subprocess.run(["node", ROOT / "tests/diagnose_at.mjs", folder / "Module.wasm", str(index), str(outer),
                    *map(str, callers), str(caller_index), str(parse_index), str(ns_index), str(angle_index),
                    str(expect_index), str(validation_index), str(branch_index), str(exit_index), str(infer_index),
                    str(entry["pending"]["indexer"]["function_index"]), str(separator_index), str(write_index),
                    str(reference_index), str(slot_index), str(store_index), str(rely_index), str(yield_index),
                    str(signature_index), str(print_index), str(values_index)],
                   check=True, timeout=120)
    with tempfile.TemporaryDirectory() as path:
        work = Path(path)
        prepare(work, code, formatter, entry["static_views"], caller_target(code, origin, index), location, rules,
                common, cap, text, parse, kind, thread_source, branch_source)
        prove(work)
        book = audit(work, raw, entry, location, rules, captures, cap, text, parse, kind, thread_source, branch_source)
        failure.reject_bytes(book, raw, entry)
        reject_location(book, raw, entry, formatter)
        reject_changes(work, book, raw, entry, index, callee)
    print("parse_angle_end checked on split, fast acceptance, EOF, last-token and invalid-run refresh,",
          "bad current row, bad successor, short reload and reporting paths")
    print("parse_expect checked on a match with a valid in-bounds successor")
    print("parse_expect checked on successor and current-row traps, EOF and last-token refresh")
    print("parse_expect checked on scans of invalid tokens and short refresh slices")
    print("parse_expect checked on mismatch through suppression, bad read and diagnostic handoff")
    print("parse_expect nonpositive reporting checked through the recorder and all caller epilogues")
    print("parse_expect tentative, fatal EOF and missing-row mismatches checked on the complete caller and parse_error")
    print("validation_thread_call_target checked on returns, traps and the thread report through recording")
    print("cg_break checked on a missing node and through both backedges to the serial diagnostic handoff")
    print("lex_separator checked through the report with a preceding hex digit and exhausted peek")
    print("check_require_referenceable checked on an indexed place with a cached resizable type")
    print("check_slot_value checked through its explicit-copy report for an indexed value")
    print("cg_address checked through its serial report for a missing assignment location")
    print("cg_coro_yield checked on invalid nodes and the serial negative instance report")
    print("cg_set_values checked through cg_result_count and the serial report for a missing scalar result")
    print("coro_validate_header_type checked on negative, invalid and void type indices")
    print("check_nonnegative_rely checked through the first variable copy, inactive watch and report")
    print("check_named_writable checked through missing indices, disabled watchers and the first diagnostic")
    print("type_reindex checked through signed early returns and the resumed pending caller")
    print("check_complete_pending checked through the table update and type_reindex arguments")
    print("check_complete_pending checked on missing destination and through the assignment operands")
    print("check_complete_pending checked through the first report, element trap and later entry")
    print("cg_branch checked from empty and exhausted label stacks through the serial diagnostic handoff")
    print("parse_expect and parse_angle_end (reporting), parse_ns_error, parse_error, cg_body_fail,",
          "cg_fail, cc_fail, diagnose and diagnose_at")
    print("checked through recording at nonpositive depth,")
    print("with skipped sites or one note, including mixed skips and repeated call tokens")
    print("checked independently from the eighth location call through recording")
    print("diagnose and diagnose_at checked through eight consecutive emissions")
    print("all handoffs checked with interleaved skips and emissions, including later named declarations")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
