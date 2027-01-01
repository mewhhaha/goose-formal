"""Recheck the exported proof bytes with BendTT and audit their statements."""

from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from . import reference, slots
from .capture import (REPORTERS, SCALAR_CELLS, SCALAR_ROWS, TYPES, array_pair, by_value, called_queries, element_bytes, holds_variables, leaves,
                      limited_queries, loop_budgets, nested_entry, nested_field, nested_queries, new_columns, only_reads, places, read_through,
                      projected_records, query_bound, query_loops,
                      read_only, record_positions, search_parameter, self_calls, slice_and_vector, slice_tables, slices_unchanged, vector_caller, vector_probe,
                      stored_references, text_turns, value_positions, walk_parameter, walk_parameters)
from .contracts import read_contracts, render, return_value
from .known import ANSWERS, ANSWERS_FROM, taken_as
from .layout import Reader, aggregate_loops, audit_layout, describe, layout, skip_body, updating_scan
from .loops import guarded_call, loop_writer, stores_words, write_limits
from .obligations import conditional_run


VERDICT = "ALL PROOFS CHECK"
# Aborted or killed, as a signal or as a shell reports it.
CRASHED = (-6, -9, 134, 137)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def kernel_path():
    # Match the cache key in Bend 2.0.41's bend2/safe.ts. The first
    # --verdict invocation builds this kernel on a standard installation.
    if os.environ.get("BENDTT"):
        path = shutil.which(os.environ["BENDTT"])
        if not path:
            raise ValueError("BENDTT must name a runnable BendTT kernel")
        return Path(path).resolve()
    home = Path.home() / ".bend"
    directory = Path(os.environ.get("BEND_DIR", home / "bend2"))
    source = directory / "bendtt.lean"
    if source.is_file():
        key = digest(b"4.34.0\0" + source.read_bytes())[:16]
        kernel = home / "bendtt" / key / "bendtt"
        if kernel.is_file():
            return kernel
    raise ValueError("set BENDTT to your compiled BendTT kernel, or run bend --verdict first")


class KernelCrash(ValueError):
    """The kernel process did not return a verdict."""


def kernel_check(folder, kernel=None, *, pass_fds=()):
    kernel = kernel or kernel_path()
    env = dict(os.environ, LEAN_STACK_SIZE_KB="4194304")
    result = subprocess.run([kernel, folder / "Proof.bendtt"], env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, pass_fds=pass_fds)
    if result.returncode in CRASHED:
        raise KernelCrash(f"BendTT crashed (exit {result.returncode})\n{result.stdout.strip()}".rstrip())
    if result.returncode or result.stdout.strip() != VERDICT:
        raise ValueError(f"BendTT rejected the saved proof\n{result.stdout.strip()}")
    return {"sha256": digest(kernel.read_bytes())}


@lru_cache(maxsize=1)
def book_lines(kernel):
    return frozenset(kernel.splitlines())


def nat(v, maximum=255):
    if type(v) is not int or not 0 <= v <= maximum:
        raise ValueError("outside supported kernel byte or index range")
    # Bend emits naturals above 4096 as an application, including an
    # explicit duplicable radix. Compare that exact term at every binding.
    if v > 4096:
        high, low = divmod(v, 4096)
        return f"(Nat.add (Nat.mul {nat(high, maximum)} +{nat(4096, 4096)}) {nat(low, 4096)})"
    return "(.Succ, (" * v + "(.Zero, ())" + ", ()))" * v


def contract_nat(value):
    return nat(value, 8191)


def vector(items):
    values = list(items)
    return ("".join("(.Con, (" + v + ", (" for v in values)
            + "(.Nil, ())" + ", ())))" * len(values))


def audit_quotes(kernel):
    """Check that each raw quote is whole instructions of one block.

    Its bytes have no meaning in the proof. A quote that contained the end
    of its own block could hide the live code behind it. No declaration
    outside the interpreter may mention the constructor in any other form.
    """
    quotes = 0
    for chunk in kernel.split("\n\n"):
        if "Wasm_3a_Unentered" not in chunk or chunk.lstrip().startswith(("Wasm_3a_", "Encode_3a_")):
            continue
        for at in (m.start() for m in re.finditer("Wasm_3a_Unentered", chunk)):
            opening = "(.Wasm_3a_Unentered, ("
            start = at - 2
            if start < 0 or not chunk.startswith(opening, start):
                raise ValueError("unsupported use of a raw instruction quote")
            pos = start + len(opening)
            data = bytearray()
            while chunk.startswith("(.Con, (", pos):
                pos += len("(.Con, (")
                size = re.compile(r"(?:\(\.Succ, \()*").match(chunk, pos).end() - pos
                data.append(min(size // len("(.Succ, ("), 255))
                pos += len(nat(data[-1])) + len(", (")
            if not data or not chunk.startswith(vector(map(nat, data)) + ", ()))", start + len(opening)):
                raise ValueError("a raw instruction quote is not a list of bytes")
            reader = Reader(bytes(data) + b"\x0b")
            if len(skip_body(reader)) != len(data) or reader.i != len(data):
                raise ValueError("a raw instruction quote leaves its block")
            quotes += 1
    return quotes


ZERO, SUCC, SUCC_END = "(.Zero, ())", "(.Succ, (", ", ()))"
NUMERAL = re.compile(f"((?:{re.escape(SUCC)})*){re.escape(ZERO)}((?:{re.escape(SUCC_END)})*)")
CODE = re.compile(r"(?:∀x[0-9]+ : Wasm_3a_Code -> )?Wasm_3a_Code =\n  (?:λ(x[0-9]+) => )?(.+)(?=\n|$)")
WORD = re.compile(r"[^(), ]+")
BYTE = r"\(#(\d+), "
PAIR = r"\(\(\.Wasm_3a_Groups, \(#(\d+), \(#(\d+), \(\)\)\)\), "
BOOL = r"\(\(\.(?:True|False), \(\)\), "
LIST = r"\(((?:\(\.Con, \(#\d+, \()*)\(\.Nil, \(\)\)(?:, \(\)\)\)\))*, "


def unsigned_pair(low, high):
    return low < 128 and high < 128


def signed_pair(low, high):
    # target() writes one byte when the high group is zero. Bit six of
    # the last byte is the sign.
    return low < 128 and high < 64 and (high > 0 or low < 64)


def padded_pair(low, high):
    # positive() adds a zero byte when the high group has its sign bit set.
    return low < 128 and high < 128 and (high > 0 or low < 64)


def one_byte(n):
    return n < 128


def payloads(groups):
    return all(n < 128 for n in groups)


def list_locals(header, *others):
    """The rules follow each of these locals separately, so no two may be the same one."""
    return max(header, *others) < 128 and len({header, *others}) == 1 + len(others)


def list_setup(copy, header, block, low, size, none, count, *rest):
    # The copy of the header's address is not read any more when the size is set.
    line = rest[:-6]
    return (list_locals(header, block, low, size, none) and copy < 128 and copy not in (block, low, none)
            and count < 2 and 0 < len(line) < 5 and payloads(rest))


def text_append(source, view, header, length, word, size, block, low, after, *rest):
    # The source local survives until memory.copy. Other locals are
    # temporaries whose values must not alias the header or one another.
    return (source in (0x20, 0x22) and list_locals(view, header, length, word, size, block, low, after)
            and 0 < len(rest[:-6]) < 5 and payloads(rest))


# Encode.bend writes these operands as given. Outside these ranges a byte
# can set the LEB continuation bit and absorb the next opcode, or carry a
# sign that the interpreter does not see. The encoding theorem then holds
# for a program that a Wasm engine reads differently.
OPERANDS = {
    **dict.fromkeys(("Get", "Set", "Tee", "Ones64", "Br", "BrIf", "Load32", "Unread", "Store32", "Const64"), (BYTE, one_byte)),
    **dict.fromkeys(("DeadCall", "WriteBytes", "Abort"), (PAIR, unsigned_pair)),
    "Call": (PAIR + r"\(#\d+, ", unsigned_pair),
    **dict.fromkeys(("LoadField", "StoreField"), (BOOL + PAIR, unsigned_pair)),
    **dict.fromkeys(("Large32", "FrameAdd"), (PAIR, padded_pair)),
    "Extended64": (PAIR, signed_pair),
    "Small32": (BYTE, lambda n: n < 256),
    "Static32": (BYTE * 3, lambda a, b, c: a < 128 and b < 128 and c < 64 and (b > 0 or c > 0 or a < 64)),
    "Variable32": (BYTE * 3, lambda a, b, c: a < 128 and b < 128 and c < 64 and (b > 0 or c > 0 or a < 64)),
    "EmptyView": (BYTE * 3, lambda *xs: payloads(xs)),
    "StaticView": (BYTE * 4, lambda a, b, c, width: max(a, b, c) < 128 and width < 4096),
    "Power64": (BYTE, lambda bits: bits < 63),
    "Boundary64": (BOOL + BYTE, lambda bits: bits < 64),
    # The fifth i32 group holds four bits, the tenth i64 group one.
    "Literal32": (LIST, lambda *xs: payloads(xs) and (len(xs) < 5 or len(xs) == 5 and xs[4] < 16)),
    "Magnitude64": (LIST, lambda *xs: payloads(xs) and (len(xs) < 10 or len(xs) == 10 and xs[9] == 1)),
    # Raw bytes behind a branch that is never taken. audit_quotes checks that
    # they are whole instructions of their block.
    "Unentered": (LIST, lambda *xs: len(xs) > 0 and all(n < 256 for n in xs)),
    # The setup of a local array is one instruction for the interpreter.
    "OpenList": (BYTE * 7 + LIST + PAIR * 3, list_setup),
    "AppendText": (BYTE * 9 + LIST + PAIR * 3, text_append),
    "ListReady": (BYTE * 3, list_locals),
    "Negative32": (LIST + BYTE, lambda *xs: payloads(xs) and len(xs) < 5 and xs[-1] < 64),
}
OPERANDS = {tag: (re.compile(", " + shape), check) for tag, (shape, check) in OPERANDS.items()}
CONTROL = {"Step", "Block", "Loop", "If32", "If64", "IfVoid", "IfElse"}
CALLEE = re.compile(r"\(Target_3a_(callee|return)(\d+), \(")


def numeral(match):
    # The enclosing constructor closes with the same text as a successor.
    depth = len(match[1]) // len(SUCC)
    if len(match[2]) < depth * len(SUCC_END):
        raise ValueError("unrecognized Wasm operand in BendTT")
    return f"#{depth}" + match[2][depth * len(SUCC_END):]


def audit_known(capture):
    """The callees with their own proof, in the order of the inputs that hold their answers."""
    functions, listed = capture["functions"], capture.get("known", [])
    called = [fn for fn in functions if "known" in fn]
    if "known" in functions[0] or listed != sorted(listed) or bool(listed) != ("known" in capture):
        raise ValueError("invalid list of called functions")
    if [[root, slot] for root, _, slot in listed] != sorted([fn["root"], fn["known"].get("answers")] for fn in called):
        raise ValueError("called functions differ from their list")
    flags = {flag["symbol"] for flag in capture.get("globals", [])}
    for k, fn in enumerate(called):
        known, records = fn["known"], projected_records(fn)
        slot = capture["symbols"].get(str(-1 - fn["root"]))
        observed = {r["id"]: [f["ordinal"] for f in r["observed"]] for r in records}
        if (known["answers"] != ANSWERS_FROM + k
                or slot != {"slot": known["answers"], "type": "answers", "owner": fn["root"], "name": None, "node": fn["root"]}
                or [r for r, _ in known["keys"]] != [r["id"] for r in records]
                or any(keys != sorted(set(keys)) or not set(keys) <= set(observed[r]) for r, keys in known["keys"])
                or not set(known["flags"]) <= flags or known["flags"] != sorted(set(known["flags"]))
                or ("written" in known) != ("changes" in known) or known.get("changes") == []
                or "written" in known and (known["written"] not in observed or known["changes"] != sorted(set(known["changes"]))
                                           or not set(known["changes"]) <= set(dict(known["keys"])[known["written"]]))
                or known["shape"] != answer_shape(fn, capture)):
            raise ValueError("invalid call of a function with its own proof")
    if any(type(general) is not bool for _, general, _ in listed):
        raise ValueError("invalid reading of a called function")
    return listed


def answer_shape(fn, capture):
    """The form of an answer: the result, then each field that may change."""
    known, results = fn["known"], fn["results"]
    if "writer" in fn:
        # The answer of a writer is its whole buffer.
        if (results or fn["params"][:1] != [fn["writer"]["id"]] or set(fn["writer"]) != {"name", "id", "element"}
                or any(t not in (1, 4, 5, 6, 7, 8, 9) for t in fn["params"][1:]) or known["keys"] or "written" in known):
            raise ValueError("a called writer changes more than its buffer")
        return "S.Octets{}"
    if len(results) > 1 or any(t not in (1, 4, 5, 6, 7, 8, 9) for t in results):
        raise ValueError("a called function returns no single number")
    number = {0: "", 1: "S.Truth{}"}.get(results[0], "S.Numeral{}") if results else ""
    if "written" not in known:
        return number
    record, = (r for r in projected_records(fn) if r["id"] == known["written"])
    fields, shape = {f["ordinal"]: f for f in record["observed"]}, "S.Nothing{}"
    code = fn["emission"].get("code")
    for k in reversed(known["changes"]):
        kind = ("S.Octets{}" if k == code else "S.Listing{}") if "table" in fields[k] else (
            "S.Truth{}" if fields[k]["type"] == 1 else "S.Numeral{}")
        shape = f"S.Part{{{k}n, {kind}, {shape}}}"
    return f"S.Joint{{{number}, {shape}}}" if number else shape


def audit_known_source(capture, source):
    """Compare the captured calls of such functions with what the evidence says about them."""
    slots = {flag["symbol"]: flag["slot"] for flag in capture.get("globals", [])}
    called = [fn for fn in capture["functions"] if "known" in fn]
    if source.count("G.Known{") != len(called):
        raise ValueError("unexpected call of a function with its own proof")
    for fn in called:
        known, keys, places = fn["known"], dict(fn["known"]["keys"]), "G.Complete{}"
        for flag in reversed(known["flags"]):
            places = f"G.Whole{{{slots[flag]}n, {places}}}"
        for slot, ty in reversed(list(zip(fn["slots"], fn["params"], strict=True))):
            listed = ", ".join(f"{k}n" for k in keys.get(ty, ()))
            places = f"G.Borrowed{{{slot}n, [{listed}], {places}}}" if ty in keys else f"G.Whole{{{slot}n, {places}}}"
        if "writer" in fn:
            # The buffer is the first parameter.
            places = "G.Filled{" + places.removeprefix("G.Whole{")
        body = re.search(rf"^def body{fn['index']}\(\) -> G\.Expr:\n  (.+)$", source, re.M)
        updates = re.findall(r"G\.Update\{(\d+)n, (\d+)n, G\.Member\{\d+n, (\d+)n\}\}", body[1]) if body else []
        record = fn["slots"][fn["params"].index(known["written"])] if "written" in known else None
        if (not body or f"G.Known{{{places}, {known['shape']}, {known['answers']}n}}" not in body[1]
                or body[1].count("G.Update{") != len(updates) or any(int(s) != record or k != n for s, k, n in updates)
                or [int(k) for _, k, _ in updates] != known.get("changes", [])):
            raise ValueError("a call of a function with its own proof differs from the captured declaration")


def audit_known_code(kernel, capture, entry):
    """Rebuild the term that stands for the body of such a function in the compiled code."""
    matches = [fn for fn in capture["functions"][1:] if describe(fn) == {k: entry[k] for k in ("name", "parameters", "results")}]
    needs = entry["known"]
    if (len(matches) != 1 or "known" not in matches[0]
            or set(needs) - {"views", "restocked", "work_list"} != {"offsets", "keys", "rows", "room", "stack", "channels"}
            or needs.get("restocked", True) is not True or needs.get("work_list", True) is not True
            or not len(needs["offsets"]) == len(needs["keys"]) == len(needs["rows"])):
        raise ValueError("invalid binding of a function with its own proof")
    fn, = matches
    known, keys = fn["known"], dict(fn["known"]["keys"])
    offsets = {r["id"]: {f["ordinal"]: f["offset"] for f in r["observed"]} for r in projected_records(fn)}
    written = known.get("written")
    if (needs["keys"] != keys.get(written, []) or needs["offsets"] != [offsets[written][k] for k in needs["keys"]]
            or needs["rows"] != [dict(fn.get("emission", {}).get("rows", [])).get(k, 0) for k in needs["keys"]]
            or written is None and "writer" not in fn and needs["room"]):
        raise ValueError("a called function lends other fields than its proof uses")

    def listed(values):
        return vector(contract_nat(v) for v in values)

    addresses = {flag["symbol"]: flag["address"] for flag in capture.get("globals", [])}
    places = constructor("Wasm_3a_Complete")
    for flag in reversed(known["flags"]):
        a = addresses[flag]
        places = constructor("Wasm_3a_Flagged", nat(a & 127), nat(a >> 7 & 127), nat(a >> 14), places)
    for i, ty in reversed(list(enumerate(fn["params"]))):
        places = (constructor("Wasm_3a_Drawn", nat(i), listed(offsets[ty][k] for k in keys[ty]), listed(keys[ty]), places)
                  if ty in keys else constructor("Wasm_3a_Given", constructor(f"Wasm_3a_{taken_as(ty)}"), nat(i), places))
    size = needs["stack"]
    stack = nat(size) if size < 256 else f"(Wasm_3a_number {constructor('Wasm_3a_Groups', nat(size % 128), nat(size // 128))})"
    shape = capture_term(known["shape"], 1 << 16)
    needed = constructor("Wasm_3a_Needed", *(listed(needs[k]) for k in ("offsets", "keys", "rows")), contract_nat(needs["room"]), stack)
    step = constructor("Wasm_3a_Step", constructor("Wasm_3a_Known", places, shape, contract_nat(known["answers"]), needed),
                       constructor("Wasm_3a_End"))
    line = f"\nTarget_3a_callee{entry['function_index']} : Wasm_3a_Code =\n  {step}\n"
    if kernel.count(line) != 1:
        raise ValueError("the stand-in for a function with its own proof differs from the captured declaration")
    return digest(step.encode())


def audit_code(kernel, label, empty_limit=None):
    """Check what the bytes of one function leave open in its code term.

    Require literal operands within the ranges that Encode.bend encodes
    faithfully. Reject anything except instruction constructors, calls to
    named functions, parts of the same body and an open continuation, so a
    proof cannot compute an operand or hide one in a helper.
    reference.audit checks the layout of the declarations read here.
    Return the instructions without operands and the callees.
    """
    root = f"Target_3a_{label}"
    pending, seen, plain, calls = [root], set(), set(), set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        start = kernel.find(f"\n{name} : ")
        found = CODE.match(kernel, start + len(name) + 4) if start >= 0 else None
        if (not found or kernel.find(f"\n{name} : ", start + 1) >= 0
                or f"\nopaque {name} : " in kernel or "#" in found[2]):
            raise ValueError(f"unrecognized Wasm code definition {name} in BendTT")
        hole, term = found.groups()
        term = NUMERAL.sub(numeral, term)
        at = 0
        while word := WORD.search(term, at):
            at, text = word.end(), word[0]
            tag = text.removeprefix(".Wasm_3a_")
            if text.startswith(root + "__"):
                pending.append(text)
            elif tag in OPERANDS and tag != text:
                shape, check = OPERANDS[tag]
                operand = shape.match(term, at)
                if not operand:
                    raise ValueError(f"unrecognized {tag} operand in BendTT")
                values = [int(n) for field in operand.groups() for n in re.findall(r"[0-9]+", field)]
                if not check(*values):
                    raise ValueError(f"{tag} operand outside its encoded range")
                # Even a zero-length memory.copy checks its source address.
                if tag == "EmptyView" and empty_limit is not None:
                    low, mid, high = values
                    if low + 128 * mid + 16384 * high > empty_limit:
                        raise ValueError("empty text source outside initial memory")
                at = operand.end()
                if tag in ("OpenList", "AppendText"):
                    plain.add(tag)
                if tag == "Call":
                    callee = CALLEE.match(term, at)
                    if not callee or int(callee[2]) != values[0] + 128 * values[1]:
                        raise ValueError("unrecognized Wasm callee in BendTT")
                    calls.add((callee[1], int(callee[2])))
                    at = callee.end()
            elif tag != text and term.startswith(", ())", at):
                plain.add(tag)
            elif not (tag != text and tag in CONTROL or hole and text == hole):
                raise ValueError(f"unrecognized Wasm code term {text[:40]} in BendTT")
    return plain, calls


def audit_profile(module, target, functions, signature):
    """Repeat the rules of wasm.decode that the interpreter depends on."""
    main = target["function_index"]
    entries = {main: target, **{entry["function_index"]: entry for entry in target["callees"]}}
    nested = target.get("nested", []) + target.get("limited", [])
    # The helper of a pair query is the one other function that enters it.
    # A caller outside the pair is the checked function, and can be the helper.
    helper = target.get("helper")
    query = target["entered"]["index"] if "entered" in target else main
    for i, (plain, calls) in functions.items():
        # A function without results returns nothing in a Wasm engine.
        if "ReturnOne" in plain and (i == main or entries[i].get("runtime") is not True
                                     or entries[i]["name"] != "$resolve_pages"):
            raise ValueError("return outside single-result helper")
        # A recursive call has an empty body in the term. The interpreter
        # expands it only inside the function that it belongs to.
        for kind, j in calls:
            if not (i == j and j in nested or j == query != main and (i == query or i == helper != main) if kind == "return" else
                    i in (main, helper) and target.get("recursive") is True if j == main == query else
                    i == query and j == helper if j == main else
                    i == main if j == query else i != j and j in entries):
                raise ValueError("unbound recursive Wasm call")
            if j == helper and i != query:
                raise ValueError("helper of a pair query called by another function")
    for i in nested:
        reached, pending = set(), [i]
        while pending:
            j = pending.pop()
            if j not in reached:
                reached.add(j)
                pending.extend(k for _, k in functions[j][1])
        # Wasm.layered links the queries inside a query as well.
        if "layered" not in target and reached.intersection(nested) != {i}:
            raise ValueError("nested query calls another recursive query")
    text = signature.get("local_text")
    if (target.get("local_text") is not text
            or text and ("OpenList" not in functions[main][0] or target.get("scratch_bytes") != 48)
            or any("AppendText" in tags and (i != main or not text) for i, (tags, _) in functions.items())):
        raise ValueError("invalid local text frame or append")
    snapshot = signature.get("emission") and any("OpenList" in tags for tags, _ in functions.values())
    if target.get("table_snapshot") is not (True if snapshot else None):
        raise ValueError("wrong channel reservation for a table copy")
    if any(plain & {"ReadAliases", "RestoreAliases"} for plain, _ in functions.values()):
        # The interpreter reads zero from global 11.
        layout(module).check_globals(12, (11,))
        if not signature.get("writer") and target.get("empty_channels") is not True:
            raise ValueError("missing runtime forwarding assumption")


def audit_encoding(kernel, module, target, callee=None, functions=None, empty_limit=None):
    # Reconstruct the expected kernel statement from the actual byte span.
    # This never consults the decoded instructions or the Bend source.
    start, end = target["instruction_offset"], target["end_offset"]
    if not 0 <= start < end <= len(module):
        raise ValueError("invalid Wasm instruction span")
    data = module[start:end]
    suffix = str(callee) if callee is not None else ""
    label = "callee" + suffix if suffix else "code"
    statement = f"Target_3a_encoding{suffix} : {{(Encode_3a_bytes Target_3a_{label}) == "
    if statement + vector(map(nat, data)) + " : (List -.Q2 -Nat)} =" not in book_lines(kernel):
        raise ValueError("Wasm instructions differ from the BendTT encoding theorem")
    code = audit_code(kernel, label, empty_limit)
    if functions is not None:
        functions[target["function_index"]] = code
    return digest(data)


def audit_called_walks(functions, target):
    """Compare the roles of a caller's callees with the captured declarations."""
    recursions, walks = called_queries(functions)
    if bool(recursions) != ("leaves" in target):
        raise ValueError("called queries differ from captured declarations")
    if not recursions:
        return
    entries = {item["function_index"]: item for item in target["callees"]}
    roles = {i: k for k in ("leaves", "cursors", "wrappers") for i in target[k]}
    kinds = {fn["function"]: "receiver_walk" in fn for fn in walks}
    if len(kinds) != len(walks):
        raise ValueError("two called queries share a name")
    # A walk that the compiler left as a call must have a role, and only
    # a receiver walk keeps its loop for the outer budget.
    called = {i: item["name"] for i, item in entries.items() if not item.get("runtime") and item["name"] in kinds}
    if (roles.keys() != called.keys()
            or any((roles[i] == "cursors") != kinds[name] for i, name in called.items())
            or any(entries[i][k] != v for i, name in called.items()
                   for k, v in describe(next(f for f in walks if f["function"] == name)).items())):
        raise ValueError("called queries differ from captured declarations")


def audit_called_queries(kernel, lines, target, callees):
    """Bind the walks beside the recursions of a caller, and which of them run a loop."""
    kinds = [target[k] for k in ("leaves", "cursors", "wrappers")]
    if (any(k in target for k in ("recursive", "cursor", "scan", "descent")) or target["results"] != ["bool"]
            or target["parameters"][1:] != ["i64"] * (len(target["parameters"]) - 1)
            or any(type(k) is not list or any(type(i) is not int or not 0 <= i < 16384 for i in k) for k in kinds)):
        raise ValueError("invalid called query binding")
    ids = [i for k in kinds for i in k]
    if len(set(ids + target["nested"])) != len(ids) + len(target["nested"]):
        raise ValueError("a called query has two roles")
    for i in ids:
        callee = callees.get(i)
        if (not callee or callee.get("runtime") or callee.get("result_abi") or callee["results"] != ["bool"]
                or callee["parameters"] != target["parameters"][:2] or len(callee["parameters"]) != 2):
            raise ValueError("invalid called query signature")
    # looping ignores callees. Only the walks named here have a loop of
    # their own, so each budget stands for the right traversal.
    loops = [(f"field__loop{i}", f"callee{i}", "True") for k in kinds[:2] for i in k]
    straight = [("straight", "code", "False")]
    straight += [(f"straight{i}", f"callee{i}", "False") for i in (*target["nested"], *target["wrappers"])]
    for law, label, answer in loops + straight:
        if f"Target_3a_{law} : {{(Wasm_3a_looping Target_3a_{label}) == (.{answer}, ()) : Bool}} =" not in lines:
            raise ValueError("a called query has an unexpected loop or lacks its own")
    leaves = [constructor("Wasm_3a_Groups", nat(i & 127), nat(i >> 7)) for i in target["leaves"]]
    if f"\nTarget_3a_leaves : (List -.Q2 -Wasm_3a_Immediate) =\n  {vector(leaves)}\n" not in kernel:
        raise ValueError("leaf query indices differ from the execution binding")


def audit_queries(kernel, target, callees, writer=False):
    """Bind each recursive leaf and both budgets independently of the quote generator.

    Only a query that selects a writer of another record may have a frame,
    and it passes the first record without the second.
    """
    nested = target.get("nested", [])
    descent = target.get("descent", False)
    if descent and (descent is not True or target.get("recursive") is not True or "cursor" in target or "scan" in target
                    or target["results"] != ["bool"] or len(target["parameters"]) != 2):
        raise ValueError("invalid recursive receiver query binding")
    caller = "leaves" in target
    if caller != ("cursors" in target) or caller != ("wrappers" in target) or caller and not nested:
        raise ValueError("invalid called query binding")
    layered = target.get("layered")
    updating = "entry_scan" in target
    if updating:
        # The second scan belongs to an ordinary Boolean callee. It
        # cannot double as the caller or either half of the frame pair.
        inner = callees.get(target.get("scan")) if type(target.get("scan")) is int else None
        if (not {"helper", "entered", "layered"} <= target.keys() or type(target["entered"]) is not dict
                or target["entry_scan"] != target["function_index"] or target["entry_scan"] == target["helper"]
                or not inner or inner.get("runtime") or inner.get("result_abi")
                or inner["results"] != ["bool"] or inner["parameters"] != target["parameters"]):
            raise ValueError("invalid updating scan binding")
    if layered is not None and (type(layered) is not list or not nested or len(layered) != len(nested)
                                or any(type(n) is not int or not 1 <= n <= 3 for n in layered)
                                or (target.get("recursive") is True) == ("entered" in target)
                                or target["results"] != (["i64"] if "helper" in target and not updating else ["bool"])
                                or len(target["parameters"]) != 2 or target.keys() & {"descent", "cursor"}):
        raise ValueError("invalid tail query binding")
    if "helper" in target:
        # W.pair_query puts the original body of the helper behind each of
        # its calls. The index and the body must belong to one function.
        helper = target["helper"]
        entry = callees.get(helper) if type(helper) is int else None
        if "entered" in target and helper == target["function_index"]:
            entry = target
        if (layered is None or not entry or not 0 <= helper < 16384 or helper in nested or entry.get("runtime")
                or entry.get("result_abi") or entry["parameters"] != target["parameters"] or entry["results"] != ["i64"]
                or target["calls"].count([helper, 2]) != 1):
            raise ValueError("invalid helper of a pair query")
        index = constructor("Wasm_3a_Groups", nat(helper & 127), nat(helper >> 7))
        if f"\nTarget_3a_helper : Wasm_3a_Immediate =\n  {index}\n" not in kernel:
            raise ValueError("helper index differs from the execution binding")
    entered = target.get("entered")
    if entered is not None:
        # W.enter_pair and W.enter_scan link a query below its caller.
        # Bind the two bodies like any other pair of functions. Each call
        # back in the query is an empty leaf.
        query = entered.get("index")
        callee = callees.get(query) if type(query) is int else None
        if ("helper" not in target or entered.keys() != {"index", "calls"} or type(entered["calls"]) is not int
                or entered["calls"] < 1 or not callee or query in nested or query == target["helper"] or not 0 <= query < 16384
                or callee.get("runtime") or callee.get("result_abi") or callee["results"] != ["i64"]
                or callee["parameters"] != target["parameters"][:2] or callee["parameters"][1:] != ["i64"]):
            raise ValueError("invalid entry to a pair query")
        index = constructor("Wasm_3a_Groups", nat(query & 127), nat(query >> 7))
        main = target["function_index"]
        leaves = [f"return{query}", *([f"callee{main}"] if target["helper"] == main else [])]
        if (f"\nTarget_3a_target{query} : Wasm_3a_Immediate =\n  {index}\n" not in kernel
                or any(f"\nTarget_3a_{leaf} : Wasm_3a_Code =\n  (.Wasm_3a_End, ())\n" not in kernel for leaf in leaves)
                or not {f"Target_3a_field__loop{query} : {{(Wasm_3a_looping Target_3a_callee{query}) == (.True, ()) : Bool}} =",
                        f"Target_3a_direct{query} : {{(Encode_3a_direct__child Target_3a_callee{query} +Target_3a_target{query})"
                        " == (.True, ()) : Bool} ="} <= book_lines(kernel)):
            raise ValueError("pair query differs from the execution binding")
    if not nested:
        if "nested" in target:
            raise ValueError("empty nested query binding")
        if "cursor" in target:
            raise ValueError("receiver walk without a nested query")
        # Another query would need a loop budget of its own.
        if descent and not all(callee.get("runtime") for callee in callees.values()):
            raise ValueError("unbound query in a recursive receiver query")
        return {}
    if (target.get("index_encoding") != "uleb2"
            or "scratch_bytes" in target and not writer or target.get("result_abi")
            or writer and (caller or descent or layered is not None or "cursor" in target or target.get("recursive")
                           or len(target["parameters"]) < 3)
            or type(nested) is not list or any(type(i) is not int or not 0 <= i < 16384 for i in nested)
            or len(set(nested)) != len(nested)):
        raise ValueError("invalid nested query binding")
    indices = []
    counts = {}
    lines = book_lines(kernel)
    cursor = target.get("cursor", False)
    if cursor and (cursor is not True or "recursive" in target or "scan" in target or target["results"] != ["bool"]):
        raise ValueError("invalid receiver walk binding")
    looping = cursor or descent or layered is not None
    leaves = target.get("nested_calls")
    if leaves is not None and (type(leaves) is not int or leaves < 2 or len(nested) != 1 or target.get("recursive")
                               or looping or caller):
        raise ValueError("invalid entry to a nested search")
    if caller:
        audit_called_queries(kernel, lines, target, callees)
    for k, i in enumerate(nested):
        callee = callees.get(i)
        if leaves is not None:
            # The linkage theorem lists every leaf. A wrong count changes
            # the label of a call there.
            ty = callee["parameters"] if callee else []
            if (len(ty) < 3 or ty != [target["parameters"][0], *["i64"] * (len(ty) - 1)]
                    or callee.get("runtime") or callee.get("result_abi") or callee["results"] != ["bool"]):
                raise ValueError("invalid nested recursive signature")
            counts[i] = leaves
        elif (not callee or callee.get("runtime") or callee.get("result_abi")
                or callee["parameters"][:2] != (target["parameters"][:2] if caller or target.get("recursive")
                                                or entered is not None
                                                else [target["parameters"][0], "i64"] if writer
                                                else target["parameters"])
                or callee["parameters"][2:] not in ([], ["bool"]) or len(callee["parameters"]) == 3 and layered is None
                or callee["parameters"][1] != "i64" or callee["results"] not in (["bool"], ["i64"])
                or (looping and layered is None or caller) and callee["results"] != ["bool"]):
            raise ValueError("invalid nested recursive signature")
        else:
            counts[i] = layered[k] if layered is not None else 0 if looping else 1 if caller else 2 if callee["results"] == ["bool"] else 1
        index = constructor("Wasm_3a_Groups", nat(i & 127), nat(i >> 7))
        indices.append(index)
        if looping:
            # looping ignores callees. The query needs a loop of its own.
            if (f"Target_3a_field__loop{i} : {{(Wasm_3a_looping Target_3a_callee{i}) == (.True, ()) : Bool}} ="
                    not in lines):
                raise ValueError("missing nested field loop")
            # W.layered replaces each of these leaves or traps on it.
            if layered is not None and f"\nTarget_3a_return{i} : Wasm_3a_Code =\n  (.Wasm_3a_End, ())\n" not in kernel:
                raise ValueError("nested back-reference differs from the original function")
            continue
        if (f"\nTarget_3a_target{i} : Wasm_3a_Immediate =\n  {index}\n" not in kernel or
                f"\nTarget_3a_return{i} : Wasm_3a_Code =\n  (.Wasm_3a_End, ())\n" not in kernel):
            raise ValueError("nested back-reference differs from the original function")
        if leaves is not None:
            site = f"(Encode_3a_site__as Target_3a_callee{i} +Target_3a_target{i} +{nat(len(ty))} "
            if any(f"Target_3a_{name}{i} : {{{site}{flags}) == (.True, ()) : Bool}} =" not in lines
                   for name, flags in (("backedge", "+(.False, ()) +(.True, ())"),
                                       ("direct", "+(.True, ()) +(.False, ())"))):
                raise ValueError("missing nested self call in or after the loop")
            continue
        if not caller and (f"Target_3a_backedge{i} : {{(Encode_3a_self__call Target_3a_callee{i} +Target_3a_target{i} "
                "+(.False, ())) == (.True, ()) : Bool} =") not in lines:
            raise ValueError("missing nested field-loop self call")
        if (caller or counts[i] == 2) and (f"Target_3a_direct{i} : {{(Encode_3a_direct__child Target_3a_callee{i} "
                              f"+Target_3a_target{i}) == (.True, ()) : Bool}} =") not in lines:
            raise ValueError("missing nested direct self call")
    if (cursor or layered is not None and entered is None) and ("Target_3a_cursor__loop : {(Wasm_3a_looping Target_3a_code) == (.True, ()) : Bool} ="
                   not in lines):
        raise ValueError("missing receiver walk loop")
    if (f"\nTarget_3a_queries : (List -.Q2 -Wasm_3a_Immediate) =\n  {vector(indices)}\n" not in kernel):
        raise ValueError("nested query indices differ from the execution binding")
    if layered is not None:
        # Each query enters itself as often as its source text says. Its
        # own calls follow every entry, so both numbers bind the labels.
        for i, count in counts.items():
            total = target["calls"].count([i, len(callees[i]["parameters"])])
            if not total or total % (count + 1):
                raise ValueError("invalid nested query in a tail query")
    elif target.get("recursive") and not descent:
        # The aggregate makes one call to each nested query. In preorder
        # this contributes the entry followed by that query's own leaves.
        # A field search without an array edge can repeat a whole query.
        search = target["calls"].count([target["function_index"], 2]) == 1
        if (target["results"] not in (["i64"], ["bool"]) or sorted(counts.values()) != [1, 2]
                or search and target["results"] != ["bool"]
                or any(calls % (count + 1) or not calls or not search and calls != count + 1
                       for i, count in counts.items() for calls in [target["calls"].count([i, 2])])):
            raise ValueError("invalid recursive aggregate query binding")
    return counts


def audited_bounds(functions):
    """The arity and the number of calls of a recursive root, if any, and of each recursive callee."""
    root = functions[0]
    bounds = [(len(f["params"]), *query_bound(root, f)) for f in [root] * ("deep" in root) + limited_queries(functions)]
    return (bounds[0], bounds[1:]) if "deep" in root else (None, bounds)


def audit_limited(kernel, target, callees, queries, deep=None):
    """Bind the recursive leaf of each depth-limited callee and count its calls."""
    limited = target.get("limited", [])
    if (type(limited) is not list or any(type(i) is not int or not 0 <= i < 16384 for i in limited)
            or len(set(limited)) != len(limited) or len(limited) != len(queries)
            or ("limited" in target) != bool(limited)):
        raise ValueError("invalid recursive query binding")
    if limited and (target.get("index_encoding") != "uleb2" or "scratch_bytes" in target or target.get("result_abi")
                    or "recursive" in target and not deep
                    or any(k in target for k in ("nested", "scan", "cursor", "descent"))):
        raise ValueError("invalid caller of recursive queries")
    counts = {}
    lines = book_lines(kernel)
    for i, query in zip(limited, queries):
        callee = callees.get(i)
        arity = len(query["params"])
        if (not callee or callee.get("runtime") or callee.get("result_abi") or not 2 <= arity <= (6 if "marks" in query["deep"] else 5) or "last" in query["deep"] and arity != 3
                or len(callee["parameters"]) != arity or callee["parameters"][1:] != ["i64"] * (arity - 1)
                or callee["results"] != ["bool"]):
            raise ValueError("invalid recursive query signature")
        index = constructor("Wasm_3a_Groups", nat(i & 127), nat(i >> 7))
        if (f"\nTarget_3a_target{i} : Wasm_3a_Immediate =\n  {index}\n" not in kernel or
                f"\nTarget_3a_return{i} : Wasm_3a_Code =\n  (.Wasm_3a_End, ())\n" not in kernel):
            raise ValueError("recursive query leaf differs from the original function")
        child = recursive_edge(f"Target_3a_callee{i}", f"Target_3a_target{i}", arity, "marks" in query["deep"])
        if f"Target_3a_direct{i} : {{{child} == (.True, ()) : Bool}} =" not in lines:
            raise ValueError("missing direct recursive call")
        counts[i] = len(query["deep"]["targets"])
    return counts


def recursive_edge(code, index, arity, marks=False):
    """The test for a call of a function to itself.

    It is outside the loops, except in a query that marks its rows.
    """
    if marks:
        return f"(Encode_3a_site__as {code} +{index} +{nat(arity)} +(.False, ()) +(.True, ()))"
    if arity > 3:
        return f"(Encode_3a_site__as {code} +{index} +{nat(arity)} +(.True, ()) +(.False, ()))"
    return f"(Encode_3a_{'depth' if arity == 3 else 'direct'}__child {code} +{index})"


def audit_call_arities(module, target, callees):
    """Check how many stack arguments each linked call consumes."""
    # A callee can read the caller's module variables without receiving a
    # pointer to them. For these callers count physical parameters in the
    # binary, independently of the source projection used by the decoder.
    parsed = layout(module) if target.get("variable_step") and target["calls"] else None
    main = target["function_index"]
    for i, arity in target["calls"]:
        own = target.get("recursive") or "entered" in target and i == target["helper"]
        bound = target if own and i == main else callees.get(i)
        if bound is None or type(arity) is not int:
            raise ValueError("missing Wasm callee or wrong arity")
        count = (len(parsed.body(i)[1][0]) if parsed else
                 len(bound["parameters"]) + int(bound.get("result_abi") == "indirect"))
        if arity != count:
            raise ValueError("missing Wasm callee or wrong arity")


def audit_links(kernel, module, target, functions=None, deep=None, limited=(), writer=False, capture=None, empty_limit=None):
    callees = {}
    for entry in target["callees"]:
        i = entry["function_index"]
        if i in callees or i == target["function_index"]:
            raise ValueError("duplicate Wasm function binding")
        callees[i] = entry
    links = []
    used = set()
    main = target["function_index"]
    recursive = target.get("recursive", False)
    if "scan" in target and "recursive" in target and "layered" not in target:
        raise ValueError("recursive caller of a guarded scan")
    nested = audit_queries(kernel, target, callees, writer) | audit_limited(kernel, target, callees, limited, deep)
    for key in ("entry_scan", "scan"):
        if key not in target:
            continue
        scan = target[key]
        label = "code" if scan == main else f"callee{scan}"
        # looping ignores callee bodies. A resolver loop alone cannot
        # justify using the link table as the caller's traversal bound.
        law = key.replace("_", "__")
        theorem = f"Target_3a_{law}__loop : {{(Wasm_3a_looping Target_3a_{label}) == (.True, ()) : Bool}} ="
        if (type(scan) is not int or scan in nested or (scan != main and scan not in callees)
                or 1 not in nested.values() or theorem not in book_lines(kernel)):
            raise ValueError("missing guarded scan loop or nested fold binding")
    if "entry_scan" in target:
        updating_scan(module[target["instruction_offset"]:target["end_offset"]], target["entered"]["index"])
    if "entered" in target:
        nested[target["entered"]["index"]] = target["entered"]["calls"]
    remaining = dict.fromkeys(nested, 0)
    if recursive:
        search = target["results"] == ["bool"]
        descent = target.get("descent", False)
        layered = "layered" in target
        # Without a depth, a field search that makes nested queries has no
        # other recursive edge.
        lone = bool(nested) and search and not descent and not deep and not layered and len(target["parameters"]) == 2
        depth = bool(nested) and search and not lone and not descent and not deep and not layered
        # A cached search without nested queries can carry a Boolean mode.
        wide = depth or search and not nested and not descent and not deep and target["parameters"][2:] == ["bool"]
        nest = search and not nested and not descent and not deep and not wide and len(target["parameters"]) > 2
        rest = ["bool"] if wide and not depth else ["i64"] * (len(target["parameters"]) - 2 if nest or deep else
                                                              1 if depth else 0)
        arity = 2 + len(rest)
        # The source traversal fixes the number of nested calls. It is
        # compared with the capture separately, before this check.
        expected = (len(deep["targets"]) if deep else max(2, target["calls"].count([main, arity])) if "helper" in target else
                    max(2, target["calls"].count([main, arity])) if nest else
                    1 if lone or descent or layered else 4 if depth else 3 if nested else 2 if search else 1)
        if (recursive is not True or target.get("index_encoding") != "uleb2"
                or type(main) is not int or not 0 <= main < 16384
                or len(target["parameters"]) != arity or target["parameters"][1:] != ["i64", *rest]
                or target["results"] not in (["i64"], ["bool"])
                or target.get("result_abi") or "scratch_bytes" in target and (not deep or target.get("limited"))
                or target["calls"].count([main, arity]) != expected):
            raise ValueError("invalid recursive function binding")
        if nested and not descent and not deep and not layered:
            aggregate_loops(module[target["instruction_offset"]:target["end_offset"]], main, require_array=depth,
                            loops=1 if lone else 3)
        # This leaf stands only for the current function. Its real bytes
        # are checked by audit_encoding on the root. W.recursive gets
        # exactly the same two digits, even when the child is never reached.
        index = constructor("Wasm_3a_Groups", nat(main & 127), nat(main >> 7))
        theorem = ("Target_3a_backedge : {(Encode_3a_self__call Target_3a_code +Target_3a_recursion "
                   "+(.False, ())) == (.True, ()) : Bool} =")
        if wide:
            theorem = ("Target_3a_backedge : {(Encode_3a_depth__edge Target_3a_code +Target_3a_recursion) "
                       "== (.True, ()) : Bool} =")
        site = "(Encode_3a_site__as Target_3a_code +Target_3a_recursion "
        if nest:
            theorem = (f"Target_3a_backedge : {{{site}+{nat(arity)} +(.False, ()) +(.True, ())) "
                       "== (.True, ()) : Bool} =")
        # The single call of a descent or a tail query is outside every loop, and so are the
        # calls of a query with a depth limit. Only the direct theorem below
        # applies to them.
        if not descent and not deep and not layered and theorem not in book_lines(kernel):
            raise ValueError("missing direct field-loop self call")
        leaf = (f"{site}+{nat(arity)} +(.True, ()) +(.False, ()))" if nest else
                recursive_edge("Target_3a_code", "Target_3a_recursion", arity, bool(deep) and "marks" in deep))
        if (search or deep or layered) and not lone and f"Target_3a_direct : {{{leaf} == (.True, ()) : Bool}} =" not in book_lines(kernel):
            raise ValueError("missing direct non-loop self call")
        if (f"\nTarget_3a_recursion : Wasm_3a_Immediate =\n  {index}\n" not in kernel or
                f"\nTarget_3a_callee{main} : Wasm_3a_Code =\n  (.Wasm_3a_End, ())\n" not in kernel):
            raise ValueError("Wasm back-reference differs from the original function")
    audit_call_arities(module, target, callees)
    for i, arity in target["calls"]:
        # Older archives bound a single natural below 256. New ones
        # bind both digits directly, independently of the decoder.
        if target.get("index_encoding") == "uleb2":
            if type(i) is not int or not 0 <= i < 16384:
                raise ValueError("outside supported two-group function index range")
            index = constructor("Wasm_3a_Groups", nat(i & 127), nat(i >> 7))
        else:
            index = nat(i)
        label = "callee"
        if i in nested:
            # E.calls is a preorder traversal. Only an entry invokes
            # the full body. Its own back-references are finite leaves.
            if remaining[i]:
                remaining[i] -= 1
                label = "return"
            else:
                remaining[i] = nested[i]
        links.append(constructor("Encode_3a_Link", index, nat(arity), f"Target_3a_{label}{i}"))
        if i != main:
            used.add(i)
    line = ("Target_3a_linkage : {(Encode_3a_calls Target_3a_code) == "
            + vector(links) + " : (List -.Q2 -Encode_3a_Binding)} =")
    if any(remaining.values()) or used != set(callees) or line not in book_lines(kernel):
        raise ValueError("Wasm call graph differs from the BendTT linkage theorem")
    found = {}
    for i, entry in callees.items():
        if "known" in entry:
            # Its bytes belong to its own proof. No law compares them here.
            if any(view not in target.get("static_views", []) for view in entry["known"].get("views", [])):
                raise ValueError("a called function needs fixed bytes that this proof doesn't assume")
            if entry["known"].get("channels") and target.get("empty_channels") is not True:
                raise ValueError("missing the runtime assumption of a called function's own proof")
            found[str(i)] = audit_known_code(kernel, capture, entry)
            if functions is not None:
                functions[i] = set(), set()
        else:
            found[str(i)] = audit_encoding(kernel, module, entry, i, functions, empty_limit)
    return found


def audit_scratch(kernel, size):
    # Bind the exact two digits for a larger aligned peak. Do not change
    # the range of nat() used by byte and index checks.
    if type(size) is int and 256 <= size < 16384 and size % 8 == 0:
        pair = constructor("Wasm_3a_Groups", nat(size % 128), nat(size // 128))
        value = f"(Wasm_3a_number {pair})"
    else:
        value = nat(size)
    expected = f"{{(Encode_3a_scratch Target_3a_code) == {value} : Nat}}"
    if f"Target_3a_scratch : {expected} =" not in book_lines(kernel):
        raise ValueError("scratch reservation differs from the BendTT theorem")


def constructor(label, *fields):
    value = "()"
    for field in reversed(fields):
        value = f"({field}, {value})"
    return f"(.{label}, {value})"


def packed_images(entries):
    literals = constructor("Wasm_3a_Unknown")
    for image in reversed(entries):
        a = image["address"]
        literals = constructor("Wasm_3a_Literals", nat(a & 127), nat(a >> 7 & 127),
                               nat(a >> 14), vector(map(nat, image["bytes"])), literals)
    return literals


def input_definition(kernel, name, types, result_type, term):
    signature = "".join(f"∀{arg} : {ty} -> " for arg, ty in types)
    binders = "".join(f"λ{arg} => " for arg, _ in types)
    expected = f"{name}_3a_inputs : {signature}{result_type} =\n  {binders}{term}\n"
    if "\n" + expected not in kernel:
        raise ValueError(f"unexpected {name}.inputs argument binding in BendTT")


def capture_term(source, limit, required=None):
    """Quote one closed Capture.bend constructor expression in BendTT syntax.

    Reads only the grammar produced by the independent IR projection.
    Calls can reference a captured body, never arbitrary Bend definitions.
    """
    remaining = dict(required or {})
    helpers = "".join(re.escape(token) + "|" for token in remaining)
    stream = re.finditer(helpers + r"\s+|[0-9]+n|body[1-9][0-9]*\(\)|(?:[GS]\.[A-Z][A-Za-z0-9]*|True|False|Con|Nil)\{|.", source)
    tokens = (m[0] for m in stream if not m[0].isspace())

    def value(token):
        if token in remaining:
            return remaining.pop(token)
        if token.endswith("n") and token[:-1].isdigit():
            # Bound the literal by the size of the saved expression.
            return nat(int(token[:-1]), limit)
        if token == "G.Literal{":
            # Byte strings can exceed the Python recursion limit. Parse the
            # closed byte-list grammar iteratively, including every delimiter.
            items = []
            while (head := next(tokens, "")) == "Con{":
                byte = next(tokens, "")
                if not byte.endswith("n") or not byte[:-1].isdigit() or next(tokens, "") != ",":
                    raise ValueError("invalid captured byte")
                items.append(nat(int(byte[:-1])))
            if head != "Nil{" or any(next(tokens, "") != "}" for _ in range(len(items) + 2)):
                raise ValueError("invalid captured byte list")
            return constructor("Goose_3a_Literal", vector(items))
        if token == "[":
            items, follow = [], next(tokens, "")
            while follow != "]":
                items.append(value(follow))
                if (follow := next(tokens, "")) == ",":
                    follow = next(tokens, "")
                elif follow != "]":
                    raise ValueError("invalid captured list")
            return vector(items)
        if token.startswith("body") and token.endswith("()"):
            return "Capture_3a_" + token[:-2]
        if len(token) < 2 or not token.endswith("{"):
            raise ValueError("invalid captured constructor")
        tag = token[:-1].replace("G.", "Goose_3a_").replace("S.", "Semantics_3a_")
        fields = []
        first = next(tokens, "")
        if first != "}":
            fields.append(value(first))
            while (delimiter := next(tokens, "")) == ",":
                fields.append(value(next(tokens, "")))
            if delimiter != "}":
                raise ValueError("invalid captured constructor fields")
        return constructor(tag, *fields)

    result = value(next(tokens, ""))
    if next(tokens, None) is not None:
        raise ValueError("trailing captured expression")
    if remaining:
        raise ValueError("missing field traversal binding")
    return result


def audit_tree(kernel, source, functions):
    """Check all bodies in the interpreter input, including direct callees."""
    if [fn["index"] for fn in functions] != list(range(len(functions))):
        raise ValueError("invalid captured function order")
    expected = {"tree", *(f"body{i}" for i in range(1, len(functions)))}
    helpers, regions = {}, {}
    for i, fn in enumerate(functions):
        if not {"fold", "tail_query", "frame"} & fn.keys():
            continue
        # Permit only the owning function's exact tuple of traversals.
        # The three branches must use distinct arguments in source order.
        region = f"region{i}"
        suffixes, names = [str(i)], ["fields"]
        fold = fn.get("fold", {})
        if "frame" in fn:
            if len(fn["frame"]["loops"]) != 4 or i and any("frame" in f for f in functions[:i]):
                raise ValueError("invalid aggregate field traversals")
            suffixes = [f"{i}{part}" for part in "abcd"]
            names = [f"fields{part}" for part in "abcd"]
        elif "branches" in fold:
            if len(fold["branches"]) != 3 or i and "depth" in fold:
                raise ValueError("invalid aggregate field traversals")
            suffixes = [f"{i}{branch}" for branch in "abc"]
            names = ["fields", "variants", "items"] if "depth" in fold else ["fields", "items", "variants"]
        expected.add(region)
        regions[region] = ", ".join(f"{name}: G.Expr" for name in names)
        helpers[region] = {name: f"x{j}" for j, name in enumerate(names)}
        for suffix in suffixes:
            expected.update((f"fold{suffix}", f"step{suffix}", f"gate{suffix}"))
            helpers[f"fold{suffix}"] = {f"{h}{suffix}()": f"Capture_3a_{h}{suffix}" for h in ("gate", "step")}
        actual = ", ".join(f"fold{suffix}()" for suffix in suffixes)
        args = " ".join(f"Capture_3a_fold{suffix}" for suffix in suffixes)
        helpers[f"body{i}" if i else "tree"] = {
            f"{region}({actual})": f"(Capture_3a_{region} {args})"}
    program, sep, _ = source.partition("\n\ndef inputs(")
    header, *definitions = program.split("\n\n")
    if not sep or header != "import Base\nimport ./Semantics.bend as S\nimport ./Goose.bend as G":
        raise ValueError("unexpected capture module")
    # The searches below would try every line of the whole book.
    kernel = "\n\n".join(chunk for chunk in kernel.split("\n\n") if "\nCapture_3a_" in f"\n{chunk}")
    compiled = dict(re.findall(r"^Capture_3a_(\w+) : Goose_3a_Expr =\n  (.+)$", kernel, re.M))
    opened = {}
    for arity in (1, 3, 4):
        types = "".join(f"∀x{i} : Goose_3a_Expr -> " for i in range(arity))
        binders = "".join(f"λx{i} => " for i in range(arity))
        for name, term in re.findall(rf"^Capture_3a_(\w+) : {types}Goose_3a_Expr =\n  {binders}(.+)$", kernel, re.M):
            if name not in regions or len(helpers[name]) != arity or name in opened:
                raise ValueError("unexpected captured traversal signature in BendTT")
            opened[name] = term
    if compiled.keys() != expected - regions.keys() or opened.keys() != regions.keys():
        raise ValueError("unexpected captured functions in BendTT")
    compiled.update(opened)
    for definition in definitions:
        match = re.fullmatch(r"def (\w+)\(([^()]*)\) -> G\.Expr:\n  (.+)", definition, re.S)
        if not match or match[1] not in expected or match[2] != regions.get(match[1], ""):
            raise ValueError("unexpected captured function definition")
        name, _, body = match.groups()
        expected.remove(name)
        if compiled[name] != capture_term(body, len(compiled[name]), helpers.get(name)):
            raise ValueError(f"captured {name} differs from BendTT")
    if expected:
        raise ValueError("missing captured function definition")


def component_alignment(t, nodes):
    """Reconstruct natural alignment from the archived type entry."""
    if t["tail"] != -1 or t["storage"]:
        raise ValueError("unsupported root storage")
    ty, kind, size = t["id"], t["kind"], t["size"]
    if ty in TYPES and tuple(t[k] for k in ("kind", "count", "flags")) == TYPES[ty][2:]:
        width = {1: 1, 2: 1, 3: 2, 4: 4, 5: 8, 6: 1, 7: 2, 8: 4, 9: 8, 10: 4, 11: 8, 12: 8}[ty]
        if width == size:
            return width
    if kind == 5 and (t["array_kind"], size, t["flags"]) == (3, 24, 0):
        return 4
    if kind == 7 and size == 4 and t["length_storage"] == -1:
        return 4
    if kind == 8 and not t["flags"]:
        decl = nodes[t["declaration"]]
        if decl["kind"] == 5 and not decl["flags"] & (1 << 43) and decl["type_id"] == ty:
            return 1
    raise ValueError("unsupported component in root frame")


ROWS = "(List -.Q2 -(List -.Q2 -Nat))"
# Stands for the fields of the next joined record until they are known. No term contains it.
FOLLOWING = "<following>"


def returned_index(call, nodes, types, seen=()):
    """The index behind a row that a call returns. Every return gives a row of the same table."""
    if types.get(call["type_id"], {}).get("kind") != 7:
        return None
    if call["symbol"] in seen:
        raise ValueError("a recursive query returns a row")
    found = []
    for n in nodes.values():
        if n["kind"] != 33 or n["symbol"] != call["symbol"]:
            continue
        value = nodes[n["first"]]
        if value["next"] != -1 or value["type_id"] != call["type_id"]:
            raise ValueError("inconsistent returned row")
        if value["kind"] == 20:
            index = returned_index(value, nodes, types, (*seen, call["symbol"]))
        else:
            index = nodes[value["left"]] if (value["kind"], value["integer"]) == (18, 49) else None
        ref = types[value["type_id"]]
        if (index is None or index["kind"] != 22
                or (ref["kind"], ref["flags"], ref["size"], ref["element"]) != (7, 4, 4, index["type_id"])):
            raise ValueError("invalid returned row")
        found.append(index)
    tables = {nodes[nodes[i["left"]]["left"] if nodes[i["left"]]["kind"] == 18 else i["left"]]["symbol"] for i in found}
    if len(tables) != 1:
        raise ValueError("a query returns rows of several tables")
    return found[0]


def indexed_base(member, nodes, bindings, types, writable=False, copied=False):
    """Trace a field read to its checked index, including local rows.

    With None for writable, the local reference to a row can be of either kind.
    """
    access = nodes[member["left"]]
    if access["kind"] == 22:
        return access
    indirect = access["kind"] == 18 and access["integer"] == 23
    name = nodes[access["left"]] if indirect else access
    if indirect and name["kind"] == 20:
        return returned_index(name, nodes, types)
    if name["kind"] != 17 or name["symbol"] not in bindings:
        return None
    local = bindings[name["symbol"]]
    value = nodes[local["right"]]
    if indirect:
        if value["kind"] != 18 or value["integer"] != 49:
            return None
        index = nodes[value["left"]]
        ref = types[value["type_id"]]
        if (ref["kind"], ref["flags"], ref["size"], ref["element"]) != (7, ref["flags"] & 4 if writable is None else 0 if writable else 4,
                                                                             4, index["type_id"]):
            raise ValueError("invalid row reference" if writable else "invalid const row reference")
    else:
        index = value
    if index["kind"] != 22:
        return None
    if copied and not indirect and local["flags"] & 1:
        # A changeable copy is a record of its own. The caller counts the columns that it copied.
        return None
    if (local["flags"] & 1 or local["type_id"] != name["type_id"]
            or local["type_id"] != value["type_id"] or access["type_id"] != index["type_id"]):
        raise ValueError("inconsistent table row binding")
    return index


def integer_view_read(view, element, nodes, tokens, types):
    """Follow a whole embedded array view through its call to a scalar read."""
    ty = types[view["type_id"]]
    if (tokens[view["token"]] != "[" or element not in (4, 5) or view["integer"] != 0
            or any(view[k] != -1 for k in ("first", "right", "third", "symbol", "aux", "coerced_type", "captures"))
            or (ty["kind"], ty["array_kind"], ty["element"], ty["size"], ty["flags"], ty["count"],
                ty["storage"], ty["tail"], ty["length_storage"]) != (6, 5, element, 8, 4, -1, 0, -1, -1)):
        raise ValueError("invalid const integer view")
    functions = {n["symbol"]: n for n in nodes.values() if n["kind"] == 3}
    matches = []
    for call in nodes.values():
        if call["kind"] != 20 or call["symbol"] not in functions:
            continue
        arg, slot = call["first"], functions[call["symbol"]]["first"]
        seen = set()
        while arg != -1 and slot != -1:
            if arg in seen:
                raise ValueError("cyclic argument list")
            seen.add(arg)
            if arg == view["id"]:
                matches.append(nodes[slot])
            arg, slot = nodes[arg]["next"], nodes[slot]["next"]
    if len(matches) != 1 or matches[0]["kind"] != 4 or matches[0]["type_id"] != ty["id"]:
        raise ValueError("unbound integer slice argument")
    for read in nodes.values():
        if read["kind"] != 22:
            continue
        src = nodes[read["left"]]
        if src["kind"] == 17 and src["symbol"] == matches[0]["symbol"]:
            if (src["type_id"] != ty["id"] or read["type_id"] != element
                    or nodes[read["right"]]["type_id"] not in (4, 5)):
                raise ValueError("inconsistent signed slice element")
            return True
    return False


def flag_store(action, member, index, nodes, tokens):
    """Reconstruct a single-bit read/modify/write on a u32 column."""
    if (action["integer"] != 32 or tokens[action["token"]] != "|=" or member["type_id"] != 8
            or nodes[index["right"]]["kind"] != 17):
        return False
    shift = nodes[action["right"]]
    if (shift["kind"] != 19 or shift["type_id"] != 5 or shift["aux"] != 5
            or shift["integer"] != 43 or tokens[shift["token"]] != "<<"):
        return False
    one, bit = nodes[shift["left"]], nodes[shift["right"]]
    return (one["integer"] == 1 and 0 <= bit["integer"] < 32
            and all(n["kind"] == 12 and n["type_id"] == 5 and n["aux"] == n["left"] == n["right"] == -1
                    for n in (one, bit))
            and all(n[key] == -1 for n in (shift, one, bit)
                    for key in ("first", "next", "third", "symbol", "captures", "coerced_type")))


def flag_clear(action, member, index, nodes, tokens):
    """Reconstruct a masked read/modify/write on an i64 column."""
    if (action["integer"] != 31 or tokens[action["token"]] != "&=" or member["type_id"] != 5
            or nodes[index["right"]]["kind"] != 17):
        return False
    mask = nodes[action["right"]]
    return (mask["kind"] == 18 and mask["integer"] == 48 and tokens[mask["token"]] == "~"
            and mask["type_id"] == 5 and nodes[mask["left"]]["type_id"] == 5
            and all(mask[key] == -1 for key in ("right", "third", "first", "next", "aux", "symbol",
                                                "captures", "coerced_type")))


def receiver_member(member, nodes, record, owners):
    """Trace a direct field of the exclusive record, including a reborrow."""
    if member["kind"] != 21 or member["symbol"] not in record["fields"]:
        return False
    access = nodes[member["left"]]
    if access["left"] not in nodes:
        return False
    name = nodes[access["left"]]
    return (access["kind"] == 18 and access["integer"] == 23 and access["type_id"] == record["element"]
            and name["kind"] == 17 and name["symbol"] in owners and name["type_id"] == record["id"]
            and member["type_id"] == nodes[member["symbol"]]["type_id"])


def rebuilt_array(field, row, outer, nodes, tokens, record, owners):
    """Find every clear and resize of a table with rows. The fill is one row."""
    found = {}
    for name, call in [(name, call) for name in ("clear", "resize") for call in array_calls(name, nodes, tokens, field)]:
        args = siblings(call["first"], nodes)
        target = args[0]
        if (outer["kind"] != 7 or outer["flags"] or call["type_id"] != 0 or call["third"] != -1 or call["right"] != -1
                or not receiver_member(target, nodes, record, owners) or target["type_id"] != outer["id"]):
            raise ValueError("invalid table reset")
        if name == "clear":
            valid = len(args) == 1
        else:
            valid = (len(args) == 3 and args[1]["type_id"] == 5 and args[2]["kind"] == 26
                     and args[2]["type_id"] == row["id"])
        if not valid:
            raise ValueError("invalid table reset arguments")
        found["clear" if name == "clear" else "refill"] = True
    return found


def small_constant(n, nodes):
    """A written number, which Goose stores in an i32 without a conversion if it fits."""
    if (n["kind"], n["integer"]) == (18, 22):
        n = nodes[n["left"]]
    return n["kind"] == 12 and n["type_id"] == 5


def element_stores(field, outer, ty, nodes, tokens, record, owners, borrowed=False, known=()):
    """Check every assignment to an element of one integer table. A record can hold the table by reference."""
    found = False
    for action in nodes.values():
        if action["kind"] != 36:
            continue
        index = nodes[action["left"]]
        if index["kind"] != 22:
            continue
        ref = nodes[index["left"]]
        header = nodes[ref["left"]] if ref["kind"] == 18 else ref
        if header["kind"] != 21 or header["symbol"] != field:
            continue
        if action["id"] in known:
            found = True  # The proof of the called function checks the store itself.
            continue
        op = (tokens[action["token"]], action["integer"])
        if (action["symbol"] != -1 or index["type_id"] != ty or index["third"] != -1
                or nodes[action["right"]]["type_id"] != ty and not (ty == 4 and small_constant(nodes[action["right"]], nodes))
                or header["type_id"] != outer["id"] or op not in ((("=", 36), ("|=", 32), ("&=", 31)) if ty in (5, 9) else (("=", 36),))
                or ref is not header and not (borrowed and ref["integer"] == 23 and ref["type_id"] == outer["element"])
                or not receiver_member(header, nodes, record, owners)):
            raise ValueError("invalid existing-element assignment")
        found = True
    return found


def stored_row(member, nodes):
    """What a stored field belongs to: a row at an index, also behind a name for it, or a record."""
    base = nodes[member["left"]]
    if base["kind"] != 18 or base["integer"] != 23 or nodes[base["left"]]["kind"] != 17:
        return base
    symbol = nodes[base["left"]]["symbol"]
    for local in nodes.values():
        if local["kind"] == 10 and local["symbol"] == symbol and local["right"] >= 0:
            borrow = nodes[local["right"]]
            if (borrow["kind"], borrow["integer"]) == (18, 49) and nodes[borrow["left"]]["kind"] == 22:
                return nodes[borrow["left"]]
    return base


def stores_column(action, field, nodes):
    """Test whether an assignment changes a column or an element of the given table."""
    member = nodes[action["left"]]
    index = stored_row(member, nodes) if member["kind"] == 21 else member
    ref = nodes[index["left"]] if index["kind"] == 22 else index
    header = nodes[ref["left"]] if ref is not index and ref["kind"] == 18 else ref
    return header is not index and header["kind"] == 21 and header["symbol"] == field


def row_of_field(index, field, outer, record, nodes, owner, owners):
    """Test whether an index expression names a row of the table in this field of the receiver."""
    if (index["kind"] != 22
            or (index["type_id"], index["third"], index["coerced_type"], index["captures"]) != (record["id"], -1, -1, -1)):
        return False
    ref = nodes[index["left"]]
    header = nodes[ref["left"]] if ref["kind"] == 18 else ref
    return (header["kind"] == 21 and header["symbol"] == field and header["type_id"] == outer["id"]
            and (ref is header or ref["integer"] == 23 and ref["type_id"] == outer["element"])
            and receiver_member(header, nodes, owner, owners))


def known_statements(capture, nodes):
    """List the nodes of the called functions that have their own proof.

    That proof checks what these statements do, and those of the functions
    that only they call. Here they only tell which columns are read and which
    tables change.
    """
    found = set()
    own = {fn["root"] for fn in capture["functions"] if "known" not in fn}
    bodies = {n["symbol"]: n["right"] for n in nodes.values() if n["kind"] == 3 and n["id"] not in own}
    work = [nodes[fn["root"]]["right"] for fn in capture["functions"] if "known" in fn]
    while work:
        n = nodes.get(work.pop())
        if n is not None and n["id"] not in found:
            found.add(n["id"])
            work += [n[k] for k in ("left", "right", "third", "first", "next")]
            if n["kind"] == 20:
                work.append(bodies.get(n["symbol"], -1))
    return found


def kept_record(n, nodes):
    """Whether a local holds a record of its own: a new one or a changeable copy."""
    if n["kind"] != 10 or n["right"] < 0 or n["flags"] & (1 << 23) or nodes[n["right"]]["type_id"] != n["type_id"]:
        return False
    return nodes[n["right"]]["kind"] == 26 or bool(n["flags"] & 1) and nodes[n["right"]]["kind"] in (17, 22)


def copied_index(n, nodes):
    """The row that such a local copies as a whole."""
    value = nodes[n["right"]] if n["kind"] == 10 and n["flags"] & 1 and kept_record(n, nodes) else None
    return value if value is not None and value["kind"] == 22 else None


def returned_row(entry, field, outer, record, nodes, owner):
    """Returning a whole row by value reads every column of this table."""
    if not entry or entry["built"]["id"] != record["id"]:
        return False
    root = nodes[entry["root"]]
    params = {n["symbol"] for n in siblings(root["first"], nodes)
              if n["kind"] == 4 and n["type_id"] == owner["id"]}
    for ret in nodes.values():
        if ret["kind"] != 33 or ret["symbol"] != root["symbol"] or ret["first"] not in nodes:
            continue
        index = nodes[ret["first"]]
        if (ret["next"] == index["next"] == index["first"] == index["symbol"] == -1
                and index["integer"] == 0 and index["right"] in nodes
                and nodes[index["right"]]["type_id"] in (4, 5, 7)
                and row_of_field(index, field, outer, record, nodes, owner, params)):
            return True
    return False


def copied_items(field, outer, record, nodes, tokens, owner, owners):
    """Assignments from the by-value scan of one copy of the receiver's table."""
    if outer["kind"] != 5 or outer["array_kind"] != 3 or outer["flags"]:
        return
    for local in nodes.values():
        if local["kind"] != 10 or local["type_id"] != outer["id"] or local["right"] not in nodes:
            continue
        empty = nodes[local["right"]]
        if (empty["kind"] != 24 or empty["type_id"] != outer["id"]
                or any(empty[k] != -1 for k in ("left", "right", "third", "first"))):
            continue
        calls = [c for c in array_calls("append", nodes, tokens) if c["id"] == local["next"]]
        if not calls:
            continue
        call, = calls
        args = siblings(call["first"], nodes)
        if len(args) != 2 or call["type_id"] != 0:
            continue
        dest, data = args
        if (dest["kind"] != 17 or dest["symbol"] != local["symbol"] or data["symbol"] != field
                or data["type_id"] != outer["id"] or not receiver_member(data, nodes, owner, owners)):
            continue
        later = siblings(call["next"], nodes)
        if not later:
            continue
        loop = later[-1]
        if loop["kind"] == 33 and loop["first"] in nodes:
            loop = nodes[loop["first"]]
        if (loop["kind"] != 29 or loop["next"] != -1 or loop["first"] not in nodes
                or loop["left"] not in nodes or loop["right"] not in nodes):
            continue
        base, item, body = nodes[loop["left"]], nodes[loop["first"]], nodes[loop["right"]]
        uses = {n["id"] for n in nodes.values() if n["symbol"] == local["symbol"]}
        if (local["flags"] & 1 and local["symbol"] >= 0
                and uses == {local["id"], dest["id"], base["id"]} and base["kind"] == 17
                and dest["type_id"] == base["type_id"] == outer["id"] and base["symbol"] == local["symbol"]
                and item["kind"] == 48 and item["type_id"] == record["id"] and not item["flags"]
                and item["symbol"] >= 0 and item["next"] == -1 and body["kind"] == 11
                and tokens[dest["token"]] == tokens[local["token"]] == tokens[base["token"]]
                and all(x["coerced_type"] == x["captures"] == -1 for x in (local, empty, dest, data, base, item, call))):
            for action in siblings(body["first"], nodes):
                if action["kind"] == 36 and action["right"] in nodes:
                    value = nodes[action["right"]]
                    if value["symbol"] == item["symbol"] and tokens[value["token"]] == tokens[item["token"]]:
                        yield action["id"]


def placed_rows(field, outer, record, nodes, tokens, owner, owners, copies=False, known=()):
    """List the assignments that replace a whole row of one exclusive table.

    The new row is a constructed one, a record parameter that is passed by
    value, or a local that holds a record. In a function with loops it is another row of the same table.
    """
    found = []
    values = {n["symbol"] for n in nodes.values()
              if (n["kind"] == 4 or kept_record(n, nodes)) and n["type_id"] == record["id"]}
    copied = set() if copies else set(copied_items(field, outer, record, nodes, tokens, owner, owners))
    for action in nodes.values():
        if action["kind"] != 36:
            continue
        index = nodes[action["left"]]
        if index["kind"] != 22 or index["type_id"] != record["id"]:
            continue
        ref, item = nodes[index["left"]], nodes[action["right"]]
        header = nodes[ref["left"]] if ref["kind"] == 18 else ref
        if header["kind"] != 21 or header["symbol"] != field:
            continue
        if action["id"] in known:
            found.append(action["id"])
            continue
        if (action["symbol"] != -1 or (action["integer"], tokens[action["token"]]) != (36, "=") or index["third"] != -1
                or header["type_id"] != outer["id"] or not receiver_member(header, nodes, owner, owners)
                or (item["type_id"], item["coerced_type"], item["captures"]) != (record["id"], -1, -1)
                or not (row_of_field(index, field, outer, record, nodes, owner, owners)
                        and row_of_field(item, field, outer, record, nodes, owner, owners) if copies or item["kind"] == 22 else
                        item["kind"] == 26 and nodes[item["left"]]["type_id"] == record["id"]
                        or item["kind"] == 17 and (item["symbol"] in values or action["id"] in copied))):
            raise ValueError("invalid assignment of a whole row")
        found.append(action["id"])
    return found


def stepped_revisions(capture, record):
    """List the tables of a record whose existing elements a record procedure replaces."""
    root = capture["functions"][0]
    emission = root.get("emission") or {}
    if "revises" not in emission:
        return []
    records = projected_records(root)
    return [k - shift for i, shift, _ in joined_records(root) if records[i]["id"] == record["id"]
            for k in emission["revises"] if 0 <= k - shift < len(record["fields"])]


def record_owners(capture, record, nodes, beside=False):
    """Collect the parameters that name the exclusive record in any function, also behind other records."""
    owners = set()
    for fn in capture["functions"]:
        param = nodes.get(nodes[fn["root"]]["first"], {})
        if beside and param:
            param = next((n for n in siblings(param["id"], nodes) if n["type_id"] == record["id"]), param)
        if param.get("kind") == 4 and param["type_id"] == record["id"]:
            owners.add(param["symbol"])
    return owners


def writer_stores(capture, nodes):
    """Find the assignments that belong to the writers behind a cached query.

    They count up a number of the second record and fill a local array with
    digits. Every other assignment has to update a row of the queried table.
    A local slice can be a view of a table, so its stores are not listed.
    """
    found = set()
    arrays = {n["symbol"] for n in nodes.values()
              if n["kind"] == 10 and nodes.get(n["right"], {}).get("kind") == 25}
    root = capture["functions"][0]
    params = siblings(nodes[root["root"]]["first"], nodes)
    others = [(r, record_owners(capture, r, nodes) | {p["symbol"] for p in params if p["type_id"] == r["id"]})
              for r in root["projected"].get("others", [])]
    for i, action in nodes.items():
        if action["kind"] != 36:
            continue
        target = nodes[action["left"]]
        if target["kind"] == 22:
            array = nodes[target["left"]]
            if target["type_id"] == 6 and array["kind"] == 17 and array["symbol"] in arrays:
                found.add(i)
        elif (action["integer"] == 34 and action["right"] == -1 and target["type_id"] == 5
              and any(receiver_member(target, nodes, r, owners) for r, owners in others)):
            found.add(i)
    return found


def changed_tables(capture, record, nodes, beside=False):
    """Classify every assignment and return the tables of the record that change.

    The tables with a store are found here without the captured list. An
    assignment of any other form is an error, never something to skip.
    """
    owners = record_owners(capture, record, nodes, beside)
    tokens = {t["id"]: t["text"] for t in capture["tokens"]}
    locals_ = {n["symbol"] for n in nodes.values() if n["kind"] == 10 and n["flags"] & 1}
    changed = set(pushed_tables(capture, record, nodes))
    for action in nodes.values():
        if action["kind"] != 36:
            continue
        target = nodes[action["left"]]
        if target["kind"] == 17 and target["symbol"] in locals_:
            continue
        if receiver_member(target, nodes, record, owners) and target["type_id"] in TYPES:
            if not scalar_store(action, target, nodes, tokens):
                raise ValueError("unrecognized field assignment beside several tables")
            continue
        index = nodes[target["left"]] if target["kind"] == 21 else target
        header = nodes[index["left"]] if index["kind"] == 22 and index["third"] == -1 else index
        if header is not index and header["kind"] == 18 and header["integer"] == 23 and header["coerced_type"] == -1:
            # The table is stored behind an exclusive reference.
            header = nodes[header["left"]]
        if header is index or not receiver_member(header, nodes, record, owners):
            raise ValueError("unrecognized assignment beside several tables")
        if target is index and index["type_id"] not in TYPES and nodes[action["right"]]["kind"] != 22:
            # The layout of the table checks a copy of another row.
            raise ValueError("cannot replace a whole row")
        changed.add(record["fields"].index(header["symbol"]))
    return sorted(changed)


def idle_growth(nodes, tokens):
    """Return the pushes of the growth loops, which must be their whole body.

    The model aborts where such a loop is entered, so these pushes never run.
    """
    idle = set()
    for loop in nodes.values():
        if loop["kind"] != 28:
            continue
        block = nodes[loop["right"]]
        at = block["first"]
        if block["kind"] != 11 or at == -1:
            raise ValueError("invalid growth loop")
        while at != -1:
            push = nodes[at]
            if push["kind"] != 20 or tokens[push["token"]] != "push" or at in idle:
                raise ValueError("invalid growth loop")
            idle.add(at)
            at = push["next"]
    return idle


def pushed_tables(capture, record, nodes):
    """Find the embedded integer arrays that take one element in a free row.

    Every push outside a growth loop must be one of these.
    """
    tokens = {t["id"]: t["text"] for t in capture["tokens"]}
    types = {t["id"]: t for t in capture["components"]}
    owners = record_owners(capture, record, nodes)
    # The loops of a called function with its own proof can do anything that this proof shows.
    idle = set() if any("loops" in fn or "known" in fn for fn in capture["functions"]) else idle_growth(nodes, tokens)
    found = []
    for i, push in nodes.items():
        if push["kind"] != 20 or tokens[push["token"]] != "push" or i in idle:
            continue
        table = nodes[push["first"]]
        item = nodes[table["next"]] if table["next"] in nodes else None
        if (item is None or item["next"] != -1 or not receiver_member(table, nodes, record, owners)
                or push["coerced_type"] != -1 or push["captures"] != -1
                or table["coerced_type"] != -1 or item["coerced_type"] != -1 or item["captures"] != -1
                or types[table["type_id"]]["element"] != item["type_id"] or item["type_id"] not in (4, 5, 8, 9)):
            raise ValueError("unsupported growth beside several tables")
        found.append(record["fields"].index(table["symbol"]))
    if len(set(found)) != len(found):
        raise ValueError("unsupported second push to one array")
    return sorted(found)


def siblings(head, nodes):
    items = []
    while head != -1:
        items.append(nodes[head])
        if len(items) > len(nodes):
            raise ValueError("cyclic node list")
        head = items[-1]["next"]
    return items


def array_views(capture, nodes, types):
    """Map each array parameter of an inlined helper to the field it borrows."""
    views = {}
    inlined = capture.get("inlined", [])
    if len(inlined) > 1 or inlined and "resized" not in capture["functions"][0]:
        raise ValueError("expected one inlined array update")
    for helper in inlined:
        fn, call = nodes[helper["root"]], nodes[helper["call"]]
        if (fn["kind"] != 3 or call["kind"] != 20 or call["symbol"] != fn["symbol"] or fn["left"] != -1
                or call["type_id"] != 0 or any(f["root"] == fn["id"] for f in capture["functions"])):
            raise ValueError("invalid inlined array update")
        params, args = siblings(fn["first"], nodes), siblings(call["first"], nodes)
        if [p["type_id"] for p in params] != helper["params"] or [a["type_id"] for a in args] != helper["params"]:
            raise ValueError("wrong arguments of an inlined array update")
        borrowed = []
        for i, (param, arg) in enumerate(zip(params, args, strict=True)):
            if param["type_id"] in TYPES:
                continue
            ref = types[param["type_id"]]
            array = types[ref["element"]]
            source = nodes[arg["left"]] if arg["left"] in nodes else {}
            if (i != len(borrowed) or (ref["kind"], ref["flags"], ref["size"], ref["storage"]) != (7, 0, 4, 0)
                    or tuple(array[k] for k in ("kind", "array_kind", "element", "flags", "storage")) != (5, 3, 4, 0, 0)
                    or (arg["kind"], arg["integer"]) != (18, 49) or source.get("kind") != 21
                    or source["type_id"] != ref["element"] or source["symbol"] in borrowed):
                raise ValueError("expected distinct embedded array arguments")
            borrowed.append(source["symbol"])
            views[param["symbol"]] = source["symbol"], param["type_id"]
        if helper["arrays"] != sorted({p["type_id"] for p in params[:len(borrowed)]}):
            raise ValueError("wrong array parameters of an inlined update")
        if not borrowed or [capture["functions"][0]["projected"]["fields"].index(f) for f in borrowed] != helper["fields"]:
            raise ValueError("wrong fields of an inlined array update")
    root = capture["functions"][0]
    for fn in capture["functions"]:
        # A table parameter of a record procedure, checked in audit_tables.
        if "same" in fn:
            param = siblings(nodes[fn["root"]]["first"], nodes)[fn["same"][0]]
            fields = projected_records(root)[written_record(root)]["fields"]
            views[param["symbol"]] = fields[fn["same"][1]], param["type_id"]
    return views


def field_access(node, field, views):
    """Whether a node names a field, or a parameter that borrows it.

    A borrow has the reference type of its array, not the field's own type.
    """
    if node["kind"] == 17 and node["symbol"] in views:
        target, ty = views[node["symbol"]]
        if node["type_id"] != ty:
            raise ValueError("inconsistent array parameter")
        return target == field
    return node["kind"] == 21 and node["symbol"] == field


def array_calls(name, nodes, tokens, field=None, views=None):
    """Find calls of a built-in array operation, on one field if given.

    A user function may have the same name. Its declaration is archived with
    the call, while a built-in symbol has none.
    """
    declared = {n["symbol"] for n in nodes.values() if n["kind"] == 3}
    calls = []
    for n in nodes.values():
        if n["kind"] != 20 or tokens[n["token"]] != name or n["symbol"] in declared:
            continue
        label = nodes.get(n["left"])
        if (n["symbol"] < 0 or label is None or (label["kind"], label["symbol"]) != (17, n["symbol"])
                or n["first"] not in nodes):
            raise ValueError(f"invalid {name} of an array")
        receiver = nodes[n["first"]]
        if field is None or field_access(receiver, field, views or {}):
            calls.append(n)
    return calls


def enlarged_array(field, mode, ty, nodes, tokens, views):
    """Check every resize of a field. The fill is always the literal -1.

    An array that is only assigned belongs to the same profile when the
    function enlarges another array.
    """
    resizes = array_calls("resize", nodes, tokens)
    calls = array_calls("resize", nodes, tokens, field, views)
    if resizes and not calls:
        for change in nodes.values():
            if change["kind"] != 36 or nodes[change["left"]]["kind"] != 22:
                continue
            ref = nodes[nodes[change["left"]]["left"]]
            base = nodes[ref["left"]] if ref["kind"] == 18 and ref["integer"] == 23 else ref
            if field_access(base, field, views):
                if mode != "inline" or ty != 4:
                    raise ValueError("unsupported array assignment")
                return True
    for call in calls:
        target = nodes[nodes[call["first"]]["next"]]
        fill = nodes[target["next"]]
        one = nodes[fill["left"]]
        if (mode != "inline" or ty != 4 or call["type_id"] != 0 or target["type_id"] != 5 or fill["next"] != -1
                or (fill["kind"], fill["integer"], fill["type_id"], tokens[fill["token"]]) != (18, 22, 5, "-")
                or (one["kind"], one["integer"], one["type_id"], tokens[one["token"]]) != (12, 1, 5, "1")):
            raise ValueError("unsupported array enlargement")
    return bool(calls)


def array_fills(field, mode, ty, nodes, tokens, views, fields=()):
    """Check each resize of a field and return one fill per call, or None for a truncation."""
    fills = []
    for call in array_calls("resize", nodes, tokens, field, views):
        args = siblings(call["first"], nodes)
        if mode != "inline" or call["type_id"] != 0 or len(args) not in (2, 3) or args[1]["type_id"] != 5:
            raise ValueError("unsupported array length")
        fill = args[2] if len(args) == 3 else None
        if fill and fields:
            parts = siblings(fill["first"], nodes)
            if (fill["kind"] != 26 or fill["type_id"] != ty or len(parts) != len(fields)
                    or any(p["kind"] != 48 or p["symbol"] != col or p["type_id"] != nodes[col]["type_id"]
                           or nodes[p["right"]]["kind"] not in (12, 15, 18)
                           for p, col in zip(parts, fields))):
                raise ValueError("invalid row fill")
        elif fill and (ty not in (1, 4, 5, 6, 8, 9) or fill["type_id"] not in (ty, 5)):
            raise ValueError("unsupported array fill")
        fills.append(fill)
    return fills


def grows_inside(loop, field, nodes, tokens, views):
    """Whether the loop body, or a function that it calls, changes the length of the given table."""
    declared = {n["symbol"]: n["id"] for n in nodes.values() if n["kind"] == 3}
    body, pending = set(), [loop["right"]]
    while pending:
        i = pending.pop()
        if i in nodes and i not in body:
            body.add(i)
            pending += [nodes[i][k] for k in ("left", "right", "first", "third", "next")]
            if nodes[i]["kind"] == 20 and nodes[i]["symbol"] in declared:
                pending.append(nodes[declared[nodes[i]["symbol"]]]["right"])
    return any(call["id"] in body for k in ("push", "append", "resize", "clear", "pop")
               for call in array_calls(k, nodes, tokens, field, views))


def entry_array(field, outer, mode, ty, nodes, tokens, types, record, owners, views):
    """Check the changes of an i32 array that holds the numbers of new rows.

    The array takes element stores, single zeros and slices of a local
    array of zeros. Nothing may shorten it or fill it with other values.
    """
    if any(array_calls(k, nodes, tokens, field, views) for k in ("pop", "clear", "resize")):
        raise ValueError("unsupported change of an index array")
    stored = [n for n in nodes.values() if n["kind"] == 36 and stores_column(n, field, nodes)]
    calls = [(k, n) for k in ("push", "append") for n in array_calls(k, nodes, tokens, field, views)]
    if not stored and not calls:
        return False
    if mode != "dynamic" or ty != 4 or outer["flags"]:
        raise ValueError("expected an exclusive i32 index array")

    def zero(n):
        return (n["kind"], n["integer"], n["type_id"], tokens[n["token"]]) == (12, 0, 4, "0")

    for action in stored:
        index = nodes[action["left"]]
        ref = nodes[index["left"]]
        header = nodes[ref["left"]] if ref["kind"] == 18 else ref
        if (action["symbol"] != -1 or (tokens[action["token"]], action["integer"]) != ("=", 36)
                or index["kind"] != 22 or index["third"] != -1 or index["type_id"] != ty
                or nodes[action["right"]]["type_id"] != ty or header["type_id"] != outer["id"]
                or not receiver_member(header, nodes, record, owners)):
            raise ValueError("invalid store to an index array")
    for name, call in calls:
        array = nodes[call["first"]]
        value = nodes.get(array["next"])
        header = nodes[array["left"]] if array["kind"] == 18 else array
        if value is None or value["next"] != -1 or name == "append" and call["type_id"] != 0 or not receiver_member(header, nodes, record, owners):
            raise ValueError("invalid growth of an index array")
        if name == "push":
            valid = zero(value)
        else:
            # The slice starts at the first element of a local that is
            # filled with zeros and never assigned.
            local = nodes[value["left"]] if value["kind"] == 23 else None
            decl = [n for n in nodes.values() if n["kind"] == 10 and local and n["symbol"] == local["symbol"]]
            fill = nodes.get(decl[0]["right"]) if len(decl) == 1 else None
            item = nodes.get(fill["first"]) if fill else None
            uses = [n["id"] for n in nodes.values() if n["kind"] == 17 and local and n["symbol"] == local["symbol"]]
            valid = (local is not None and local["kind"] == 17 and value["right"] == value["first"] == -1
                     and item is not None and fill["kind"] == 25 and item["next"] == -1 and zero(item)
                     and types[decl[0]["type_id"]]["element"] == 4 and uses == [local["id"]])
        if not valid:
            raise ValueError("an index array grows by something else than zeros")
    return True


def audit_placed(capture, root, record, nodes, tokens, types):
    """Allow only the writes that the evidence states, whatever else the archive holds.

    entry_array and table_layout check the form of the listed writes. Every
    other one is an error here, and so is a way to reach a table under
    another name.
    """
    placed = root["placed"]
    fields = record["fields"]
    arrays = {fields[i] for i in placed["arrays"]}
    rows = fields[placed["rows"]]
    owners = {nodes[nodes[root["root"]]["first"]]["symbol"]}
    declared = {n["symbol"]: n["id"] for n in nodes.values() if n["kind"] == 3}
    callees = [fn["root"] for fn in capture["functions"][1:]]
    numbers = {n["symbol"] for n in nodes.values() if n["kind"] == 10 and n["flags"] & 1 and n["type_id"] in TYPES}
    slices, writes, pushed = set(), set(), []

    def owned(header, symbols):
        header = nodes[header["left"]] if header["kind"] == 18 else header
        return receiver_member(header, nodes, record, owners) and header["symbol"] in symbols

    for n in nodes.values():
        if n["kind"] == 36:
            target = nodes[n["left"]]
            if target["kind"] == 17 and target["symbol"] in numbers:
                continue
            writes.add(n["id"])
            if target["kind"] == 21:
                valid = owned(target, {fields[i] for i in placed["scalars"]}) and target["type_id"] in TYPES
            else:
                valid = target["kind"] == 22 and owned(nodes[target["left"]], arrays)
        elif n["kind"] == 20 and n["symbol"] in declared:
            valid = declared[n["symbol"]] in callees
        elif n["kind"] == 20:
            name = tokens[n["token"]]
            valid = name == "len"
            if name in ("push", "append"):
                writes.add(n["id"])
                valid = owned(nodes[n["first"]], arrays | {rows} if name == "push" else arrays)
                slices.add(nodes[n["first"]]["next"])
                if valid and owned(nodes[n["first"]], {rows}):
                    pushed.append(nodes[n["first"]]["next"])
        elif n["kind"] == 18:
            # Only a negation and the implicit dereference, no address.
            valid = n["integer"] in (22, 23)
        elif n["kind"] == 10:
            # A local holds a number, or the zeros that are appended.
            kind = types.get(n["type_id"], {})
            valid = n["type_id"] in TYPES or kind.get("kind") == 5 and kind["array_kind"] == 0 and kind["element"] == 4
        else:
            continue
        if not valid:
            raise ValueError("unlisted write beside index arrays")
    # Each new row is a listed constructor of the row type.
    row = types[types[types[nodes[rows]["type_id"]]["element"]]["element"]]
    if (sorted(pushed) != sorted(m["item"] for m in placed["literals"])
            or any(set(m) != {"item", "declaration"} or m["declaration"] != row["declaration"]
                   or nodes[m["item"]]["kind"] != 26 or nodes[m["item"]]["type_id"] != row["id"]
                   for m in placed["literals"])):
        raise ValueError("unlisted row beside index arrays")
    if any(n["kind"] == 23 and n["id"] not in slices for n in nodes.values()):
        raise ValueError("unlisted slice beside index arrays")
    body, pending = set(), list(callees)
    while pending:
        i = pending.pop()
        if i in nodes and i not in body:
            body.add(i)
            pending += [nodes[i][k] for k in ("left", "right", "first", "third")]
            if i not in callees:
                pending.append(nodes[i]["next"])
    if body & writes or any(fn.get("projected") and not read_only(fn["projected"]) for fn in capture["functions"][1:]):
        raise ValueError("a query beside index arrays writes")


def row_columns(record, used, every, nodes, tokens, types, *, local=False):
    """Lay out a packed record. Keep the columns that are read, or all of them."""
    used = set(used)
    fields, columns = [], []
    offset, i = 0, record["first"]
    while i != -1:
        col = nodes[i]
        ty = col["type_id"]
        item = types[ty]
        if (i in fields or col["kind"] != 6 or col["integer"] != offset or item["size"] <= 0):
            raise ValueError("invalid column offset")
        if local and every and i not in used and col["next"] == -1 and item["kind"] == 8:
            # A local constructed from a final plain record stores all
            # its members together. Recompute both levels of offsets.
            inner = nodes[item["declaration"]]
            if (item["flags"] or item["storage"] or item["tail"] != -1 or item["length_storage"] != -1
                    or inner["kind"] != 5 or inner["flags"] & (1 << 43)
                    or inner["type_id"] != ty or inner["first"] != item["first"]):
                raise ValueError("invalid final record column")
            _, _, suffix = row_columns(item, (), True, nodes, tokens, types)
            for sub in suffix:
                if sub["type"] not in (1, 4, 5, 6, 8, 9):
                    raise ValueError("unsupported nested column type")
                columns.append({"ordinal": len(fields) + sub["ordinal"], "offset": offset + sub["offset"],
                                "name": tokens[col["token"]] + "." + sub["name"], "type": sub["type"]})
        elif every or i in used:
            if (ty not in (1, 2, 3, 4, 5, 6, 7, 8, 9) or item["size"] != (1 if ty == 1 else TYPES[ty][3] // 8)
                    or tuple(item[k] for k in ("kind", "count", "flags")) != TYPES[ty][2:]):
                raise ValueError("unsupported column type")
            used.discard(i)
            columns.append({"ordinal": len(fields), "offset": offset, "name": tokens[col["token"]], "type": ty})
        fields.append(i)
        offset += item["size"]
        i = col["next"]
    if used or not 0 < offset == record["size"] <= 8191:
        raise ValueError("inconsistent table stride or columns")
    return offset, fields, columns


def borrowed_array(capture, record):
    """Rebuild the single field of a growing array passed by reference.

    The reference points to the array header, so the array is field zero of
    a record without a declaration. Parameters stand for that field.
    """
    nodes = {n["id"]: n for n in capture["nodes"]}
    tokens = {t["id"]: t["text"] for t in capture["tokens"]}
    types = {item["id"]: item for item in capture.get("components", [])}
    ref, array = types.get(record["id"]), types.get(record["element"])
    item = types.get(array["element"]) if array else None
    if (not ref or not item or tuple(ref[k] for k in ("kind", "element", "size", "storage", "tail", "length_storage"))
            != (7, array["id"], 4, 0, -1, -1) or ref["flags"] not in (0, 4) or array["kind"] != 5):
        raise ValueError("invalid reference to a growing array")
    name = tokens[nodes[item["declaration"]]["token"]] if item["kind"] == 8 else TYPES.get(item["id"], ("",))[0]
    # A symbol is a number and a field is a node, so this key matches neither.
    field = ("array", array["id"])
    enlarged = "collected" in capture["functions"][0] and not ref["flags"]
    views = {}
    for fn in capture["functions"]:
        params = siblings(nodes[fn["root"]]["first"], nodes)
        if array_pair(fn):
            # Only the first descriptor carries "others". The two
            # arguments can share a type, but not a witness of a write.
            params = [params[0 if "others" in record else 1]]
        for param in params:
            borrow = types.get(param["type_id"], {})
            if borrow.get("kind") == 7 and borrow["element"] == array["id"]:
                views[param["symbol"]] = field, param["type_id"]
    expected = [{"ordinal": 0, "offset": 0, "type": array["id"], "name": "",
                 "table": table_layout(field, nodes, tokens, types, enlarged=enlarged, views=views, outer=array)}]
    if {**record, "observed": expected} != {
            "id": ref["id"], "name": ("const " if ref["flags"] else "") + name + "[>..]&",
            "element": array["id"], "declaration": -1, "bytes": 24, "fields": [array["id"]], "sizes": [24],
            "observed": record["observed"], **({"others": record["others"]} if "others" in record else {})}:
        raise ValueError("inconsistent growing array argument")
    return expected


def borrowed_number(capture, record):
    """Rebuild the single field of a number or a Boolean passed by exclusive reference.

    Only a function read one statement at a time may have such a parameter.
    """
    types = {item["id"]: item for item in capture.get("components", [])}
    ref, cell = types.get(record["id"]), record["element"]
    if (not ref or tuple(ref[k] for k in ("kind", "element", "size", "flags", "storage", "tail", "length_storage"))
            != (7, cell, 4, 0, 0, -1, -1) or "steps" not in (capture["functions"][0].get("emission") or {})):
        raise ValueError("invalid reference to a number")
    width = SCALAR_CELLS[cell]
    expected = [{"ordinal": 0, "offset": 0, "type": cell, "name": ""}]
    if record != {
            "id": ref["id"], "name": TYPES[cell][0] + "&", "element": cell, "declaration": -1, "bytes": width,
            "fields": [cell], "sizes": [width], "observed": expected,
            **({"others": record["others"]} if "others" in record else {})}:
        raise ValueError("inconsistent reference to a number")
    return expected


def visited_items(field, outer, record, nodes, tokens, views, bindings, changed):
    """The symbols that name an element in a loop over this table."""
    # A for-item declaration binds the element itself. Its source is
    # the loop iterable, so there is no index expression to follow.
    items = set()
    for loop in nodes.values():
        if loop["kind"] != 29 or loop["first"] < 0:
            continue
        source = nodes[loop["left"]]
        if source["kind"] != 21 or source["symbol"] != field:
            continue
        item = nodes[loop["first"]]
        symbol = item["symbol"]
        number = nodes.get(item["next"])
        if number is not None:
            # The visits also take the number of each row. The table can get
            # new rows elsewhere, but none while it is visited.
            if ((number["kind"], number["type_id"], number["right"], number["next"]) != (48, 5, -1, -1)
                    or grows_inside(loop, field, nodes, tokens, views)):
                raise ValueError("a visited table changes")
        elif grows_inside(loop, field, nodes, tokens, views):
            raise ValueError("a visited table changes")
        elif item["next"] != -1:
            raise ValueError("unknown number of a visited row")
        if (changed or source["type_id"] != outer["id"]
                or item["kind"] != 48 or item["type_id"] != record["id"] or item["flags"] or symbol < 0
                or symbol in bindings or symbol in items):
            raise ValueError("invalid table iteration binding")
        items.add(symbol)
    return items


def table_layout(field, nodes, tokens, types, writable=False, revision=False, record_owner=None, owners=(), rewritten=(),
                 rebuild=None, enlarged=False, views=None, outer=None, keyed=False, extended=False, looped=False, copied=False, queried=None,
                 stepped=False, entries=False, known=(), result=None):
    """Derive stride, offsets and column ordinals from archived declarations."""
    views = views or {}
    outer = outer or types[nodes[field]["type_id"]]
    if writable and (outer["kind"] != 7 or outer["flags"]):
        raise ValueError("expected an exclusive table reference")
    if (outer["kind"], outer["size"]) == (7, 4) and outer["flags"] in (0, 4):
        array = types[outer["element"]]
        if (array["kind"], array["array_kind"], array["size"], array["flags"], array["count"]) != (5, 3, 24, 0, -1):
            raise ValueError("invalid dynamic table")
        mode = "dynamic"
    elif (outer["kind"], outer["array_kind"], outer["size"], outer["flags"], outer["count"]) == (5, 3, 24, 0, -1):
        mode, array = "inline", outer
    elif ((outer["kind"], outer["size"], outer["array_kind"], outer["count"]) == (6, 8, 0 if outer["id"] == 12 else 5, -1)
          and outer["flags"] in (0, 4)):
        mode, array = ("slice" if outer["flags"] else "mutable"), outer
        if mode == "mutable" and types[outer["element"]]["kind"] != 8 and outer["element"] not in (4, 5, 8, 9):
            raise ValueError("invalid mutable row type")
    else:
        raise ValueError("invalid table reference")
    # A function with modelled loops has no loop that only grows an array.
    idle = idle_growth(nodes, tokens) if keyed and not looped and not known else ()
    # The helper of a slot write appends through its own parameter.
    append = extended or any(call["id"] not in idle for call in array_calls("push", nodes, tokens, field, views))
    record = types[array["element"]]
    if record["id"] == 6:
        if (mode not in ("inline", "dynamic") and outer["id"] != 12
                or tuple(record[k] for k in ("kind", "count", "flags", "size")) != (3, 8, 1, 1)
                or any(t["storage"] or t["tail"] != -1 or t["length_storage"] != -1
                       for t in (outer, array, record))):
            raise ValueError("invalid byte storage")
        if stepped and any(array_calls(k, nodes, tokens, field, views) for k in ("clear", "resize")):
            return {"mode": mode, "row": 6, "stride": 1, "fields": [], "clear": True,
                    "columns": [{"ordinal": 0, "offset": 0, "type": 6, "name": "value"}]}
        return {"mode": mode, "row": 6, "stride": 1, "fields": [], "columns": []}
    if record["id"] in (4, 5, 8, 9) or record["id"] == 1 and (stepped or outer["flags"] == 4):
        ty = record["id"]
        stride = element_bytes(ty)
        if (tuple(record[k] for k in ("kind", "count", "flags")) != TYPES[ty][2:]
                or record["size"] != stride
                or any(t["storage"] or t["tail"] != -1 or t["length_storage"] != -1
                       for t in (outer, array, record))):
            raise ValueError("invalid integer table storage")
        # A length query observes the header alone. Only an actual
        # element read permits a load at byte offset zero in each row.
        columns = []
        for index in nodes.values():
            if index["kind"] not in (22, 23):
                continue
            ref = nodes[index["left"]]
            base = nodes[ref["left"]] if ref["kind"] == 18 and ref["integer"] == 23 else ref
            if not field_access(base, field, views):
                continue
            if base["kind"] == 21 and base["type_id"] != outer["id"] or ref["type_id"] != array["id"]:
                raise ValueError("inconsistent integer table reference")
            if index["kind"] == 23:
                if mode != "inline" or ref["kind"] != 21:
                    raise ValueError("expected an embedded array view")
                if not integer_view_read(index, ty, nodes, tokens, types):
                    continue
            elif index["type_id"] != ty or nodes[index["right"]]["type_id"] not in (4, 5):
                raise ValueError("inconsistent integer table element")
            columns = [{"ordinal": 0, "offset": 0, "type": ty, "name": "value"}]
        # So does a loop that visits the elements.
        bindings = {n["symbol"] for n in nodes.values() if n["kind"] == 10 and n["right"] >= 0}
        if visited_items(field, outer, record, nodes, tokens, views, bindings, writable or revision):
            columns = [{"ordinal": 0, "offset": 0, "type": ty, "name": "value"}]
        # Taking the last element reads it, with or without a use.
        if any(True for _ in array_calls("pop", nodes, tokens, field, views)):
            if ty != 5 or mode != "dynamic":
                raise ValueError("expected a growing array of i64 numbers")
            columns = [{"ordinal": 0, "offset": 0, "type": ty, "name": "value"}]
        if keyed and append:
            element_stores(field, outer, ty, nodes, tokens, record_owner, owners, known=known)
            if mode != "inline":
                raise ValueError("expected an exclusive embedded integer table")
            if stepped and ty not in (4, 5):
                raise ValueError("unsupported scalar row write")
            return {"mode": mode, "row": ty, "stride": stride, "fields": [], "revise": True, "append" if stepped else "push": True,
                    "columns": [{"ordinal": 0, "offset": 0, "type": ty, "name": "value"}]}
        if entries:
            changed = entry_array(field, outer, mode, ty, nodes, tokens, types, record_owner, owners, views)
            layout = {"mode": mode, "row": ty, "stride": stride, "fields": [], "columns": columns}
            if changed:
                layout.update(grow=True, columns=[{"ordinal": 0, "offset": 0, "type": ty, "name": "value"}])
            return layout
        if stepped and array_fills(field, mode, ty, nodes, tokens, views):
            columns = [{"ordinal": 0, "offset": 0, "type": ty, "name": "value"}]
        elif enlarged_array(field, mode, ty, nodes, tokens, views):
            if append or outer["flags"]:
                raise ValueError("expected one kind of array update")
            return {"mode": mode, "row": ty, "stride": stride, "fields": [], "grow": True,
                    "columns": [{"ordinal": 0, "offset": 0, "type": ty, "name": "value"}]}
        if append:
            if ty not in (4, 5):
                raise ValueError("unsupported scalar row write")
            return {"mode": mode, "row": ty, "stride": stride, "fields": [], "grow" if enlarged else "append": True,
                    "columns": [{"ordinal": 0, "offset": 0, "type": ty, "name": "value"}]}
        layout = {"mode": mode, "row": ty, "stride": stride, "fields": [], "columns": columns}
        # The caller refuses a store to a table that is not listed as revised.
        if revision:
            borrowed = copied and mode == "dynamic" and not outer["flags"]
            if not element_stores(field, outer, ty, nodes, tokens, record_owner, owners, borrowed, known):
                raise ValueError("missing existing-element assignment")
            if mode != "inline" and not borrowed and not (stepped and mode == "mutable" and ty == 4) or not columns:
                raise ValueError("expected an exclusive embedded integer table")
            layout["revise"] = True
        return layout
    decl = nodes[record["declaration"]]
    if (record["kind"] != 8 or record["flags"] or decl["kind"] != 5
            or decl["flags"] & (1 << 43) or decl["type_id"] != record["id"]
            or decl["first"] != record["first"]
            or any(t["storage"] or t["tail"] != -1 or t["length_storage"] != -1
                   for t in (outer, array, record))):
        raise ValueError("invalid row type")
    used = set()
    bindings = {n["symbol"]: n for n in nodes.values() if n["kind"] == 10 and n["right"] >= 0}
    items = visited_items(field, outer, record, nodes, tokens, views, bindings, writable or revision)
    for node in nodes.values():
        if (whole := copied_index(node, nodes)) and whole["type_id"] == record["id"]:
            ref = nodes[whole["left"]]
            if field_access(nodes[ref["left"]] if ref["kind"] == 18 else ref, field, views):
                used.update(n["id"] for n in siblings(record["first"], nodes))
        if node["kind"] != 21:
            continue
        name = nodes[node["left"]]
        if name["kind"] == 17 and name["symbol"] in items:
            if name["type_id"] != record["id"]:
                raise ValueError("inconsistent table iteration item")
            used.add(node["symbol"])
            continue
        index = indexed_base(node, nodes, bindings, types, None if stepped or node["id"] in known else writable, stepped)
        if index is None:
            continue
        ref = nodes[index["left"]]
        base = nodes[ref["left"]] if ref["kind"] == 18 else ref
        if field_access(base, field, views):
            if index["type_id"] != record["id"] or base["kind"] == 21 and base["type_id"] != outer["id"]:
                raise ValueError("inconsistent table element")
            used.add(node["symbol"])
    placed = []
    if revision and (stepped or keyed and copied):
        placed = placed_rows(field, outer, record, nodes, tokens, record_owner, owners, copies=not stepped, known=known)
    # A constructor fills the whole packed row. A truncation alone needs no columns.
    if stepped:
        declared = [c["id"] for c in siblings(record["first"], nodes)]
        if any(array_fills(field, mode, record["id"], nodes, tokens, views, declared)):
            used.update(declared)
    every = append or bool(placed) or returned_row(result, field, outer, record, nodes, record_owner)
    offset, fields, columns = row_columns(record, used, every, nodes, tokens, types, local=stepped)
    layout = {"mode": mode, "row": record["id"], "stride": offset, "fields": fields, "columns": columns}
    if append and enlarged:
        # The caller searches a list in this table, appends one row and
        # keeps the receiver, so the header moves with the record.
        if mode != "inline" or outer["flags"] or writable or revision:
            raise ValueError("expected a table embedded in the exclusive receiver")
        layout["grow"] = True
    elif append:
        layout["append"] = True
    if rebuild:
        # The entry resets one table to default rows. Both updated tables
        # stay behind their dynamic header.
        layout.update(rebuilt_array(field, record, outer, nodes, tokens, record_owner, owners))
    if revision:
        # The regular revision runner returns the table alone. A mutable
        # slice runs in the record frame and may also update scalar fields.
        if append and not rebuild and not stepped or outer["flags"] or mode not in ("dynamic", "inline", "mutable"):
            raise ValueError("expected an exclusive fixed-length table")
        # A local accumulator can precede the call. Exclude only a
        # checked local name, never a field or indexed assignment.
        locals_ = {n["symbol"] for n in nodes.values() if n["kind"] == 10 and n["flags"] & 1}
        stores = [n for n in nodes.values() if n["kind"] == 36
                  and not (nodes[n["left"]]["kind"] == 17 and nodes[n["left"]]["symbol"] in locals_)]
        if keyed:
            # Other tables and scalars of the record change too. Each table
            # checks the stores that go through its own field.
            stores = [n for n in stores if stores_column(n, field, nodes) and n["id"] not in placed]
        if queried:
            beside = writer_stores(queried, nodes)
            stores = [n for n in stores if n["id"] not in beside]
        changed = bool(placed)
        for action in stores:
            if action["id"] in known:
                changed = True
                continue
            member = nodes[action["left"]]
            index = stored_row(member, nodes) if stepped else nodes[member["left"]]
            if rebuild and member["symbol"] == rebuild:
                one = nodes[action["right"]]
                if (not receiver_member(member, nodes, record_owner, owners) or action["symbol"] != -1
                        or (action["integer"], tokens[action["token"]]) != (26, "+=") or member["type_id"] != 5
                        or (one["kind"], one["integer"], one["type_id"]) != (12, 1, 5)):
                    raise ValueError("invalid count of indexed rows")
                continue
            if mode == "mutable" and index["kind"] == 18:
                if (not record_owner or not receiver_member(member, nodes, record_owner, owners)
                        or action["symbol"] != -1 or action["integer"] != 36 or tokens[action["token"]] != "="
                        or member["type_id"] not in (1, 5, 6, 9)
                        or member["type_id"] != nodes[action["right"]]["type_id"]):
                    raise ValueError("invalid record assignment beside a slice")
                continue
            base = nodes[index["left"]]
            header = nodes[base["left"]] if base["kind"] == 18 else base
            if header["kind"] == 21 and header["symbol"] != field and header["symbol"] in rewritten:
                # Another listed table, whose own layout checks this store.
                continue
            # An i32 value may be stored in an i64 column. The capture
            # makes this sign extension explicit.
            types_ = member["type_id"], nodes[action["right"]]["type_id"]
            plain = (action["integer"] == 36 and tokens[action["token"]] == "="
                      and (types_ in ((4, 4), (5, 5), (8, 8), (5, 4)) or keyed and types_ in ((1, 1), (2, 2))))
            step = ((action["integer"], tokens[action["token"]], member["type_id"]) in
                    ((26, "+=", 5), (32, "|=", 6), (27, "-=", 5), (26, "+=", 4), (27, "-=", 4))
                    and member["type_id"] == nodes[action["right"]]["type_id"])
            narrow = (action["integer"] == 36 and tokens[action["token"]] == "=" and member["type_id"] == 4
                      and negated_literal(nodes[action["right"]], nodes, tokens))
            if (action["symbol"] != -1 or member["kind"] != 21 or member["symbol"] not in fields
                    or not (plain or step or narrow or flag_store(action, member, index, nodes, tokens)
                            or flag_union(action, member, index, nodes, tokens)
                            or flag_clear(action, member, index, nodes, tokens))
                    or index["kind"] != 22 or header["kind"] != 21 or header["symbol"] != field):
                raise ValueError("invalid existing-row assignment")
            if (keyed or mode == "mutable") and (not record_owner or not receiver_member(header, nodes, record_owner, owners)):
                raise ValueError("invalid slice receiver")
            changed = True
        if not changed:
            raise ValueError("missing existing-row assignment")
        layout["revise"] = True
    return layout


def row_slice(capture, kind):
    """Rebuild a parameter's row layout and observed columns from the archived declarations."""
    nodes = {n["id"]: n for n in capture["nodes"]}
    tokens = {t["id"]: t["text"] for t in capture["tokens"]}
    types = {t["id"]: t for t in capture["components"]}
    outer = types[kind]
    record = types[outer["element"]]
    decl = nodes[record["declaration"]]
    if (tuple(outer[k] for k in ("kind", "array_kind", "size", "flags", "count")) != (6, 5, 8, 4, -1)
            or record["kind"] != 8 or record["flags"] or decl["kind"] != 5 or decl["flags"] & (1 << 43)
            or decl["type_id"] != record["id"] or decl["first"] != record["first"]
            or any(t["storage"] or t["tail"] != -1 or t["length_storage"] != -1 for t in (outer, record))):
        raise ValueError("invalid record slice layout")
    formals = {n["symbol"] for n in nodes.values() if n["kind"] == 4 and n["type_id"] == kind}
    bindings = {n["symbol"]: n for n in nodes.values() if n["kind"] == 10 and n["right"] >= 0}
    # A loop over the slice binds each row itself, and maybe its position.
    items = set()
    for loop in nodes.values():
        if loop["kind"] == 29 and loop["first"] >= 0 and nodes[loop["left"]]["kind"] == 17 and nodes[loop["left"]]["symbol"] in formals:
            item = nodes[loop["first"]]
            names = [item] + ([nodes[item["next"]]] if item["next"] >= 0 else [])
            symbols = [n["symbol"] for n in names]
            if (nodes[loop["left"]]["type_id"] != kind or item["type_id"] != record["id"] or names[-1]["next"] != -1
                    or any(n["kind"] != 48 or n["flags"] or n["symbol"] < 0 for n in names)
                    or any(n["type_id"] != 5 for n in names[1:]) or len({*symbols}) != len(symbols)
                    or {*symbols} & (items | {*bindings} | formals)):
                raise ValueError("invalid slice iteration binding")
            items.add(item["symbol"])
    used = set()
    for node in nodes.values():
        if node["kind"] == 21 and nodes[node["left"]]["kind"] == 17 and nodes[node["left"]]["symbol"] in items:
            if nodes[node["left"]]["type_id"] != record["id"]:
                raise ValueError("inconsistent slice iteration item")
            used.add(node["symbol"])
        elif node["kind"] == 21 and (index := indexed_base(node, nodes, bindings, types)):
            base = nodes[index["left"]]
            if base["kind"] == 17 and base["symbol"] in formals:
                if base["type_id"] != kind or index["type_id"] != record["id"]:
                    raise ValueError("inconsistent slice element")
                used.add(node["symbol"])
    stride, fields, columns = row_columns(record, used, False, nodes, tokens, types)
    return {"id": kind, "name": f"const {tokens[decl['token']]}[:]",
            "table": {"mode": "slice", "row": record["id"], "stride": stride, "fields": fields, "columns": columns}}


def flag_union(action, member, index, nodes, tokens):
    """A read/modify/write on an i64 column reads the row index twice, so it must be a name."""
    return (action["integer"] == 32 and tokens[action["token"]] == "|="
            and member["type_id"] == nodes[action["right"]]["type_id"] == 5
            and nodes[index["right"]]["kind"] == 17)


def negated_literal(value, nodes, tokens):
    """A literal such as -1 that is stored in an i32 field but keeps its i64 type."""
    if (value["kind"], value["integer"], value["type_id"], tokens[value["token"]]) != (18, 22, 5, "-"):
        return False
    digits = nodes[value["left"]]
    return digits["kind"] == 12 and digits["type_id"] == 5 and 0 < digits["integer"] <= 1 << 31


def scalar_store(action, member, nodes, tokens):
    """A built-in assignment to a scalar field, with the operators the projection models."""
    op, ty = tokens[action["token"]], member["type_id"]
    if action["symbol"] != -1:
        return False
    if op == "--":
        return ty in (5, 9) and action["right"] == -1
    if op == "++":
        return ty == 5 and action["right"] == -1 and action["integer"] == 34
    if action["right"] == -1:
        return False
    if (op, ty, action["integer"]) == ("=", 4, 36) and negated_literal(nodes[action["right"]], nodes, tokens):
        return True
    if nodes[action["right"]]["type_id"] != ty:
        return False
    return (op == "=" and action["integer"] == 36 and ty in (1, 4, 5, 6, 9)
            or op == "+=" and action["integer"] == 26 and ty in (4, 5, 9)
            or op == "-=" and action["integer"] == 27 and ty == 4
            or op == "^=" and action["integer"] == 33 and ty == 9
            or op == "-=" and ty in (5, 9))


def record_probe(root, nodes, loops):
    """The one loop of a record update moves an i64 cursor over the rows of a table."""
    probe = root.get("probe")
    if type(probe) is not dict or set(probe) != {"loop", "cursor"} or loops != [probe["loop"]] or root["stores"] != [0]:
        return False
    loop, seed = nodes[probe["loop"]], nodes[probe["cursor"]]
    read = nodes[nodes[loop["left"]]["left"]]
    moves = [n["id"] for n in nodes.values() if n["kind"] == 36 and nodes[n["left"]]["kind"] == 17]
    last = nodes[nodes[loop["right"]]["first"]]
    for _ in nodes:
        if last["next"] == -1:
            break
        last = nodes[last["next"]]
    return (loop["kind"] == 28 and seed["kind"] == 10 and seed["flags"] & 1 and seed["type_id"] == 5
            and seed["next"] == loop["id"] and read["kind"] == 22 and nodes[read["right"]]["kind"] == 17
            and nodes[read["right"]]["symbol"] == seed["symbol"] and moves == [last["id"]]
            and nodes[last["left"]]["symbol"] == seed["symbol"])


def stored_fields(capture):
    """Bind every assignment to one of several exclusive records.

    Return the declarations of all table fields with a changed row.
    """
    nodes = {n["id"]: n for n in capture["nodes"]}
    tokens = {t["id"]: t["text"] for t in capture["tokens"]}
    root = capture["functions"][0]
    made = root.get("row_constructor", {"item": -1, "declaration": -1})
    if (type(made) is not dict or set(made) != {"item", "declaration"}
            or "row_constructor" in root and nodes[made["item"]]["type_id"] != nodes[made["declaration"]]["type_id"]):
        raise ValueError("invalid constructed row of an exclusive record")
    projected = root["projected"]
    records = [projected, *projected.get("others", [])]
    owners = {i: set() for i in root["stores"]}
    for fn in capture["functions"]:
        i = nodes[fn["root"]]["first"]
        while i != -1:
            for position, symbols in owners.items():
                if nodes[i]["kind"] == 4 and nodes[i]["type_id"] == records[position]["id"]:
                    symbols.add(nodes[i]["symbol"])
            i = nodes[i]["next"]
    names = {n["symbol"] for n in nodes.values() if n["kind"] == 10 and n["flags"] & 1}
    links = ("first", "left", "right", "third", "next")
    bodies, writers = {}, {nodes[root["root"]]["symbol"]}
    for fn in capture["functions"]:
        pending, body = [nodes[fn["root"]][key] for key in links[:-1]], []
        while pending:
            i = pending.pop()
            if i in nodes:
                body.append(nodes[i])
                pending.extend(nodes[i][key] for key in links)
        symbol = nodes[fn["root"]]["symbol"]
        bodies[symbol] = body
        if any(n["kind"] == 36 and nodes[n["left"]]["kind"] != 17 for n in body):
            writers.add(symbol)
    # A helper that only reads may scan a slice with its own counter. One
    # that writes, also through another function, may not repeat the write.
    for _ in bodies:
        writers |= {s for s, body in bodies.items() if any(n["kind"] == 20 and n["symbol"] in writers for n in body)}
    loops = [n["id"] for s in writers for n in bodies[s] if n["kind"] in (28, 29, 30)]
    if loops and not record_probe(root, nodes, loops):
        raise ValueError("unsupported loop over several exclusive records")

    def owned(member):
        return any(receiver_member(member, nodes, records[i], symbols) for i, symbols in owners.items())

    changed, written = set(), set()
    for action in nodes.values():
        if action["kind"] != 36:
            continue
        member = nodes[action["left"]]
        if member["kind"] == 17 and member["symbol"] in names:
            continue
        if action["symbol"] != -1 or member["kind"] not in (21, 22):
            raise ValueError("invalid assignment to an exclusive record")
        # The element of an integer table is its own row.
        element = member["kind"] == 22
        index = member if element else nodes[member["left"]]
        if index["kind"] == 18:
            if not scalar_store(action, member, nodes, tokens) or not owned(member):
                raise ValueError("invalid field assignment to an exclusive record")
            continue
        base = nodes[index["left"]]
        header = nodes[base["left"]] if base["kind"] == 18 else base
        plain = (action["integer"] == 36 and tokens[action["token"]] == "="
                 and member["type_id"] == nodes[action["right"]]["type_id"])
        item = nodes.get(action["right"], {})
        # Only an update of a single record can store a whole row or merge
        # a value of the column's type.
        single = len(records) == 1 and (
            element and plain and item["kind"] == 26 and made["item"] == item["id"]
            or nodes[index["right"]]["kind"] == 17 and member["type_id"] == item["type_id"]
            and (action["integer"], tokens[action["token"]], member["type_id"]) in ((32, "|=", 8), (26, "+=", 4)))
        if (index["kind"] != 22 or header["kind"] != 21 or not owned(header)
                or not (single or plain and member["type_id"] in (4, 5, 6, 8)
                        or flag_store(action, member, index, nodes, tokens)
                        or flag_union(action, member, index, nodes, tokens))):
            raise ValueError("invalid row assignment to an exclusive record")
        changed.add(header["symbol"])
    return changed


def audit_built(capture):
    """Rebuild the layout of a returned record from its archived declaration."""
    root = capture["functions"][0]
    built = root["built"]
    nodes = {n["id"]: n for n in capture["nodes"]}
    tokens = {t["id"]: t["text"] for t in capture["tokens"]}
    item = next((t for t in capture.get("components", []) if t["id"] == built.get("id")), None)
    sizes = {1: 1, 4: 4, 5: 8, 6: 1, 8: 4, 9: 8}
    decl = nodes.get(item["declaration"]) if item else None
    if (not decl or item["kind"] != 8 or item["flags"] or decl["kind"] != 5 or decl["flags"] & (1 << 43)
            or decl["type_id"] != item["id"] or decl["first"] != item["first"]):
        raise ValueError("invalid returned record")
    fields, types, offsets, size, at = [], [], [], 0, item["first"]
    while at != -1:
        field = nodes.get(at)
        if not field or field["kind"] != 6 or field["type_id"] not in sizes or field["integer"] != size:
            raise ValueError("invalid field layout in a returned record")
        fields.append(field["id"])
        types.append(field["type_id"])
        offsets.append(size)
        size += sizes[field["type_id"]]
        at = field["next"]
    literals = [{"item": n["id"], "declaration": decl["id"]} for n in capture["nodes"]
                if n["kind"] == 26 and n["type_id"] == item["id"]]
    expected = {"name": tokens[decl["token"]], "id": item["id"], "declaration": decl["id"], "fields": fields,
                "types": types, "offsets": offsets, "bytes": size}
    # A changeable copy lives in the frame until the function returns it.
    drafts = [n["id"] for n in capture["nodes"] if n["kind"] == 10 and n["type_id"] == item["id"]]
    if drafts:
        expected["local"], = drafts
    if (not fields or item["size"] != size
            or repr({k: v for k, v in built.items() if k != "literals"}) != repr(expected)
            or sorted(built.get("literals", []), key=lambda x: x["item"]) != sorted(literals, key=lambda x: x["item"])):
        raise ValueError("invalid layout of a returned record")
    # Nothing may write beside it, and only the checked function returns one.
    if (root["results"] != [item["id"]] or not only_reads(capture["functions"])
            or any("built" in fn for fn in capture["functions"][1:]) or "walk" in root or "walks" in root):
        raise ValueError("expected no writes beside a returned record")


def embedded_record(capture, parent, ordinal, components, nodes, tokens):
    """Rebuild the layout of a record stored in a field of an exclusive parent."""
    field = nodes[parent["fields"][ordinal]]
    item = components[field["type_id"]]
    saved, = [f.get("record") for f in parent["observed"] if f["ordinal"] == ordinal]
    if saved is None:
        raise ValueError("missing layout of an embedded record")
    ref = components[saved["id"]]
    decl = nodes[item["declaration"]]
    borrows = [n for n in nodes.values() if n["kind"] == 18 and n["integer"] == 49
               and nodes[n["left"]]["kind"] == 21 and nodes[n["left"]]["symbol"] == field["id"]]
    used = [n for n in nodes.values() if n["kind"] == 21 and n["symbol"] == field["id"]]
    if (item["flags"] or item["storage"] or decl["kind"] != 5 or decl["type_id"] != item["id"]
            or decl["first"] != item["first"] or decl["flags"] & (1 << 43) or "frame_offsets" in parent
            or item["id"] == parent["element"] or read_only(parent)
            or tuple(ref[k] for k in ("kind", "element", "size", "flags", "storage")) != (7, item["id"], 4, 0, 0)
            or saved["element"] != item["id"] or saved["declaration"] != decl["id"]
            or saved["name"] != tokens[decl["token"]] + "&"
            or saved["bytes"] != item["size"] or item["size"] != parent["sizes"][ordinal]
            or len(borrows) != len(used) or any(n["type_id"] != ref["id"] for n in borrows)):
        raise ValueError("invalid embedded record")
    observed = projected_fields(capture, saved)
    if not observed or any(f["type"] not in TYPES for f in observed):
        raise ValueError("expected scalar fields of an embedded record")
    return {**saved, "observed": observed}


def inner_tables(record, ordinal, start, components, nodes, tokens, reading):
    """Rebuild the const tables read through a record stored in the parent."""
    field = nodes[record["fields"][ordinal]]
    item = components[field["type_id"]]
    decl = nodes[item["declaration"]]
    if (item["flags"] or item["storage"] or decl["kind"] != 5 or decl["type_id"] != item["id"]
            or decl["first"] != item["first"] or decl["flags"] & (1 << 43) or item["id"] == record["element"]
            or not reading and read_only(record)):
        raise ValueError("invalid embedded record")
    found = []
    offset = position = 0
    at = item["first"]
    while at != -1:
        node = nodes[at]
        outer = components[node["type_id"]]
        if node["kind"] != 6 or node["integer"] != offset or outer["size"] <= 0:
            raise ValueError("invalid embedded field layout")
        reads = [n for n in nodes.values() if n["kind"] == 21 and n["symbol"] == at]
        if reads:
            if (any(nodes[n["left"]]["kind"] != 21 or nodes[n["left"]]["symbol"] != field["id"]
                    or n["type_id"] != outer["id"] for n in reads)
                    or outer["kind"] != 7 or outer["flags"] != 4 or outer["size"] != 4
                    or any(n["kind"] == 36 and stores_column(n, at, nodes) for n in nodes.values())):
                raise ValueError("expected reads of a borrowed const table")
            found.append({"ordinal": len(record["fields"]) + position, "offset": start + offset,
                          "type": outer["id"], "name": f"{tokens[field['token']]}.{tokens[node['token']]}",
                          "through": ordinal, "table": table_layout(at, nodes, tokens, components)})
        offset += outer["size"]
        position += 1
        at = node["next"]
    uses = [n for n in nodes.values() if n["kind"] == 21 and n["symbol"] == field["id"]]
    inner = {n["left"] for n in nodes.values() if n["kind"] == 21}
    if offset != item["size"] or not found or any(n["id"] not in inner for n in uses):
        raise ValueError("invalid read of an embedded record")
    return found


def referenced_fields(capture, record, ordinal, start, components, nodes, tokens):
    """Rebuild the fields read through a reference that the parent stores."""
    field = nodes[record["fields"][ordinal]]
    ref = components[field["type_id"]]
    if (tuple(ref[k] for k in ("kind", "size", "storage")) != (7, 4, 0) or ref["flags"] not in (0, 4)
            or not capture["functions"][0]["results"]):
        raise ValueError("invalid stored reference")
    item = components[ref["element"]]
    decl = nodes[item["declaration"]]
    root = bool(decl["flags"] & (1 << 43))
    if (item["kind"] != 8 or item["flags"] or item["storage"] or decl["kind"] != 5 or decl["type_id"] != item["id"]
            or decl["first"] != item["first"]):
        raise ValueError("invalid record behind a stored reference")
    uses = {n["id"]: n for n in nodes.values() if n["kind"] == 21 and n["symbol"] == field["id"]}
    borrows = {n["id"] for n in nodes.values() if n["kind"] == 18 and n["integer"] == 23 and n["left"] in uses}
    reads = [n for n in nodes.values() if n["kind"] == 21 and n["left"] in borrows]
    parents = [nodes[n["left"]] for n in uses.values()]
    if (any(n["type_id"] != ref["id"] for n in uses.values())
            or any(n["kind"] != 18 or n["integer"] != 23 or n["type_id"] != record["element"] for n in parents)
            or any(nodes[b]["type_id"] != item["id"] for b in borrows)
            or {nodes[b]["left"] for b in borrows} != set(uses) or {n["left"] for n in reads} != borrows):
        raise ValueError("invalid read through a stored reference")
    if any(n["kind"] == 36 and nodes[n["left"]]["kind"] != 17 for n in nodes.values()):
        raise ValueError("assignment beside a stored reference")
    found = []
    offset = position = 0
    at = item["first"]
    while at != -1:
        node = nodes[at]
        outer = components[node["type_id"]]
        if root:
            offset += -offset % component_alignment(outer, nodes)
        if node["kind"] != 6 or node["integer"] != (4 * position if root else offset) or outer["size"] <= 0:
            raise ValueError("invalid field layout behind a stored reference")
        mine = [n for n in reads if n["symbol"] == at]
        if mine:
            ty = outer["id"]
            info = {"ordinal": len(record["fields"]) + position, "offset": offset, "type": ty,
                    "name": f"{tokens[field['token']]}.{tokens[node['token']]}", "through": ordinal,
                    "reference": {"id": ref["id"], "offset": start}}
            if any(n["type_id"] != ty for n in mine):
                raise ValueError("invalid read through a stored reference")
            if ty not in TYPES:
                info["table"] = table_layout(at, nodes, tokens, components)
            elif outer["size"] != {1: 1, 4: 4, 6: 1, 8: 4, 5: 8, 9: 8}.get(ty):
                raise ValueError("unsupported projected field width")
            found.append(info)
        offset += outer["size"]
        position += 1
        at = node["next"]
    if not found or len(found) != len({n["symbol"] for n in reads}):
        raise ValueError("invalid read through a stored reference")
    return found


def audit_variables(capture, record):
    """Check that the module variables lie apart, in the order of their declarations.

    Their sizes and addresses follow from the checked rows, which the replay
    and the module check read again.
    """
    end = 0
    offsets, sizes = record["frame_offsets"], record["sizes"]
    known = [i for i, at in enumerate(offsets) if at is not None]
    if record["variables"] is not True or known != list(range(len(known))) or not (
            len(offsets) == len(sizes) == len(record["fields"]) == len(set(record["fields"]))):
        raise ValueError("invalid module variables")
    for i in known:
        if type(offsets[i]) is not int or type(sizes[i]) is not int or offsets[i] < end or sizes[i] <= 0:
            raise ValueError("overlapping module variables")
        end = offsets[i] + sizes[i]
    if record["bytes"] != end or any(f["offset"] != offsets[f["ordinal"]] for f in record["observed"]):
        raise ValueError("inconsistent module variables")
    entry = capture["functions"][0]
    if entry.get("projected", {}).get("id") != record["id"] or entry["params"][0] != record["id"]:
        raise ValueError("the module variables are not the first parameter")


def keyed_tables(function, record):
    """The fields of this record whose tables the function stores to. Another record can use the same ordinals."""
    keys, records = function.get("keyed", []), projected_records(function)
    if keys and len(records) > 1:
        chosen = function.get("receiver")
        written = [r for i, r in enumerate(records) if (not read_only(r) if chosen is None else i == chosen)]
        return keys if [r["id"] for r in written] == [record["id"]] else []
    return keys


def projected_fields(capture, record, stored=None):
    """Check all field extents and rebuild the ordered set of member reads."""
    if record["declaration"] == -1:
        if stored is not None:
            raise ValueError("unsupported write to a growing array argument")
        if record["element"] in SCALAR_CELLS:
            return borrowed_number(capture, record)
        return borrowed_array(capture, record)
    nodes = {n["id"]: n for n in capture["nodes"]}
    tokens = {t["id"]: t["text"] for t in capture["tokens"]}
    decl = nodes[record["declaration"]]
    root = bool(decl["flags"] & (1 << 43))
    components = {item["id"]: item for item in capture.get("components", [])}
    if (decl["kind"] != 5 or decl["type_id"] != record["element"]
            or root != ("frame_offsets" in record)):
        raise ValueError("invalid projected record declaration")
    expected = []
    offset = 0
    offsets = []
    widest = 4
    current = decl["first"]
    views = array_views(capture, nodes, components)
    followed = {n["id"] for n in nodes.values() if n["kind"] == 21 and nodes[n["left"]]["kind"] == 18
                and nodes[nodes[n["left"]]["left"]]["kind"] == 21}
    # The record behind a stored reference may have the type of a parameter.
    used = {n["symbol"] for n in nodes.values() if n["kind"] == 21 and n["id"] not in followed}
    # A copy of a whole record into the result reads every field.
    built = capture["functions"][0].get("built")
    if built and record["element"] == built["id"]:
        owners = {n["left"] for n in nodes.values() if n["kind"] == 21}
        local = nodes[built["local"]]["symbol"] if "local" in built else None
        if any(n["kind"] in (17, 18) and n["type_id"] == built["id"] and n["id"] not in owners
               and n["symbol"] != local for n in nodes.values()):
            used |= set(record["fields"])
    # So does a record passed by value that becomes a whole row.
    if by_value(record) and "steps" in (capture["functions"][0].get("emission") or {}):
        owners = {n["left"] for n in nodes.values() if n["kind"] == 21}
        if any(n["kind"] == 17 and n["type_id"] == record["id"] and n["id"] not in owners for n in nodes.values()):
            used |= set(record["fields"])
    used |= {field for field, _ in views.values()}
    through = {nodes[n["left"]]["symbol"] for n in nodes.values()
               if n["kind"] == 21 and nodes[n["left"]]["kind"] == 21} & set(record["fields"])
    reading = read_through(capture["functions"])
    if len(through) > 1 or through and "keyed" not in capture["functions"][0] and not reading:
        raise ValueError("unsupported tables of embedded records")
    referenced = {nodes[nodes[nodes[i]["left"]]["left"]]["symbol"] for i in followed} & set(record["fields"])
    if len(referenced) + len(through) > 1 or referenced and stored is not None:
        raise ValueError("unsupported fields behind stored references")
    flat = []
    variables = "variables" in record
    if variables:
        audit_variables(capture, record)
        if through or referenced:
            raise ValueError("unsupported part of a module variable")
    for i, (field, size) in enumerate(zip(record["fields"], record["sizes"], strict=True)):
        if variables:
            # Only the rows of the variables that the function uses are kept.
            if field not in used:
                continue
            offset, current = record["frame_offsets"][i], field
        node = nodes[field]
        if (node["kind"] != 6 or field != current or node["integer"] != (i * 4 if root else offset)
                or type(size) is not int or size <= 0):
            raise ValueError("invalid projected field layout")
        if root:
            item = components[node["type_id"]]
            if size != item["size"]:
                raise ValueError("root component size mismatch")
            align = component_alignment(item, nodes)
            if variables and offset % align:
                raise ValueError("misaligned module variable")
            offset += -offset % align
            widest = max(widest, align)
            offsets.append(offset)
        if field in through:
            if components[node["type_id"]]["size"] != size:
                raise ValueError("invalid embedded record")
            flat = inner_tables(record, i, offset, components, nodes, tokens, reading)
        elif field in referenced:
            if components[node["type_id"]]["size"] != size:
                raise ValueError("invalid stored reference")
            flat = referenced_fields(capture, record, i, offset, components, nodes, tokens)
        elif field in used:
            ty = node["type_id"]
            info = {"ordinal": i, "offset": offset, "type": ty, "name": tokens[node["token"]]}
            if ty not in TYPES and components[ty]["kind"] == 8:
                info["record"] = embedded_record(capture, record, i, components, nodes, tokens)
            elif ty not in TYPES or ty == 12:
                writable = capture["functions"][0].get("link") == "chain"
                entry = capture["functions"][0]
                stepped = i in stepped_revisions(capture, record)
                keyed = stepped or i in keyed_tables(entry, record)
                rebuild = entry.get("rebuild")
                rewrites = [rebuild["table"], rebuild["rows"]] if rebuild else entry.get("rewrites") or []
                revision = entry.get("revision") == i or keyed or i in rewrites
                owners = {nodes[nodes[fn["root"]]["first"]]["symbol"] for fn in capture["functions"]
                          if rebuild and fn.get("projected", {}).get("id") == record["id"]}
                if stepped:
                    # A function that is called can store through its parameter too.
                    owners |= {n["symbol"] for fn in capture["functions"]
                               for n in siblings(nodes[fn["root"]]["first"], nodes)
                               if n["kind"] == 4 and n["type_id"] == record["id"]}
                elif keyed or revision and components[ty]["kind"] == 6:
                    for fn in capture["functions"]:
                        # A loop can write a record that stands behind others.
                        beside = "loops" in entry and i in keyed_tables(fn, record)
                        if (fn.get("revision") != i and i not in fn.get("keyed", [])
                                or fn.get("projected", {}).get("id") != record["id"] and not beside):
                            continue
                        param = nodes[nodes[fn["root"]]["first"]]
                        if beside:
                            param = next((n for n in siblings(param["id"], nodes) if n["type_id"] == record["id"]), param)
                        if param["kind"] != 4 or param["type_id"] != record["id"]:
                            raise ValueError("invalid slice parameter")
                        owners.add(param["symbol"])
                if "placed" in entry:
                    owners = record_owners(capture, record, nodes)
                extended = capture["functions"][0].get("extension", {}).get("table") == i
                info["table"] = table_layout(field, nodes, tokens, components, writable, revision, record, owners,
                                             [record["fields"][k] for k in rewrites],
                                             rebuild and record["fields"][rebuild["count"]],
                                             "resized" in entry, views, keyed=keyed, extended=extended,
                                             looped="loops" in entry, copied=loop_writer(capture["functions"]), stepped="steps" in (entry.get("emission") or {}),
                                             entries="placed" in entry, known=known_statements(capture, nodes),
                                             result=entry if "built" in entry and "loops" in entry else None,
                                             queried=capture if entry.get("emission", {}).get("record") is not None else None)
                # List updates and writers of several records check their own stores and table roles.
                if (not entry.get("link") and "stores" not in entry
                        and not info["table"].keys() & {"revise", "append", "grow"}
                        and any(n["kind"] == 36 and stores_column(n, field, nodes) for n in nodes.values())):
                    raise ValueError("unlisted existing-row assignment")
                if stored is not None:
                    # A written record holds its tables behind exclusive
                    # headers. Appends need a different machine, and so do
                    # bytes unless they are only stored, one per row.
                    table = info["table"]
                    if table["mode"] not in ("dynamic", "mutable") or table.get("append"):
                        raise ValueError("unsupported table in a written record")
                    if field in stored:
                        if components[ty]["flags"]:
                            raise ValueError("expected an exclusive table")
                        table["revise"] = True
                        if table["row"] == 6:
                            table["columns"] = [{"ordinal": 0, "offset": 0, "type": 6, "name": "value"}]
                    elif table["row"] == 6:
                        raise ValueError("unsupported table in a written record")
                if size != components[ty]["size"]:
                    raise ValueError("inconsistent table field size")
                if extended and "row" in capture["functions"][0]["extension"]:
                    info["table"].update(append=True, revise=True)
                elif extended:
                    table = info["table"]
                    whole = components[table["row"]]["kind"] == 8
                    if (table["mode"] != "dynamic" or components[ty]["flags"] or not whole and table["row"] != slots.ITEM
                            or set(table) - {"append"} != {"mode", "row", "stride", "fields", "columns"}
                            or whole and any(c["type"] not in (1, slots.ITEM) for c in table["columns"])):
                        raise ValueError("invalid slot table")
                    table.update(append=True, revise=True)
                    if not whole:
                        table["columns"] = [{"ordinal": 0, "offset": 0, "type": slots.ITEM, "name": "value"}]
            elif size != {1: 1, 4: 4, 6: 1, 8: 4, 5: 8, 9: 8}.get(ty):
                raise ValueError("unsupported projected field width")
            expected.append(info)
        offset += size
        current = node["next"]
    if variables:
        if expected != record["observed"]:
            raise ValueError("inconsistent module variables")
        return expected
    if root:
        offset += -offset % widest
        if offsets != record["frame_offsets"]:
            raise ValueError("inconsistent root frame offsets")
    if current != -1 or offset != record["bytes"] or expected + flat != record["observed"]:
        raise ValueError("inconsistent projected record fields")
    return expected + flat


def audit_offset_writer(nodes, types, fn, declared):
    """Check a helper that writes a number into its caller's scratch bytes.

    It may change only the bytes and the offset that it is passed, and every
    call has to pass a local array and a local number. Returns its stores.
    """
    data, offset, _ = (p["symbol"] for p in siblings(nodes[fn["root"]]["first"], nodes))
    cell = types.get(fn["offset_ref"], {})
    if (fn["results"] or fn.get("reference") is not None or fn["params"] != [fn["slice_id"], fn["offset_ref"], 5]
            or tuple(cell.get(k) for k in ("kind", "element", "flags", "storage")) != (7, 5, 0, 0)
            or fn["slice_id"] in TYPES or fn["slice_id"] in types
            or set(fn) != {"root", "function", "source", "index", "params", "slots", "results", "reference",
                           "slice_id", "offset_ref"}):
        raise ValueError("invalid scratch writer")
    stores, work = set(), [nodes[fn["root"]]["right"]]
    while work:
        n = nodes.get(work.pop())
        if n is None:
            continue
        work += [n[k] for k in ("left", "right", "third", "first", "next")]
        if n["kind"] == 36:
            target = nodes[n["left"]]
            base = nodes[target["left"]] if target["kind"] == 22 else {}
            if not (target["kind"] == 17 and (target["symbol"] == offset or target["symbol"] in declared)
                    or base.get("kind") == 17 and base["symbol"] == data):
                raise ValueError("a scratch writer changes something else")
            stores.add(n["id"])
    calls = [n for n in nodes.values() if n["kind"] == 20 and n["symbol"] == nodes[fn["root"]]["symbol"]]
    for call in calls:
        first, second, _ = siblings(call["first"], nodes)
        cell = nodes.get(second["left"], {})
        array = nodes.get(declared.get(first["symbol"], {}).get("right"), {})
        if (first["kind"] != 17 or array.get("kind") != 25 or second["kind"] != 18 or second["integer"] != 49
                or cell.get("kind") != 17 or declared.get(cell["symbol"], {}).get("type_id") != 5):
            raise ValueError("a scratch writer needs a local array and a local offset")
    if not calls:
        raise ValueError("a scratch writer without a call")
    return stores


def audit_output(capture, root):
    """Check a void writer that reads records, and return its buffer's position.

    Every written byte has to go to that buffer. The records are inputs only,
    so no assignment may reach them and each call that has no result must be
    another writer, called on the caller's own buffer.
    """
    nodes = {n["id"]: n for n in capture["nodes"]}
    types = {t["id"]: t for t in capture.get("components", [])}
    writer, params = root["writer"], root["params"]
    position = writer.get("position")
    effects = ("receiver", "revision", "link", "emission", "guarded_push", "stores", "offset_ref", "word_cell",
               "resized", "edit_append", "extension", "append_field", "keyed", "pushes", "lists")
    ref, array = types.get(writer["id"]), types.get(writer["element"])
    # A separate number writer owns only its designated output. A
    # read-only query may compute the word with a bounded table walk.
    printing = bool(capture.get("known"))
    if printing:
        if (set(writer) & {"frames", "deferred", "turns"}
                or any(f["params"] != [writer["id"], 5] or not f.get("writer")
                       for f in capture["functions"][1:] if "known" in f)):
            raise ValueError("expected a direct word writer beside the input records")
        # A caller inherits traversal from a bounded argument query. The
        # root may only forward limits to read-only callees (loop_limits).
        if "loops" in root and (root.get("traversal") is not True or not query_loops(capture["functions"])):
            raise ValueError("missing limits for a query before a number writer")
    # A frame for scratch bytes and a loop over a text have different limits.
    frames = any("scratch_blocks" in f.get("writer", {}) for f in capture["functions"])
    # Calls of a decimal writer are set aside, so none may need a frame beside it.
    deferred = any("scratch_loops" in f.get("writer", {}) for f in capture["functions"][1:])
    if (writer.get("frames", False) is not frames or writer.get("deferred", False) is not deferred
            or frames + deferred + ("turns" in writer) > 1
            or set(writer) - {"slice_id", "turns", "frames", "deferred"} != {"name", "id", "element", "position"} or writer["name"] != "u8[>..]&"
            or type(position) is not int or not 0 <= position < len(params) or params.count(writer["id"]) != 1
            or params[position] != writer["id"] or root["results"] or root.get("reference") is not None
            or not capture["uses_memory"] or not ref or not array
            or tuple(ref[k] for k in ("kind", "element", "size", "flags", "storage")) != (7, array["id"], 4, 0, 0)
            or tuple(array[k] for k in ("kind", "array_kind", "element", "size", "flags", "storage", "count"))
            != (5, 3, 6, 24, 0, 0, -1)
            or set(root) - ({"loops", "traversal"} if printing and "loops" in root else set()) - {
                "root", "function", "source", "index", "params", "slots", "results", "reference", "writer", "projected"}):
        raise ValueError("invalid output buffer beside a record")
    # Reads after a write are only allowed for a function that counts over a text.
    turns = [f for f in projected_records(root)[0]["observed"] if f["ordinal"] == writer.get("turns", -1)]
    if (("turns" in writer) != any(n["kind"] == 29 for n in nodes.values())
            or "turns" in writer and [f.get("table", {}).get("row") for f in turns] != [6]):
        raise ValueError("a loop beside an output buffer has to count over one text")
    declared = {n["symbol"]: n for n in nodes.values() if n["kind"] == 10 and n["flags"] & 1}
    buffers, scratch = {}, set()
    for fn in capture["functions"]:
        for param in siblings(nodes[fn["root"]]["first"], nodes):
            if param["type_id"] == writer["id"]:
                buffers[param["symbol"]] = fn["root"]
        own = fn.get("writer")
        if "offset_ref" in fn:
            scratch |= audit_offset_writer(nodes, types, fn, declared)
            continue
        if fn is not root and own and (fn["results"] or fn.get("reference") is not None or "growth" in own
                                       or any(own.get(k) != writer[k] for k in ("name", "id", "element"))):
            raise ValueError("a helper has to write the caller's own buffer")
        if not fn["results"] and not own:
            raise ValueError("a function without a result has to write the output buffer")
        if fn.get("reference") is not None or any(k in fn for k in effects):
            raise ValueError("a query beside an output buffer may not change its records")
    # Every other call without a result writes through its first argument.
    offsets = {nodes[f["root"]]["symbol"] for f in capture["functions"] if "offset_ref" in f}
    for n in nodes.values():
        if n["kind"] == 20 and n["type_id"] == 0 and n["symbol"] not in offsets:
            target = nodes.get(n["first"], {})
            if target.get("kind") != 17 or target["symbol"] not in buffers:
                raise ValueError("a call writes to something else than the output buffer")
    # A store may reach a mutable local, the bytes of an array that a local
    # owns, or a byte of the buffer. A view of a record's bytes is no local array.
    for n in nodes.values():
        if n["kind"] != 36 or n["id"] in scratch:
            continue
        target = nodes.get(n["left"], {})
        if target.get("kind") == 17 and target["symbol"] in declared:
            continue
        base = nodes.get(target.get("left"), {}) if target.get("kind") == 22 else {}
        if base.get("kind") == 17 and nodes.get(declared.get(base["symbol"], {}).get("right"), {}).get("kind") == 25:
            continue
        name = nodes.get(base.get("left"), {})
        if not (base.get("kind") == 18 and name.get("kind") == 17 and name["symbol"] in buffers):
            raise ValueError("write to a record beside an output buffer")
    return position


def audit_row_slot(capture, root, nodes, tokens, types):
    """Check a new row that is put at a count, and that nothing else is written.

    The archive has no symbol rows, so only capture tells the builtins
    `push` and `len` from user functions with these names.
    """
    plan, record = root["extension"], root["projected"]
    param = nodes[nodes[root["root"]]["first"]]
    statements = siblings(nodes[nodes[root["root"]]["right"]]["first"], nodes)
    queries = {nodes[f["root"]]["symbol"] for f in capture["functions"][1:]}
    found = slots.row_write(nodes.__getitem__, lambda n: tokens[n["token"]], statements[-3:], param["symbol"])
    tables = {f["ordinal"]: f["table"] for f in record["observed"] if "table" in f}
    if (found is None or param["type_id"] != record["id"]
            or [plan["table"], plan["count"]] != [record["fields"].index(found[k]["symbol"]) for k in ("table", "count")]
            # A store in the compiled code does not name its table.
            or set(tables) != {plan["table"]}
            or plan["row"] != found["literal"]["id"]
            or {n["id"] for n in nodes.values() if n["kind"] == 36} != {found["store"]["id"], found["step"]["id"]}
            or [n["id"] for n in nodes.values() if n["kind"] == 20 and n["symbol"] not in queries
                and tokens[n["token"]] != "len"] != [found["push"]["id"]]
            or any(n["kind"] == 28 or n["kind"] == 10 and n["flags"] & 1 for n in nodes.values())):
        raise ValueError("row slot differs from the captured statements")
    for n in statements[:-3]:
        ends = siblings(nodes[n["right"]]["first"], nodes)
        if n["kind"] != 27 or n["third"] != -1 or [(e["kind"], e["first"]) for e in ends] != [(33, -1)]:
            raise ValueError("expected only returning guards before a row slot")
    table, header = tables[plan["table"]], types[found["table"]["type_id"]]
    if (table["row"] != found["local"]["type_id"] or table["row"] != found["place"]["type_id"]
            or header["kind"] == 7 and header["flags"]
            or not whole_row(nodes, found["literal"], table, root.get("row_constructor"))):
        raise ValueError("new row differs from the rows of its table")
    if "row_search" in root or "walk" in root:
        raise ValueError("unexpected loop before a row slot")


def whole_row(nodes, item, table, constructor):
    """One value of the right type for every column, in the order of the declaration."""
    parts = siblings(item["first"], nodes)
    return (constructor is not None and set(constructor) == {"item", "declaration"} and constructor["item"] == item["id"]
            and nodes[constructor["declaration"]]["type_id"] == table["row"]
            and nodes[constructor["declaration"]]["first"] == table["fields"][0]
            and [p["symbol"] for p in parts] == table["fields"]
            and all(nodes[p["right"]]["type_id"] == nodes[f]["type_id"] and nodes[p["right"]]["coerced_type"] == -1
                    for p, f in zip(parts, table["fields"], strict=True)))


def packed_bytes(table):
    """A byte array is read as one view. A stored byte makes each byte a row."""
    return table.get("row") == 6 and not table.get("revise") and not table.get("clear")


def audit_extension(capture):
    """Check the slot helper again from archived rows and bind its fields."""
    root = capture["functions"][0]
    plan, record = root["extension"], root.get("projected")
    nodes = {n["id"]: n for n in capture["nodes"]}
    tokens = {t["id"]: t["text"] for t in capture["tokens"]}
    types = {t["id"]: t for t in capture.get("components", [])}
    built = "row" in plan
    if (set(plan) != ({"table", "count", "row"} if built else {"table", "count", "helper", "call"})
            or not record or "others" in record
            or read_only(record) or root["results"]
            or len(root["params"]) < 2 or root["params"][0] != record["id"]
            or not built and set(root["params"][1:]) - {1, slots.ITEM}
            or any(k in root for k in ("revision", "receiver", "guarded_push", "emission", "link", "append_field", "edit_append", "trace", "resized", "stores",
                                  "walks", "writer", "output", "product", "row_argument", "fold", "descent", "lists"))
            or root["reference"] is not None
            or any(f["results"] != [1] or f.get("projected", {}).get("element") != record["element"]
                   for f in capture["functions"][1:])):
        raise ValueError("invalid slot write profile")
    if built:
        return audit_row_slot(capture, root, nodes, tokens, types)
    call, helper = nodes[plan["call"]], nodes[plan["helper"]]
    params = []
    i = nodes[root["root"]]["first"]
    while i != -1 and len(params) <= len(root["params"]):
        params.append(nodes[i])
        i = nodes[i]["next"]
    data, count, item, word = slots.arguments(nodes.__getitem__, call, params[0]["symbol"])
    slots.body(nodes.__getitem__, lambda n: tokens[n["token"]], types.__getitem__, helper,
               types[data["type_id"]], types[word])
    void = [n["id"] for n in nodes.values() if n["kind"] == 20 and n["type_id"] == 0]
    stores = {n["id"] for n in nodes.values() if n["kind"] == 36 and n["type_id"] == 0
              and nodes[n["left"]]["kind"] in {21, 22}}
    reuse = nodes[nodes[nodes[helper["right"]]["first"]]["right"]]["first"]
    table = next((f["table"] for f in record["observed"] if f["ordinal"] == plan["table"]), None)
    names = {p["symbol"] for p in params[1:]}
    if (table is None or len(params) != len(root["params"]) or call["symbol"] != helper["symbol"] or call["next"] != -1
            or not slot_item(nodes, item, table, names, root.get("row_constructor"))
            or [plan["table"], plan["count"]] != [record["fields"].index(n["symbol"]) for n in (data, count)]
            or [f["ordinal"] for f in record["observed"]] != sorted((plan["table"], plan["count"]))
            or void != [call["id"]] or stores != {reuse}):
        raise ValueError("slot write differs from the captured call")
    # A loop of the writer itself is a search of the same table before the
    # write. It needs the budget of one visit for each row, which the walk
    # of the root records. Loops of a callee belong to its own walk.
    body, pending = set(), [nodes[root["root"]]["right"]]
    while pending:
        i = pending.pop()
        if i in nodes and i not in body:
            body.add(i)
            pending.extend(nodes[i][key] for key in ("first", "left", "right", "third", "next"))
    loops = [i for i in body if nodes[i]["kind"] in (28, 29, 30)]
    search = root.get("row_search")
    if "row_search" in root and (type(search) is not dict or set(search) != {"loop", "table"}
                                 or len(capture["functions"]) != 1 or search["table"] != plan["table"]
                                 or root.get("walk") != [0, plan["table"]]):
        raise ValueError("invalid search before a slot write")
    if loops != ([search["loop"]] if search else []) or search and nodes[loops[0]]["kind"] != 29:
        raise ValueError("unrecorded loop before a slot write")


def slot_item(nodes, item, table, names, constructor):
    """The written item: an i64 parameter, or one value for every column."""
    if not table["fields"]:
        return constructor is None and item["kind"] == 17 and item["symbol"] in names
    parts = []
    i = item["first"]
    while i != -1 and len(parts) <= len(table["fields"]):
        parts.append(nodes[i])
        i = nodes[i]["next"]
    values = [nodes[p["right"]] for p in parts]
    # A value is a parameter of the column's type or a plain literal.
    return (item["kind"] == 26 and item["type_id"] == table["row"]
            and constructor is not None and set(constructor) == {"item", "declaration"} and constructor["item"] == item["id"]
            and nodes[constructor["declaration"]]["type_id"] == table["row"]
            and nodes[constructor["declaration"]]["first"] == table["fields"][0]
            and [p["symbol"] for p in parts] == table["fields"]
            and all(v["type_id"] == nodes[f]["type_id"] and v["coerced_type"] == -1
                    and (v["kind"] == 17 and v["symbol"] in names or v["kind"] in (12, 15))
                    for v, f in zip(values, table["fields"], strict=True)))


def audit_emission_calls(capture, root, emission, groups, fields, target):
    """Check the calls that write consecutive instructions into one record.

    Each call has a role: it writes an event and an instruction through
    the record, or it only appends bytes to the code. A site names the
    compiled function that takes such a role, the fields it is lent and
    the part of the reserved bytes it may use.
    """
    fns = capture["functions"]
    calls = emission["calls"]
    observed = {f["ordinal"]: f for f in fields}
    tables = {k: f["table"] for k, f in observed.items() if "table" in f}
    code, events = emission["code"], emission.get("events")
    if (set(emission) != {"allocates", "calls", "events", "code"} or emission["allocates"] is not False
            or len(groups) != 1 or root["results"] or code == events or set(tables) != {code, events}
            or any(t["mode"] != "dynamic" for t in tables.values())
            or tables[code]["row"] != 6 or tables[code].get("append")
            or tables[events]["stride"] != 9 or not tables[events].get("append")
            or not isinstance(calls, list) or not calls):
        raise ValueError("invalid instruction sequence")
    for item in calls:
        i, kind = item.get("function"), item.get("kind")
        if type(i) is not int or not 0 < i < len(fns) or fns[i]["index"] != i or fns[i]["results"]:
            raise ValueError("invalid call in an instruction sequence")
        if kind == "events":
            # A callee may use fewer fields than the whole sequence.
            valid = (set(item) == {"function", "kind", "fields"}
                     and item["fields"] == [k for k in sorted(observed) if k in item["fields"]]
                     and {code, events} <= set(item["fields"])
                     and fns[i].get("projected", {}).get("id") == root["projected"]["id"]
                     and fns[i]["params"] == [root["projected"]["id"], 5])
        else:
            valid = (set(item) == {"function", "kind"} and kind in ("bytes", "constant") and bool(fns[i].get("writer"))
                     and fns[i]["params"] in ([observed[code]["type"]], [observed[code]["type"], 5]))
        if not valid:
            raise ValueError("wrong destination in an instruction sequence")
    count = sum(item["kind"] == "events" for item in calls)
    if not count or root.get("append_count", 1) != count:
        raise ValueError("wrong event count in an instruction sequence")
    if target is None:
        return
    sites = target.get("emission_sites")
    lent = [[observed[k]["offset"] for k in item["fields"]] for item in calls if item["kind"] == "events"]
    # An event writer ends in an opcode or an instruction. A byte writer
    # may add one opcode to a constant of at most 11 bytes.
    rooms = {"events": (1, 11), "bytes": range(1, 13), "constant": (11, 12)}
    if (type(target.get("spare_bytes")) is not int or not len(calls) <= target["spare_bytes"] <= 12 * len(calls)
            or any(k in target for k in ("spare_lengths", "reserved_local_bytes"))
            or not isinstance(sites, list) or not 0 < len(sites) <= len(calls)
            or any(type(site.get("function")) is not int or type(site.get("room")) is not int for site in sites)
            or [site["function"] for site in sites] != sorted({site["function"] for site in sites})):
        raise ValueError("invalid reservation for an instruction sequence")
    for site in sites:
        kind = site.get("kind")
        if (kind not in {item["kind"] for item in calls} or site["function"] < 0
                or set(site) != {"function", "kind", "room"} | ({"fields"} if kind == "events" else set())
                or kind == "events" and site["fields"] not in lent
                or site["room"] not in rooms[kind]):
            raise ValueError("wrong callee role in an instruction sequence")


def audit_procedure(capture, root, emission, groups, target):
    """Check the effects of a procedure on the fields of one record.

    Any other record is of another type, and the procedure only reads it.

    The plan in the target only guides the runner, which faults when it
    does not fit the code. The free bytes and rows are assumptions, so
    they must be stated and may only concern fields that can grow.
    """
    fns = capture["functions"]
    records = projected_records(root)
    written = written_record(root)
    joined = emission.get("joined", [written])
    if "joined" in emission and (
            not isinstance(joined, list) or len(joined) < 2 or any(type(i) is not int for i in joined)
            or joined != sorted(set(joined)) or joined[0] != written or not set(joined) <= set(range(len(records)))
            or any(read_only(records[i]) for i in joined) or "steps" not in emission
            or not isinstance(emission["calls"], list)
            or any(c.get("kind") not in (("whole", "bytes", "constant") if "code" in emission else ("whole",)) for c in emission["calls"])
            or any("same" in fn for fn in fns)):
        raise ValueError("invalid joined records of a procedure")
    if (type(written) is not int or not 0 <= written < len(groups) or read_only(records[written])
            or any(len({r[key] for r in records}) != len(records) for key in ("id", "element"))
            or any(f.get("table", {}).get(k) for i, (_, group) in enumerate(groups) if i not in joined
                   for f in group for k in ("append", "revise", "grow", "push"))):
        raise ValueError("invalid written record of an emission procedure")
    observed = {f["ordinal"]: f for f in joined_fields(root)}
    tables = {k: f["table"] for k, f in observed.items() if "table" in f}
    code, events, calls = emission.get("code"), emission.get("events"), emission["calls"]
    grown = [k for k, n in emission["rows"]]
    # The reported assumptions name the tables that lose a row.
    nodes = {n["id"]: n for n in capture["nodes"]}
    tokens = {t["id"]: t["text"] for t in capture["tokens"]}
    members = [n for i in joined for n in records[i]["fields"]]
    taken = [k for k in tables if any(array_calls("pop", nodes, tokens, members[k]))]
    if any(array_calls("pop", nodes, tokens, records[i]["fields"][f["ordinal"]])
           for i, (_, group) in enumerate(groups) if i not in joined for f in group if "table" in f):
        raise ValueError("invalid written record of an emission procedure")
    if "steps" in emission:
        # Any record. Only the tables that change need a header with an arena.
        # A loop can add any number of rows, which is -1 in `rows`. The proof still names the free rows that it assumes.
        changed = {*emission["pushes"], *emission["pops"], *emission.get("revises", ())}
        cleared = [k for k in tables if any(array_calls("clear", nodes, tokens, members[k]))]
        fitted = [k for k, t in tables.items()
                  if array_fills(members[k], t["mode"], t["row"], nodes, tokens, {}, t["fields"])]
        if fitted and root.get("loops"):
            # Only a checked resize with a fill can account for an extra
            # top-level loop. Rebuild its position among the source loops.
            fills = {n["id"]: k for k in fitted for n in array_calls("resize", nodes, tokens, members[k])
                     if len(siblings(n["first"], nodes)) == 3}
            if fills or any("fill" in item for item in root["loops"]):
                statements = siblings(nodes[nodes[root["root"]]["right"]]["first"], nodes)
                # A final guarded resize still contributes a static Wasm
                # loop. No source loop follows it when the guard is false.
                final = guarded_call(statements, nodes)
                if final in fills:
                    statements[-1] = nodes[final]
                # The checker can wrap a final void loop in an implicit return.
                if statements and statements[-1]["kind"] == 33 and statements[-1]["first"] >= 0:
                    statements[-1] = nodes[statements[-1]["first"]]
                order = [fills.get(n["id"]) for n in statements if n["kind"] in (28, 29, 30) or n["id"] in fills]
                if (len(fills) != 1 or len(fitted) != 1 or fitted[0] not in order
                        or [item.get("fill") for item in root["loops"]] != order):
                    raise ValueError("invalid position of a resize fill")
        emptied = {*cleared, *fitted}
        moved = {tables[k]["row"] for k in {*changed, *emptied, *([] if code is None else [code])} & set(tables)}
        caller = vector_caller(fns, nodes)
        if (set(emission) != {"allocates", "procedure", "steps", "calls", "pushes", "pops", "stores", "revises", "rows"}
                | ({"written"} if len(groups) > 1 else set())
                | {k for k in ("code", "appends", "clears", "fits", "joined") if k in emission}
                or emission["allocates"] is not False or emission["procedure"] is not True or emission["steps"] is not True
                or root["results"] not in ([], [1], [4], [5])
                or not changed <= set(tables) or code in changed
                or "code" in emission and (code not in tables or tables[code]["row"] != 6 or tables[code]["mode"] != "dynamic")
                or not (caller or len(fns) == 1 and slice_and_vector(root)) and any(
                       t["mode"] != "dynamic" if k in emission["pops"] else t["mode"] not in ("dynamic", "inline", "slice")
                       for k, t in tables.items())
                # A slice may show rows of any table of its kind, so none of these may change.
                or not caller and any(t["mode"] == "slice" and (k == code or t["row"] in moved) for k, t in tables.items())
                or emission.get("clears", []) != cleared or "clears" in emission and not cleared
                or emission.get("fits", []) != fitted or "fits" in emission and not fitted
                or any((tables[k]["row"] == 6) != (tables[k].get("clear") is True) for k in emptied)
                or any(t.get("clear") for k, t in tables.items() if k not in emptied)
                or code in emptied
                or any(t["row"] == 6 for k, t in tables.items() if k in changed)
                or not isinstance(calls, list) or any(c.get("kind") not in ("whole", "bytes", "constant") for c in calls)
                or grown != sorted(set(emission["pushes"])) or any(type(n) is not int or n < 1 and n != -1 for k, n in emission["rows"])
                or grown != [k for k, t in tables.items() if t.get("append")]
                or sorted(set(emission["revises"])) != [k for k, t in tables.items() if t.get("revise")]
                or any(t.get(k) for t in tables.values() for k in ("grow", "push"))
                or sorted(set(emission["pops"])) != taken
                or any(k not in observed or k in tables for k in emission["stores"])
                or "appends" in emission and (
                    "code" not in emission or not isinstance(emission["appends"], list) or not emission["appends"]
                    or any(type(i) is not int or i not in value_positions(root) or root["params"][i] != 12
                           for i in emission["appends"]))):
            raise ValueError("invalid record procedure")
    elif (set(emission) != {"allocates", "procedure", "calls", "pushes", "pops", "stores", "events", "code", "rows"}
            | ({"written"} if len(groups) > 1 else set())
            or emission["allocates"] is not False or emission["procedure"] is not True
            or root["results"] not in ([], [5]) or code == events
            or not {code, events} <= set(tables) or any(t["mode"] != "dynamic" for t in tables.values())
            or tables[code]["row"] != 6 or tables[code].get("append")
            or tables[events]["stride"] != 9
            or any(t["row"] == 6 for k, t in tables.items() if k != code)
            or not isinstance(calls, list) or grown != sorted(set(grown))
            or any(k == code or k not in tables or type(n) is not int or n < 1 for k, n in emission["rows"])
            or any(k not in grown for k, t in tables.items() if t.get("append"))
            or any(tables[k]["row"] != 5 for k in emission["pushes"] if k in tables)
            or sorted(set(emission["pushes"])) != [k for k, t in tables.items() if t.get("append") and k != events]
            or sorted(set(emission["pops"])) != taken
            or any(k not in observed or k in tables for k in emission["stores"])):
        raise ValueError("invalid emission procedure")
    for item in calls:
        i, kind = item.get("function"), item.get("kind")
        if (type(i) is not int or not 0 < i < len(fns) or fns[i]["index"] != i
                or kind not in ("record", "events", "local", "saved", "whole", "choice", "bytes", "constant")
                or not set(item.get("fields", ())) <= set(observed)):
            raise ValueError("invalid call in an emission procedure")
    if any("same" in fn for fn in fns):
        audit_tables(capture, root, observed, tables, written, nodes, tokens)
    if target is None:
        return
    plan = target.get("procedure")
    free = plan.get("rows") if isinstance(plan, dict) else None
    offsets = {f["offset"]: k for k, f in observed.items()}
    if (not isinstance(plan, dict) or set(plan) != {"plan", "depth", "room", "rows", "stack"}
            or type(plan["depth"]) is not int or not 0 <= plan["depth"] < 256
            or type(plan["room"]) is not int or not 0 <= plan["room"] <= 8191
            or type(plan["stack"]) is not int or not 0 <= plan["stack"] <= 8191
            or target.get("spare_bytes") != plan["room"]
            or not isinstance(free, list) or [k for k, n in free] != sorted({k for k, n in free})
            or any(offsets.get(k) not in grown or type(n) is not int or not 0 < n < 256 for k, n in free)
            or (vector_caller(fns, nodes) or slice_and_vector(root)) and free != [[observed[grown[0]]["offset"], 1]]
            or target.get("spare_lengths", []) != spare_slices(root)
            or any(k in target for k in ("reserved_local_bytes", "reserved_row_bytes",
                                         "reserved_rows", "emission_sites"))):
        raise ValueError("invalid reservation for an emission procedure")


def audit_tables(capture, root, observed, tables, written, nodes, tokens):
    """Check each table parameter that stands for a field of the written record."""
    if "steps" not in root["emission"]:
        raise ValueError("a table parameter outside a record procedure")
    fields, views = projected_records(root)[written]["fields"], array_views(capture, nodes, None)
    roles = {}
    for fn in capture["functions"]:
        if "same" not in fn:
            continue
        same, params = fn["same"], fn["params"]
        if (not isinstance(same, list) or len(same) != 3 or any(type(i) is not int for i in same[:2])
                or not 0 <= same[0] < len(params) or same[0] in record_positions(fn) or same[1] not in tables
                or tables[same[1]]["mode"] != "dynamic" or params[same[0]] != observed[same[1]]["type"]
                or same[2] != array_name(params[same[0]], capture, nodes, tokens)):
            raise ValueError("invalid table parameter of a record procedure")
        roles[nodes[fn["root"]]["symbol"]] = fn
    for call in nodes.values():
        if call["kind"] != 20 or call["symbol"] not in roles:
            continue
        # Every call has to pass this field of the record that it lends.
        fn = roles[call["symbol"]]
        args = siblings(call["first"], nodes)
        position, ordinal, _ = fn["same"]
        if len(args) != len(fn["params"]) or not field_access(args[position], fields[ordinal], views):
            raise ValueError("a call passes another table")
        if args[position]["kind"] == 21:
            owner = nodes[nodes[args[position]["left"]]["left"]]
            if owner["kind"] != 17 or all(args[i]["kind"] != 17 or args[i]["symbol"] != owner["symbol"]
                                          for i in record_positions(fn)):
                raise ValueError("a call passes a table of another record")


def array_name(ty, capture, nodes, tokens):
    """The declared type of a reference to a growing array, from the captured types."""
    types = {item["id"]: item for item in capture.get("components", [])}
    item = types[types[types[ty]["element"]]["element"]]
    return (tokens[nodes[item["declaration"]]["token"]] if item["kind"] == 8 else TYPES[item["id"]][0]) + "[>..]&"


def written_record(function):
    """The record that an emission function writes, among all its records."""
    emission = function.get("emission") or {}
    return emission.get("written", emission.get("record", 0))


def joined_records(function):
    """The written records of a procedure, each with the place of its first field in the joined list, by ordinal and by offset."""
    records, places, shift, base = projected_records(function), [], 0, 0
    joined = (function.get("emission") or {}).get("joined", [written_record(function)])
    if not isinstance(joined, list) or any(type(i) is not int or not 0 <= i < len(records) for i in joined):
        raise ValueError("invalid joined records of a procedure")
    for i in joined:
        places.append((i, shift, base))
        shift, base = shift + len(records[i]["fields"]), base + records[i]["bytes"]
    return places


def joined_fields(function):
    """The observed fields of the written records, numbered as the machine's list holds them."""
    records = projected_records(function)
    return [{**f, "ordinal": shift + f["ordinal"], "offset": base + f["offset"]}
            for i, shift, base in joined_records(function) for f in records[i]["observed"]]


def spare_slices(function):
    """The inputs of the byte slices that a procedure appends. All record fields come first."""
    fields = sum(len(r["observed"]) for r in projected_records(function))
    positions = value_positions(function)
    return [fields + positions.index(i) for i in function["emission"].get("appends", ())]


def free_bytes(wasm):
    """The free bytes assumed by an appending body: a number, and the length of each appended slice."""
    room = nat(wasm["spare_bytes"], 8191)
    for j, pos in enumerate(wasm.get("spare_lengths", [])):
        count = f"(Semantics_3a_count x{pos})"
        room = f"(Nat.add {room} {count})" if j or wasm["spare_bytes"] else count
    return room


def procedure_call(slots, m, signature, wasm, limits=None):
    """The execution of a procedure along the plan in its target, with the limits of its loops if it has any."""
    records = projected_records(signature)
    written = written_record(signature)
    keys = vector(nat(f["ordinal"], 8191) for f in joined_fields(signature))
    run = "run__procedure"
    if limits is not None:
        if records[written].get("variables"):
            if len(records) != 1 or not signature["emission"].get("steps") or "joined" in signature["emission"]:
                raise ValueError("expected one written module record beside a loop")
            # Reconstruct the receiver and the copied code separately.
            copies = f"(Wasm_3a_with__trips Target_3a_code{''.join(' +' + term for term in limits)})"
            return (f"(Wasm_3a_procedure__looped +{nat(wasm['procedure']['depth'])} +Target_3a_code +{slots} "
                    f"(Wasm_3a_module__record {slots}) +x{m} +Target_3a_plan +{keys} {free_bytes(wasm)} "
                    f"+{nat(wasm['procedure']['stack'], 8191)} {copies})")
        run = f"run__looped +{nat(signature.get('written', 0))}"
    elif records[written].get("variables"):
        run = "run__module"
    elif len(records) > 1:
        # The record of module variables is no parameter of the code.
        run = f"run__beside +{nat(signature['written'] - holds_variables(signature))}"
    if "joined" in signature["emission"]:
        if not run.startswith(("run__beside", "run__looped")):
            raise ValueError("unsupported runner for joined records")
        sizes = vector(nat(len(records[i]["fields"]), 8191) for i in signature["emission"]["joined"][:-1])
        run = run.replace("run__beside", f"run__joined +{sizes}").replace("run__looped", f"run__joined__looped +{sizes}")
    return (f"(Wasm_3a_{run} +{nat(wasm['procedure']['depth'])} +Target_3a_code +{slots} +x{m} "
            f"+Target_3a_plan +{keys} +{free_bytes(wasm)} +{nat(wasm['procedure']['stack'], 8191)}"
            f"{''.join(' +' + term for term in limits or ())})")


def emission_call(slots, m, observed, wasm):
    """The execution of an instruction sequence over its callees' effects."""
    sites = []
    for site in wasm["emission_sites"]:
        i = site["function"]
        index = constructor("Wasm_3a_Groups", nat(i & 127), nat(i >> 7))
        name = {"events": "Events", "bytes": "Bytes", "constant": "Constant"}[site["kind"]]
        lent = [vector(nat(k, 8191) for k in site["fields"])] if site["kind"] == "events" else []
        sites.append(constructor(f"Wasm_3a_{name}", index, *lent, nat(site["room"])))
    keys = vector(nat(f["ordinal"], 8191) for f in observed)
    return f"(Wasm_3a_run__emission +Target_3a_code +{slots} +x{m} +{vector(sites)} +{keys} +{nat(wasm['spare_bytes'], 8191)})"


def column_slots(columns, legacy=False):
    """Expected machine slots for the observed columns of a packed row."""
    slots = constructor("Wasm_3a_Unknown")
    for col in reversed(columns):
        if not legacy:
            tag = {1: "Boolean", 2: "Byte", 3: "Halfword", 4: "Dword", 5: "Word",
                   6: "Byte", 7: "Unsigned16", 8: "Dword", 9: "Word"}[col["type"]]
            width = constructor("Wasm_3a_" + tag)
        else:
            # Earlier table receipts used a Boolean byte/word selector.
            if col["type"] in (1, 3, 4, 8):
                raise ValueError("unsupported column in a legacy table")
            width = constructor("False" if col["type"] == 6 else "True")
        slots = constructor("Wasm_3a_Column", nat(col["offset"], 8191), nat(col["ordinal"], 8191), width, slots)
    return slots


def check_integer_slice(capture, kind, element, *, writable=False):
    """Compare a slice of scalars with its archived type and that of its element."""
    types = {t["id"]: t for t in capture["components"]}
    a, e = types[kind], types[element]
    if (element not in SCALAR_ROWS or a["element"] != element or writable and element != 5
            or tuple(a[k] for k in ("kind", "array_kind", "size", "flags", "count")) != (6, 5, 8, 0 if writable else 4, -1)
            or tuple(e[k] for k in ("kind", "count", "flags")) != TYPES[element][2:]
            or e["size"] != element_bytes(element)
            or any(t["storage"] or t["tail"] != -1 or t["length_storage"] != -1 for t in (a, e))):
        raise ValueError("invalid integer slice layout")


def audit_report(capture, target):
    """Match an error report with its reporter, beside no other effect."""
    root = capture["functions"][0]
    projected, report = root.get("projected"), root.get("report")
    if any("local_text" in fn for fn in capture["functions"][1:]):
        raise ValueError("a local text can only be opened by the reporting function")
    if "local_text" in root:
        # The checked row replay also rebuilds the exact sequence of appends.
        nodes = {n["id"]: n for n in capture["nodes"]}
        body = nodes[nodes[root["root"]]["right"]]
        local, *writes, last = siblings(body["first"], nodes)
        appends, seen = [], set()

        def trace(items):
            for write in items:
                if write["id"] in seen:
                    raise ValueError("a repeated local text update")
                seen.add(write["id"])
                if write["kind"] == 27 and nodes[write["left"]]["type_id"] == 1 and write["right"] != -1:
                    for side in (write["right"], write["third"]):
                        if side != -1:
                            if nodes[side]["kind"] != 11:
                                raise ValueError("invalid local text arm")
                            trace(siblings(nodes[side]["first"], nodes))
                elif write["kind"] == 20 and nodes[write["first"]]["symbol"] == local["symbol"]:
                    appends.append(write["id"])
                else:
                    raise ValueError("invalid local text update")

        trace(writes)
        slot = capture["symbols"][str(local["symbol"])]
        ty = next((t for t in capture["components"] if t["id"] == local["type_id"]), {})
        if (report is None or root["results"] or local["kind"] != 10 or slot["node"] != local["id"]
                or slot["owner"] != root["root"] or slot["type"] != "u8[>..]"
                or root["local_text"] != {"node": local["id"], "slot": slot["slot"], "appends": appends}
                or [ty.get(k) for k in ("kind", "element", "array_kind", "storage", "size", "count", "flags")]
                   != [5, 6, 3, 0, 24, -1, 0]):
            raise ValueError("invalid local text in an error report")
    if "report" in root:
        # The record is only read, and the proof ends at the call of the
        # reporter. Every callee that reports passes its errors to the same one.
        reporter = next((n for n in capture["nodes"] if n["id"] == report), None)
        names = {t["id"]: t["text"] for t in capture["tokens"]}
        if (type(report) is not int or reporter is None or reporter["kind"] != 3 or names[reporter["token"]] not in REPORTERS
                or not projected or "others" in projected or root["results"] not in ([], [5])
                or root["params"][0] != projected["id"] or root["params"].count(projected["id"]) != 1
                or report in [fn["root"] for fn in capture["functions"]]
                or any(fn.get("report", report) != report for fn in capture["functions"][1:])
                or any(f.get("table", {}).get(k) for f in projected["observed"] for k in ("append", "revise", "grow"))
                or any(root.get(k) is not None for k in (
                    "reference", "writer", "product", "receiver", "link", "revision", "emission", "guarded_push", "edit_append",
                    "extension", "walk", "walks", "span", "stores", "resized", "rewrites", "rebuild", "keyed", "output", "trace",
                    "fold", "descent", "descent_query", "tail_query", "frame", "deep", "nest", "rounds", "inner_walk", "word_cell", "offset_ref", "same",
                    "row_argument", "append_field", "collected", "row_search", "float_frame", "loops", "built", "work_list", "placed"))
                or target is not None and type(target.get("report")) is not int):
            raise ValueError("invalid error report")
    elif any("report" in fn for fn in capture["functions"]) or target is not None and "report" in target:
        raise ValueError("unlisted error report")


def audit_stops(capture, source, partial):
    """A proof that ends at error reports names each function called there, and leaves open when there is an answer."""
    if "stops" not in capture:
        return
    stops, tokens = capture["stops"], {t["id"]: t["text"] for t in capture["tokens"]}
    read = {f["root"] for f in capture["functions"]}
    called = {tokens.get(n["token"]) for n in capture["nodes"] if n["kind"] == 3 and n["id"] not in read}
    if (not partial or not isinstance(stops, list) or not stops or any(type(n) is not str for n in stops) or stops != sorted(set(stops))
            or not set(stops) <= called or "report" in capture["functions"][0]
            # The report can also stand in a function whose own proof is used.
            or "G.Abort{}" not in source and "known" not in capture):
        raise ValueError("invalid list of error reports that end the claim")


def audit_growth_field(capture, writer):
    """Reconstruct the owner layout and the reference read by both loop operations."""
    nodes = {n["id"]: n for n in capture["nodes"]}
    tokens = {t["id"]: t["text"] for t in capture["tokens"]}
    types = {t["id"]: t for t in capture["components"]}
    member = writer["growth_field"]
    owner = types[member["owner"]]
    decl = nodes[owner["declaration"]]
    fields = siblings(owner["first"], nodes)
    size = 0
    for field in fields:
        width = types[field["type_id"]]["size"]
        if field["kind"] != 6 or field["integer"] != size or width <= 0:
            raise ValueError("invalid growth owner layout")
        size += width
    field, array = nodes[member["id"]], types[writer["element"]]
    for ty, element in ((types[writer["id"]], owner), (types[member["pointer"]], array)):
        if tuple(ty[k] for k in ("kind", "element", "size", "flags", "storage")) != (7, element["id"], 4, 0, 0):
            raise ValueError("invalid growth reference")
    uses = [n for n in nodes.values() if n["kind"] == 21]
    if (owner["kind"] != 8 or owner["flags"] or decl["kind"] != 5 or decl["flags"] & (1 << 43)
            or decl["first"] != owner["first"] or decl["type_id"] != owner["id"]
            or writer["name"] != tokens[decl["token"]] + "&" or size != owner["size"]
            or size != member["bytes"] or size > 8191 or field not in fields
            or member["offset"] != field["integer"] or member["name"] != tokens[field["token"]]
            or member["pointer"] != field["type_id"] or len(uses) != 2 or any(
                n["symbol"] != field["id"] or n["type_id"] != field["type_id"] for n in uses)
            or tuple(array[k] for k in ("kind", "array_kind", "element", "size", "flags", "storage", "count"))
            != (5, 3, writer["record"], 24, 0, 0, -1) or types[writer["record"]]["size"] != writer["growth"]):
        raise ValueError("invalid growth field")
    return member["offset"]


def audit_inputs(kernel, signature, capture, function, target):
    """Rebuild the kernel input definitions from the declaration's ABI.

    The translation and execution theorems use named input functions.
    Even an unused address must receive its designated argument.
    """
    if not capture.get("functions"):
        raise ValueError("missing captured declaration")
    root = capture["functions"][0]
    if (root["function"] != function or capture["function"] != function
            or capture["root"] != root["root"] or root["index"] != 0
            or root["slots"] != list(range(len(root["params"])))):
        raise ValueError("inconsistent captured declaration")
    if any("same" in fn for fn in capture["functions"]) and "steps" not in (root.get("emission") or {}):
        raise ValueError("a table parameter outside a record procedure")
    ref = root.get("reference")
    writer = root.get("writer")
    projected = root.get("projected")
    streams = root.get("output")
    if "output" in root:
        for i, member in enumerate(capture["functions"]):
            if (member.get("output") is not True or member["params"] not in ([], [5], [12])
                    or member["results"] and (i != 0 or member["params"] or member["results"] != [5])
                    or any(member.get(k) for k in ("reference", "writer", "projected", "product"))
                    or capture.get("globals")):
                raise ValueError("unexpected stream output signature")
    receiver = root.get("receiver")
    if "receiver" in root and (type(receiver) is not int or not projected
                               or root["results"] not in ([], [1], [4], [5], [9]) or root.get("link") or root.get("emission") or root.get("guarded_push")
                               or root.get("revision") is not None):
        raise ValueError("invalid output record selection")
    stores = root.get("stores")
    if "stores" in root and (type(stores) is not list or not stores or not projected or root["results"]
                             or (len(stores) == 1) != ("others" not in projected)
                             or any(type(i) is not int for i in stores) or stores != sorted(set(stores))
                             or any(k in root for k in ("receiver", "revision", "link", "emission", "guarded_push",
                                                        "row_argument", "writer", "product", "output", "offset_ref",
                                                        "slice_id", "integer_slices", "row_slices", "text_slices", "fold", "descent",
                                                        "resized", "edit_append", "trace", "extension"))
                             or len(stores) == 1 and len(capture["functions"]) != 1
                             or ("walk" in root) != ("probe" in root)
                             or any("stores" in fn for fn in capture["functions"][1:])):
        raise ValueError("invalid selection of several written records")
    if "probe" in root and stores != [0]:
        raise ValueError("unexpected probe of a table")
    link = root.get("link")
    revision = root.get("revision")
    trace = root.get("trace")
    if any("trace" in fn for fn in capture["functions"][1:]):
        raise ValueError("stream trace outside the entry")
    printers = [fn for fn in capture["functions"][1:] if "output" in fn]
    if "trace" in root:
        # One more logical field follows every declared field. The field
        # numbers of the declaration therefore cannot denote the trace.
        if (type(trace) is not int or not projected or "others" in projected
                or trace != len(projected["fields"]) or root["results"] or "output" in root
                or any("table" in f and (f["table"].get("append") or f["table"].get("revise"))
                       for f in projected["observed"])
                or any(root.get(k) is not None for k in ("reference", "writer", "product", "receiver", "link",
                                                         "revision", "emission", "guarded_push", "edit_append", "extension", "walk"))
                or capture.get("globals") or not printers
                or any(fn["output"] is not True or fn["params"] not in ([], [12]) or fn["results"]
                       for fn in printers)):
            raise ValueError("invalid stream trace beside a record update")
    elif printers and "output" not in root:
        raise ValueError("unobserved stream output")
    report = root.get("report")
    audit_report(capture, target)
    extension = root.get("extension")
    if "extension" in root:
        audit_extension(capture)
        table = next(f["table"] for f in projected["observed"] if f["ordinal"] == extension["table"])
        if target is not None and (target.get("reserved_row_bytes") != table["stride"] or target.get("reserved_rows")):
            raise ValueError("invalid spare row reservation")
    listed = [fn for fn in capture["functions"] if "work_list" in fn]
    if listed and (len(listed) != 1 or not root.get("loops") or not listed[0].get("loops") or not only_reads(capture["functions"])
                   or root["results"] not in ([1], [4], [5]) or listed[0]["work_list"].get("element") != 5):
        raise ValueError("a local array needs a query that has loops and no other effect")
    # The interpreter follows one array, in the body of the root.
    if listed and target is not None and listed != [root] and listed[0]["root"] not in dict(target["loops"]["copied"]):
        raise ValueError("a local array needs a compiled body that contains it")
    if target is not None:
        rounds = {fn["function"]: fn["rounds"] for fn in capture["functions"][1:] if "rounds" in fn}
        named = {item["function_index"]: item["name"] for item in target.get("callees", [])}
        listed = target.get("rounds", [])
        if (set(rounds.values()) - {65} or root.get("rounds", 65) != 65 or len(set(listed)) != len(listed)
                or [named.get(i) for i in listed] != [n for n in rounds if n in named.values()]):
            raise ValueError("loops over integers differ from the source")
        # Bind the limits of each callee to its own compiled function, unless
        # the compiler copied it into its callers.
        limited = target.get("loops", {"callees": [], "copied": []})
        copied = dict(limited["copied"])
        # A function without a body that has no loop of its own only passes calls on.
        looping = [[fn["function"], fn["root"]] for fn in capture["functions"][1:]
                   if fn.get("loops") and fn["root"] not in copied
                   and (fn["function"] in named.values() or any("callee" not in item for item in fn["loops"]))]
        if (("loops" in target) != any("loops" in fn for fn in capture["functions"])
                or not set(copied) <= {fn["root"] for fn in capture["functions"][1:]}
                or any(type(n) is not int or n < 1 for n in copied.values())
                or [[named.get(i), f] for i, f, _ in limited["callees"]] != looping):
            raise ValueError("loop limits differ from the source")
        entry = nested_entry(capture["functions"])
        queries = [entry] if entry else nested_queries(capture["functions"])
        if target.get("nested_calls") != (len(set(entry["nest"]["calls"])) if entry else None):
            raise ValueError("nested search differs from the source traversal")
        if entry and not 2 <= entry["nest"]["limit"] <= 1026:
            raise ValueError("wrong nested depth limit")
        if queries or "nested" in target:
            ids = target.get("nested", [])
            entries = {item["function_index"]: item for item in target["callees"]}
            if (not queries or len(queries) != len(ids) or len(set(ids)) != len(ids)
                    or any(i not in entries or any(entries[i][k] != v for k, v in describe(fn).items())
                           for i, fn in zip(ids, queries))):
                raise ValueError("nested query differs from captured declaration")
        limited = limited_queries(capture["functions"])
        if limited or "limited" in target:
            ids = target.get("limited", [])
            entries = {item["function_index"]: item for item in target["callees"]}
            if (len(limited) != len(ids) or len(set(ids)) != len(ids)
                    or any(i not in entries or any(entries[i][k] != v for k, v in describe(fn).items())
                           for i, fn in zip(ids, limited))):
                raise ValueError("recursive query differs from captured declaration")
        audit_called_walks(capture["functions"], target)
        fold = root.get("fold")
        search = root.get("descent")
        nest = root.get("nest")
        descent = root.get("descent_query")
        deep, tail, frame = root.get("deep"), root.get("tail_query"), root.get("frame")
        pair = next((fn for fn in capture["functions"] if "frame" in fn), None)
        if (("recursive" in target) != any(v is not None for v in (fold, search, descent, nest, deep, tail, frame))
                or ("layered" in target) != (tail is not None or pair is not None)
                or ("helper" in target) != (pair is not None)
                or ("entered" in target) != (pair is not None and pair is not root)
                or ("descent" in target) != (descent is not None)):
            raise ValueError("recursive binding does not match the source traversal")
        if descent is not None and (target["recursive"] is not True or target["descent"] is not True
                or fold is not None or search is not None or not projected or revision != descent["keys"]
                or root.get("walk") != [0, descent["links"]] or descent["keys"] == descent["links"]
                or type(descent["target"]) is not int or root["params"] != [projected["id"], 5]
                or root["slots"] != [0, 1] or root["results"] != [1] or target["results"] != ["bool"]
                or target["calls"].count([target["function_index"], 2]) != 1):
            raise ValueError("wrong recursive query receiver, key or traversal")
        if tail is not None and (target["recursive"] is not True or target["layered"] != [self_calls(fn) for fn in queries]
                or fold is not None or search is not None or descent is not None
                or not projected or revision != tail["keys"]
                or root.get("walk") != [0, tail["links"]] or tail["keys"] == tail["links"]
                or type(tail["target"]) is not int or root["params"] != [projected["id"], 5]
                or root["slots"] != [0, 1] or root["results"] != [1] or target["results"] != ["bool"]
                or target["calls"].count([target["function_index"], 2]) != 1):
            raise ValueError("wrong tail query receiver, key or traversal")
        if frame is not None:
            helper = next((fn for fn in capture["functions"][1:] if fn["index"] == frame["helper"]), None)
            entry = next((item for item in target["callees"] if item["function_index"] == target["helper"]), None)
            if (target["recursive"] is not True or target["layered"] != [self_calls(fn) for fn in queries]
                    or any(v is not None for v in (fold, search, descent, nest, deep, tail))
                    or not projected or revision != frame["keys"]
                    or root.get("walk") != [0, frame["links"]] or frame["keys"] == frame["links"]
                    or any(len(set(frame[k])) != len(frame[k]) or any(type(i) is not int for i in frame[k])
                           for k in ("targets", "loops"))
                    or root["params"] != [projected["id"], 5] or root["slots"] != [0, 1] or root["results"] != [5]
                    or target["results"] != ["i64"]
                    or helper is None or helper in queries or helper["params"] != root["params"] or helper["results"] != [5]
                    or helper.get("revision") != revision
                    or entry is None or any(entry[k] != v for k, v in describe(helper).items())
                    or target["calls"].count([target["function_index"], 2]) != len(frame["targets"])):
                raise ValueError("wrong frame query receiver, key, helper or traversal")
        if pair is not None and pair is not root:
            plan, entries = pair["frame"], {item["function_index"]: item for item in (target, *target["callees"])}
            helper = capture["functions"][plan["helper"]]
            own = helper["root"] == root["root"]
            updating = root.get("guarded_scan", {}).get("updating") is True
            query = entries.get(target["entered"]["index"])
            entry = entries.get(target["helper"])
            if (target["layered"] != [self_calls(fn) for fn in queries]
                    or any(v is not None for v in (fold, search, descent, nest, deep, tail))
                    or not projected or revision != plan["keys"] or pair.get("revision") != revision
                    or root.get("walk") != [0, plan["links"]] or plan["keys"] == plan["links"]
                    or any(len(set(plan[k])) != len(plan[k]) or any(type(i) is not int for i in plan[k])
                           for k in ("targets", "loops"))
                    or pair["params"] != [projected["id"], 5] or root["params"] != pair["params"]
                    or updating != ("entry_scan" in target) or own == updating
                    or root["slots"] != [0, 1] or root["results"] != ([1] if updating else [5]) or pair["results"] != [5]
                    or helper in queries or pair in queries or helper["params"] != pair["params"] or helper["results"] != [5]
                    or helper.get("revision") != revision or query is None or entry is None
                    or own != (target["helper"] == target["function_index"])
                    or any(query[k] != v for k, v in describe(pair).items())
                    or any(entry[k] != v for k, v in describe(helper).items())
                    or target["entered"]["calls"] != len(plan["targets"]) - own):
                raise ValueError("wrong caller of a frame query, or wrong helper")
        depth = fold is not None and "depth" in fold
        found = fold is not None and "stop" in fold
        if fold is not None and queries and not found:
            branches = fold.get("branches", [])
            targets = {b["target"] for b in branches}
            if (len(branches) != 3 or len({b["loop"] for b in branches}) != 3 or len(targets) != 3
                    or ("array" in fold) != depth
                    or depth and (fold["depth"] != 2 or type(fold["array"]) is not int or fold["array"] in targets)
                    or target["calls"].count([target["function_index"], 3 if depth else 2]) != (4 if depth else 3)):
                raise ValueError("recursive aggregate differs from the source traversal")
        if deep is not None and (target["recursive"] is not True or not projected or revision is not None
                or fold is not None or search is not None or queries
                or (root["results"], target["results"]) not in (([1], ["bool"]), ([5], ["i64"]))
                or not 2 <= len(root["params"]) <= (6 if "marks" in deep else 5) or root["slots"] != list(range(len(root["params"])))
                or root["params"] != [projected["id"], *[5] * (len(root["params"]) - 1)]
                or set(deep) - {"marks"} != {"last" if "last" in deep else "table", "targets"}
                or "marks" in deep and (deep["marks"] is not True or "last" in deep or root["results"] != [1]) or "last" in deep and len(root["params"]) != 3
                or any(type(deep[k]) is not int or not 0 <= deep[k] < 254 for k in deep if k not in ("targets", "marks"))
                or not deep["targets"] or len(set(deep["targets"])) != len(deep["targets"])):
            raise ValueError("wrong depth-limited receiver, parameters or calls")
        if nest is not None and (target["recursive"] is not True or not projected or revision is not None
                or fold is not None or search is not None or root.get("walk", [None])[0] != 0
                or type(nest["limit"]) is not int or not 2 <= nest["limit"] <= 1026
                or len(root["params"]) < 3 or root["params"] != [projected["id"], *[5] * (len(root["params"]) - 1)]
                or root["slots"] != list(range(len(root["params"])))
                or len(set(nest["calls"])) != len(nest["calls"]) or len(nest["calls"]) < 2
                or target["calls"].count([target["function_index"], len(root["params"])]) != len(nest["calls"])
                or root["results"] != [1] or target["results"] != ["bool"]):
            raise ValueError("wrong nested receiver, depth limit or traversal")
        if search is not None and (target["recursive"] is not True or not projected or revision is not None
                or root.get("walk") != [0, search["links"]] or search["keys"] == search["links"]
                or len(set(search["targets"])) != 2 or root["params"] != [projected["id"], 5]
                or root["slots"] != [0, 1] or root["results"] != [1] or target["results"] != ["bool"]):
            raise ValueError("wrong recursive search receiver, key or traversal")
        # A cached search has one array query and one field query. It can
        # pass a Boolean mode through both edges. A search with nested
        # queries has the field query alone.
        extra = [5] if depth else [1] if found and len(root["params"]) == 3 else []
        if fold is not None and (target["recursive"] is not True or not projected or revision is None
                or root.get("walk") != [0, fold["links"]] or revision == fold["links"]
                or root["params"] != [projected["id"], 5, *extra]
                or root["slots"] != list(range(2 + len(extra)))
                or root["results"] != ([1] if depth or found else [5])
                or target["results"] != (["bool"] if depth or found else ["i64"])):
            raise ValueError("wrong recursive receiver, key or traversal")
        if found and (("direct" in fold) == bool(queries)
                or len({fold[k] for k in ("loop", "direct", "target", "stop") if k in fold}) != 4 - bool(queries)
                or target["calls"].count([target["function_index"], len(root["params"])]) != 2 - bool(queries)):
            raise ValueError("recursive search differs from the source traversal")
    keyed = root.get("keyed")
    if "keyed" in root and (type(keyed) is not list or any(type(k) is not int for k in keyed)
                            or keyed != sorted(set(keyed)) or not projected or link or revision is not None
                            # A loop can write a record beside others, and return a number.
                            or (root["results"] or receiver is not None) and (receiver is None or "loops" not in root)
                            or any(k in root for k in ("guarded_push", "emission", "row_argument", "walk", "resized",
                                                  "stores", "edit_append", "trace", "extension", "lists"))):
        raise ValueError("invalid update of several tables")
    # Each loop aborts the model if entered and traps in the quoted code.
    loops = sum(n["kind"] == 28 for n in capture["nodes"]) if keyed is not None and "loops" not in root else 0
    if type(root.get("idle_loops", 0)) is not int or root.get("idle_loops", 0) != loops:
        raise ValueError("unlisted growth loop")
    if "pushes" in root and (keyed is None or "loops" in root or not root["pushes"] or repr(root["pushes"]) != repr(
            pushed_tables(capture, projected, {n["id"]: n for n in capture["nodes"]}))):
        raise ValueError("invalid pushes beside several tables")
    slice_edit = False
    resized = root.get("resized")
    links = {i for fn in capture["functions"] for i in fn.get("lists", ())}
    if len(links) > 1 or (links and ("resized" not in root or not links <= set(root["resized"]))):
        raise ValueError("invalid list search profile")
    if "resized" in root and (not isinstance(resized, list) or not projected or root["results"] or revision is not None
                              or (len(capture["functions"]) != 1 and "lists" not in root)
                              or capture.get("globals") or receiver is not None
                              or any(k in root for k in ("link", "guarded_push", "emission", "row_argument", "walk", "edit_append", "trace",
                                                    "extension"))):
        raise ValueError("invalid array enlargement profile")
    collected = root.get("collected")
    if any("collected" in fn for fn in capture["functions"][1:]):
        raise ValueError("nested pushes to a borrowed array")
    if any("element_search" in fn for fn in capture["functions"]) and (
            "collected" not in root or root.get("element_search") is not True):
        raise ValueError("invalid search of a borrowed array")
    if "collected" in root and (type(collected) is not list or len(collected) > 1
                                or any(type(c) is not list or [type(v) for v in c] != [int, int] for c in collected)
                                or not projected or root["results"] or capture.get("globals")
                                or set(root) - {"root", "function", "source", "index", "params", "slots", "results", "reference",
                                                "projected", "receiver", "traversal", "collected", "row_constructor", "element_search"}):
        raise ValueError("invalid pushes to a borrowed array")
    appended = [root["edit_append"]] if "edit_append" in root else []
    if any("edit_append" in f for f in capture["functions"][1:]):
        raise ValueError("nested append without a row reservation")
    rewrites = root.get("rewrites")
    if "rewrites" in root and (not isinstance(rewrites, list) or len(rewrites) < 2 or not projected or root["results"]
                               or revision is not None or resized is not None or receiver is not None
                               or any(type(k) is not int for k in rewrites) or rewrites != sorted(set(rewrites))
                               or len(capture["functions"]) != 1 or capture.get("globals")
                               or any(k in root for k in ("link", "guarded_push", "emission", "row_argument", "edit_append",
                                                       "keyed", "pushes"))):
        raise ValueError("invalid update of several tables")
    placed = root.get("placed")
    if any("placed" in f for f in capture["functions"][1:]):
        raise ValueError("nested stores of row numbers")
    if "placed" in root:
        # Every other function of the capture is a query of the same record.
        if (not isinstance(placed, dict) or set(placed) != {"literals", "rows", "arrays", "scalars"}
                or type(placed["rows"]) is not int or any(
                    type(placed[k]) is not list or any(type(i) is not int for i in placed[k]) or placed[k] != sorted(set(placed[k]))
                    for k in ("arrays", "scalars"))
                or not placed["arrays"] or placed["rows"] in placed["arrays"] or len(placed["scalars"]) > 1
                or type(placed["literals"]) is not list or not placed["literals"]
                or not projected or "others" in projected or projected["name"].startswith("const ")
                or root["results"] != [5] or root["params"][0] != projected["id"]
                or any(t not in TYPES or t == 12 for t in root["params"][1:]) or capture.get("globals")
                or set(root) - {"root", "function", "source", "index", "params", "slots", "results", "reference",
                                "projected", "traversal", "walk", "row_constructor", "placed"}
                or any(f["results"] != [5] or set(f) - {"root", "function", "source", "index", "params", "slots", "results",
                                                       "reference", "projected", "traversal", "walk"}
                       for f in capture["functions"][1:])
                or {f["ordinal"]: (f["table"]["mode"], bool(f["table"].get("grow")), bool(f["table"].get("append")))
                    if "table" in f else None for f in projected["observed"]} != {
                    f["ordinal"]: ("dynamic", f["ordinal"] in placed["arrays"], f["ordinal"] == placed["rows"])
                    if "table" in f else None for f in projected["observed"]}
                or [f["ordinal"] for f in projected["observed"] if "table" not in f] != placed["scalars"]
                or {placed["rows"], *placed["arrays"]} - {f["ordinal"] for f in projected["observed"] if "table" in f}):
            raise ValueError("invalid index arrays beside a table")
        audit_placed(capture, root, projected, {n["id"]: n for n in capture["nodes"]},
                     {t["id"]: t["text"] for t in capture["tokens"]}, {t["id"]: t for t in capture["components"]})
        placed = {k: placed[k] for k in ("rows", "arrays", "scalars")}
    rebuild = root.get("rebuild")
    if "rebuild" in root:
        # The root is the rebuild itself or calls it through functions that
        # return an i64 and change nothing else.
        holders = [f for f in capture["functions"] if "extent" in f]
        callers = [f for f in capture["functions"] if "rebuild" in f and "extent" not in f]
        helpers = [f for f in capture["functions"] if "rebuild" not in f and "extent" not in f]
        roles = ("table", "rows", "count", "extent")
        if (not isinstance(rebuild, dict) or set(rebuild) != set(roles)
                or any(type(k) is not int for k in rebuild.values()) or len(set(rebuild.values())) != len(roles)
                or not projected or "others" in projected or capture.get("globals")
                or resized is not None or rewrites is not None or receiver is not None
                or len(holders) != 1 or holders[0].get("rebuild") != rebuild or holders[0]["results"]
                or holders[0]["params"] != [projected["id"]] or holders[0]["extent"].get("field") != rebuild["extent"]
                or any(f["results"] != [5] or f["rebuild"] != rebuild or f["params"][0] != projected["id"]
                       or any(t not in TYPES or t == 12 for t in f["params"][1:]) for f in callers)
                or any(k in root for k in ("link", "guarded_push", "emission", "row_argument", "edit_append", "append_count",
                                          "keyed", "pushes", "idle_loops"))
                or [f["rewrites"] for f in helpers if not f["results"]] != [sorted([rebuild["table"], rebuild["rows"]])]
                or any(k in f for f in capture["functions"] for k in ("append_field", "revision", "resized", "keyed"))
                or any("rewrites" in f for f in [*holders, *callers])
                or any("rewrites" in f and f["results"] for f in helpers)):
            raise ValueError("invalid table rebuild profile")
    # A cached query on the first record can select between two writers of
    # the second one. The two effects have one runner, checked below.
    queried = root.get("emission", {}).get("record") is not None
    if queried and (revision is None or root["emission"]["record"] != 1 or root["results"] != [5]):
        raise ValueError("invalid query before a counting writer")
    if revision is not None and (type(revision) is not int or not projected or root["results"] not in ([], [1], [5])
                                 or link or ("walk" in root and not root["results"])
                                 or "emission" in root and not queried
                                 or any(k in root for k in ("guarded_push", "row_argument"))):
        raise ValueError("invalid existing-row update profile")
    if link is not None and (not projected or link not in ("cells", "list", "chain") or root["results"]
                             or len(capture["functions"]) != 1 or capture.get("globals")
                             or any(k in root for k in ("guarded_push", "emission", "walk", "row_argument"))):
        raise ValueError("invalid list update profile")
    fields = []
    groups = []
    embedded = []
    memory = capture["uses_memory"]
    params = root["params"]
    if ref:
        if not memory or not params or params[0] != ref["id"]:
            raise ValueError("invalid cursor argument")
        params = [12, 5, *params[1:]]
    buffer, turns = 0, None
    if writer and projected:
        place = audit_output(capture, root)
        kinds = (writer["id"], writer.get("slice_id"))
        params = [12 if t in kinds else t for t in params]
    elif writer:
        if (ref or not memory or not params or params[0] != writer["id"] or root["results"]
                or "position" in writer):
            raise ValueError("invalid output buffer argument")
        params = [12, *(12 if t == writer.get("slice_id") else t for t in params[1:])]
    records = []
    direct_arrays = array_pair(root)
    if projected:
        records = [projected, *projected.get("others", [])]
        positions = record_positions(root)
        writable = [i for i, layout in enumerate(records) if not read_only(layout)]
        # A void update names its output only when the choice is not unique.
        # A function with a result always names the record paired with it.
        if receiver is not None and (receiver not in writable or not root["results"] and len(writable) < 2):
            raise ValueError("invalid output record index")
        if stores and (not set(stores) <= set(writable)
                       or any(len({r[key] for r in records}) != len(records) for key in ("id", "element"))):
            raise ValueError("invalid written record index")
        # A procedure names the record that it writes, and audit_procedure compares that with its body.
        # Its runner gets every other one as read only, so a write there faults.
        effect = root.get("emission") or {}
        named = effect.get("procedure") is True and effect.get("written") in writable
        if (ref or not memory or [params[i] for i in positions] != [r["id"] for r in records]
                or not root["results"] and receiver is None and not stores and not writer and not named and "steps" not in effect
                and len(writable) != (2 if link == "list" or direct_arrays else 1)
                or any("others" in r for r in records[1:])):
            raise ValueError("invalid projected record argument")
        # The address of a record passed by value can be that of the caller's own row, so nothing may
        # write beside it. In a procedure the receipt asks for a copy apart from the written record,
        # and no procedure hands such a value on.
        for layout in records:
            if by_value(layout) == layout["name"].endswith("&"):
                raise ValueError("a record's name differs from how it is passed")
        if (any(map(by_value, records)) and "steps" not in effect
                and not (root["results"] and only_reads(capture["functions"]))):
            raise ValueError("expected no writes beside a record passed by value")
        changed = stored_fields(capture) if stores else None
        for position, layout in enumerate(records):
            projected_fields(capture, layout, changed if stores and position in stores else None)
            inner = nested_field(layout)
            if inner and (root["results"] or link or revision is not None or resized is not None or stores or root.get("emission")
                          or root.get("guarded_push")
                          or receiver not in (None, len(groups))):
                raise ValueError("an embedded record requires a scalar update")
            observed = leaves(layout)
            embedded.append(inner)
            groups.append((len(fields), observed))
            fields.extend(observed)
        # Only the bytes of a text can bound the loops of such an update.
        if (any(embedded) and "walk" in root
                and ("span" in root or not packed_bytes(fields[walk_parameter(root)].get("table", {})))):
            raise ValueError("an embedded record requires a scalar update")
        if stores == [0] and len({f["table"]["row"] for f in fields if "table" in f}) != sum("table" in f for f in fields):
            raise ValueError("slices of one row type can share rows")
        if positions != list(range(len(records))) and any(
                k in ("revision", "resized", "extension", "guarded_push", "append_field", "descent",
                                    "descent_query", "tail_query", "frame", "fold", "nest", "link", "row_argument")
                or k == "emission" and not (root[k].get("procedure") is True and "written" in root[k]) for k in root):
            raise ValueError("expected a leading record for a table update")
        if stores and any("append" in table or "grow" in table or "revise" in table and i not in stores
                          for i, (_, group) in enumerate(groups) for f in group for table in [f.get("table", {})]):
            raise ValueError("invalid table write beside several records")
        params = [field["type"] for field in fields] + [params[i] for i in value_positions(root)]
        if writer:
            buffer = len(fields) + value_positions(root).index(place)
            turns = text_turns(root)
            if embedded != [None] * len(records) or any(
                    f.get("table", {}).get(k) for f in fields for k in ("append", "revise", "grow")):
                raise ValueError("unsupported record write beside an output buffer")
        if revision is not None:
            writes = [f["ordinal"] for f in fields if f.get("table", {}).get("revise")]
            slice_edit = any(f.get("table", {}).get("mode") == "mutable" for f in fields)
            if appended and (type(appended[0]) is not int or not slice_edit or appended == [revision]
                             or "append_count" in root
                             or any(f["table"]["mode"] != "dynamic" for f in fields if f["ordinal"] in appended)):
                raise ValueError("invalid append beside a mutable slice")
            if slice_edit and (root["results"] or sum("table" in f for f in fields) != 1 + ("edit_append" in root)):
                raise ValueError("invalid mutable slice profile")
            if (len(records) != 1 + queried or read_only(records[0]) or writes != [revision]
                    or [f["ordinal"] for f in fields if f.get("table", {}).get("append")] != appended
                    or any(t not in TYPES or t == 12 for t in params[len(fields):])):
                raise ValueError("invalid existing-row layout")
        if keyed is not None:
            tables = [f for f in fields if "table" in f]
            written = [r for i, r in enumerate(records) if (not read_only(r) if receiver is None else i == receiver)]
            # Two records of one type would share the fields that name a table.
            if (len(written) != 1 or read_only(written[0]) or len(records) != 1 and (
                        "loops" not in root or len({r["element"] for r in records}) != len(records))
                    or any(f.get("table", {}).get(k) for r in records if r is not written[0] for f in r["observed"]
                           for k in ("revise", "push", "append"))
                    or keyed != [f["ordinal"] for f in tables if f["table"].get("revise")]
                    or [f["ordinal"] for f in tables if f["table"].get("push")] != root.get("pushes", [])
                    or keyed != changed_tables(capture, written[0], {n["id"]: n for n in capture["nodes"]}, len(records) > 1)
                    or any(f["table"]["mode"] not in (("dynamic",) if "through" in f else ("inline", "dynamic"))
                           or f["table"].get("append") for f in tables) or not tables
                    or any(t not in TYPES or t == 12 for t in params[len(fields):])):
                raise ValueError("invalid layout for an update of several tables")
        if collected is not None:
            # The array is the only field of the written record. Every other
            # record is a distinct type and is only read.
            written = [i for i, r in enumerate(records) if not read_only(r)] if receiver is None else [receiver]
            if len(written) != 1 or not 0 <= written[0] < len(records):
                raise ValueError("expected one array to append to")
            output, = written
            first, members = groups[output]
            if (records[output]["declaration"] != -1
                    or any(len(f["table"]["columns"]) != max(len(f["table"]["fields"]), 1) for f in members)
                    or [f["table"].get("grow") for f in members] != [True]
                    or len({r["id"] for r in records}) != len(records)
                    or any(f.get("table", {}).get(k) for i, f in enumerate(fields) if i != first
                           for k in ("grow", "append", "revise"))
                    or any(t not in TYPES or t == 12 for t in params[len(fields):])
                    or signature.get("collected") != {"parameter": positions[output], "list": collected}):
                raise ValueError("invalid array of collected numbers")
        elif signature.get("collected") is not None:
            raise ValueError("invalid array of collected numbers")
        grown = [f["ordinal"] for f in fields if f.get("table", {}).get("grow") and collected is None and placed is None]
        if direct_arrays:
            # Source inputs are separate one-field records. The result
            # keys 1 and 2 distinguish their two field-zero arrays.
            if (resized != [1, 2] or any(type(i) is not int for i in resized)
                    or grown != [0, 0] or positions != [0, 1]
                    or any(r["declaration"] != -1 or r["name"] != "i32[>..]&" for r in records)
                    or any(f["table"]["mode"] != "inline" or f["table"]["row"] != 4 for f in fields)
                    or any(t not in range(1, 10) for t in params[2:]) or capture.get("inlined")
                    or any(k in root for k in ("stores", "lists", "loops", "collected", "placed", "writer"))):
                raise ValueError("invalid pair of resized arrays")
        elif grown != (resized or []) or (resized is not None and (
                len(records) != 1 or read_only(records[0]) or len(grown) != len(fields)
                or any(t not in TYPES or t == 12 for t in params[len(fields):]))):
            raise ValueError("invalid enlarged array layout")
        if rewrites is not None and (
                len(records) != 1 or records[0]["name"].startswith("const ")
                or [f["ordinal"] for f in fields] != rewrites
                or any(f.get("table", {}).get("mode") != "dynamic" or not f["table"].get("revise")
                       or f["table"].get("append") for f in fields)
                or any(t not in TYPES or t == 12 for t in params[len(fields):])):
            raise ValueError("invalid layout of several updated tables")
        if rebuild is not None:
            roles_ = ("clear", "refill", "revise", "append", "grow")
            expected = {rebuild["extent"]: [], rebuild["table"]: ["clear", "refill", "revise"],
                        rebuild["rows"]: ["revise", "append"], rebuild["count"]: None}
            if (records[0]["name"].startswith("const ") or bool(params[len(fields):]) and not root["results"]
                    or {f["ordinal"]: [k for k in roles_ if f["table"].get(k)] if "table" in f else None for f in fields} != expected
                    or any(f["table"]["mode"] != "dynamic" if "table" in f else f["type"] != 5 for f in fields)):
                raise ValueError("invalid layout of a rebuilt table")
        lists = [f["offset"] for f in fields if f["ordinal"] in links]
        if signature.get("lists") != (lists[0] if lists else None):
            raise ValueError("invalid table of the list search")
        if link:
            table = fields[0].get("table", {}) if fields else {}
            if (len(groups[0][1]) != 1 or not table or root["params"][-1] != 5
                    or any(read_only(r) for r in records)):
                raise ValueError("invalid list link receiver")
            columns = [(c["offset"], c["type"]) for c in table["columns"]]
            if link == "cells":
                words = {v["id"]: v for v in capture["components"]}.get(root["params"][1], {})
                if (len(records) != 1 or root["params"][1:3] != [words.get("id")] * 2 or len(params) != 4
                        or tuple(words.get(k) for k in ("kind", "element", "size", "flags", "storage")) != (7, 5, 4, 0, 0)
                        or table["mode"] != "dynamic" or table.get("append")
                        or len(columns) != 1 or columns[0][1] != 4):
                    raise ValueError("invalid pair of writable i64 references")
                params = [params[0], 5, 5, 5]
            elif link == "chain":
                if (len(records) != 1 or params[1:] != [5, 5] or table["mode"] != "dynamic"
                        or table.get("append") or not columns or any(t != 4 for _, t in columns)):
                    raise ValueError("invalid chain update layout")
            elif (len(records) != 2 or len(root["params"]) != 3 or table["mode"] != "inline"
                  or not table.get("append") or columns != [(0, 5), (8, 5)] or table["stride"] != 16
                  or [(f["ordinal"], f["offset"], f["type"]) for f in fields[1:]]
                  != [(0, 0, 5), (1, 8, 5), (2, 16, 5)]
                  or target is not None and (target.get("reserved_row_bytes") != 16 or target.get("reserved_rows"))):
                raise ValueError("invalid list append layout")
    argument = root.get("row_argument")
    if signature.get("row_argument") != argument:
        raise ValueError("by-value row signature mismatch")
    if argument:
        if (len(groups) != 1 or len(fields) != 1 or root["results"] != [5]
                or params[1:] != [argument["id"]] or argument["id"] in TYPES
                or not fields[0].get("table", {}).get("append")
                or fields[0]["table"]["row"] != argument["id"]
                or len(capture["functions"]) != 1 or capture.get("globals")):
            raise ValueError("invalid by-value append layout")
        destination = fields[0]["table"]
    offset_ref = root.get("offset_ref")
    if "offset_ref" in root:
        cell, = [c for c in capture.get("components", []) if c["id"] == offset_ref]
        if (type(offset_ref) is not int or offset_ref in TYPES or offset_ref == root.get("slice_id")
                or cell["kind"] != 7 or cell["size"] != 4 or cell["element"] != 5
                or cell["flags"] or cell["storage"] or params != [root["slice_id"], offset_ref, 5]
                or root["results"] or len(capture["functions"]) != 1 or capture.get("globals")
                or streams or capture.get("signed_arithmetic") or root.get("counter_loop")):
            raise ValueError("invalid cursor offset reference")
        params = [root["slice_id"], 5, 5]
    word_cell = root.get("word_cell")
    if "word_cell" in root:
        position, kind = word_cell
        cell, = [c for c in capture.get("components", []) if c["id"] == kind]
        if (type(position) is not int or type(kind) is not int or kind in TYPES
                or params.count(kind) != 1 or params[position] != kind or not root["results"] or not memory
                or tuple(cell[k] for k in ("kind", "element", "size", "flags", "storage")) != (7, 5, 4, 0, 0)
                or ref or writer or projected or streams or argument or root.get("product")
                or "slice_result" in root or root.get("counter_loop")):
            raise ValueError("invalid i64 cursor reference")
        params = [5 if i == position else t for i, t in enumerate(params)]
    if "slice_id" in root:
        kind = root["slice_id"]
        if ref or writer or not memory or kind in TYPES or kind not in params[len(fields):]:
            raise ValueError("invalid input slice")
        params = params[:len(fields)] + [12 if t == kind else t for t in params[len(fields):]]
    if ("slice_write" in signature and type(signature["slice_write"]) is not int
            or any(signature.get(key) != root.get(key) for key in ("integer_slices", "row_slices", "text_slices", "slice_write"))):
        raise ValueError("slice signature mismatch")
    if "text_slices" in root:
        # Only the outer descriptor is passed by value. Reconstruct the
        # type of each packed header as well as that of the byte it views.
        types = {t["id"]: t for t in capture["components"]}
        if (ref or writer or not memory or len(capture["functions"]) != 1
                or len(root["params"]) != 2 or root["slots"] != [0, 1] or root["results"] != [12]
                or record_positions(root) != [1] or not read_only(root["projected"])
                or len(root["text_slices"]) != 1 or len(params) != len(fields) + 1
                or any(k in root for k in ("integer_slices", "row_slices", "stores", "slice_write", "slice_id"))):
            raise ValueError("invalid input table of byte slices")
        kind, inner = root["text_slices"][0]
        if (kind != root["params"][0] or kind != params[-1] or kind in TYPES or inner in TYPES
                or kind not in types or inner not in types or 6 not in types
                or types[kind]["element"] != inner or types[inner]["element"] != 6
                or any(tuple(types[i][k] for k in ("kind", "array_kind", "size", "flags", "count", "storage",
                                                  "tail", "length_storage")) != (6, 5, 8, 0, -1, 0, -1, -1)
                       for i in (kind, inner))
                or tuple(types[6][k] for k in ("kind", "count", "flags")) != TYPES[6][2:] or types[6]["size"] != 1):
            raise ValueError("invalid packed byte slice layout")
    if any("text_slices" in fn for fn in capture["functions"][1:]):
        raise ValueError("nested byte slice table in a callee")
    slices = slice_tables(root)
    if "row_slices" in root:
        if ref or writer or not memory or len({s["id"] for s in root["row_slices"]}) != len(root["row_slices"]):
            raise ValueError("invalid record slice")
        for item in root["row_slices"]:
            if item["id"] in TYPES or item["id"] not in params[len(fields):] or item != row_slice(capture, item["id"]):
                raise ValueError("record slice differs from its declaration")
    if "integer_slices" in root and (ref or writer or not memory):
        raise ValueError("invalid integer slice")
    for kind, _ in root.get("integer_slices", []):
        if kind in TYPES or kind not in params[len(fields):]:
            raise ValueError("invalid integer slice")
    # A condition on a call reads the callee's own list of slices.
    for fn in capture["functions"][1:]:
        if any(item["id"] not in fn["params"] or item != row_slice(capture, item["id"]) for item in fn.get("row_slices", [])):
            raise ValueError("record slice differs from its declaration in a callee")
        if any(kind not in fn["params"] for kind, _ in fn.get("integer_slices", [])):
            raise ValueError("invalid integer slice in a callee")
    if "slice_write" in root:
        if (len(capture["functions"]) != 1 or not projected or read_only(projected)
                or len(root["params"]) < 2
                or type(root["slice_write"]) is not int or root["slice_write"] != 1
                or root["params"][0] != projected["id"] or root["params"][2:] != [5] * (len(root["params"]) - 2)
                or root.get("integer_slices") != [[root["params"][1], 5]]):
            raise ValueError("invalid exclusive word slice")
    for fn in capture["functions"]:
        for kind, element in fn.get("integer_slices", []):
            check_integer_slice(capture, kind, element, writable=fn is root and "slice_write" in root)
    known = audit_known(capture)
    answers = len(params)
    params = params + [ANSWERS] * len(known)
    ordinary = len(params)
    flags = capture.get("globals", [])
    params = params + [1] * len(flags)
    place_written = positions[written_record(root)] if projected and "written" in (root.get("emission") or {}) else None
    if "built" in root:
        audit_built(capture)
    if (signature["parameters"] != params or signature["results"] != root["results"]
            or repr(signature.get("built")) != repr(root.get("built"))
            or signature.get("globals", []) != flags
            or signature.get("writer") != writer or signature.get("projected") != projected
            or signature.get("output") is not streams or signature.get("offset_ref") != offset_ref
            or signature.get("word_cell") != word_cell
            or signature.get("emission") != root.get("emission")
            or signature.get("written") != place_written or type(signature.get("written")) is not type(place_written)
            or signature.get("link") != link
            or signature.get("revision") != revision or repr(signature.get("keyed")) != repr(keyed)
            or json.dumps(signature.get("stores")) != json.dumps(stores)
            or signature.get("resized") != resized
            or signature.get("edit_append") != root.get("edit_append")
            or signature.get("trace") != trace or type(signature.get("trace")) is not type(trace)
            or signature.get("local_text") is not (True if "local_text" in root else None)
            or signature.get("report") != report or type(signature.get("report")) is not type(report)
            or signature.get("rewrites") != rewrites
            or signature.get("rebuild") != rebuild or signature.get("placed") != placed
            or signature.get("extension") != extension
            or signature.get("receiver") != receiver or type(signature.get("receiver")) is not type(receiver)
            or signature.get("reference") != ref or signature["memory"] != memory
            or signature.get("product") != root.get("product")):
        raise ValueError("captured declaration differs from proof signature")
    env = constructor("Goose_3a_EmptyEnv")
    frame = constructor("Wasm_3a_EmptyPages" if target and target.get("empty_pages") else "Wasm_3a_BaseLocals")
    if target is not None:
        for i, (_, _, slot) in enumerate(known, answers):
            frame = constructor("Wasm_3a_AnswersAt", contract_nat(slot), f"x{i}", frame)
    previous = -1
    for i, flag in enumerate(flags, ordinary):
        address = flag["address"]
        symbol = capture["symbols"][str(flag["symbol"])]
        if (symbol != {"name": flag["name"], "type": "bool", "owner": -1,
                       "node": flag["declaration"], "slot": flag["slot"]}
                or flag["slot"] < len(root["params"]) or not previous < address < (1 << 32)
                or target is not None and address >= 1 << 20):
            raise ValueError("invalid module flag binding")
        previous = address
        if target is not None:
            frame = constructor("Wasm_3a_FlagAt", nat(address & 127), nat(address >> 7 & 127),
                                nat(address >> 14), f"x{i}", frame)
    formals = []
    machine = []
    next_pointer = len(params)
    record = next_pointer + sum(i >= len(fields) and (t == 12 or t in slices) for i, t in enumerate(params))
    addresses = {}
    next_table = record + len(groups) + (2 if link == "cells" else 0)
    emission = root.get("emission")
    if emission and ("branches" in emission or "pair" in emission):
        paired = "pair" in emission
        key = "pair" if paired else "branches"
        targets = emission[key]
        capacity = 12 if paired else 11
        fns = capture["functions"]
        if (set(emission) != {key, "allocates", "capacity", "code"}
                or emission["allocates"] is not False or emission["capacity"] != capacity
                or len(groups) != 1 or len(fields) != 1 or root["results"]
                or root["params"][1:] != ([5] if paired else [5, 5]) or len(flags) != int(paired)
                or fields[0]["ordinal"] != emission["code"]
                or fields[0].get("table", {}).get("mode") != "dynamic"
                or fields[0]["table"]["row"] != 6 or fields[0]["table"].get("append")
                or not isinstance(targets, list) or len(targets) != 2
                or any(type(i) is not int or not 0 < i < len(fns) or fns[i]["index"] != i
                       or not fns[i].get("writer") or fns[i]["results"]
                       or fns[i]["params"] != [fields[0]["type"], 5] for i in targets)
                or target is not None and (target.get("spare_bytes") != capacity
                                            or any(k in target for k in ("spare_lengths",
                                                       "reserved_row_bytes", "reserved_local_bytes")))):
            raise ValueError("invalid output field choice")
    elif emission and emission.get("procedure"):
        audit_procedure(capture, root, emission, groups, target)
    elif emission and "calls" in emission:
        audit_emission_calls(capture, root, emission, groups, fields, target)
    elif emission and "sequence" in emission:
        # Every call receives the one referenced byte array. The kernel
        # checks the reservation where the machine is applied below.
        base = len(fields) - 1
        counted = emission.get("counted")
        # Beside a query only the second record is written. The first one
        # brings its cache and the tables that the query walks.
        written = emission.get("record", 0)
        first, own = groups[written] if type(written) is int and 0 <= written < len(groups) else (0, [])
        # A search before the count reads one more table.
        search = emission.get("search")
        extra = {k for k in ("counted", "search", "record") if emission.get(k) is not None}
        # A counting writer observes the byte array and its counter only,
        # so the machine cannot store another field unseen.
        if (set(emission) != {"allocates", "code", "sequence"} | extra
                or search is not None and (counted is None or type(search) is not int or search == emission["code"])
                or counted is not None and (len(own) != 2 + (search is not None) or not capture.get("signed_arithmetic")
                                            or [f["type"] for f in own if f["ordinal"] == counted and "table" not in f] != [5])
                or root["results"] != ([5] if counted is not None else []) or emission["allocates"] is not False
                or type(emission["sequence"]) is not int or emission["sequence"] < len(root["params"])
                or len(groups) != 1 + queried or any(t not in TYPES for t in root["params"][1 + queried:])
                or queried and (search is None or records[0]["element"] == records[1]["element"] or read_only(records[1])
                                or first != 2 or any(f.get("table", {}).get("mode") != "dynamic" for f in fields[:first])
                                or sorted(f["ordinal"] for f in fields[:first]) != sorted({revision, root.get("walk", [0, None])[1]} - {None})
                                or root["walk"][0] != 0)
                or sorted(f["ordinal"] for f in own if "table" in f) != sorted({emission["code"], search} - {None})
                or any(f["table"]["mode"] != "dynamic" or f["table"].get("append")
                       or (f["table"]["row"] == 6) != (f["ordinal"] == emission["code"])
                       for f in own if "table" in f)
                or target is not None and (
                    type(target.get("spare_bytes")) is not int or not 0 <= target["spare_bytes"] <= 8191
                    or any(type(i) is not int or not base < i < len(params) or params[i] != 12
                           for i in target.get("spare_lengths", []))
                    or any(k in target for k in ("reserved_row_bytes", "reserved_local_bytes", "static_data")))):
            raise ValueError("invalid record field writer")
    elif emission:
        local = emission.get("locals")
        observed = {f["ordinal"]: f["table"] for f in fields if "table" in f}
        expected = {emission["code"], emission["events"]}
        if local is not None:
            expected.add(local)
        if (len(groups) != 1 or len(expected) != 2 + (local is not None)
                or set(observed) != expected or bool(emission["allocates"]) != (local is not None)
                or root["results"] != ([] if local is None else [5])
                or any(t["mode"] != "dynamic" or bool(t.get("append")) != (field != emission["code"])
                       for field, t in observed.items())
                or observed[emission["code"]]["row"] != 6 or observed[emission["events"]]["stride"] != 9
                or (local is not None and observed[local]["row"] != 5)
                or emission["capacity"] not in (1, 11)
                or target is not None and (target.get("spare_bytes") != emission["capacity"]
                                            or target.get("spare_lengths")
                                            or target.get("reserved_local_bytes") != (8 if local is not None else None))):
            raise ValueError("invalid disjoint output fields")
    if root.get("guarded_push"):
        destinations = [f for f in fields if f.get("table", {}).get("append")]
        if (root["results"] or len(groups) != 1 or len(destinations) != 1
                or destinations[0]["ordinal"] != root.get("append_field")
                or destinations[0]["table"]["mode"] != "dynamic"
                or root.get("append_count", 1) != 1):
            raise ValueError("invalid conditional append target")
    for i, field in enumerate(fields):
        if table := field.get("table"):
            if ((not root["results"] or receiver is not None) and not root.get("guarded_push")
                    and not emission and not link and revision is None and extension is None
                    and resized is None and not stores and not writer and keyed is None
                    and rewrites is None and rebuild is None and collected is None and report is None):
                # The sole output is a scalar record. An observed table
                # may only occur on a different, read-only record.
                output = receiver if receiver is not None else writable[0]
                first, members = groups[output]
                if first <= i < first + len(members) or table.get("append") or table.get("revise"):
                    raise ValueError("unsupported writable table argument")
            addresses[i] = next_table
            next_table += 1 + int(table["mode"] == "dynamic")
    inner_pointers = {position: next_table + i for i, position in enumerate(stored_references(records))}
    next_table += len(inner_pointers)
    images = target.get("static_views", []) if target else []
    view_result = root["results"] in ([12], [root.get("slice_result", -1)])
    # A predicate may get its text through projected fields or directly
    # from one packed byte slice. In the latter case the data pointer
    # precedes all image pointers and there are no record addresses.
    # A query that publishes into one record keeps its text apart from it.
    predicate = root["results"] == [1] and (projected or receiver is None and params == [12] and memory)
    # Integer tags compare against one byte buffer in the projected
    # input. Image arguments follow every record and table address.
    tag = (root["results"] == [5] and projected and not link and not emission
           and not root.get("product")
           and params.count(12) + sum(f.get("table", {}).get("row") == 6 for f in fields) == 1)
    deferred = bool(writer and writer.get("deferred"))
    beside = bool(writer and projected)
    plain = bool(writer) and set(writer) == {"name", "id", "element"}
    # A procedure may read a flag too. No text may hold the flag's byte.
    kept = bool(flags) and not (emission and "steps" in emission
                                and all(not i["address"] <= f["address"] < i["address"] + len(i["bytes"]) for i in images for f in flags))
    if images and (kept or ref or writer and not (beside or deferred or plain) or revision is not None and not queried
                   or not (streams or trace is not None or report is not None or view_result or predicate or tag or beside or deferred or plain
                           or emission and emission.keys() & {"sequence", "steps"})):
        raise ValueError("expected a predicate, i64 tag or byte view without global flags")
    for image in (target or {}).get("output_globals", []):
        a = image["address"]
        frame = constructor("Wasm_3a_GlobalView", nat(a & 127), nat(a >> 7 & 127),
                            nat(a >> 14), vector(map(nat, image["bytes"])), frame)
    for pos, image in enumerate(images):
        a = image["address"]
        frame = constructor("Wasm_3a_ImageAt", nat(a & 127), nat(a >> 7 & 127),
                            nat(a >> 14), f"x{next_table + pos}", vector(map(nat, image["bytes"])), frame)
    bound = {}
    if holds_variables(root) and (flags or images or (target or {}).get("output_globals") or writer
                                  or emission and not emission.get("procedure")
                                  or link or "built" in root):
        raise ValueError("unsupported data beside module variables")
    moved = {f["offset"]: at for f, (_, at) in zip(records[0]["observed"], places(records[0], target["variable_step"]))} if target is not None and holds_variables(root) else {}
    procedure = emission if emission and emission.get("procedure") else None
    joined = {i: base for i, _, base in joined_records(root)} if procedure else {}
    shifts = {i: shift for i, shift, _ in joined_records(root)} if procedure else {}
    if direct_arrays:
        joined = {0: 0, 1: records[0]["bytes"]}
    for position, (first, observed) in enumerate(groups):
        written = emission and position == written_record(root)
        # A pair of resized arrays shares a layout without emitting bytes.
        code_field = emission.get("code") if written or (procedure and position in joined) else None
        beside = procedure and position not in joined
        mutable = ((not root["results"] or receiver is not None or rebuild or placed is not None) and report is None and not root.get("guarded_push") and not emission
                   and not writer and not (link and position == 0) and (revision is None or slice_edit)
                   and receiver in (None, position) and (not stores or position in stores)
                   and not read_only(records[position]))
        value = "Semantics_3a_blank"
        if trace is not None:
            value = f"(Semantics_3a_put {nat(trace, 8191)} (Semantics_3a_bit (.True, ())) {value})"
        cells = inner = constructor("Wasm_3a_Unknown")
        if position in joined and position != max(joined):
            cells = FOLLOWING
        reserved = None
        for i, field in reversed(list(enumerate(observed, first))):
            offset = nat(moved[field["offset"]] if moved and position == 0 else joined.get(position, 0) + field["offset"], 8191)
            table = field.get("table")
            tag = ("buffer" if code_field == shifts.get(position, 0) + field["ordinal"] else
                   "view" if table and packed_bytes(table) else
                   "table" if table else "bit" if field["type"] == 1 else "word")
            # An i64 field of a sequence of appends is its 64-bit pattern.
            masked = bool(field["type"] in (5, 9) and capture.get("signed_arithmetic")
                          and emission and "sequence" in emission)
            if masked:
                tag = "word64"
            ordinal = nat(field["ordinal"], 8191)
            arg = f"+x{i}" if tag == "view" else f"x{i}"
            value = f"(Semantics_3a_put {ordinal} (Semantics_3a_{tag} {arg}) {value})"
            # Source proofs have no target module. Their absence of a Wasm
            # width type says nothing about the format of a table column.
            if target is None:
                continue
            if table:
                columns = column_slots(table["columns"], "\nWasm_3a_Width :" not in kernel)
                if beside:
                    columns = constructor("Wasm_3a_ReadOnly", columns)
                elif procedure:
                    count = dict(target["procedure"]["rows"]).get(joined[position] + field["offset"], 0)
                    if count > 1:
                        columns = constructor("Wasm_3a_Batch", nat(count), columns)
                    if count:
                        columns = constructor("Wasm_3a_Reserved", columns)
                    if table["mode"] == "mutable":
                        columns = constructor("Wasm_3a_SliceAt", offset, columns)
                    elif table["mode"] == "slice" and vector_probe(capture):
                        columns = constructor("Wasm_3a_ReadOnly", columns)
                    if shifts[position] + field["ordinal"] in emission.get("fits", ()):
                        columns = constructor("Wasm_3a_Elastic", columns)
                elif rebuild:
                    if field["ordinal"] != rebuild["extent"]:
                        columns = constructor("Wasm_3a_Growable", offset, columns)
                    if any(k in target for k in ("reserved_rows", "reserved_row_bytes")):
                        raise ValueError("unexpected row reservation in a table rebuild")
                elif placed is not None:
                    if table.get("append") or table.get("grow"):
                        columns = constructor("Wasm_3a_Growable", offset, columns)
                    if any(k in target for k in ("reserved_rows", "reserved_row_bytes")):
                        raise ValueError("unexpected row reservation beside index arrays")
                elif table.get("append"):
                    count = root.get("append_count", 1)
                    key = ("reserved_local_bytes" if emission and emission.get("locals") == field["ordinal"]
                           else "reserved_row_bytes")
                    if (type(count) is not int or count < 1 or target.get("reserved_rows", 1) != count
                            or target.get(key) != table["stride"] * count):
                        raise ValueError("missing row reservation")
                    if count > 1:
                        columns = constructor("Wasm_3a_Batch", nat(count), columns)
                    columns = constructor("Wasm_3a_Reserved", columns)
                elif table.get("grow"):
                    columns = constructor("Wasm_3a_Growable", offset, columns)
                elif slice_edit or rewrites or stores and mutable or table.get("revise") and field["ordinal"] in (keyed or ()):
                    if table.get("push"):
                        columns = columns.replace(constructor("Wasm_3a_Unknown"),
                                                  constructor(
                                                      "Wasm_3a_Append", constructor("Wasm_3a_Spare", constructor(str(target["push_arena"])))))
                    columns = constructor("Wasm_3a_SliceAt", offset, columns)
                elif revision is not None and field["ordinal"] != revision and not (queried and written):
                    columns = constructor("Wasm_3a_ReadOnly", columns)
                ptr = addresses[i]
                if packed_bytes(table):
                    fixed = emission and "steps" in emission and not beside and shifts.get(position, 0) + field["ordinal"] != emission.get("code")
                    slot = constructor("Wasm_3a_DirectSlice" if fixed else "Wasm_3a_Packed",
                                       f"x{ptr}", f"(Semantics_3a_count x{i})", f"x{i}")
                else:
                    slot = constructor("Wasm_3a_Rows", f"x{ptr}", nat(table["stride"], 8191), columns, f"x{i}")
                if table["mode"] == "dynamic":
                    slot = constructor("Wasm_3a_Header", f"x{ptr + 1}", slot)
                    if "same" in root and position == written_record(root) and field["ordinal"] == root["same"][1]:
                        header = slot
                elif table["mode"] == "inline":
                    slot = constructor("Wasm_3a_Inline", slot)
            else:
                kind = {1: "Flag", 4: "Full32", 8: "Full32", 6: "Small", 5: "Long", 9: "Long"}[field["type"]]
                slot = constructor("Wasm_3a_" + kind, f"(Semantics_3a_bits64 x{i})" if masked else f"x{i}")
            if "reference" in field:
                if mutable:
                    raise ValueError("stored reference in a written record")
                inner = constructor("Wasm_3a_Cell", offset, slot, inner)
            elif root.get("guarded_push") and table and table.get("append"):
                # The machine finds the append table by its tag alone.
                if reserved is not None:
                    raise ValueError("more than one append table")
                reserved = offset, slot
            elif not mutable:
                cells = constructor("Wasm_3a_Cell", offset, slot, cells)
            else:
                key = nat(position + 1) if direct_arrays else ordinal
                cells = constructor("Wasm_3a_Entry", offset, key, slot, cells)
        if reserved:
            cells = constructor("Wasm_3a_Cell", *reserved, cells)
        if position in inner_pointers and target is not None:
            start, = {f["reference"]["offset"] for f in observed if "reference" in f}
            cells = constructor("Wasm_3a_Cell", nat(start, 8191),
                                constructor("Wasm_3a_Record", f"x{inner_pointers[position]}", nat(0), inner), cells)
        if embedded[position]:
            key = nat(embedded[position]["ordinal"], 8191)
            value = f"(Semantics_3a_put {key} {value} Semantics_3a_blank)"
        env = constructor("Goose_3a_Bind", nat(positions[position]), value, env)
        if beside:
            cells = constructor("Wasm_3a_ReadOnly", cells)
        if joined.get(position):
            # The first written record's local holds the fields of all of them.
            start = positions[min(joined)]
            bound[start] = bound[start].replace(FOLLOWING, cells)
            cells = constructor("Wasm_3a_Unknown")
        shape = "Mutable" if mutable else "Record"
        address = constructor("Wasm_3a_" + shape, f"x{record + position}", nat(joined.get(position, 0), 8191), cells)
        if stores and mutable:
            address = constructor("Wasm_3a_Owned", nat(stores.index(position)), address)
        bound[positions[position]] = address
        if "same" in root and position == written_record(root):
            bound[root["same"][0]] = header
    values = value_positions(root) if projected else []
    for i, t in enumerate(params):
        if i in addresses:
            ty = "(List -.Q2 -Nat)" if packed_bytes(fields[i]["table"]) else ROWS
        elif argument and i == 1:
            ty = "(List -.Q2 -Nat)"
        elif t in slices or i == 0 and writer and writer.get("record"):
            ty = ROWS
        elif t == ANSWERS:
            ty = "Semantics_3a_Atom"
        elif t in TYPES:
            ty = "(List -.Q2 -Nat)" if memory and t == 12 else TYPES[t][1]
        else:
            raise ValueError("unknown input type")
        name = f"x{i}"
        formals.append((name, ty))
        reused = (memory and t == 12) or (i in addresses and packed_bytes(fields[i]["table"]))
        machine.append(("+" + name if reused else name, ty))
        if i >= ordinary:
            index = nat(flags[i - ordinary]["slot"])
            env = constructor("Goose_3a_Bind", index, f"(Semantics_3a_bit {name})", env)
            continue
        if t == ANSWERS:
            env = constructor("Goose_3a_Bind", contract_nat(known[i - answers][2]), constructor("Semantics_3a_Good", name), env)
            continue
        if (ref and i == 1) or i < len(fields):
            continue
        if argument and i == 1:
            count = nat(len(destination["fields"]), 8191)
            value = f"(Semantics_3a_by__value {count} {name})"
            slot = constructor("Wasm_3a_RowArgument", nat(destination["stride"], 8191), name)
        elif t in slices:
            value = f"(Semantics_3a_table {name})"
            columns = (constructor("Wasm_3a_Listed", constructor("Wasm_3a_TextColumn"))
                       if slices[t].get("texts") else column_slots(slices[t]["columns"]))
            slot = constructor("Wasm_3a_Rows", f"x{next_pointer}", nat(slices[t]["stride"], 8191), columns, name)
            next_pointer += 1
        elif t == 12:
            pointer = f"x{next_pointer}"
            next_pointer += 1
            if ref and i == 0:
                value = "(Semantics_3a_cursor +x0 x1)"
                slot = constructor("Wasm_3a_Ref", f"x{record}", pointer, name, "x1")
            elif writer and i == 0 and writer.get("record"):
                stride = writer["growth"]
                if (type(stride) is not int or not 1 <= stride <= 127 or params != [12, 5]
                        or len(capture["functions"]) != 1 or flags or not root.get("packed_constructors")
                        or target is not None and (target.get("growth_stride") != stride
                            or target.get("scratch_bytes", 0) < stride
                            or any(k in target for k in ("spare_lengths", "spare_bytes", "static_data")))):
                    raise ValueError("invalid packed growth reservation")
                value = f"(Semantics_3a_table {name})"
                literals = packed_images(target.get("growth_images", []) if target else [])
                slot = constructor("Wasm_3a_Rows", pointer, nat(stride), literals, name)
                if "growth_field" in writer:
                    offset = audit_growth_field(capture, writer)
                    cell = constructor("Wasm_3a_Cell", nat(offset, 8191), slot, constructor("Wasm_3a_Unknown"))
                    slot = constructor("Wasm_3a_Record", f"x{record}", nat(0), cell)
            elif writer and i == buffer:
                value = f"(Semantics_3a_buffer {name})"
                if writer.get("growth"):
                    stride = {"u8[>..]&": 1, "i32[>..]&": 4, "i64[>..]&": 8}.get(writer["name"])
                    if (stride is None or type(writer["growth"]) is not int or writer["growth"] != stride
                            or params != [12, 5] or len(capture["functions"]) != 1
                            or flags
                            or target is not None and (target.get("growth_stride") != stride or any(
                                k in target for k in ("spare_lengths", "spare_bytes", "static_data")))):
                        raise ValueError("invalid scalar growth reservation")
                    fixed = 0
                else:
                    fixed = target["spare_bytes"] if target is not None else 0
                capacity = contract_nat(fixed)
                for j, pos in enumerate(target.get("spare_lengths", []) if target else []):
                    # The text that the root counts over is a field of its record.
                    if (type(pos) is not int or pos != turns and (
                            not len(fields) <= pos < len(params) or pos == buffer or params[pos] != 12)):
                        raise ValueError("invalid input slice in writer reservation")
                    count = f"(Semantics_3a_count x{pos})"
                    capacity = f"(Nat.add {capacity} {count})" if j or fixed else count
                extra = []
                if "\nWasm_3a_Workspace :" in kernel:
                    image = constructor("Wasm_3a_Apart" if turns is not None else "Wasm_3a_Unknown")
                    if target and (data := target.get("static_data")):
                        a = data["address"]
                        image = constructor("Wasm_3a_Image", nat(a & 127), nat(a >> 7 & 127),
                                            nat(a >> 14), vector(map(nat, data["bytes"])))
                    extra.append(image)
                slot = constructor("Wasm_3a_Output", pointer, name, capacity, *extra)
            elif memory:
                value = f"(Semantics_3a_view +{name})"
                slot = constructor("Wasm_3a_Packed", pointer, f"(Semantics_3a_count {name})", name)
            else:
                value = f"(Semantics_3a_extent {name})"
                slot = constructor("Wasm_3a_Packed", pointer, name, constructor("Nil"))
        else:
            tag = {1: "bit", 2: "i8", 3: "i16", 10: "f32", 11: "f64"}.get(t, "word")
            value = f"(Semantics_3a_{tag} {name})"
            kind = {1: "Flag", 2: "Signed8", 3: "Signed16", 4: "Full32",
                    6: "Small", 7: "Half", 8: "Full32", 10: "Float32", 11: "Float64"}.get(t, "Long")
            if (writer and not projected or root.get("counter_loop")) and t in (5, 9):
                kind = "Wide"
            if t in (5, 9) and (capture.get("signed_arithmetic") or root.get("counter_loop")
                                or writer and (writer.get("loop_bound") or writer.get("growth"))):
                value = f"(Semantics_3a_word64 {name})"
                name = f"(Semantics_3a_bits64 {name})"
            if t in (4, 8) and stores_words(root):
                value = f"(Semantics_3a_word32 {name})"
                name = f"(Semantics_3a_bits32 {name})"
            slot = constructor("Wasm_3a_" + kind, name)
        if offset_ref and i == 1:
            slot = constructor("Wasm_3a_RefWord", f"x{record}", nat(0), name)
        if word_cell and i == word_cell[0]:
            # The distinguished tail selects a result paired with the final
            # cell. It cannot arise from an ordinary record's field list.
            entry = constructor("Wasm_3a_Entry", nat(0), nat(0), slot, constructor("Wasm_3a_Position"))
            slot = constructor("Wasm_3a_Mutable", f"x{record}", nat(0), entry)
        elif (word_cell or "loops" in root) and i == 0 and t == 12:
            # Its sums are ordinary i64 sums, not positions in this text.
            slot = constructor("Wasm_3a_DirectSlice", pointer, f"(Semantics_3a_count {name})", name)
        if link == "cells" and i in (1, 2):
            slot = constructor("Wasm_3a_RefWord", f"x{record+i}", nat(8 * (i - 1)), name)
        index = values[i - len(fields)] if projected else i - int(bool(ref) and i > 1)
        env = constructor("Goose_3a_Bind", nat(index), value, env)
        bound[index] = slot
    if target is not None and holds_variables(root):
        # The code has no parameter for this record. It names each variable by its address.
        listed = constructor("Wasm_3a_NoPlace")
        for a, at in reversed(places(records[0], target["variable_step"])):
            if a >= 1 << 20:
                raise ValueError("invalid address of a module variable")
            listed = constructor("Wasm_3a_Place", nat(a & 127), nat(a >> 7 & 127), nat(a >> 14), nat(at, 8191), listed)
        frame = constructor("Wasm_3a_VariablesAt", listed, bound.pop(0), frame)
        bound = {i - 1: slot for i, slot in bound.items()}
    for index, slot in sorted(bound.items()):
        frame = constructor("Wasm_3a_SetAt", nat(index), slot, frame)
    input_definition(kernel, "Capture", formals, "Goose_3a_Env", env)
    if target is not None:
        single = ref or offset_ref or word_cell or writer and writer.get("growth_field")
        pointers_end = next_table if projected else record + int(bool(single))
        machine.extend((f"x{i}", "Nat") for i in range(len(params), pointers_end + len(images)))
        if target.get("result_abi") == "indirect":
            dest = f"x{len(machine)}"
            machine.append((dest, "Nat"))
            slot = constructor("Wasm_3a_Dest", dest, nat(0))
            if "built" in root:
                fields = constructor("Wasm_3a_Unknown")
                for col in reversed(new_columns(root["built"])):
                    unset = column_slots([{**col, "offset": 0, "ordinal": 0}])
                    fields = constructor("Wasm_3a_Entry", nat(col["offset"], 8191), nat(col["ordinal"], 8191),
                                         unset, fields)
                slot = constructor("Wasm_3a_Mutable", dest, nat(0), fields)
            frame = constructor("Wasm_3a_SetAt", nat(len(root["params"]) - holds_variables(root)), slot, frame)
        if "same" in root:
            # The table occurs twice, so its inputs are marked for reuse.
            twice = set(re.findall(r"\bx[0-9]+\b", header))
            machine = [("+" + name if name in twice else name, ty) for name, ty in machine]
        input_definition(kernel, "Target", machine, "Wasm_3a_Locals", frame)


def copied_load_statement():
    # The source address, padding before the field and the complete row
    # are independent of the frame size and of the old frame contents.
    payload = "(List -.Q2 -Nat)"
    params = ["Wasm_3a_Width", payload, payload, payload, "Wasm_3a_Slot",
              "Wasm_3a_Stack", "Wasm_3a_Locals", "Wasm_3a_Slot", "Nat", "Wasm_3a_Slot", "Nat"]
    head = "".join(f"∀+x{i} : {kind} -> " for i, kind in enumerate(params))
    length = "(Semantics_3a_count (Memory_3a_append x2 x3))"
    at = "(Semantics_3a_count x2)"
    after = constructor("Wasm_3a_Copying", "x7", "x8", "x4")
    return (head + f"∀x11 : {{(Nat.is__le {length} x8) == (.True, ()) : Bool}} -> "
            f"∀x12 : {{(Wasm_3a_field x4 +{at}) == (Records_3a_read x0 x3) : Wasm_3a_Slot}} -> "
            f"{{(Tables_3a_from__copy x0 {at} x10 (Tables_3a_snapshot +{length} "
            "(Semantics_3a_count x1) x4 x5 x6 x7 x8 x9 x10)) == (Wasm_3a_read__field "
            f"(Records_3a_read x0 (Records_3a_absolute +x1 +x2 x3)) x0 x6 x5 {after}) : Wasm_3a_Flow}}")


def float_frame(root, source):
    """Whether the captured program reads the bytes of a floating-point value."""
    if root.get("float_frame", False) is not ("G.FloatBytes{" in source):
        raise ValueError("invalid frame for the bytes of a floating-point value")
    return "float_frame" in root


def loop_arguments(wasm, limits):
    """The width and the limits of a query with a limit for each loop."""
    def call(name, *args):
        return (constructor(name.replace("W.", "Wasm_3a_"), *args) if name.startswith("W.") else
                f"({name.replace('S.', 'Semantics_3a_')} {' '.join(a.replace('input', 'x') for a in args)})")
    return write_limits(wasm["loops"], *limits, call=call,
                        number=lambda n, term: nat(n) if term is None else constructor("Succ", term),
                        plus=lambda a, b: f"(Nat.add {a} {b})")


def decimal_slots(word):
    """The direct decimal writer with its actual output length and any extra room.

    x0 is the prefix, x1 the input word, x2 the buffer address and x4 the extra room.
    The main execution theorem still supplies the fixed reservation for linked calls.
    """
    bits = "(Semantics_3a_bits64 x1)"
    digits = (f"(Semantics_3a_signed__digits +{bits})" if word == 5 else
              f"(Semantics_3a_digits__of +{nat(20)} {bits})")
    room = f"(Nat.add x4 (Semantics_3a_count {digits}))"
    out = constructor("Wasm_3a_Output", "x2", "x0", room, constructor("Wasm_3a_Unknown"))
    base = constructor("Wasm_3a_SetAt", nat(0), out, constructor("Wasm_3a_BaseLocals"))
    return constructor("Wasm_3a_SetAt", nat(1), constructor("Wasm_3a_Wide", bits), base)


def exact_checks(kernel, signature, wasm, contracts, post, walk=None, search=None, walks=None, span=False,
                 breaks=False, nest=None, budgets=None, deep=None, limited=(), values=False, depth=False,
                 limits=None, listing=False, partial=False):
    """Match the whole theorem, including quantifiers and all premises.

    Reconstruct the expected BendTT terms from the checked signature, without
    parsing either the generator's Bend source or the user's proof script.
    """
    params = signature["parameters"]
    memory = signature["memory"]
    if wasm is not None and wasm["memory"] != memory:
        raise ValueError("inconsistent memory profile")
    predicate = (not signature.get("reference") and not signature.get("word_cell")
                 and signature.get("revision") is None and signature.get("receiver") is None
                 and signature["results"] == [1]
                 and not (signature.get("emission") or {}).get("procedure"))
    result = "(Maybe -.Q2 -Bool)" if predicate else "Semantics_3a_Value"
    payload = "Bool" if predicate else "Semantics_3a_Atom"
    answer_tag = ".Some" if predicate else ".Semantics_3a_Good"
    first = signature.get("projected")
    records = [first, *first.get("others", [])] if first else []
    fields = [f for r in records for f in leaves(r)]
    tables = {i: f["table"] for i, f in enumerate(fields) if "table" in f}
    slices = slice_tables(signature)
    formals = ["(List -.Q2 -Nat)" if i == 1 and signature.get("row_argument") else
               "(List -.Q2 -Nat)" if i in tables and packed_bytes(tables[i]) else
               ROWS if i in tables or t in slices or i == 0 and signature.get("writer", {}).get("record")
               else "Bool" if t == 1
               else "(List -.Q2 -Nat)" if memory and t == 12 else "Semantics_3a_Atom" if t == ANSWERS else "Nat"
               for i, t in enumerate(params)]
    count = len(params)

    def bind(types, reuse=False):
        mark = "+" if reuse else ""
        return "".join(f"∀{mark}x{i} : {ty} -> " for i, ty in enumerate(types))

    def apply(label, args):
        return f"({label} {' '.join(args)})" if args else label

    model = apply("Model_3a_run", [f"+x{i}" for i in range(count)])
    env = apply("Capture_3a_inputs", [f"x{i}" for i in range(count)])

    def evaluate(modulus=None):
        policy = ("(.Semantics_3a_Exact, ())" if modulus is None
                  else f"(.Semantics_3a_Modulo, (x{modulus}, ()))")
        return f"(Goose_3a_eval Capture_3a_tree +{env} +{policy})"

    def observe(term):
        return f"(Semantics_3a_predicate {term})" if predicate else term

    def answers(term, i):
        return f"{{{term} == ({answer_tag}, (x{i}, ())) : {result}}}"

    def transfer(inputs, runner, reuse, guarded=False):
        i = len(inputs) + int(guarded)
        return (bind(inputs, reuse) + (f"∀x{len(inputs)} : {condition} -> " if guarded else "") + f"∀x{i} : {payload} -> ∀x{i+1} : {answers(model, i)} -> "
                + answers(observe(runner), i))

    conditional = bool(contracts and contracts.entry)
    condition = (f"{{(Goose_3a_eval Requires_3a_entry +{env} +(.Semantics_3a_Exact, ())) == "
                 "(Semantics_3a_bit (.True, ())) : Semantics_3a_Value}")

    def domain(inputs):
        extra = f"∀x{len(inputs)} : {condition} -> " if conditional else ""
        return bind(inputs, True) + extra

    witness = count + int(conditional)
    expected = {
        "translation": bind(formals) + f"{{{model} == {observe(evaluate())} : {result}}}",
        "preservation": transfer(formals + ["Nat"], evaluate(count), False),
        "Safety_3a_total": (domain(formals) + f"(Exists -{payload} -λ-x{witness} => "
                            + answers(model, witness) + ")"),
    }
    if post is not None:
        expected_value = f"(Goose_3a_eval LAWS_3a_expected +{env} +(.Semantics_3a_Exact, ()))"
        expected["LAWS_3a_returns"] = (domain(formals)
            + f"{{{model} == {observe(expected_value)} : {result}}}")
    if conditional:
        possible = condition
        for i, ty in reversed(list(enumerate(formals))):
            possible = f"(Exists -{ty} -λ-x{i} => {possible})"
        expected["Safety_3a_satisfiable"] = possible
    if contracts and contracts.effect:
        effect = f"(Goose_3a_eval Requires_3a_effect +{env} +(.Semantics_3a_Exact, ()))"
        expected["Safety_3a_effect"] = domain(formals) + f"{{{evaluate()} == {effect} : Semantics_3a_Value}}"
    agreements = [("calls", "rules")] if contracts and contracts.calls else []
    if contracts and contracts.summaries:
        agreements.append(("summaries", "summaries"))
    for law, rules in agreements:
        tree = f"(Contracts_3a_enforce Capture_3a_tree +Requires_3a_{rules})"
        guarded = f"(Goose_3a_eval {tree} +{env} +(.Semantics_3a_Exact, ()))"
        expected[f"Safety_3a_{law}"] = domain(formals) + f"{{{guarded} == {evaluate()} : Semantics_3a_Value}}"
    inputs = formals + ["Nat"]
    runner = evaluate(count)
    if wasm is not None:
        actuals = [f"+x{i}" if (memory and t == 12) or (i in tables and packed_bytes(tables[i]))
                   else f"x{i}" for i, t in enumerate(params)]
        pointers = (sum(i >= len(fields) and (t == 12 or t in slices) for i, t in enumerate(params)) + sum(1 + int(t["mode"] == "dynamic") for t in tables.values())
                    + int(bool(signature.get("reference") or signature.get("offset_ref") or signature.get("word_cell")
                               or signature.get("writer", {}).get("growth_field"))) + len(records)
                    + len(stored_references(records))
                    + (2 if signature.get("link") == "cells" else 0)
                    + len(wasm.get("static_views", [])) + int(wasm.get("result_abi") == "indirect"))
        actuals += [f"x{count+i}" for i in range(pointers)]
        if "same" in signature:
            # The table that a parameter repeats, with its two addresses.
            shared = [f for r in records[:written_record(signature)] for f in leaves(r)]
            shared, = (len(shared) + i for i, f in enumerate(leaves(records[written_record(signature)]))
                       if f["ordinal"] == signature["same"][1])
            at = len(actuals) - sum(1 + int(t["mode"] == "dynamic") for i, t in tables.items() if i >= shared)
            for i in (shared, at, at + 1):
                actuals[i] = f"+x{i}"
        inputs = formals + ["Nat"] * (pointers + 1)
        slots = apply("Target_3a_inputs", actuals)
        m = len(actuals)
        if signature.get("offset_ref"):
            runner = f"(Wasm_3a_slice__groups Target_3a_code +{slots} x{m})"
        elif signature.get("output"):
            out, err = wasm["streams"]
            runner = f"(Wasm_3a_output Target_3a_code {slots} x{m} {nat(out)} {nat(err)})"
        elif signature.get("trace") is not None:
            out, err = wasm["streams"]
            runner = (f"(Wasm_3a_run__traced +Target_3a_code +{slots} x{m} "
                      f"{nat(signature['trace'], 8191)} {nat(out)} {nat(err)})")
        elif signature.get("report") is not None:
            report = "text__report" if signature.get("local_text") else "reported"
            runner = f"(Wasm_3a_run__{report} +Target_3a_code +{slots} x{m} {nat(wasm['report'], 16383)})"
        elif deep is not None or limited:
            if len(limited) != len(wasm.get("limited", [])) or walk is not None and walk not in tables:
                raise ValueError("missing recursive query or loop bound")
            visits = nat(1) if walk is None else constructor("Succ", f"(Semantics_3a_rows x{walk})")

            def bounded(calls, table):
                if table not in tables:
                    raise ValueError("missing row bound for recursive calls")
                return (constructor("Succ", f"(Semantics_3a_rows x{table})") if calls is None else
                        f"(Semantics_3a_after__known (Semantics_3a_rows x{table}) +{nat(calls)})")

            # Each entry is the bound of one callee, in the order of its binding.
            entries = [constructor("Wasm_3a_Query", f"Target_3a_target{i}", nat(arity), bounded(*bound))
                       for i, (arity, *bound) in zip(wasm.get("limited", []), limited)]
            code = "Target_3a_code"
            if limits is not None:
                if signature.get("receiver") is not None:
                    raise ValueError("a query that calls itself beside a written record and a result")
                runner = (f"(Wasm_3a_looped__calling {code} {slots} x{m} {' '.join(loop_arguments(wasm, limits))} "
                          f"{vector(entries)} {visits})")
            elif deep is None:
                runner = f"(Wasm_3a_calling {code} +{slots} x{m} {vector(entries)} +{visits})"
            elif not wasm.get("recursive"):
                raise ValueError("missing recursive binding")
            else:
                arity, *bound = deep
                if entries:
                    code = f"(Wasm_3a_attached {code} +{vector(entries)} +{visits})"
                fn = "Wasm_3a_limited__calls"
                if "scratch_bytes" in wasm:
                    # Each call of the query has a stack frame of its own.
                    if entries:
                        raise ValueError("a stack frame beside a query with other recursive queries")
                    fn, code = "Wasm_3a_limited__frames", f"+{code}"
                runner = (f"({fn} {code} +{slots} x{m} Target_3a_recursion {nat(arity)} "
                          f"{bounded(*bound)} +{visits})")
        elif nest is not None and "nested_calls" in wasm:
            if walk not in tables or wasm.get("recursive"):
                raise ValueError("missing loop bound for a nested search")
            index, = wasm["nested"]
            runner = (f"(Wasm_3a_nested__entry Target_3a_code {slots} x{m} +Target_3a_target{index} "
                      f"Target_3a_callee{index} +{nat(len(nest['params']))} {nat(nest['limit'])} +x{walk})")
        elif nest is not None:
            if walk not in tables or len(tables) != 1 or not wasm.get("recursive"):
                raise ValueError("missing loop bound for nested calls")
            runner = (f"(Wasm_3a_nested__calls Target_3a_code {slots} x{m} Target_3a_recursion "
                      f"+{nat(len(nest['params']))} {nat(nest['limit'])} +x{walk})")
        elif limits is not None:
            if signature.get("emission"):
                runner = procedure_call(slots, m, signature, wasm, loop_arguments(wasm, limits))
            elif signature.get("writer") and records and ANSWERS in params:
                runner = (f"(Wasm_3a_print__looped +Target_3a_code +{slots} x{m} "
                          f"{nat(signature['writer']['position'])} {' '.join(loop_arguments(wasm, limits))})")
            else:
                answering = signature["results"] and signature.get("receiver") is not None
                if listing and answering:
                    raise ValueError("a local array beside a written record and a result")
                name, keep = ("listing", "+") if listing else ("looped__answer" if answering else "looped", "")
                if signature.get("built"):
                    if listing or answering or "local" in signature["built"]:
                        raise ValueError("expected a read-only loop returning a record")
                    name = "looped__built"
                runner = f"(Wasm_3a_{name} {keep}Target_3a_code {keep}{slots} {keep}x{m} {' '.join(loop_arguments(wasm, limits))})"
        elif budgets is not None:
            if any(type(b) is not str and b[0] not in tables for b in budgets):
                raise ValueError("missing loop bound for a nested loop")
            visits = [nat(int(b[:-1])) if type(b) is str else constructor("Succ", f"(Semantics_3a_rows x{b[0]})")
                      for b in budgets]
            ids = vector([constructor("Wasm_3a_Groups", nat(i & 127), nat(i >> 7)) for i in wasm.get("rounds", [])])
            runner = f"(Wasm_3a_nested__loops Target_3a_code {slots} x{m} {' '.join(visits)} {ids})"
        elif search is not None:
            if search not in tables or walk not in tables or walk == search or not wasm.get("recursive"):
                raise ValueError("missing independent search bounds")
            runner = f"(Wasm_3a_search Target_3a_code {slots} x{m} Target_3a_recursion x{search} x{walk})"
        elif emission := signature.get("emission"):
            if "sequence" in emission:
                room = contract_nat(wasm["spare_bytes"])
                for j, pos in enumerate(wasm.get("spare_lengths", [])):
                    count = f"(Semantics_3a_count x{pos})"
                    room = f"(Nat.add {room} {count})" if j or wasm["spare_bytes"] else count
                if "counted" in emission:
                    # Beside a query the writers observe the second record.
                    observed = signature["projected"]["observed"]
                    before = len(observed) if "record" in emission else 0
                    if before:
                        observed = signature["projected"]["others"][0]["observed"]
                    entry = "Semantics_3a_blank"
                    for i, f in reversed(list(enumerate(observed, before))):
                        tag = ("buffer" if f["ordinal"] == emission["code"] else
                               "table" if f["ordinal"] == emission.get("search") else "word64")
                        entry = f"(Semantics_3a_put {nat(f['ordinal'], 8191)} (Semantics_3a_{tag} x{i}) {entry})"
                    call = f"(Wasm_3a_field__counter +Target_3a_code +{slots} +x{m} +{room}"
                    if "search" in emission:
                        rows, = [i for i, f in enumerate(observed, before) if f["ordinal"] == emission["search"]]
                        call = f"(Wasm_3a_search__counter +Target_3a_code +{slots} +x{m} +{room} +x{rows}"
                    if before:
                        if (not wasm.get("nested") or wasm.get("recursive") or walk not in range(before)
                                or any(k in wasm for k in ("leaves", "scan", "cursor", "cursors"))):
                            raise ValueError("missing bounds of a query before a counting writer")
                        index, = [i for i, f in enumerate(signature["projected"]["observed"]) if f["ordinal"] == signature["revision"]]
                        if walk == index:
                            raise ValueError("missing bounds of a query before a counting writer")
                        program = "Semantics_3a_blank"
                        for i, f in reversed(list(enumerate(signature["projected"]["observed"]))):
                            program = f"(Semantics_3a_put {nat(f['ordinal'], 8191)} (Semantics_3a_table x{i}) {program})"
                        call = (f"(Wasm_3a_queried__counter Target_3a_code Target_3a_queries +{slots} +x{m} +{room} "
                                f"+x{index} +x{walk} {nat(signature['revision'], 8191)} {program} +x{rows}")
                    runner = (f"{call} "
                              f"+{nat(emission['counted'], 8191)} +{nat(emission['code'], 8191)} +{entry})" if before else f"{call} "
                              f"{nat(emission['counted'], 8191)} {nat(emission['code'], 8191)} {entry})")
                else:
                    runner = f"(Wasm_3a_field__writer +Target_3a_code +{slots} +x{m} +{room})"
            elif "pair" in emission:
                runner = f"(Wasm_3a_field__pairs +Target_3a_code {slots} x{m})"
            elif "branches" in emission:
                runner = f"(Wasm_3a_field__const +Target_3a_code {slots} x{m})"
            elif emission.get("procedure"):
                runner = procedure_call(slots, m, signature, wasm)
            elif "calls" in emission:
                runner = emission_call(slots, m, signature["projected"]["observed"], wasm)
            else:
                runner = f"(Wasm_3a_emit Target_3a_code {slots} x{m} {nat(emission['capacity'])})"
        elif signature.get("revision") is not None:
            key = nat(signature['revision'], 8191)
            observed = signature["projected"]["observed"]
            if walk is not None and (walk not in tables or not signature["results"]):
                raise ValueError("invalid loop bound in receiver update")
            if signature.get("edit_append") is not None:
                runner = f"(Wasm_3a_run__append +Target_3a_code +{slots} x{m})"
            elif any(f.get("table", {}).get("mode") == "mutable" for f in observed):
                runner = f"(Wasm_3a_run Target_3a_code {slots} x{m})"
            elif len(observed) > 1:
                # Bind the original receiver independently of Target.inputs.
                # The writable table need not be the first observed field.
                index, = [i for i, f in enumerate(observed) if f["ordinal"] == signature["revision"]]
                entry = "Semantics_3a_blank"
                for i, f in reversed(list(enumerate(observed))):
                    tag = ("view" if f.get("table", {}).get("row") == 6 else "table" if "table" in f
                           else "bit" if f["type"] == 1 else "word")
                    arg = f"+x{i}" if tag == "view" else f"x{i}"
                    entry = f"(Semantics_3a_put {nat(f['ordinal'], 8191)} (Semantics_3a_{tag} {arg}) {entry})"
                if "layered" in wasm:
                    if walk is None or walk == index:
                        raise ValueError("missing independent field traversal bound")
                    # Inner queries are linked first. Every recursion starts
                    # with the original lengths of both tables.
                    if "entered" in wasm:
                        query, helper = wasm["entered"]["index"], wasm["helper"]
                        other = "code" if helper == wasm["function_index"] else f"callee{helper}"
                        method = "enter__scan" if "entry_scan" in wasm else "enter__pair"
                        runner = (f"(Wasm_3a_{method} Target_3a_code {slots} x{m} +Target_3a_target{query} "
                                  f"+Target_3a_helper Target_3a_callee{query} Target_3a_{other} "
                                  f"+Target_3a_queries x{index} {key} {entry} x{walk})")
                    else:
                        query, helper = "tail", ""
                        if "helper" in wasm:
                            query, helper = "pair", f"+Target_3a_helper Target_3a_callee{wasm['helper']} "
                        runner = (f"(Wasm_3a_{query}__query Target_3a_code {slots} x{m} +Target_3a_recursion "
                                  f"{helper}+Target_3a_queries x{index} {key} {entry} x{walk})")
                elif wasm.get("recursive"):
                    if walk is None or walk == index:
                        raise ValueError("missing independent field traversal bound")
                    code = "Target_3a_code"
                    if wasm.get("nested"):
                        # Expand the two query bodies first. Each recursive
                        # invocation uses the original type and link bounds.
                        code = (f"(Wasm_3a_embedded {code} +Target_3a_queries "
                                f"+(.Succ, ((Semantics_3a_rows x{index}), ())) "
                                f"+(.Succ, ((Semantics_3a_rows x{walk}), ())))")
                    if depth:
                        runner = (f"(Wasm_3a_depth__query {code} {slots} x{m} Target_3a_recursion "
                                  f"+x{index} {key} {entry} x{walk})")
                    else:
                        query = "mode__query" if len(wasm["parameters"]) == 3 else "recursive"
                        runner = (f"(Wasm_3a_{query} {code} {slots} x{m} Target_3a_recursion "
                                  f"x{index} {key} {entry} x{walk})")
                elif wasm.get("nested"):
                    if walk is None or walk == index:
                        raise ValueError("missing independent nested traversal bound")
                    if "leaves" in wasm:
                        # Link the loops below each recursion first. The
                        # recursion then copies the linked body.
                        depth = constructor("Succ", f"(Semantics_3a_rows x{index})")
                        visits = constructor("Succ", f"(Semantics_3a_rows x{walk})")
                        linked = f"(Wasm_3a_embedded Target_3a_code +Target_3a_leaves +{depth} +{visits})"
                        if wasm["cursors"]:
                            linked = f"(Wasm_3a_embedded {linked} +Target_3a_queries +{depth} +{visits})"
                            runner = f"(Wasm_3a_walk__framed {linked} {slots} x{m} x{index} {key} {entry} x{walk})"
                        else:
                            runner = (f"(Wasm_3a_nested__queries {linked} {slots} x{m} Target_3a_queries "
                                      f"+x{index} {key} {entry} +x{walk})")
                    elif "scan" in wasm or "cursor" in wasm:
                        # The recursive queries and the caller have
                        # independent iteration budgets. The former use
                        # both table lengths, the latter only the links.
                        depth = constructor("Succ", f"(Semantics_3a_rows x{index})")
                        visits = constructor("Succ", f"(Semantics_3a_rows x{walk})")
                        linked = f"(Wasm_3a_embedded Target_3a_code +Target_3a_queries +{depth} +{visits})"
                        runner = f"(Wasm_3a_walk__framed {linked} {slots} x{m} x{index} {key} {entry} x{walk})"
                    else:
                        # nested_queries consumes each table both as an input
                        # and as a bound. BendTT records both uses explicitly.
                        runner = (f"(Wasm_3a_nested__queries Target_3a_code {slots} x{m} Target_3a_queries "
                                  f"+x{index} {key} {entry} +x{walk})")
                elif walk is not None:
                    # A walk that ends with a break has its own runner for
                    # borrowed predicate calls and the writes after the loop.
                    run = "search__framed" if breaks else "walk__framed"
                    runner = f"(Wasm_3a_{run} Target_3a_code {slots} x{m} x{index} {key} {entry} x{walk})"
                elif signature["results"]:
                    runner = f"(Wasm_3a_run__framed Target_3a_code {slots} x{m} x{index} {key} {entry})"
                else:
                    updated = f"(Wasm_3a_run__edits Target_3a_code {slots} x{m} x{index})"
                    runner = f"(Semantics_3a_update {updated} {entry} {key})"
            elif signature["results"]:
                runner = f"(Wasm_3a_run__revised Target_3a_code {slots} x{m} x0 {key})"
            else:
                updated = f"(Wasm_3a_run__edits Target_3a_code {slots} x{m} x0)"
                runner = f"(Semantics_3a_put {key} {updated} Semantics_3a_blank)"
        elif rebuild := signature.get("rebuild"):
            index, = [i for i, f in enumerate(signature["projected"]["observed"]) if f["ordinal"] == rebuild["extent"]]
            run = "rebuilt" if signature["results"] else "index"
            runner = f"(Wasm_3a_run__{run} +Target_3a_code +{slots} x{m} x{index})"
        elif "slice_write" in signature:
            runner = f"(Wasm_3a_run__loan +Target_3a_code +{slots} x{m})"
        elif signature.get("stores") == [0]:
            visits = ZERO if walk is None else constructor("Succ", f"(Semantics_3a_rows x{walk})")
            runner = f"(Wasm_3a_run__mixed +Target_3a_code +{slots} x{m} {visits})"
        elif signature.get("stores"):
            runner = f"(Wasm_3a_run__stores +Target_3a_code +{slots} x{m})"
        elif signature.get("resized") is not None:
            runner = f"(Wasm_3a_run__resizes +Target_3a_code +{slots} x{m})"
            if signature.get("lists") is not None:
                runner = f"(Wasm_3a_run__lists +Target_3a_code +{slots} x{m} +{nat(signature['lists'], 8191)})"
        elif signature.get("placed"):
            runner = f"(Wasm_3a_run__placed +Target_3a_code +{slots} x{m})"
        elif signature.get("collected") is not None:
            position = nat(signature["collected"]["parameter"])
            visits = nat(0)
            if signature["collected"]["list"]:
                (source, ordinal), = signature["collected"]["list"]
                bounds = [i for i, (r, f) in enumerate((r, f) for r, layout in enumerate(records) for f in leaves(layout))
                          if (r, f["ordinal"]) == (source, ordinal) and "through" not in f]
                if records[source]["declaration"] == -1 or len(bounds) != 1 or bounds[0] not in tables:
                    raise ValueError("invalid loop bound beside a borrowed array")
                visits = constructor("Succ", f"(Semantics_3a_rows x{bounds[0]})")
            runner = f"(Wasm_3a_run__collect +Target_3a_code +{slots} x{m} {position} +{visits})"
        elif signature.get("link") == "chain":
            runner = f"(Wasm_3a_run__edits Target_3a_code {slots} x{m} x0)"
        elif signature.get("link"):
            runner = f"(Wasm_3a_run__links +Target_3a_code +{slots} x{m})"
        elif signature.get("writer") and records:
            state = f"(Wasm_3a_initial (Wasm_3a_get {slots} +{nat(signature['writer']['position'])}))"
            entry = constructor("Wasm_3a_Run", slots, constructor("Wasm_3a_EmptyStack"), state)
            turns = text_turns(signature)
            limit = f"+{nat(10)}" if turns is None else f"+(Nat.add (Semantics_3a_count x{turns}) {nat(11)})"
            runner = (f"(Wasm_3a_observe (Wasm_3a_limited__in Target_3a_code {entry} x{m} {limit} "
                      "(Wasm_3a_allowance Target_3a_code)))")
            if ANSWERS in params:
                runner = (f"(Wasm_3a_print__run +Target_3a_code +{slots} x{m} "
                          f"{nat(signature['writer']['position'])})")
            elif signature["writer"].get("frames"):
                runner = (f"(Wasm_3a_observe (Wasm_3a_fixed__in +Target_3a_code {entry} x{m} "
                          "(Wasm_3a_reservation Target_3a_code)))")
            elif signature["writer"].get("deferred"):
                runner = (f"(Wasm_3a_beside__writer +Target_3a_code +{slots} +x{m} "
                          f"+{nat(signature['writer']['position'])})")
        elif signature.get("writer", {}).get("fixed"):
            runner = f"(Wasm_3a_fixed__writer +Target_3a_code +{slots} x{m})"
        elif signature.get("writer", {}).get("deferred"):
            runner = f"(Wasm_3a_buffer__writer +Target_3a_code +{slots} +x{m})"
        elif signature.get("writer", {}).get("scratch_call"):
            runner = f"(Wasm_3a_signed__const +Target_3a_code {slots} x{m})"
        elif signature.get("writer", {}).get("scratch_blocks"):
            runner = f"(Wasm_3a_signed__op +Target_3a_code +{slots} x{m})"
        elif signature.get("writer", {}).get("record"):
            mode = "through" if "growth_field" in signature["writer"] else "record"
            runner = f"(Wasm_3a_grow__{mode} Target_3a_code {slots} +x{m})"
        elif signature.get("writer", {}).get("growth"):
            bits = 8 * signature["writer"]["growth"]
            runner = f"(Wasm_3a_grow{bits} Target_3a_code {slots} x{m})"
        elif signature.get("extension"):
            runner = f"(Wasm_3a_run__extension +Target_3a_code +{slots} x{m})"
        elif signature.get("built"):
            run = "drafted" if "local" in signature["built"] else "built"
            runner = f"(Wasm_3a_run__{run} +Target_3a_code +{slots} x{m})"
        elif signature.get("receiver") is not None and signature["results"]:
            if walk is None:
                runner = f"(Wasm_3a_run__answer Target_3a_code {slots} x{m})"
            elif walk in tables:
                runner = f"(Wasm_3a_walk__answer Target_3a_code {slots} x{m} x{walk})"
            else:
                raise ValueError("invalid loop bound in a published answer")
        elif walks is not None:
            if walk != walks[0] or any(w not in tables for w in walks):
                raise ValueError("invalid table bound in Wasm execution statement")
            runner = f"(Wasm_3a_walk__tables Target_3a_code {slots} x{m})"
        elif walk is not None:
            # The bound of a slice is its position in the function. A record
            # in front of it stands for all of its observed fields.
            formal = walk + len(fields) - 1 if records else walk
            inner = [f for f in map(nested_field, records) if f]
            if inner and not span and packed_bytes(tables.get(walk, {})):
                # The loops that write the embedded cells read a part of a
                # text that another record holds. The source gives its bytes.
                key = nat(inner[0]["ordinal"], 8191)
                visits = f"(Goose_3a_trips Capture_3a_tree +{env})"
                runner = f"(Wasm_3a_run__with Target_3a_code {slots} x{m} {visits})"
                runner = f"(Semantics_3a_put {key} {runner} Semantics_3a_blank)"
            elif not span and walk in tables:
                runner = f"(Wasm_3a_walk Target_3a_code {slots} x{m} x{walk})"
            elif ((not records or span and len(records) == 1 and walk > 0) and len(fields) <= formal < count
                  and (params[formal] in slices or memory and params[formal] == 12)):
                runner = f"(Wasm_3a_span Target_3a_code +{slots} x{m} {nat(walk)})"
            else:
                raise ValueError("invalid loop bound in Wasm execution statement")
        elif len(signature.get("keyed") or ()) > 4:
            runner = f"(Wasm_3a_run__steady +Target_3a_code +{slots} x{m})"
        else:
            runner = f"(Wasm_3a_run Target_3a_code {slots} x{m})"
            if inner := [f for f in map(nested_field, records) if f]:
                # The machine only sees the embedded cells. The other
                # fields of the parent have no writable address at all.
                key = nat(inner[0]["ordinal"], 8191)
                runner = f"(Semantics_3a_put {key} {runner} Semantics_3a_blank)"
        if values:
            # The bytes of a floating-point value live in a private frame.
            if runner != f"(Wasm_3a_run Target_3a_code {slots} x{m})":
                raise ValueError("the bytes of a floating-point value need an ordinary function")
            if records and signature.get("writer"):
                raise ValueError("unexpected record beside the bytes of a floating-point value")
            name = "write__values" if signature.get("writer") else "run__values"
            runner = f"(Wasm_3a_{name} +Target_3a_code +{slots} x{m})"
        # Only a writer that prints a number of a table may need the condition
        # to run like the source, see obligations.conditional_run.
        guarded = conditional_run(signature.get("writer"), contracts, signature.get("placed"))
        if signature.get("placed") and not guarded:
            raise ValueError("rows in index arrays need an entry condition")
        premise = f"∀x{len(inputs)} : {condition} -> " if guarded else ""
        expected["Target_3a_execution"] = (bind(inputs) + premise
            + f"{{{runner} == {evaluate(m)} : Semantics_3a_Value}}")
        expected["Target_3a_compiled"] = transfer(inputs, runner, True, guarded)
        # A writer may prove a tighter reservation than its call interface.
        # Check the whole unguarded statement, including the actual instructions
        # and both inputs, before recording the smaller memory assumption.
        if "\nBACKEND_3a_capacity :" in kernel:
            if (params not in ([12, 5], [12, 9]) or not memory or signature["results"]
                    or not signature.get("writer", {}).get("scratch_loops") or pointers != 1
                    or guarded or partial or contracts or records or wasm.get("spare_bytes") != 20
                    or any(key in wasm for key in ("spare_lengths", "static_data"))
                    or runner != f"(Wasm_3a_run Target_3a_code {slots} x{m})"):
                raise ValueError("unexpected inputs of a decimal reservation")
            direct = f"(Wasm_3a_run Target_3a_code {decimal_slots(params[1])} x{m})"
            expected["BACKEND_3a_capacity"] = (bind([*inputs, "Nat"], reuse=True)
                + f"{{{direct} == {evaluate(m)} : Semantics_3a_Value}}")
    if partial:
        # The code gives each answer of the source. When there is one stays open.
        if contracts is not None or post is not None:
            raise ValueError("a condition or result beside a proof without the total statement")
        del expected["Safety_3a_total"]
        expected["certified"] = transfer(inputs, runner, True)
    i = len(inputs) + int(conditional)
    if not partial:
        expected["certified"] = (domain(inputs) + f"(Exists -{payload} -λ-x{i} => "
                             + f"(Pair -{answers(model, i)} -{answers(observe(runner), i)}))")
    statements = book_lines(kernel)
    for name, body in expected.items():
        if f"{name} : {body} =" not in statements:
            raise ValueError(f"unexpected {name} statement in BendTT")
    return {name.split("_3a_")[-1]: body for name, body in expected.items()}


def stated(kernel, label):
    """Match the first line `label : statement =`. A search with ^ would try every line."""
    line = re.compile(rf"{re.escape(label)} : (.+) =$", re.M)
    match, at = line.match(kernel), 0
    while not match and (at := kernel.find(f"\n{label} : ", at) + 1):
        match = line.match(kernel, at)
    return match


def audit(folder, target, signature, function, scope, post=None, *, pin=False, partial=False):
    # Check linkage. A human must still review the laws for strength.
    laws = (folder / "LAWS.bend").read_text()
    kernel = (folder / "Proof.bendtt").read_text()
    names = re.findall(r"^law ([A-Za-z][A-Za-z0-9_]*):", laws, re.M)
    if not names or len(names) != len(re.findall(r"^law\b", laws, re.M)):
        raise ValueError("expected named 'law name:' declarations in LAWS.bend")
    if not ("\n" + kernel).count("\nModel_3a_run : "):
        raise ValueError("generated Model.run missing from BendTT")
    claims = {}
    for name in names:
        encoded = "LAWS_3a_" + name.replace("_", "__")
        match = stated(kernel, encoded)
        if not match or not re.search(r"\bModel_3a_run\b", match[1]):
            raise ValueError(f"law {name} must refer directly to Model.run")
        claims[name] = match[1]
    contracts = None
    if signature:
        capture = json.loads((folder / "capture.json").read_text())
        audit_inputs(kernel, signature, capture, function, target)
        source = (folder / "Capture.bend").read_text()
        audit_tree(kernel, source, capture["functions"])
        audit_known_source(capture, source)
        audit_stops(capture, source, partial)
        if not slices_unchanged(capture["functions"][0], source):
            raise ValueError("unsupported slice or stored reference beside a write")
        if scope is not None:
            contracts = read_contracts(folder / "contracts.json", capture)
            if contracts.scope != {k: v for k, v in scope.items() if k != "path"}:
                raise ValueError("preconditions differ from receipt")
            contracts.audit(kernel, contract_nat, constructor)
        if post is not None:
            term = render(return_value(post, capture), (contract_nat, constructor))
            if f"\nLAWS_3a_expected : Goose_3a_Expr =\n  {term}\n" not in kernel:
                raise ValueError("unexpected return expression in BendTT")
    root = capture["functions"][0]
    nest = nested_entry(capture["functions"]) or (root if "nest" in root else None)
    checks = (exact_checks(kernel, signature, target, contracts, post,
                           walk_parameter(root), search_parameter(root), walk_parameters(root),
                           "span" in root, root.get("search", False),
                           {**nest["nest"], "params": nest["params"]} if nest else None,
                           loop_budgets(capture["functions"]),
                           *audited_bounds(capture["functions"]),
                           values=float_frame(root, source),
                           depth="depth" in root.get("fold", {}),
                           limits=query_loops(capture["functions"]),
                           listing=any("work_list" in fn for fn in capture["functions"]),
                           partial=partial) if signature else {})
    if pin:
        checks["interpreters"] = reference.audit(folder, kernel, target is not None, scope is not None)
    if "\nMask_3a_signed__zero :" in kernel:
        whole = f"(Bits_3a_low {constructor('Succ', 'x0')} x1)"
        zero = ("∀+x0 : Nat -> ∀+x1 : Nat -> "
                "{(Nat.is__eq (Bits_3a_low x0 x1) (.Zero, ())) == "
                f"(Bool.or (Nat.is__eq {whole} (.Zero, ())) "
                f"(Nat.is__eq {whole} (Signed_3a_weight x0))) : Bool}}")
        mask = ("∀+x0 : Nat -> ∀+x1 : Nat -> ∀+x2 : Nat -> "
                "{(Bits_3a_masked (Nat.add x0 x1) +x2 (Signed_3a_mask x0)) == (Bits_3a_low x0 x2) : Nat}")
        for name, expected in (("low_mask", mask), ("signed_zero", zero)):
            label = "Mask_3a_" + name.replace("_", "__")
            if f"{label} : {expected} =" not in book_lines(kernel):
                raise ValueError(f"missing exact {name} statement in BendTT")
            checks[name] = expected
    if target and signature and signature.get("projected"):
        statement = stated(kernel, "Records_3a_linear__load")
        if not statement:
            raise ValueError("missing record load correspondence in BendTT")
        checks["linear_load"] = statement[1]
        first = signature["projected"]
        if any("table" in f for r in [first, *first.get("others", [])] for f in r["observed"]):
            for name in ("row_bound", "row_address", "column_load"):
                label = "Tables_3a_" + name.replace("_", "__")
                statement = stated(kernel, label)
                if not statement:
                    raise ValueError(f"missing {name} statement in BendTT")
                checks[name] = statement[1]
            if "\nWasm_3a_signed__index :" in kernel:
                width = constructor("Succ", "x0")
                expected = ("∀+x0 : Nat -> ∀+x1 : Nat -> ∀+x2 : Nat -> "
                            f"∀x3 : (Signed_3a_Below x2 (Signed_3a_weight {width})) -> "
                            f"{{(Bits_3a_low {width} (Wasm_3a_signed__index x0 x1 x2)) == x2 : Nat}}")
                if f"Tables_3a_wrapped__index : {expected} =" not in book_lines(kernel):
                    raise ValueError("missing exact index narrowing theorem in BendTT")
                checks["wrapped_index"] = expected
            if "\nWasm_3a_copy__row :" in kernel:
                expected = copied_load_statement()
                if f"Tables_3a_copied__load : {expected} =" not in book_lines(kernel):
                    raise ValueError("missing exact copied field load theorem in BendTT")
                checks["copied_load"] = expected
        if not signature["results"] or signature.get("receiver") is not None:
            for name in ("current_load", "linear_store"):
                label = "RecordWrite_3a_" + name.replace("_", "__")
                statement = stated(kernel, label)
                if not statement:
                    raise ValueError(f"missing {name} statement in BendTT")
                checks[name] = statement[1]
    if signature and signature.get("reference"):
        for name in ("advance_bound", "first_addend", "second_addend"):
            label = "Bounds_3a_" + name.replace("_", "__")
            statement = stated(kernel, label)
            if not statement:
                raise ValueError(f"missing {name} statement in BendTT")
            checks[name] = statement[1]
    # Format 3 receipts predate unconditional totality and exact statement checks.
    for name in (() if signature else ("translation", "preservation")):
        statement = stated(kernel, name)
        if not statement or not all(word in statement[1] for word in
                                    ("Model_3a_run", "Goose_3a_eval", "Capture_3a_tree")):
            raise ValueError(f"missing {name} statement in BendTT")
        checks[name] = statement[1]
    if target is not None:
        module = (folder / "Module.wasm").read_bytes()
        if signature:
            audit_layout(module, target, capture["functions"])
        # A push has two raw branches, for a segmented array and for a full
        # one. A push into an arena has none.
        root = capture["functions"][0] if signature else {}
        extra = audit_quotes(kernel) - root.get("idle_loops", 0)
        arena = "pushes" in root and not extra
        if extra % 2 or extra < 2 * len(() if arena else root.get("pushes", [])) or extra and "pushes" not in root:
            raise ValueError("raw instruction quotes differ from the source growth")
        if target.get("push_arena") is not (arena if "pushes" in root else None):
            raise ValueError("wrong storage for a pushed array")
        functions = {}
        empty_limit = layout(module).page_limits()["initial"] * 65536 if "local_text" in root else None
        checks["encoded_instructions_sha256"] = audit_encoding(kernel, module, target, functions=functions, empty_limit=empty_limit)
        # A call carries the body that the interpreter runs. A receipt that
        # leaves out its calls must not skip the comparison with the module.
        if pin and not all(isinstance(target.get(key), list) for key in ("calls", "callees")):
            raise ValueError("missing Wasm call bindings")
        if "calls" in target or "Target_3a_linkage : " in kernel:
            checks["encoded_callees_sha256"] = audit_links(
                kernel, module, target, functions, capture.get("functions", [{}])[0].get("deep"),
                limited_queries(capture["functions"]) if capture.get("functions") else (),
                "record" in capture.get("functions", [{}])[0].get("emission", {}), capture, empty_limit)
        if pin:
            audit_profile(module, target, functions, signature)
        elif "local_text" in root:
            raise ValueError("a local text requires a pinned channel reservation")
        elif root.get("built"):
            raise ValueError("a returned record requires a pinned result layout")
        elif root.get("emission") and any("OpenList" in tags for tags, _ in functions.values()):
            raise ValueError("a table copy requires a pinned channel reservation")
        if "\nEncode_3a_scratch :" in kernel:
            size = target.get("scratch_bytes", 0)
            audit_scratch(kernel, size)
            checks["scratch_bytes"] = size
            if size and "\nEncode_3a_limits :" in kernel:
                limits = target.get("frame_limits")
                if type(limits) is not int or not 0 <= limits <= 3:
                    raise ValueError("missing frame limits")
                expected = f"{{(Encode_3a_limits +Target_3a_code) == {nat(limits)} : Nat}}"
                if f"Target_3a_limits : {expected} =" not in book_lines(kernel):
                    raise ValueError("frame limits differ from the BendTT theorem")
                checks["frame_limits"] = limits
        if signature and signature.get("writer"):
            statement = stated(kernel, "Store_3a_absolute__store")
            if not statement or not all(token in statement[1] for token in
                                        ("Store_3a_put", "Store_3a_memory", "Store_3a_run")):
                raise ValueError("missing absolute_store theorem in BendTT")
            checks["absolute_store"] = statement[1]
            if "\nWasm_3a_replace__byte :" in kernel:
                for name, tokens in (("indexed_store", ("Store_3a_put", "Store_3a_memory", "Store_3a_indexed__run")),
                                     ("same_size", ("Semantics_3a_count", "Semantics_3a_replace__byte"))):
                    label = "Store_3a_" + name.replace("_", "__")
                    statement = stated(kernel, label)
                    if not statement or not all(token in statement[1] for token in tokens):
                        raise ValueError(f"missing {name} theorem in BendTT")
                    checks[name] = statement[1]
            if "\nWasm_3a_Workspace :" in kernel:
                statement = stated(kernel, "Store_3a_absolute__copy")
                if not statement or not all(token in statement[1] for token in
                                            ("Store_3a_put__block", "Store_3a_memory", "Store_3a_block")):
                    raise ValueError("missing absolute_copy theorem in BendTT")
                checks["absolute_copy"] = statement[1]
            if "\nWasm_3a_merge :" in kernel:
                for name, tokens in (("absolute_segment", ("Store_3a_put__block", "Store_3a_memory")),
                                     ("segment_return", ("Store_3a_publish",))):
                    label = "Store_3a_" + name.replace("_", "__")
                    statement = stated(kernel, label)
                    if not statement or not all(token in statement[1] for token in
                                                (*tokens, "Wasm_3a_observe", "Wasm_3a_merge")):
                        raise ValueError(f"missing {name} theorem in BendTT")
                    checks[name] = statement[1]
            if "\nWasm_3a_unallocated :" in kernel:
                statement = stated(kernel, "Store_3a_scratch__bound")
                if not statement or "Wasm_3a_unallocated" not in statement[1]:
                    raise ValueError("missing scratch_bound theorem in BendTT")
                checks["scratch_bound"] = statement[1]
        if target.get("memory"):
            for name in ("absolute_load", "load_in_bounds", "no_address_wrap", "effective_address"):
                label = "Memory_3a_" + name.replace("_", "__")
                statement = stated(kernel, label)
                if not statement:
                    raise ValueError(f"missing {name} statement in BendTT")
                checks[name] = statement[1]
        legacy = [("execution", "Goose_3a_eval"), ("compiled", "Model_3a_run")]
        for name, expected_reference in ([] if signature else legacy):
            statement = stated(kernel, f"Target_3a_{name}")
            if not statement or not all(word in statement[1] for word in
                                        ("Wasm_3a_run", "Target_3a_code", expected_reference)):
                raise ValueError(f"missing {name} statement in BendTT")
            checks[name] = statement[1]
    return claims, checks
