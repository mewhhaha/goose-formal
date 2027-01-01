"""Calls of functions that have their own proof.

A caller's proof does not contain the body of such a function. The call
gives an arbitrary answer: the proof covers every list of answers, one for
each tuple of arguments. The check of the whole module then puts the real
answers there. It compares what the caller assumes about the function (its
arguments, the fields that it uses and changes) with the function's own
proof. This module reads those facts from the checked IR.
"""

import re


# The input type of a list of answers. It is no Goose type.
ANSWERS = -1
# Above every local. The kernel counts such numbers out, so a small one keeps proofs short.
ANSWERS_FROM = 512
# What says how a function's own proof reads it. The answer has the same form.
READING = {"root", "function", "source", "index", "params", "slots", "results", "reference", "projected",
           "walk", "walks", "traversal", "loops", "descent", "deep", "nest", "guarded_scan", "row_walk", "span",
           "fold", "frame", "receiver_walk", "search", "rounds", "tail_query", "descent_query", "row_constructor",
           "packed_constructors", "probe"}
# Effects on one record whose tables keep their lengths or gain a known number of rows.
WRITING = {"emission", "revision", "append_field", "append_count", "keyed", "receiver", "rewrites", "guarded_push", "link"}
NUMBERS = (1, 4, 5, 6, 7, 8, 9)
# What says how a writer of one byte buffer fills it.
BUFFERS = {"name", "id", "element", "scratch_loops", "scratch_blocks", "scratch_call", "loop_bound", "deferred"}
UPDATE = re.compile(r"G\.Update\{\d+n, (\d+)n")


def taken_as(ty):
    """How the machine takes an argument of this type, as a constructor of W.Taken."""
    return {1: "AsFlag", 2: "AsByte"}.get(ty, "AsNumber" if ty in NUMBERS else "AsPlain")


def require(condition, message):
    if not condition:
        raise ValueError("IR capture: " + message)


def before(known, root):
    """The callees that stand before a function in the order of the list. Its own proof can use only their proofs."""
    found = {}
    for key, general in known.items():
        if key == root:
            break
        found[key] = general
    return found


# What the check of a compiled function records about its code. Anything else is an
# assumption about memory that a call of the function doesn't state.
BINDINGS = {"body_offset", "callees", "calls", "cursor", "cursors", "descent", "emission_sites", "empty_channels",
            "end_offset", "entered", "exports", "flags", "frame_limits", "function_index", "helper", "index_encoding", "instruction_offset",
            "layered", "leaves", "limited", "local_groups", "loops", "memory", "name", "nested", "nested_calls", "optimization",
            "parameters", "procedure", "recursive", "reserved_row_bytes", "reserved_rows", "results", "scan", "scratch_bytes",
            "spare_bytes", "variable_step", "wrappers"}


def const_predicate(f):
    """A Boolean query on a single const record reference and an i64."""
    records = records_of(f)
    if len(records) != 1:
        return False
    r, = records
    return (r["id"] != r["element"] and r["name"].startswith("const ") and not r.get("variables")
            and f["params"] == [r["id"], 5] and f["results"] == [1] and f["reference"] is None)


def supports_work_list(own):
    """Only a private list in a read-only helper can be hidden behind a scalar reply."""
    functions = own["functions"]
    listed = [f for f in functions if "work_list" in f]
    if not listed:
        return True
    allowed = {"root", "function", "source", "index", "params", "slots", "results", "reference",
               "projected", "traversal", "loops", "work_list"}
    return (len(listed) == 1 and listed[0] is not functions[0] and listed[0]["work_list"].get("element") == 5
            and not own.keys() & {"known", "globals", "stops", "intrinsics", "output_globals"}
            and all(f.keys() <= allowed and f.get("loops") and const_predicate(f)
                    and f["params"] == functions[0]["params"] for f in functions))


def needs_work_list(functions, target):
    """A private list takes a free channel with room for each push, including in a called proof."""
    return (any("work_list" in f for f in functions)
            or any(c.get("known", {}).get("work_list") for c in (target or {}).get("callees", ())))


def restocked(target):
    """Whether a proof takes its free bytes and rows to be there again in every round of a loop.

    The plan step `Turns` does, and so does a call of a function whose own proof does.
    """
    plan = target.get("procedure")
    return bool(plan and "Turns{" in plan["plan"] and (plan["room"] or plan["rows"])
                or any(c.get("known", {}).get("restocked") for c in target.get("callees", ())))


def known_needs(entry, own, target):
    """What the function's own proof assumes about memory.

    These are the fields of its written record with their free rows, the
    free bytes, the stack, whether the runtime may forward addresses,
    whether every round of a loop finds that space again, the channel
    for a private work list and the bytes that the module sets at its start.
    `own` and `target` are the evidence and the compiled facts of that proof.
    """
    # A push to the array of local types needs one free row there, like any other table.
    extra = target.keys() - BINDINGS - {"reserved_local_bytes", "static_views"}
    require(not extra, f"the proof of {entry['function']} assumes more than a call can state ({', '.join(sorted(extra))})")
    # Its stack has one size, and only global 10 limits it.
    require("scratch_bytes" not in target or not target.get("recursive") and target.get("frame_limits", 1) == 1,
            f"the proof of {entry['function']} needs a stack without a fixed size")
    needs = {"offsets": [], "keys": [], "rows": [], "room": 0,
             "stack": max(target.get("scratch_bytes", 0), target.get("procedure", {}).get("stack", 0)),
             "channels": bool(target.get("empty_channels"))}
    if target.get("static_views"):
        # The texts of its error reports, which no write reaches. The caller's proof has to assume them too.
        require("procedure" in target, f"the proof of {entry['function']} reads fixed bytes that a call can't state")
        needs["views"] = target["static_views"]
    if needs_work_list(own["functions"], target):
        needs["work_list"] = True
    if restocked(target):
        needs["restocked"] = True
    if "writer" in entry:
        # A writer of one buffer lends nothing but its free bytes.
        require(not target.get("spare_lengths"), f"the proof of {entry['function']} needs an unknown number of free bytes")
        return {**needs, "room": target.get("spare_bytes", 0)}
    if "written" not in entry["known"]:
        return needs
    root = own["functions"][0]
    fields = next(r for r in records_of(root) if r["id"] == entry["known"]["written"])["observed"]
    if "procedure" in target:
        rows = {at: n for at, n in target["procedure"]["rows"]}
    else:
        rows = {f["offset"]: target.get("reserved_rows", 1) for f in fields
                if "reserved_row_bytes" in target and f.get("table", {}).get("append")}
        for f in fields:
            if "reserved_local_bytes" in target and f["ordinal"] == own["functions"][0]["emission"].get("locals"):
                rows[f["offset"]] = 1
    return {**needs, "offsets": [f["offset"] for f in fields], "keys": [f["ordinal"] for f in fields],
            "rows": [rows.get(f["offset"], 0) for f in fields], "room": target.get("spare_bytes", 0)}


def compare_known(caller, entry, own, target, needs):
    """Refuse a caller that assumes something else about a function than the function's own proof shows."""
    root, name = own["functions"][0], entry["function"]

    def match(condition, what):
        if not condition:
            raise ValueError(f"the call of {name} differs from its proof in {what}")

    match(all(entry[k] == root[k] for k in ("root", "function", "source", "params", "results")), "its declaration")
    match(entry["known"]["flags"] == [f["symbol"] for f in own.get("globals", [])], "the module flags")
    match("same" not in root and "report" not in root and ("writer" in entry) == ("writer" in root), "its form")
    match("writer" not in entry or all(entry["writer"][k] == root["writer"][k] for k in entry["writer"])
          and not root["writer"].keys() - BUFFERS and "output_globals" not in own, "its buffer")
    ours, theirs = records_of(entry), records_of(root)
    match([r["id"] for r in ours] == [r["id"] for r in theirs], "the records")
    for mine, record in zip(ours, theirs, strict=True):
        fields = {f["ordinal"]: f for f in mine["observed"]}
        listed = [f["ordinal"] for f in record["observed"]]
        match([record["id"], listed] in entry["known"]["keys"] and set(listed) <= fields.keys(), "the fields that it uses")
        for field in record["observed"]:
            seen = fields[field["ordinal"]]
            match(all(seen[k] == field[k] for k in ("type", "name", "offset")) and ("table" in seen) == ("table" in field), "a field")
            if "table" in field:
                a, b = seen["table"], field["table"]
                match(all(a[k] == b[k] for k in ("mode", "row", "stride", "fields"))
                      and all(c in a["columns"] for c in b["columns"])
                      and all(a.get(k) for k in ("append", "revise", "clear") if b.get(k)), "a table")
    match(supports_work_list(own), "the use of a local work list")
    match(needs == known_needs(entry, own, target), "the space that it needs")
    match(all(f["address"] == next(g["address"] for g in caller["globals"] if g["symbol"] == f["symbol"])
              for f in own.get("globals", [])), "the address of a module flag")


def records_of(function):
    projected = function.get("projected")
    return [projected, *projected.get("others", [])] if projected else []


class KnownCalls:
    """The part of the reader that stands for functions with their own proof."""

    known: dict
    own_readings: dict
    # The functions in `known` that this one calls itself, once a first reading has found them. The others only stand in their proofs.
    called: set | None = None
    # Whether a loop keeps the names of the answers.
    kept: bool = False

    def links(self, first):
        found = []
        while first >= 0:
            require(len(found) < 1024, "cyclic list of nodes")
            found.append(self.nodes[first])
            first = found[-1]["next"]
        return found

    def is_known(self, fn):
        return bool(self.functions) and fn["id"] in self.known

    def known_function(self, fn, read):
        """Enter a function into the evidence without reading its body for the caller.

        `read` captures it as the checked function of its own proof, from
        the same rows of the IR.
        """
        key = fn["id"]
        require(key not in self.active, "recursive call graph")
        own = self.own_readings.get(key) or self.own_readings.setdefault(key, read(key, self.known[key]))
        root = own.evidence["functions"][0]
        require(not own.evidence.keys() & {"intrinsics", "output_globals"} and supports_work_list(own.evidence)
                and not any(r.get("variables") or r["id"] == r["element"] for r in records_of(root)),
                "a called function has a form without an answer")
        writer = root.get("writer")
        # A writer of one buffer, whose answer is the whole buffer.
        require(writer is None or root["params"][:1] == [writer["id"]] and not records_of(root) and not root["results"]
                and all(t in NUMBERS for t in root["params"][1:]) and not writer.keys() - BUFFERS,
                "a called function has a form without an answer")
        # Where its proof ends at an error report, this one does too.
        self.stopped |= set(own.evidence.get("stops", ()))
        extra = root.keys() - READING - WRITING - {"writer"}
        # A checked probe changes one record of fixed mutable slices. It needs no free rows.
        probe = ("probe" in root and extra == {"stores"} and root["stores"] == [0]
                 and len(records_of(root)) == 1 and not root["results"]
                 and root["params"] == [records_of(root)[0]["id"], 5, 8, 4]
                 and len(own.evidence["functions"]) == 1 and not own.evidence.get("globals"))
        require((not extra or probe) and root["reference"] is None and len(root["results"]) < 2,
                "a called function has a form without an answer")
        for caller in self.active:
            self.reached[caller] |= {key}
            self.callees[caller].append(key)
        self.reached[key], self.callees[key] = set(), []
        token = self.record(fn)
        # The rows of its body say which fields and columns it uses.
        for n in own.evidence["nodes"]:
            self.record(self.nodes[n["id"]])
        for item in own.evidence.get("components", []):
            self.components.setdefault(item["id"], self.types[item["id"]])
        for n in self.links(fn["left"]):
            self.record(n)
            self.check_type(n["type_id"])
            require(n["type_id"] in NUMBERS, "a called function has a form without an answer")
        entry = {"root": key, "function": token["text"], "source": token["source"], "index": len(self.functions),
                 "params": list(root["params"]), "slots": [], "results": list(root["results"]), "reference": None}
        self.memory |= 12 in entry["params"]
        # The scope of its parameters is its own.
        params, theirs = self.links(fn["first"]), records_of(root)
        used, records, frame, scope = {}, [], [], set()
        for record in theirs:
            records.append(self.known_record(record, probe))
            used[record["id"]] = [f["ordinal"] for f in record["observed"]]
        for param in params:
            ours = next((r for r in records if r["id"] == param["type_id"]), None)
            if writer and param["type_id"] == writer["id"]:
                ours = writer
            require(ours is not None or param["type_id"] in (*NUMBERS, 12) or param["type_id"] == 2 and self.steps, "a called function has a form without an answer")
            slot = self.bind(fn, param, 4, scope, ours)
            entry["slots"].append(slot)
            frame.append((slot, used.get(param["type_id"])))
        # The module flags that it reads are arguments as well.
        flags = self.known_flags(own)
        frame += [(self.globals[symbol]["slot"], None) for symbol in flags]
        if records:
            entry["projected"] = {**records[0], "others": records[1:]} if len(records) > 1 else records[0]
        uses = {(record["element"], k) for record in theirs for k in used[record["id"]]}
        for user in (*self.active, key):
            self.field_uses.setdefault(user, set()).update(uses)
        self.functions[key] = entry
        entry["known"] = {"answers": self.answers_slot(fn), "keys": [[r["id"], used[r["id"]]] for r in theirs],
                          "flags": flags}
        if writer:
            entry["writer"] = {k: writer[k] for k in ("name", "id", "element")}
        written = [i for i, r in enumerate(records) if not r["name"].startswith("const ")
                   and entry["params"].index(r["id"]) in self.written_parameters(fn)]
        body = self.known_body(fn, entry, own, frame, theirs, records, written)
        self.definitions.append(f"def body{entry['index']}() -> G.Expr:\n  {body}")
        return entry

    def inside(self, part, whole):
        """Whether a value of one type can hold a value of the other, also through an array or a reference."""
        seen, pending = set(), [whole]
        while pending:
            i = pending.pop()
            if i == part:
                return True
            if i < 0 or i in seen:
                continue
            seen.add(i)
            kind = self.types[i]["kind"]
            if kind not in (*range(1, 9), 10, 13):
                return True  # An enum's variants can hold anything.
            pending.append(self.types[i]["element"])
            pending += [n["type_id"] for n in self.links(self.types[i]["first"])] if kind in (8, 13) else []
        return False

    def known_flags(self, own):
        """Enter the module flags that a function's own proof reads."""
        flags = [flag["symbol"] for flag in own.evidence.get("globals", [])]
        for symbol in flags:
            self.flag(symbol, self.tokens[self.nodes[self.symbols[symbol]["node"]]["token"]])
        return flags

    def constant_slots(self, read):
        """What the calls of such functions read besides their arguments. A loop round keeps these names."""
        flags, called = [], self.known.keys() if self.called is None else self.called
        self.kept = True
        for key, general in self.known.items():
            if key not in called:
                continue
            if key not in self.own_readings:
                self.own_readings[key] = read(key, general)
            flags += self.known_flags(self.own_readings[key])
        return [*range(ANSWERS_FROM, ANSWERS_FROM + len(called)), *(self.globals[symbol]["slot"] for symbol in flags)]

    def answers_slot(self, fn):
        """The slot of the answers. No numbering of the other slots reaches it."""
        slot = ANSWERS_FROM + sum("known" in f for f in self.functions.values())
        self.bindings[-1 - fn["id"]] = {"slot": slot, "type": "answers", "owner": fn["id"], "name": None, "node": fn["id"]}
        return slot

    def check_slots(self):
        """No other slot may be the one of the answers, also none that came after them."""
        require(all((b["type"] == "answers") == (b["slot"] >= ANSWERS_FROM) for b in self.bindings.values()), "too many slots")

    def known_slot(self, node, fn):
        slot = self.next_slot()
        self.bindings[-1 - node] = {"slot": slot, "type": "effect", "owner": fn["id"], "name": None, "node": node}
        return slot

    def known_record(self, record, probe):
        """The caller's view of a record, with every field that the called function uses."""
        ours = self.record_reference(record["id"])
        for field in record["observed"]:
            require("record" not in field and "through" not in field and "reference" not in field,
                    "a called function uses a part that an answer has no form for")
            mine = next((f for f in ours["observed"] if f["ordinal"] == field["ordinal"]), None)
            if mine is None:
                mine = {k: field[k] for k in ("ordinal", "type", "name", "offset")}
                if "table" in field:
                    mine["table"] = self.table_layout(field["type"])
                else:
                    self.check_type(field["type"])
                ours["observed"].append(mine)
                ours["observed"].sort(key=lambda f: f["ordinal"])
            if "table" in field:
                table, theirs = mine["table"], field["table"]
                require(all(table[k] == theirs[k] for k in ("mode", "row", "stride", "fields"))
                        and (table["mode"] == "mutable" if probe else table["mode"] in ("dynamic", "inline"))
                        and not theirs.keys() - {"mode", "row", "stride", "fields", "columns", "append", "revise", "clear"},
                        "a called function uses a part that an answer has no form for")
                # The caller can read every column of a new row.
                require(not theirs.get("append") or theirs["row"] == 6 or len(theirs["columns"]) == len(theirs["fields"]) > 0
                        or not theirs["fields"], "a called function adds a row that it does not describe")
                present = {c["ordinal"]: c for c in table["columns"]}
                for column in theirs["columns"]:
                    present.setdefault(column["ordinal"], dict(column))
                table["columns"] = [present[k] for k in sorted(present)]
                for flag in ("append", "revise", "clear"):
                    if theirs.get(flag):
                        table[flag] = True
        return ours

    def known_body(self, fn, entry, own, frame, theirs, records, written):
        """The call as a term: the arguments, the form of the answer and the changed record."""
        functions, definitions = own.evidence["functions"], own.definitions
        root, places = functions[0], "G.Complete{}"
        for slot, keys in reversed(frame):
            listed = "[" + ", ".join(f"{k}n" for k in keys or ()) + "]"
            places = f"G.Whole{{{slot}n, {places}}}" if keys is None else f"G.Borrowed{{{slot}n, {listed}, {places}}}"
        if "writer" in entry:
            places = "G.Filled{" + places.removeprefix("G.Whole{")
            entry["known"]["shape"] = "S.Octets{}"
            return f"G.Block{{G.Known{{{places}, S.Octets{{}}, {entry['known']['answers']}n}}}}"
        number = "" if not root["results"] else "S.Truth{}" if root["results"] == [1] else "S.Numeral{}"
        if not written:
            require(number and not root.keys() & WRITING and not any(UPDATE.search(body) for body in definitions),
                    "a called function changes no single record")
            entry["known"]["shape"] = number
            return f"G.Block{{G.Known{{{places}, {number}, {entry['known']['answers']}n}}}}"
        require(len(written) == 1, "a called function changes no single record")
        output = theirs[written[0]]
        # The function's own proof takes its records to be apart. Its answer is wrong if one is part of the changed one.
        require(all(r is output or not self.inside(r["element"], output["element"]) and not self.inside(output["element"], r["element"])
                    for r in theirs) and 12 not in entry["params"], "a called function changes a record that another argument can show")
        position = entry["params"].index(output["id"])
        fields = {f["ordinal"]: f for f in output["observed"]}
        changed = sorted(self.written_fields(fn, position))
        if "stops" in own.evidence:
            # Its proof doesn't look at a field that only changes behind an error report. Such an input has no answer.
            changed = [k for k in changed if k in fields]
        # The syntax says which fields change. The terms themselves have to agree.
        assigned = {int(k) for body in definitions for k in UPDATE.findall(body)}
        require(changed and assigned <= set(changed) <= fields.keys(), "a called function changes an unknown field")
        shape, tables, numbers = "S.Nothing{}", [], []
        for k in reversed(changed):
            table = fields[k].get("table")
            (numbers if table is None else tables).append(k)
            kind = ("S.Truth{}" if fields[k]["type"] == 1 else "S.Numeral{}") if table is None else (
                "S.Octets{}" if table["row"] == 6 and not table.get("append") and not table.get("clear") else "S.Listing{}")
            shape = f"S.Part{{{k}n, {kind}, {shape}}}"
        if number:
            shape = f"S.Joint{{{number}, {shape}}}"
        entry["known"].update(shape=shape, changes=changed, written=output["id"])
        entry["emission"] = self.known_effect(root, tables, numbers, fields)
        if len(records) > 1:
            entry["emission"]["written"] = written[0]
            self.read_tables.update(entry["slots"][entry["params"].index(r["id"])]
                                    for i, r in enumerate(records) if i != written[0])
        receiver = entry["slots"][position]
        self.editable.add(receiver)
        answer = self.known_slot(fn["right"], fn)
        call = f"G.Share{{G.Known{{{places}, {shape}, {entry['known']['answers']}n}}}}"
        parts, tree = answer, f"G.Name{{{receiver}n}}"
        if number:
            parts = self.known_slot(fn["left"], fn)
            tree = f"G.Pair{{G.First{{G.Name{{{answer}n}}}}, {tree}}}"
        for k in reversed(changed):
            tree = f"G.Let{{{receiver}n, G.Share{{G.Update{{{receiver}n, {k}n, G.Member{{{parts}n, {k}n}}}}}}, {tree}}}"
        if number:
            tree = f"G.Let{{{parts}n, G.Share{{G.Second{{G.Name{{{answer}n}}}}}}, {tree}}}"
        return f"G.Block{{G.Let{{{answer}n, {call}, {tree}}}}}"

    def known_effect(self, root, tables, numbers, fields):
        """The effect as the statement rule describes it: changed fields and free rows that the call needs."""
        emission = root.get("emission") or {}
        require("sequence" not in emission and "counted" not in emission and not emission.get("appends"),
                "a called function has a form without an answer")
        # The caller's receipt says nothing about the pools of these arrays.
        require("fits" not in emission, "a called function resizes an array")
        rows = dict(map(tuple, emission.get("rows", ())))
        if "rows" not in emission and "events" in emission:
            rows = {emission["events"]: max(1, sum(c["kind"] == "events" for c in emission.get("calls", ())))}
        if "rows" not in emission and "locals" in emission:
            rows[emission["locals"]] = 1
        if "append_field" in root:
            rows = {root["append_field"]: root.get("append_count", 1)}
        require(all(n > 0 for n in rows.values()), "a called function adds an unknown number of rows")
        bytes_ = [k for k in tables if fields[k]["table"]["row"] == 6 and k not in rows]
        require(len(bytes_) < 2 and (not bytes_ or emission.get("code") == bytes_[0]),
                "a called function has a form without an answer")
        grown = {k for k in tables if fields[k]["table"].get("append")}
        require(grown <= rows.keys() | set(emission.get("pushes", ())) and rows.keys() <= set(tables),
                "a called function adds an unknown number of rows")
        # A pop removes the last row. Preserve this alongside growth so
        # the caller audits both effects when two callees share a table.
        popped = set(emission.get("pops", ()))
        require(popped <= set(tables), "a called function removes a row from an unknown table")
        revised = [k for k in tables if k not in bytes_
                   and (k not in rows and k not in popped or fields[k]["table"].get("revise"))]
        effect = {"allocates": bool(emission.get("allocates")), "procedure": True, "steps": True, "calls": [],
                  "pushes": sorted(k for k in tables if k in rows and k not in bytes_), "pops": sorted(popped),
                  "stores": sorted(numbers), "revises": sorted(revised), "clears": [],
                  "rows": sorted([k, n] for k, n in rows.items() if n)}
        if "code" in emission:
            effect["code"] = emission["code"]
        return effect

    def written_fields(self, fn, position, seen=()):
        """The fields of one parameter that a function may change, by its syntax.

        A field counts when a place inside it is assigned or passed to a
        function that may write it, also through further calls.
        """
        require(fn["id"] not in seen, "recursive call graph")
        param = self.links(fn["first"])[position]
        item = self.types[self.types[param["type_id"]]["element"]]
        # A borrowed array or number is a record with one field.
        fields = [f["id"] for f in self.links(item["first"])] if item["kind"] == 8 else None
        found, pending, visited = set(), [fn["right"]], set()

        def change(n, whole=None):
            held = None
            while n["kind"] in (18, 21, 22, 23) and n["left"] >= 0:
                held = n["symbol"] if n["kind"] == 21 else held
                n = self.nodes[n["left"]]
            if n["kind"] == 17 and n["symbol"] == param["symbol"]:
                if fields is None:
                    found.add(0)
                    return
                require(held in fields or held is None and whole is not None, "a called function replaces a whole record")
                found.update(whole if held is None else [fields.index(held)])

        while pending:
            i = pending.pop()
            if i < 0 or i in visited:
                continue
            visited.add(i)
            n = self.nodes[i]
            if n["kind"] == 36:
                change(self.nodes[n["left"]])
            # A name for a place that can be written later.
            if n["kind"] == 10 and n["right"] >= 0 and self.exclusive(n["type_id"]):
                change(self.nodes[n["right"]])
            if n["kind"] == 29 and any(self.exclusive(m["type_id"]) for m in self.links(n["first"])):
                change(self.nodes[n["left"]])
            if n["kind"] == 20 and n["first"] >= 0:
                args = self.links(n["first"])
                decl = self.symbols[n["symbol"]]["node"] if n["symbol"] >= 0 else -1
                body = self.nodes[decl] if decl >= 0 else None
                if body and body["kind"] == 3 and body["right"] >= 0:
                    for at in self.written_parameters(body):
                        direct = args[at]["kind"] == 17 and args[at]["symbol"] == param["symbol"]
                        change(args[at], (found if body["id"] == fn["id"] else self.written_fields(body, at, (*seen, fn["id"])))
                               if direct else None)
                elif decl < 0:
                    if self.tokens[n["token"]]["text"] != "len":
                        change(args[0])
                else:
                    for a in args:
                        if self.exclusive(a["type_id"]):
                            change(a)
            pending += [n[k] for k in ("next", "left", "right", "third", "first")]
        return found
