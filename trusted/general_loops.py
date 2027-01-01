"""Capture functions with any nesting of loops, one statement at a time.

A loop repeats a limited number of rounds. The limit comes from the inputs of
the function: one round for each row of a table or element of a slice, and one
for the last test. Running out is a fault, so a wrong limit can only lose a
proof. Every round starts by binding each live name again, in one fixed order.

The statements behind an outermost loop belong to its last round. A loop
inside another loop has a value instead: the locals of the enclosing body that
it changes. If it can return, the value is a pair of a flag and either that
answer or those locals.

A function without a result can write to one record. The record is then one
more name that a round can change, and its last version is the answer.
"""

from dataclasses import dataclass, field, replace
import re

from .loops import LITERAL


def require(ok, why):
    if not ok:
        raise ValueError(f"IR capture: {why}")


@dataclass(frozen=True)
class Place:
    """Where the statements of a block continue."""
    results: list
    loops: list = field(compare=False)  # The limits of the loops found here, in source order.
    end: str | None = None  # Behind the last statement. None means that every path must return.
    loop: dict | None = None  # The innermost loop, with the terms that leave and repeat it.
    leave: str = ""
    again: str = ""
    valued: bool = False  # Whether a return gives its answer to an enclosing loop.
    hidden: tuple = ()  # Unnamed counters and ends of the enclosing loops.
    written: int | None = None  # The slot of the record that these statements may change.
    steps: tuple = ()  # The written records, if a round is read statement by statement, with calls and pushes.


def rebind(items, tree):
    for slot, value in reversed(items):
        tree = f"G.Let{{{slot}n, {value}, {tree}}}"
    return tree


def name(slot):
    return f"G.Name{{{slot}n}}"


def state(slots):
    """The values of some locals, as one local or as nested pairs."""
    if not slots:
        return "G.Integer{0n}"
    first, *rest = slots
    return f"G.Pair{{{name(first)}, {state(rest)}}}" if rest else name(first)


def parts(slots, value):
    """How to get each local back from `state`."""
    if len(slots) < 2:
        return [(s, value) for s in slots]
    return [(slots[0], f"G.First{{{value}}}"), *parts(slots[1:], f"G.Second{{{value}}}")]


def field_state(slots, record, fields):
    """Like `state`, with only the changed fields of the record."""
    values = [v for s in slots for v in ([f"G.Member{{{s}n, {k}n}}" for k in fields] if s == record else [name(s)])]
    result = values.pop()
    for value in reversed(values):
        result = f"G.Pair{{{value}, {result}}}"
    return result


def field_parts(slots, record, fields, value):
    """Like `parts`, for such a state. The other fields come from the record before the loop."""
    places = [(s, k) for s in slots for k in (fields if s == record else [None])]
    found = parts([*range(len(places))], value)
    return [(s, part if k is None else f"G.Update{{{s}n, {k}n, {part}}}") for (s, k), (_, part) in zip(places, found)]


class GeneralLoops:
    """Methods of Projection. `self.general` selects this capture for the whole call graph."""

    def node(self, i):
        require(type(i) is int and 0 <= i, "missing node")
        return self.nodes[i]

    def siblings(self, i):
        found, seen = [], set()
        while i != -1:
            require(i not in seen, "cyclic node chain")
            seen.add(i)
            found.append(self.node(i))
            i = found[-1]["next"]
        return found

    def below(self, n, above=()):
        """A node and everything inside it, in the order left, right, third, children."""
        require(n["id"] not in above, "cyclic node")
        yield n
        above = {*above, n["id"]}
        for key in ("left", "right", "third"):
            if n[key] >= 0:
                yield from self.below(self.node(n[key]), above)
        for child in self.siblings(n["first"]):
            yield from self.below(child, above)

    def loop_behind(self, statement):
        """Whether a statement runs a loop, itself or in a function that it calls for its effect."""
        return any(m["kind"] in (28, 29, 30) or m["kind"] == 20 and m["type_id"] == 0 and (called := self.effect_body(m)) is not None
                   and self.loop_behind(called) for m in self.below(statement))

    def effect_body(self, call):
        """The body of a function that returns nothing, for a direct call that is not recursive."""
        target = self.symbols[call["symbol"]]["node"] if call["symbol"] >= 0 else -1
        fn = self.node(target) if target >= 0 else None
        return self.node(fn["right"]) if fn and fn["kind"] == 3 and fn["right"] >= 0 and not fn["flags"] & 16 else None

    def has_general_loop(self, fn):
        # A recursive query keeps the loop rule of its own shape.
        # A record procedure reads the loops of its queries this way too.
        chosen = self.general or self.steps and self.functions and fn["id"] != next(iter(self.functions))
        return (chosen and not fn["flags"] & 16
                and any(n["kind"] in (28, 29, 30) for n in self.below(self.node(fn["right"]))))

    def loop_function(self, fn, statements, results, scope):
        entry = self.functions[fn["id"]]
        require(results and fn["id"] not in self.revising and not entry["reference"] and not any(
            entry.get(k) is not None for k in ("word_cell", "offset_ref", "writer", "product", "slice_result")),
            "expected loops in a read-only function with a result")
        return self.loop_statements(fn, statements, scope, Place(results, self.start_loops(fn)))

    def start_loops(self, fn):
        entry = self.functions[fn["id"]]
        self.signed_ranges.add(fn["id"])
        self.looping.add(fn["id"])
        self.memory = self.arithmetic = True
        entry["traversal"] = next(iter(self.functions.values()))["traversal"] = True
        entry["loops"] = []
        return entry["loops"]

    def loop_writer(self, fn, statements, scope, slot):
        """The last version of the one record that this function writes."""
        entry = self.functions[fn["id"]]
        require(not entry["reference"], "expected loops in the checked function")
        self.editable.add(slot)
        self.loop_writers.append(fn["id"])
        place = Place(entry["results"], self.start_loops(fn), end=None if entry["results"] else name(slot), written=slot)
        looping = [n for n in statements if self.loop_behind(n)]
        own = all(any(m["kind"] in (28, 29, 30) for m in self.below(n)) for n in looping)
        if own and len(looping) < 2 and not entry["index"]:
            return self.loop_statements(fn, statements, scope, place)
        # The tables keep their rows, so every limit can come from the record at the start.
        # Then it doesn't depend on the loops before.
        start = self.hidden_slot(fn, -1 - fn["right"], fn)
        self.first_versions[fn["id"]] = slot, start
        tree = self.loop_statements(fn, statements, scope, replace(place, hidden=(start,)))
        # The caller can have loops before the call, so it says where a called function starts.
        return tree if entry["index"] else f"G.Let{{{start}n, {name(slot)}, {tree}}}"

    def start_frame(self, caller, target, values, frame):
        """Bind the record whose tables limit the loops of a called function."""
        called = next((k for k in self.first_versions if self.functions[k] is target), None)
        if called is None:
            return frame
        slot, start = self.first_versions[called]
        written, first = self.first_versions.get(caller, (None, None))
        given = values[target["slots"].index(slot)]
        if written is None or given != name(written):
            first = slot
        require(first == slot or first not in target["slots"], "a call binds the slot of the first record")
        return f"G.Let{{{start}n, {name(first)}, {frame}}}"

    def loop_edit(self, fn, n, scope, slot):
        """One change of the record. A table keeps its rows, so a limit from the inputs stays valid."""
        require(slot is not None, "expected a function that writes a record")
        require(n["kind"] == 36 or not (self.builtin(n, "push") or self.builtin(n, "resize") or self.builtin(n, "clear")),
                "a loop beside a table that grows")
        require(n["kind"] != 36 or self.named_row(n) is None, "a loop that writes through the name of a row")
        action = self.edit_action(n, scope, slot)
        effect = self.functions[fn["id"]].get("emission")
        if effect is not None:
            # The statement rule lists what it changes.
            found = re.match(rf"G\.Update\{{{slot}n, (\d+)n, (G\.Revise\{{)?", action)
            require(found, "expected a change of one field")
            effect["revises" if found[2] else "stores"].append(int(found[1]))
        return slot, action

    def written_parts(self, inside, slot):
        """The scalar fields of the record that a loop assigns, and whether it changes the record at all."""
        fields, changes = set(), False
        for n in inside:
            changes |= n["kind"] == 20 and n["type_id"] == 0
            if n["kind"] != 36:
                continue
            base = target = self.node(n["left"])
            while base["kind"] in (21, 22) or base["kind"] == 18 and base["integer"] == 23:
                base = self.node(base["left"])
            if base is not target and base["symbol"] in self.bindings and self.bindings[base["symbol"]]["slot"] == slot:
                changes = True
                if target["kind"] == 21 and self.node(target["left"])["kind"] != 22:
                    fields.add(target["symbol"])
        return fields, changes

    def changed_fields(self, inside, slot, scope):
        """The ordinals of the record's own fields that a loop assigns, or None if it can change any field."""
        found = set()
        for n in inside:
            if n["kind"] == 20 and n["type_id"] == 0:
                return None
            if n["kind"] != 36:
                continue
            chain = [self.node(n["left"])]
            while chain[-1]["kind"] in (21, 22) or chain[-1]["kind"] == 18 and chain[-1]["integer"] == 23:
                chain.append(self.node(chain[-1]["left"]))
            base = chain[-1]
            if base is chain[0] or base["symbol"] not in self.bindings or self.bindings[base["symbol"]]["slot"] != slot:
                continue
            member = next(m for m in reversed(chain) if m["kind"] in (21, 22))
            fields = self.ref_name(base, scope)[1]["fields"]
            if member["kind"] != 21 or member["symbol"] not in fields or self.types[member["type_id"]]["kind"] == 8:
                return None
            found.add(fields.index(member["symbol"]))
        return sorted(found)

    def pushes_before(self, fn, loop, slot, field, scope):
        """How many pushes before this loop can add a row to this table."""
        total = 0
        for call in self.below(self.node(fn["right"])):
            if call["kind"] != 20 or call["first"] == -1 or call["token"] >= loop["token"] or self.record(call)["text"] != "push":
                continue
            member = self.node(call["first"])
            base = self.node(member["left"]) if member["kind"] == 21 else member
            if base["kind"] == 18 and base["integer"] == 23:
                base = self.node(base["left"])
            if base["kind"] == 17 and base["symbol"] in self.bindings and self.bindings[base["symbol"]]["slot"] == slot:
                fields = self.ref_name(base, scope)[1]["fields"]
                total += member["symbol"] in fields and fields.index(member["symbol"]) == field
        return total

    def loop_block_end(self, fn):
        """The last statement of a function."""
        return self.siblings(self.node(fn["right"])["first"])[-1]["id"]

    def detached_return(self, fn, loop):
        """Keep the parse rows of a return behind a loop that only returns leave.

        The compiler detaches such a statement before it checks types. The
        source match needs it, and it is never a way out of the loop.
        """
        for ident in range(loop["id"] + 1, loop["id"] + 4):
            try:
                n = self.node(ident)
            except ValueError:
                return  # The loop ends the parsed program.
            if n["kind"] == 33 and n["type_id"] == n["symbol"] == n["next"] == -1 and n["first"] >= 0:
                parts = [*self.below(n)]
                if (sorted(m["id"] for m in parts) == [*range(loop["id"] + 1, ident + 1)]
                        and all(m["type_id"] == -1 for m in parts)):
                    for m in parts:
                        self.record(m)
                    self.functions[fn["id"]]["unreachable_return"] = ident
                return

    def loop_block(self, fn, i, scope, place):
        block = self.node(i)
        if block["kind"] == 27 and block["next"] == -1:
            # The other arm of a guard can be a guard itself.
            return self.loop_statements(fn, [block], scope.copy(), place)
        self.record(block)
        require(block["kind"] == 11 and block["type_id"] in (-1, 0)
                and block["next"] == block["coerced_type"] == block["captures"] == -1, "expected a block")
        return self.loop_statements(fn, self.siblings(block["first"]), scope.copy(), place)

    def read_only_row(self, fn, n, written):
        """A const borrow of a direct field of another, unwritten parameter."""
        if not self.steps or self.types[n["type_id"]]["flags"] != 4:
            return False
        borrow = self.node(n["right"])
        if borrow["kind"] != 18 or borrow["integer"] != 49:
            return False
        index = self.node(borrow["left"])
        if index["kind"] != 22:
            return False
        field = self.node(index["left"])
        if field["kind"] == 18 and field["integer"] == 23:
            field = self.node(field["left"])
        if field["kind"] != 21:
            return False
        base = self.node(field["left"])
        if base["kind"] != 18 or base["integer"] != 23:
            return False
        name = self.node(base["left"])
        binding = self.bindings.get(name["symbol"])
        return (name["kind"] == 17 and binding is not None and binding["owner"] == fn["id"]
                and binding["slot"] != written and binding["slot"] in self.read_tables
                and binding["slot"] not in self.editable and not self.lives(fn, n))

    def loop_statements(self, fn, items, scope, place):
        """Every path through these statements returns, or ends in one of the terms of the place."""
        self.open_loops[fn["id"]] = place.loops
        if not items:
            require(place.end is not None, "missing final return")
            return place.end
        n, *tail = items
        require(n["coerced_type"] == -1, "converted statement")
        if reporter := self.ends_claim(n):
            return self.stop(reporter, items)
        if n["kind"] in (28, 29, 30):
            return self.general_loop(fn, n, tail, scope, place)
        if n["kind"] == 10:
            value = self.node(n["right"])
            require(n["captures"] == -1 and not n["flags"] & (1 << 23), "expected one local")
            mutable = bool(n["flags"] & 1)
            if value["kind"] == 25 and mutable:
                slot, init = self.open_fixed(fn, n, value, scope, place)
            elif value["kind"] == 24:
                slot, init = self.open_list(fn, n, value, scope)
            elif self.is_scalar(n["type_id"]):
                init = self.term(value["id"], scope)
                if (value["type_id"], n["type_id"]) == (4, 5):
                    label = self.node(n["left"])
                    self.record(label)
                    require(label["kind"] == 38 and label["type_id"] == 5, "a widened local needs its type")
                    init = f"G.Widen32{{{init}}}"
                else:
                    require(value["type_id"] == n["type_id"], "converted local")
                slot = self.bind(fn, n, 10, scope, mutable=mutable)
                if self.copied_item is not None and mutable:
                    init = f"G.Share{{{init}}}"
            else:
                require(not mutable, "expected an immutable row")
                # With a single version of the record a saved index can
                # read the updated row. A sizing loop retains a second version.
                if (place.written is not None and (place.results or self.steps)
                        and self.types[n["type_id"]]["kind"] == 7
                        and (fn["id"] in self.first_versions or not self.lives(fn, n))):
                    behind = [m for later in tail for m in self.below(later)]
                    if self.written_parts(behind, place.written)[1] and not self.read_only_row(fn, n, place.written):
                        # In a procedure the next immutable Boolean or integer can consume the borrow.
                        # It cannot keep the reference or change the record, and no
                        # statement after it may mention the borrowed row.
                        first = tail[0]
                        require(self.steps and first["kind"] == 10 and 1 <= first["type_id"] <= 9
                                and not first["flags"] & 1 and not self.has_effects(self.below(first))
                                and not self.written_parts(self.below(first), place.written)[1]
                                and all(m["symbol"] != n["symbol"] for later in tail[1:] for m in self.below(later)),
                                "a row is borrowed beside a record that changes")
                slot, init = self.bind_row(fn, n, scope)
            return f"G.Let{{{slot}n, {init}, {self.loop_statements(fn, tail, scope, place)}}}"
        if n["kind"] == 36 and self.fixed_target(self.node(n["left"])):
            slot, value = self.fixed_assignment(n, scope)
            return f"G.Let{{{slot}n, {value}, {self.loop_statements(fn, tail, scope, place)}}}"
        if self.is_push(n):
            slot, value = self.push_list(n, scope)
            return f"G.Let{{{slot}n, {value}, {self.loop_statements(fn, tail, scope, place)}}}"
        if n["kind"] in (20, 36):
            local = n["kind"] == 36 and self.node(n["left"])["kind"] == 17
            slot, value = self.local_assign(n, scope) if local else self.loop_edit(fn, n, scope, place.written)
            if self.copied_item is not None and local:
                value = f"G.Share{{{value}}}"
            return f"G.Let{{{slot}n, {value}, {self.loop_statements(fn, tail, scope, place)}}}"
        self.record(n)
        if n["kind"] == 27:
            require(n["type_id"] == 0 and n["captures"] == -1 and self.node(n["left"])["type_id"] == 1,
                    "expected a Boolean guard")
            test = self.term(n["left"], scope)
            # For a single local assignment, select its new value and
            # share the continuation. A chain of minima then stays linear.
            if n["third"] == -1 and self.general and self.uses_fixed(scope, tail):
                body = self.node(n["right"])
                if body["kind"] == 11 and body["first"] != -1:
                    arm = self.node(body["first"])
                    if (arm["kind"] == 36 and arm["integer"] == 36 and arm["next"] == -1
                            and self.node(arm["left"])["kind"] == 17 and arm["coerced_type"] == -1
                            and self.is_scalar(self.node(arm["left"])["type_id"])):
                        self.record(body)
                        require(body["type_id"] in (-1, 0) and body["next"] == body["coerced_type"] == body["captures"] == -1,
                                "expected a plain conditional assignment")
                        slot, value = self.local_assign(arm, scope)
                        choice = f"G.If{{{test}, {value}, {name(slot)}}}"
                        return f"G.Let{{{slot}n, {choice}, {self.loop_statements(fn, tail, scope, place)}}}"
            # Both arms continue behind the guard. Those statements are
            # captured once, in the scope outside, and limits stay in order.
            later = []
            end = self.loop_statements(fn, tail, scope.copy(), replace(place, loops=later)) if tail else place.end
            require(end is None or len(end) <= 16384, "too many paths behind a branch")
            arm = replace(place, end=end)
            yes = self.loop_block(fn, n["right"], scope, arm)
            no = self.loop_block(fn, n["third"], scope, arm) if n["third"] != -1 else end
            require(no is not None, "missing final return")
            place.loops.extend(later)
            return f"G.If{{{test}, {yes}, {no}}}"
        require(not tail, "statement behind a jump")
        if n["kind"] == 33:
            if place.written is None and not place.results:
                # The caller of this statement list supplies the record.
                require(n["symbol"] == fn["symbol"] and n["type_id"] == 0 and place.valued
                        and all(n[k] == -1 for k in ("next", "first", "left", "right", "third", "captures")),
                        "expected a return without a value")
                answer = "G.Integer{0n}"
            elif place.results:
                answer = self.returned(fn, n, place.results, scope)
                if place.written is not None:
                    answer = f"G.Pair{{{answer}, {name(place.written)}}}"
            elif place.written is None:
                answer = self.returned(fn, n, place.results, scope)
            else:
                require(n["symbol"] == fn["symbol"] and all(n[k] == -1 for k in ("next", "left", "right", "third", "captures")),
                        "expected a return without a value")
                answer = name(place.written)
                if n["first"] != -1:
                    # The last action of a function can stand inside its return.
                    action, = self.siblings(n["first"])
                    require(action["type_id"] == 0 and place.loop is None, "expected a final record action")
                    return self.loop_statements(fn, [action], scope, replace(place, end=answer))
            return f"G.Pair{{G.Boolean{{True{{}}}}, {answer}}}" if place.valued else answer
        require(n["kind"] in (34, 35) and place.loop is not None, f"unsupported statement {n['id']}")
        self.jump(n, place.loop)
        return place.leave if n["kind"] == 34 else place.again

    def uses_fixed(self, scope, tail):
        return any(s in scope for s in self.fixed_lists) or any(
            x["kind"] == 10 and x["flags"] & 1 and x["right"] >= 0 and self.node(x["right"])["kind"] == 25
            for x in tail)

    @staticmethod
    def fixed_budget(n):
        # Count the final test as well as every allowed body visit.
        return ["sum", ["literal", n], ["literal", 1]]

    def open_fixed(self, fn, n, value, scope, place):
        """A mutable, fixed-size i64 array initialized by a literal zero repeat."""
        entry = self.functions[fn["id"]]
        require(self.general and place.loop is None and place.written is None and place.results and entry["slots"],
                "expected a fixed array at the top of a read-only query")
        require(type(n["symbol"]) is int and 0 <= n["symbol"] < len(self.symbols)
                and type(n["type_id"]) is int and 0 <= n["type_id"] < len(self.types),
                "expected a named array with a checked type")
        symbol = self.symbols[n["symbol"]]
        ty = self.types[n["type_id"]]
        count = ty["count"]
        require(ty["id"] == n["type_id"] and ty["kind"] == 5 and ty["array_kind"] == 0 and ty["element"] == 5
                and type(count) is int and 0 < count <= LITERAL and ty["size"] == count * 8
                and ty["storage"] == ty["flags"] == ty["padding"] == 0
                and all(ty[k] == -1 for k in ("declaration", "first", "pool", "prefix", "tail", "length_storage", "arguments")),
                "expected a fixed array of i64")
        self.components[ty["id"]] = ty
        self.check_type(5)
        label = self.node(n["left"])
        element, length = self.node(label["left"]), self.node(label["right"])
        for node in (label, element, length, value):
            self.record(node)
        require(n["flags"] & 1 and symbol["flags"] & 8 and n["third"] == n["first"] == -1
                and label["kind"] == 39 and label["type_id"] == ty["id"]
                and element["kind"] == 38 and element["type_id"] == 5
                and length["kind"] == 12 and length["integer"] == count and length["type_id"] == -1
                and all(part[x] == -1 for part in (label, element, length)
                        for x in ("symbol", "coerced_type", "first", "next", "third", "captures")),
                "expected an explicit fixed array type")
        cell, = self.siblings(value["first"])
        amount = self.node(value["right"])
        require(value["type_id"] == ty["id"] and value["integer"] == 0
                and all(value[k] == -1 for k in ("left", "third", "symbol", "captures", "coerced_type", "next"))
                and cell["kind"] == amount["kind"] == 12 and cell["type_id"] == amount["type_id"] == 5
                and amount["integer"] == count and amount["next"] == -1 and cell["integer"] == 0,
                "expected an exact zero repeat")
        item = self.term(cell["id"], scope)
        size = self.term(amount["id"], scope)
        slot = self.bind(fn, n, 10, scope, {"name": "list"}, mutable=True)
        self.fixed_lists[n["symbol"]] = dict(mode="fixed", count=count, row=5, stride=8, fields=[], columns=[])
        place.loops.append({"limit": self.fixed_budget(count), "loops": []})
        return slot, f"G.Resize{{G.NoRows{{}}, G.Pair{{{size}, G.RowCell{{{item}, G.EmptyRow{{}}}}}}}}"

    def fixed_target(self, target):
        if not self.fixed_lists or target["kind"] != 22:
            return False
        base = self.node(target["left"])
        return base["kind"] == 17 and base["symbol"] in self.fixed_lists

    def fixed_assignment(self, n, scope):
        token = self.record(n)
        lhs, rhs = self.node(n["left"]), self.node(n["right"])
        base = self.node(lhs["left"])
        require(n["integer"] == token["kind"] == 36 and token["text"] == "=" and n["type_id"] == 0
                and n["first"] == n["third"] == n["captures"] == n["symbol"] == -1
                and lhs["type_id"] == rhs["type_id"] == self.node(lhs["right"])["type_id"] == 5
                and rhs["coerced_type"] == -1, "expected an indexed assignment to a fixed i64 array")
        array, _ = self.row_index(lhs, scope, scalar=True)
        key = self.row_key(lhs, scope)
        value = self.term(rhs["id"], scope)
        return self.bindings[base["symbol"]]["slot"], f"G.Revise{{{array}, G.Pair{{{key}, G.Pair{{G.Integer{{0n}}, {value}}}}}}}"

    def open_list(self, fn, n, value, scope):
        """A growing local array of integers, with at most one element to begin with."""
        ty = self.types[n["type_id"]]
        self.record(value)
        items = self.siblings(value["first"])
        require(n["flags"] & 1 and value["type_id"] == n["type_id"] and value["coerced_type"] == value["captures"] == -1
                and all(value[k] == -1 for k in ("left", "right", "third")) and len(items) <= 1
                and ty["kind"] == 5 and ty["array_kind"] == 3 and ty["element"] == 5,
                "expected a growing local array of i64")
        label = self.node(n["left"])
        self.record(label)
        element = self.node(label["left"])
        self.record(element)
        require(label["kind"] == 39 and label["type_id"] == n["type_id"] and label["right"] == label["first"] == -1
                and element["kind"] == 38 and element["type_id"] == ty["element"], "expected the type of a growing array")
        layout = self.table_layout(n["type_id"])
        layout["columns"] = [{"name": "value", "type": ty["element"], "offset": 0, "ordinal": 0}]
        cells = [self.list_cell(item, layout, scope) for item in items]
        slot = self.bind(fn, n, 10, scope, {"name": "list"}, mutable=True)
        require(not self.local_lists, "expected one local list")
        self.local_lists[n["symbol"]] = layout
        self.functions[fn["id"]]["work_list"] = {"node": n["id"], "slot": slot, "element": ty["element"]}
        tree = "G.NoRows{}"
        for cell in cells:
            tree = f"G.PushRow{{{tree}, {cell}}}"
        return slot, tree

    def list_cell(self, item, layout, scope):
        require(item["captures"] == item["coerced_type"] == -1
                and (item["type_id"] == layout["row"] or (item["type_id"], layout["row"]) == (4, 5)),
                "expected an element of the list")
        value = self.term(item["id"], scope)
        if item["type_id"] != layout["row"]:
            value = f"G.Widen32{{{value}}}"
        return f"G.RowCell{{{value}, G.EmptyRow{{}}}}"

    def local_list(self, base, scope):
        self.record(base)
        slot = self.bindings[base["symbol"]]["slot"]
        decl = self.node(self.bindings[base["symbol"]]["node"])
        require(base["symbol"] in scope and base["type_id"] == decl["type_id"]
                and base["coerced_type"] == base["captures"] == -1, "wrong local list")
        tables = self.fixed_lists if base["symbol"] in self.fixed_lists else self.local_lists
        return name(slot), tables[base["symbol"]]

    def is_push(self, n):
        return (n["kind"] == 20 and n["first"] != -1 and self.node(n["first"])["symbol"] in self.local_lists
                and self.record(n)["text"] == "push")

    def push_list(self, n, scope):
        symbol, ref, args = self.symbols[n["symbol"]], self.node(n["left"]), self.siblings(n["first"])
        self.record(ref)
        require(symbol["flags"] & 64 and symbol["node"] == -1 and self.tokens[symbol["name_token"]]["text"] == "push"
                and ref["kind"] == 17 and ref["symbol"] == n["symbol"] and n["right"] == n["third"] == n["captures"] == -1
                and len(args) == 2 and args[0]["kind"] == 17 and args[0]["symbol"] in self.local_lists,
                "expected a push to a local list")
        data, layout = self.local_list(args[0], scope)
        slot = self.bindings[args[0]["symbol"]]["slot"]
        return slot, f"G.PushRow{{{data}, {self.list_cell(args[1], layout, scope)}}}"

    def hidden_slot(self, fn, key, node):
        slot = self.next_slot()
        require(key not in self.bindings, "repeated loop")
        self.bindings[key] = {"slot": slot, "type": "effect", "owner": fn["id"], "name": None, "node": node["id"]}
        return slot

    def copied_table(self, local):
        """A fresh local followed immediately by an append of one entire table."""
        if local["kind"] != 10 or local["right"] < 0 or local["next"] < 0:
            return None
        empty, append = self.node(local["right"]), self.node(local["next"])
        if empty["kind"] != 24 or append["kind"] != 20 or not self.builtin(append, "append"):
            return None
        args = self.siblings(append["first"])
        if len(args) == 2 and args[0]["kind"] == 17 and args[0]["symbol"] == local["symbol"] and args[1]["kind"] == 21:
            return args[1]

    def snapshot(self, fn, entry, local, table, scope):
        """An empty local followed by an append copies the table at this point.

        The only remaining use is a loop over its elements, by value.
        """
        empty, label, append = (self.node(local[k]) for k in ("right", "left", "next"))
        element, dest, callee = self.node(label["left"]), self.node(append["first"]), self.node(append["left"])
        ty = self.types[local["type_id"]]
        for n in (empty, label, element, append, dest, callee):
            self.record(n)
        require(not self.local_lists and not entry["index"] and fn["id"] in self.first_versions
                and local in self.siblings(self.node(fn["right"])["first"])
                and ty["kind"] == 5 and ty["array_kind"] == 3 and ty["flags"] == 0
                and label["kind"] == 39 and label["integer"] == 3 and element["kind"] == 38
                and element["type_id"] == ty["element"] and self.types[ty["element"]]["kind"] == 8
                and all(n["type_id"] == local["type_id"] for n in (label, empty, dest, table))
                and all(n["coerced_type"] == n["captures"] == -1 for n in (local, label, element, empty, dest, append, callee))
                and all(empty[k] == dest[k] == -1 for k in ("left", "right", "third", "first"))
                and label["right"] == label["first"] == label["third"] == -1
                and self.record(local)["text"] == self.record(dest)["text"] and local["flags"] & 1
                and append["type_id"] == 0 and append["right"] == append["third"] == -1
                and append["token"] == callee["token"] and self.record(append)["text"] == "append",
                "expected a fresh local and a whole table")
        tail = self.siblings(append["next"])
        uses = [m for n in tail for m in self.below(n) if m["symbol"] == local["symbol"]]
        require(tail and len(uses) == 1, "expected one scan of the copy")
        loop = self.node(tail[-1]["first"]) if tail[-1]["kind"] == 33 else tail[-1]
        require(loop["kind"] == 29 and loop["next"] == -1 and loop["left"] == uses[0]["id"]
                and uses[0]["kind"] == 17 and self.record(uses[0])["text"] == self.record(local)["text"],
                "expected a final scan of the copy")
        item = self.node(loop["first"])
        require(item["kind"] == 48 and item["next"] == -1 and not item["flags"] and item["type_id"] == ty["element"]
                and item["symbol"] >= 0 and item["coerced_type"] == item["captures"] == -1,
                "expected a copied row by value")
        self.copied_item = item["symbol"]
        data, layout = self.table(table, scope)
        require(layout["mode"] == "inline" and layout["fields"], "expected a table of records")
        slot = self.bind(fn, local, 10, scope, {"name": "list"}, mutable=True)
        self.local_lists[local["symbol"]] = layout
        return slot, data

    def doubling_table(self, loop, body):
        """The input table that a procedure sizes its new array from or copies next."""
        if not self.steps or loop["kind"] != 28:
            return None
        test, actions = self.node(loop["left"]), self.siblings(body["first"])
        if test["kind"] != 19 or test["integer"] != 41 or len(actions) != 1:
            return None
        product, length, step = self.node(test["left"]), self.node(test["right"]), actions[0]
        if (product["kind"] == 17 and product["type_id"] == 5 and length["kind"] == 19
                and length["integer"] == 23 and loop["next"] >= 0
                and step["kind"] == 36 and step["integer"] == 45):
            # size <= 2 * (record.count + 1), then a copy of the old rows.
            factor, plus = self.node(length["left"]), self.node(length["right"])
            dest, shift = self.node(step["left"]), self.node(step["right"])
            if (factor["kind"] == shift["kind"] == 12 and factor["integer"] == 2 and shift["integer"] == 1
                    and dest["kind"] == 17 and product["symbol"] == dest["symbol"] >= 0
                    and plus["kind"] == 19 and plus["integer"] == 21 and self.node(plus["left"])["kind"] == 21
                    and self.node(plus["right"])["kind"] == 12 and self.node(plus["right"])["integer"] == 1):
                return self.copied_table(self.node(loop["next"]))
        if (product["kind"] != 19 or product["integer"] != 23 or length["kind"] != 20
                or not self.builtin(length, "len") or step["kind"] != 36 or step["integer"] != 45):
            return None
        factor, name = self.node(product["left"]), self.node(product["right"])
        dest, shift, table = self.node(step["left"]), self.node(step["right"]), self.node(length["first"])
        if (factor["kind"] == shift["kind"] == 12 and factor["integer"] == 2 and shift["integer"] == 1
                and dest["kind"] == name["kind"] == 17 and dest["symbol"] == name["symbol"] >= 0
                and name["type_id"] == 5 and table["kind"] == 21):
            return table
        return None

    def general_loop(self, fn, n, tail, scope, place):
        entry = self.functions[fn["id"]]
        self.record(n)
        body = self.node(n["right"])
        require(n["type_id"] == 0 and n["third"] == n["captures"] == -1 and body["kind"] == 11, "expected an ordinary loop")
        inner, held = scope.copy(), []
        inside = [*self.below(body)]
        # The names of the enclosing scope that a round can change.
        targets = {self.assigned(m) for m in inside if m["kind"] == 36}
        targets |= {self.node(m["first"])["symbol"] for m in inside if self.is_push(m)}
        changed = {self.bindings[s]["slot"] for s in targets if s in scope}
        moving = targets & scope
        if place.written is not None:
            fields, written = (set(), True) if place.steps else self.written_parts(inside, place.written)
            changed |= {place.written, *place.steps} if written else set()
            moving |= fields
        changed = sorted(changed)
        if n["kind"] == 29:
            require(self.tokens[n["token"]]["text"] == "for", "expected a for loop")
            source, names = self.node(n["left"]), self.siblings(n["first"])
            if source["kind"] == 46:
                own, seeds, test, steps, load = self.range_loop(fn, n, source, names, inner)
                moving = moving | {names[0]["symbol"]}
                table = None
            else:
                own, seeds, test, steps, load, table = self.item_loop(fn, n, source, names, inner)
                if place.written is not None and table[0].startswith("G.Member{"):
                    # An element is read once, so no round may store to its table.
                    self.borrowed_rows.setdefault(fn["id"], []).append(table[0])
        elif n["kind"] == 30:
            require(self.tokens[n["token"]]["text"] == "loop" and n["left"] == n["first"] == -1, "expected a loop without a test")
            own, seeds, steps, load, table = [], [], [], [], None
            held = self.open_loops[fn["id"]] = []
            test = None
        else:
            require(self.tokens[n["token"]]["text"] == "while" and n["first"] == -1
                    and self.node(n["left"])["type_id"] == 1, "expected a while loop with a Boolean test")
            own, seeds, steps, load, table = [], [], [], [], None
            held = self.open_loops[fn["id"]] = []
            test = self.term(n["left"], inner)
            inside = [*self.below(self.node(n["left"])), *inside]
        if table is None:
            def moved(nodes):
                return next((m for m in nodes if m["kind"] == 22
                             and self.node(m["left"])["symbol"] not in self.local_lists
                             and any(k["kind"] in (17, 21) and k["symbol"] in moving for k in self.below(self.node(m["right"])))), None)

            index = moved(inside)
            if index is None:
                # The index can be a name that each round sets from a moving one, as in a binary search.
                for m in inside:
                    if m["kind"] == 10 and any(k["kind"] in (17, 21) and k["symbol"] in moving for k in self.below(self.node(m["right"]))):
                        moving = moving | {m["symbol"]}
                index = moved(inside)
            if index is None:
                # A doubling loop only reads the length. Use the same
                # visits budget as an indexed loop. Exhaustion faults.
                base = self.doubling_table(n, body)
                if base is None:
                    # For a changing word in the condition, allow one
                    # round per bit and one final test. This is a fuel
                    # limit, not a claim that the loop terminates.
                    params = entry["params"]
                    require(n["kind"] == 28 and place.written is None and params
                            and all(t in (5, 9) for t in params)
                            and any(t["kind"] == 17 and t["symbol"] in targets & scope
                                    for t in self.below(self.node(n["left"]))),
                            "expected a loop that moves through a table or a word loop with a changing test")
            else:
                # In `roots[alts[i].root]` the loop goes through `alts`.
                while inner_index := moved(self.below(self.node(index["right"]))):
                    index = inner_index
                base = self.node(index["left"])
            if base is not None:
                table = self.loop_table(base, scope)
                # Give a scan of a local array the budget of the enclosing
                # while loop when no list limit was selected by its test.
                if test is not None:
                    for m in self.below(self.node(n["left"])):
                        if m["kind"] == 17 and m["symbol"] in self.local_lists:
                            self.local_lists[m["symbol"]]["limit"] = table
                    if n["kind"] == 28:
                        for m in inside:
                            if m["kind"] == 17 and m["symbol"] in self.local_lists:
                                self.local_lists[m["symbol"]].setdefault("limit", table)
        elif table[1] is not None and "limit" in table[1]:
            table = table[1]["limit"]
            require(table is not None, "expected a table to bound the local list")
        limit, wrapper = self.loop_limit(entry, table, place.written, self.first_versions.get(fn["id"], (None, None))[1])
        if limit[0] == "rows" and "G.LimitedRows{%dn, " % limit[1] in wrapper:
            # The compiled loop counts its rounds from the rows at the start of the function.
            if more := self.pushes_before(fn, n, *limit[1:], scope):
                limit = ["sum", ["literal", more], limit]
        found = {"limit": limit, "loops": held}
        place.loops.append(found)
        live = sorted({*(self.bindings[s]["slot"] for s in scope if s not in self.same), *place.hidden,
                       *self.constant_slots(self.own_reading)})
        same = [(s, name(s)) for s in live]
        hidden = (*place.hidden, *own)
        again = rebind([*same, *steps], "G.Recur{}")
        # What follows a loop stands inside its last round. A writer with more
        # loops behind this one gets the changed values instead, like a nested loop.
        nested = place.loop is not None or place.written is not None and any(map(self.loop_behind, tail))
        returns = any(m["kind"] == 33 for m in inside)
        # The fields that stay as they are keep their known values behind the loop.
        fields = self.changed_fields(inside, place.written, scope) if not place.steps and nested and place.loop is None and place.written in changed else None
        if nested:
            result = state(changed) if fields is None else field_state(changed, place.written, fields)
            done = f"G.Pair{{G.Boolean{{False{{}}}}, {result}}}" if returns else result
        elif test is None and not any(m["kind"] == 34 and m["symbol"] == n["id"] for m in inside):
            # Only a return ends this loop, so nothing behind it runs.
            later, done = [], None
            if n["id"] == self.loop_block_end(fn):
                self.detached_return(fn, n)
        else:
            later = []
            done = self.loop_statements(fn, tail, scope.copy(), replace(place, loops=later))
        within = Place(place.results, found["loops"], again, n, done, again, nested and returns, hidden, place.written, place.steps)
        if place.steps:
            self.record(body)
            visit, rows = self.procedure_body(fn, self.siblings(body["first"]) if body["first"] >= 0 else [], inner, entry, True, within)
            entry["emission"].setdefault("repeated", set()).update(rows)
        else:
            visit = self.loop_block(fn, n["right"], inner, within)
        round_ = visit if test is None else f"G.If{{{test}, {rebind(load, visit)}, {done}}}"
        tree = rebind([*same, *zip(own, seeds)], f"{wrapper}{round_}}}")
        if not nested:
            place.loops.extend(later)
            return tree
        slot = self.hidden_slot(fn, -1 - n["right"], body)
        value = f"G.Second{{{name(slot)}}}" if returns else name(slot)
        found = parts(changed, value) if fields is None else field_parts(changed, place.written, fields, value)
        after = rebind(found, self.loop_statements(fn, tail, scope.copy(), place))
        if returns:
            answer = name(slot) if place.valued else f"G.Return{{{value}}}"
            after = f"G.If{{G.First{{{name(slot)}}}, {answer}, {after}}}"
        if place.loop is None or self.copied_item is not None and place.loop["id"] != n["id"]:
            # A shared value has one name, so that a proof does not repeat the loop.
            tree = f"G.Share{{{tree}}}"
        return f"G.Let{{{slot}n, {tree}, {after}}}"

    def range_loop(self, fn, loop, source, names, scope):
        self.record(source)
        item, = names
        require(item["type_id"] == source["type_id"] == 5 and item["left"] == item["right"] == -1
                and source["integer"] == 17 and source["token"] == loop["token"]
                and all(source[k] == -1 for k in ("first", "next", "third", "coerced_type", "captures", "symbol")),
                "expected a half-open i64 range")
        ends = [self.node(source[k]) for k in ("left", "right")]
        require(all(e["type_id"] == 5 for e in ends), "expected i64 range bounds")
        seeds = [self.term(e["id"], scope) for e in ends]
        slot = self.bind(fn, item, 48, scope)
        stop = self.hidden_slot(fn, -1 - loop["id"], loop)
        step = f"G.Compute{{S.Plus{{}}, False{{}}, {name(slot)}, G.Integer{{1n}}}}"
        return ([slot, stop], seeds, f"G.Binary{{S.SignedLt{{}}, {name(slot)}, {name(stop)}}}",
                [(slot, step), (stop, name(stop))], [])

    def item_loop(self, fn, loop, source, names, scope):
        """Each element of a slice or a table, with an optional index."""
        require(len(names) in (1, 2) and (len(names) == 1 or names[1]["type_id"] == 5), "expected an element and an index")
        table = self.loop_table(source, scope)
        data, layout, _ = table
        require(layout is None or layout.get("mode") != "fixed", "expected an index loop for a fixed array")
        item = names[0]
        if len(names) == 2:
            at = self.bind(fn, names[1], 48, scope)
        else:
            at = self.hidden_slot(fn, -1 - loop["id"], loop)
        if layout is None:
            require(item["type_id"] == 6, "expected a byte")
            value = f"G.Index{{{data}, {name(at)}}}"
            slot = self.bind(fn, item, 48, scope)
        elif self.is_scalar(layout["row"]):
            require(item["type_id"] == layout["row"] != 6, "expected an element of the table")
            layout["columns"] = [{"name": "value", "type": layout["row"], "offset": 0, "ordinal": 0}]
            value = self.column_value(layout["row"], f"G.Column{{{data}, G.Pair{{{name(at)}, G.Integer{{0n}}}}}}")
            slot = self.bind(fn, item, 48, scope)
        else:
            row = self.types[layout["row"]]
            require(item["type_id"] == row["id"], "expected a row of the table")
            label = self.record(self.node(row["declaration"]))["text"]
            value = f"G.Index{{{data}, {name(at)}}}"
            slot = self.bind(fn, item, 48, scope, {"name": label})
            self.local_rows[item["symbol"]] = (layout, False)
        step = f"G.Compute{{S.Plus{{}}, False{{}}, {name(at)}, G.Integer{{1n}}}}"
        test = f"G.Binary{{S.Lt{{}}, {name(at)}, G.Length{{{data}}}}}"
        return [at], ["G.Integer{0n}"], test, [(at, step)], [(slot, value)], table

    def loop_table(self, base, scope):
        """The term of a table or slice, its layout and the parameter of a slice."""
        slot = self.bindings[base["symbol"]]["slot"] if base["kind"] == 17 and base["symbol"] in scope else None
        if base["symbol"] in self.same:
            slot = None  # The parameter stands for a table of the record.
        if slot is not None and self.is_bytes(base["type_id"]):
            return self.term(base["id"], scope), None, slot
        data, layout = self.table(base, scope, visited=True)
        return data, layout, slot

    def list_callee(self, call, target, caller, args):
        """Name a callee with loops where its call stands, since the compiler may copy it there.

        In a caller without loops of its own, a call that ends several paths
        is read once for each, but counts once.
        """
        key = caller["root"], call["id"]
        if not target.get("loops") or key in self.placed:
            return
        if caller["root"] not in self.looping:
            self.placed.add(key)
        loops = caller.setdefault("loops", [])
        item = {"callee": target["root"]}
        # A wrapper can be copied at several calls, each with a different
        # byte string. The copied comparisons need the width of that call.
        if not caller["index"] and target["root"] in self.literal_calls:
            index, first = self.literal_calls[target["root"]]
            arg = args[index]
            if arg["kind"] == 14 and self.is_bytes(arg["type_id"]):
                width = self.literal_length(arg)
                if width != first and width <= LITERAL:
                    item["literal"] = width
        self.open_loops.get(caller["root"], loops).append(item)

    def returns_unread(self, arg):
        """Whether an argument is a text from a function that no call has read yet."""
        if arg["kind"] != 20 or not self.is_bytes(arg["type_id"]) or arg["symbol"] < 0:
            return False
        return self.symbols[arg["symbol"]]["node"] not in self.functions

    def bound_from_call(self, target, args, caller, scope):
        """Take the limit of a loop over a slice from the call, in terms of the caller's inputs.

        A shared body uses the first call. A limit that is too small only loses
        the proof, so nothing depends on this choice being right.
        """
        root = next(iter(self.functions.values()))
        self.settle_bounds(target, args, caller, root)
        self.settle_rows(target, args, caller, root)
        waiting = [item for item in target.get("loops", ()) if "callee" not in item
                   and item["limit"][0] == "length" and "bound" not in item]
        if not waiting:
            return
        texts, tables = [], []
        for arg in args:
            if not self.is_bytes(arg["type_id"]):
                continue
            slot = self.bindings[arg["symbol"]]["slot"] if arg["kind"] == 17 and arg["symbol"] in self.bindings else None
            if slot is not None:
                if caller is root and slot in root["slots"]:
                    texts.append(["length", root["slots"].index(slot)])
                continue
            if arg["kind"] == 20:
                # A part of a text that a callee returns.
                called = self.node(self.symbols[arg["symbol"]]["node"])
                arg = next((m for m in self.below(self.node(called["right"])) if m["kind"] == 23), arg)
            base = self.node(arg["left"]) if arg["kind"] == 23 else None
            if base and base["kind"] == 17 and base["symbol"] in self.bindings:
                # A part of a slice is never longer than the slice.
                slot = self.bindings[base["symbol"]]["slot"]
                if caller is root and slot in root["slots"]:
                    tables.append(["length", root["slots"].index(slot)])
            elif base and base["kind"] in (18, 21):
                _, layout = self.table(base, {*self.bindings})
                shared = caller is root or (caller.get("projected") and root.get("projected")
                                            and caller["projected"]["element"] == root["projected"]["element"])
                if shared:
                    record, field = self.table_source(caller, layout)
                    tables.append(["rows", record if caller is root else root["slots"][0], field])
        self.share_limit(target, args, caller)
        # Slices that are compared have one length, and that of a parameter is an input.
        handed = [slot for slot in map(self.parameter_slot, args) if slot in caller["slots"]]
        for item in waiting:
            if caller is not root and handed:
                # The caller's own callers say which input this parameter is.
                self.unsettled.setdefault(caller["root"], []).append((item, handed[0]))
            elif texts or tables:
                item.setdefault("bound", (texts or tables)[0])
            elif caller is root:
                self.bound_integer_length(target, args, scope, root, item)

    def bound_integer_length(self, target, args, scope, root, item):
        """Use the same immutable slice when the root passes it by name at this position."""
        from .capture import integer_slice

        i = item["limit"][1]
        if not 0 <= i < min(len(args), len(target["params"])):
            return
        arg = args[i]
        ty, sym = arg["type_id"], arg["symbol"]
        if (arg["kind"] != 17 or arg["coerced_type"] != -1 or sym not in scope or sym not in self.bindings
                or ty != target["params"][i] or ty not in dict(target.get("integer_slices", ()))):
            return
        t = self.types[ty]
        binding = self.bindings[sym]
        if (integer_slice(t) and t["element"] == dict(target["integer_slices"])[ty]
                and t["element"] == dict(root.get("integer_slices", ())).get(ty)
                and binding["owner"] == root["root"] and binding["slot"] in root["slots"]):
            given = root["slots"].index(binding["slot"])
            if root["params"][given] == ty:
                item.setdefault("bound", ["length", given])

    def parameter_slot(self, arg):
        """The slot of a text that is handed on under its name, or None."""
        if self.is_bytes(arg["type_id"]) and arg["kind"] == 17 and arg["symbol"] in self.bindings:
            return self.bindings[arg["symbol"]]["slot"]
        return None

    def settle_bounds(self, target, args, caller, root):
        """Name the input behind each limit that `target` only knows as its own parameter."""
        pending = self.unsettled.pop(target["root"], ())
        # Recognize a wrapper consisting only of calls with one flat
        # scan each, all bounded by the same forwarded parameter.
        if pending and caller is root and len({slot for _, slot in pending}) == 1:
            inner = [self.functions[loop["callee"]].get("loops", []) for loop in target.get("loops", ())
                     if set(loop) == {"callee"}]
            if (len(inner) == len(target["loops"]) == len(pending)
                    and all(len(steps) == 1 and not steps[0].get("loops") and steps[0] is item
                            for steps, (item, _) in zip(inner, pending))):
                index = target["slots"].index(pending[0][1])
                arg = args[index]
                if arg["kind"] == 14 and self.is_bytes(arg["type_id"]):
                    self.literal_calls[target["root"]] = index, self.literal_length(arg)
        for item, slot in pending:
            arg = args[target["slots"].index(slot)]
            if arg["kind"] == 14 and self.is_bytes(arg["type_id"]):
                # The outer call can pass a fixed text through its helper.
                # Count the final test and use the same literal cap as loops.
                length = self.literal_length(arg)
                if length <= LITERAL:
                    item.setdefault("bound", self.fixed_budget(length))
                continue
            given = self.parameter_slot(arg)
            if given is None or given not in caller["slots"]:
                continue
            if caller is root:
                item.setdefault("bound", ["length", root["slots"].index(given)])
            else:
                self.unsettled.setdefault(caller["root"], []).append((item, given))

    def settle_rows(self, target, args, caller, root):
        """Name the input behind each table of another record than the first, which every callee can share."""
        shared = (target.get("projected") and root.get("projected") and target["slots"]
                  and target["projected"]["element"] == root["projected"]["element"])

        def visits(items):
            for item in items:
                if "callee" not in item:
                    yield item
                    yield from visits(item["loops"])

        waiting = [(item, *item["limit"][1:]) for item in visits(target.get("loops", ()))
                   if item["limit"][0] == "rows" and "bound" not in item and not (shared and item["limit"][1] == target["slots"][0])]
        for item, slot, field in [*waiting, *self.unsettled_rows.pop(target["root"], ())]:
            if "bound" in item or slot not in target["slots"]:
                continue
            arg = args[target["slots"].index(slot)]
            given = self.bindings[arg["symbol"]]["slot"] if arg["kind"] == 17 and arg["symbol"] in self.bindings else None
            if given not in caller["slots"]:
                continue
            if caller is root:
                item["bound"] = ["rows", given, field]
            else:
                self.unsettled_rows.setdefault(caller["root"], []).append((item, given, field))

    def share_limit(self, target, args, caller):
        """Bound a callee's loops over a slice by one that no round of the caller changes.

        The rounds are counted once, before the caller's first round, when
        another slice can still have another length.
        """
        fixed = [i for i, a in enumerate(args) if self.parameter_slot(a) in caller["slots"]]
        literal = None
        if (not fixed and len(args) == 2 and args[0]["kind"] == 23 and args[1]["kind"] == 14
                and target["params"] == [target.get("slice_id"), target.get("frozen_slice_id")]
                and target["results"] == [1] and target["loops"] == [{"limit": ["length", 0], "loops": []}]):
            # A different part of a text can reach this comparison on each
            # visit. The literal is fixed even on visits that skip the call.
            from .capture import byte_literal
            token = self.record(args[1])
            text = token["text"]
            if token["kind"] == 4 and byte_literal(text, LITERAL - 1):
                fixed = [1]
                literal = len(text) - 2
        if not fixed:
            return
        moving = [target["slots"][i] for i, a in enumerate(args) if self.is_bytes(a["type_id"]) and i not in fixed]
        label = f"def body{target['index']}("
        for at, text in enumerate(self.definitions):
            if text.startswith(label):
                for slot in moving:
                    text = text.replace(f"G.Across{{{slot}n, ", f"G.Across{{{target['slots'][fixed[0]]}n, ")
                self.definitions[at] = text
        for item in target["loops"]:
            if item.get("limit", [None])[0] == "length" and item["limit"][1] not in fixed:
                item["limit"] = ["length", fixed[0]]
                if literal is not None:
                    item["bound"] = ["literal", 1 + literal]

    def loop_limit(self, entry, table, written=None, start=None):
        """The input that bounds the rounds, and the term that expands them.

        The slot `start` holds the written record as it was at first."""
        if table is None:
            return self.fixed_budget(64), f"G.Limited{{63n, {entry['slots'][0] + 1}n, "
        _, layout, slot = table
        if layout is not None and layout.get("mode") == "fixed":
            # Limited expands the body before descending and seals the
            # inner backedges. Its allowance is last + 2. The parameter
            # delays reduction but does not choose the number of rounds.
            delay = next((s for s, ty in zip(entry["slots"], entry["params"]) if ty == 5), entry["slots"][0])
            return self.fixed_budget(layout["count"]), f"G.Limited{{{layout['count'] - 1}n, {delay + 1}n, "
        if slot is not None and slot in entry["slots"]:
            return ["length", entry["slots"].index(slot)], f"G.Across{{{slot}n, "
        record, field = self.table_source(entry, layout)
        source = start if start is not None and record == written else self.slice_bound(entry, layout, record)
        return ["rows", record, field], f"G.LimitedRows{{{source}n, {field}n, "
