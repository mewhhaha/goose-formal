"""Plan how the compiled body of an emission procedure is run.

The body edits several parts of one record: it appends to tables and to
the code buffer, removes a last element and stores scalar fields. The
runner W.run_procedure opens one part at a time. This module follows the
quoted code once and says which part each stretch needs, and which calls
run a callee alone. Nothing here is trusted: the runner faults on a plan
that does not fit the code.
"""
import re

from .capture import by_value, joined_records, offset_base, output_bytes, projected_records, record_output, record_positions, vector_probe

TOKEN = re.compile(r"\s*(?:([A-Za-z_][\w.]*)|(\d+)n?|(.))")
ROOM = {"choice": 11}
NOTHING, BYTES, SCALARS, CELLS = None, ("Buffer",), ("Scalars",), ("Cells",)
# A part for loops that write nothing but the frame.
READING = ("Reading",)
# A copy of a row to the frame. It is held from the end of this part on.
HOLDING = ("Holding",)
# A use of the stack frame. A new row is built there before it is copied,
# so the frame opens with the table that grows next.
FRAME = ("Frame",)


class Unplanned(ValueError):
    pass


def parse(text):
    """Read a quoted term as nested tuples (name, arguments...)."""
    tokens = [(a.removeprefix("W."), b, c) for a, b, c in TOKEN.findall(text) if a or b or c]
    stack, done = [["", []]], None
    for name, number, mark in tokens:
        if name:
            stack[-1][1].append([name])
        elif number:
            stack[-1][1].append(int(number))
        elif mark in "{([":
            if mark == "[":
                stack[-1][1].append(["list"])
            stack.append(["", []])
        elif mark in "})]":
            done = stack.pop()[1]
            stack[-1][1][-1].extend(done)
        elif mark != ",":
            raise Unplanned(f"unexpected {mark!r} in quoted code")
    (term,), = [x[1] for x in stack]
    return term


def nodes(code):
    """The statements of a sequence, without their tails."""
    found = []
    while code[0] != "End":
        found.append(code[:-1])
        code = code[-1]
    return found


def number(op):
    if op[0] in ("Small32", "Const64"):
        return op[1]
    if op[0] in ("Large32", "Extended64") and isinstance(op[1], list):
        return op[1][1] + (op[1][2] << 7)
    return {"True32": 1, "False32": 0, "Count64": 32}.get(op[0])


def displacement(op):
    """The constant that a load adds to its address, if it is a small one."""
    at = op[1] if len(op) > 1 else 0
    return at if isinstance(at, int) else None


def stored_place(op, address):
    """The address that a store writes to."""
    if not address or address[0] != "record":
        return address
    at = op[1] if op[0] == "Store32" else op[2] if op[0] == "StoreField" else 8 if op[0] == "StoreNext64" else 0
    return ("record", address[1] + (at if isinstance(at, int) else at[1] + (at[2] << 7)))


PUSH = {"Small32", "Large32", "Static32", "Variable32", "Literal32", "Negative32", "True32", "False32", "Const64", "Count64",
        "Extended64", "Boundary64", "Power64", "Magnitude64", "MinusOne", "Mask16", "Mask32", "Product64",
        "ReadLimit", "Pages", "ReadAliases", "Ones64"}
SAME = {"Eqz32", "Eqz64", "Wrap64", "Extend32", "ExtendS32", "Extend8", "Extend16", "Ctz64", "Grow"}
POP = {"Drop", "BrIf", "RestoreAliases", "WriteFrame"}
STORE = {"Store32", "Store64", "StoreByte", "StoreHalf", "StorePair", "StoreBytes32", "StoreBytes64",
         "StoreNext64", "StoreField", "StoreF32", "StoreF64"}
LOAD = {"Load32", "Load64", "Load8", "LoadPair", "LoadBytes32", "LoadBytes64", "LoadU16", "LoadS8", "LoadS16", "LoadField"}
END = {"Br", "Abort", "DeadCall", "Unreachable"}


# The bytes of a growing array that a record holds itself.
HEADER = 24


class Trace:
    """Follow addresses through a body, without regard to branches.

    A value is the record with an offset, an address in the storage of a
    field, a number, or nothing. The last item of an address says whether
    a constant was subtracted, which only removing a row does.
    """

    def __init__(self, tables, callees, place, rows=False, variables=(), inline=()):
        self.tables, self.callees, self.rows, self.inline = tables, callees, rows, inline
        # The addresses of module variables stand for a record that no local holds.
        self.variables = dict(variables)
        self.locals, self.stack = {} if variables else {place: ("record", 0)}, []
        # Whether a followed node stored to the record.
        self.stored = False
        # The table whose new length a followed node stored, which ends a push.
        self.published = None
        # Whether the frame holds a copy of a row that later stores can change.
        self.kept = False
        # Whether a row was stored to the frame and not copied yet, and whether
        # the same row was copied from there more than once.
        self.fresh, self.reused = False, False
        # Whether the frame got a row from another record, whether a call came
        # after that, and whether the code still read the row behind the call.
        self.foreign, self.crossed, self.outlived = False, False, False
        # Whether such a row is held like a row of the record itself.
        self.holds = False
        # Whether a followed node read a table of another record, or a number.
        self.loaded = False
        # The arrays inside the record whose headers a followed node read.
        self.headers = set()

    def pop(self):
        return self.stack.pop() if self.stack else NOTHING

    def follow(self, node):
        """The parts written by a node and the fields whose storage it uses."""
        writes, uses, name = [], set(), node[0]
        base = len(self.stack)

        def use(value):
            if value and value[0] == "at":
                uses.add(value[1])

        def store(address, value):
            use(address)
            use(value)
            self.stored |= not address or address[0] != "frame"
            # The header of an array that lies in the record itself.
            header = next((i for i in self.inline if address and address[0] == "record" and i <= address[1] < i + HEADER), None)
            if header is not None:
                writes.append(("Clearing" if value == ("number", 0) else "Growing", header))
                self.published = header
            elif address and address[0] == "record":
                writes.append(CELLS if self.rows else SCALARS)
            elif address and address[0] == "frame":
                self.fresh = True
                writes.append(HOLDING if self.kept else FRAME)
                if self.kept:
                    self.published = HOLDING
            elif address and address[0] == "at" and address[3:] == ("rows",):
                writes.append(CELLS)
            elif address and address[0] == "at" and address[3:] == ("pool",) and (value or ())[3:] == ("lowered",):
                writes.append(("Fitting", address[1]))
            # The length zero, then a cursor of the arena that does not come from the old one.
            elif self.rows and address and address[0] == "at" and (
                    value == ("number", 0) if len(address) == 3 else address[3] == "pool" and (value or ())[3:] != ("cursor",)):
                writes.append(("Clearing", address[1]))
            elif address and address[0] == "at":
                field = address[1]
                if self.rows and address[2:] == (False,):
                    self.published = field
                if self.tables[field] == "code":
                    writes.append(BYTES)
                else:
                    # A smaller length goes to the header. A new row can hold any number.
                    shorter = value and value[0] == "at" and value[2] and not (self.rows and address[3:])
                    writes.append(("Dropping" if shorter else "Growing", field))

        def taken(source):
            if self.rows and source and source[0] == "frame":
                self.reused |= not self.fresh
                self.fresh = False

        if name == "Call":
            index, arity = node[1][1] + (node[1][2] << 7), node[2]
            args = [self.pop() for _ in range(arity)][::-1]
            for value in args:
                use(value)
            callee = self.callees[index]
            self.crossed |= self.foreign and isinstance(callee, dict)
            self.stored |= callee not in ("resolve", "value", "query")
            if callee == "resolve":
                self.stack.append(args[0])
            elif isinstance(callee, dict):
                self.stack.extend([NOTHING] * callee["results"])
            elif callee == "value":
                self.stack.append(NOTHING)
            elif callee == "query":
                # Its proof takes the whole record, which only this part shows.
                writes.append(READING)
                self.stack.append(NOTHING)
            return writes, uses
        if name in ("Block", "Loop", "IfVoid", "IfElse", "If32", "If64"):
            if name.startswith("If"):
                use(self.pop())
            height, result = len(self.stack), NOTHING
            for body in node[1:]:
                for inner in nodes(body):
                    w, u = self.follow(inner)
                    writes += w
                    uses |= u
                if name in ("If32", "If64"):
                    result = result or (self.stack[-1] if len(self.stack) > height else NOTHING)
                del self.stack[height:]
            if name in ("If32", "If64"):
                self.stack.append(result)
            return writes, uses
        op = node[1]
        kind = op[0]
        if kind == "Get":
            self.stack.append(self.locals.get(op[1]))
        elif kind == "Set":
            self.locals[op[1]] = self.pop()
        elif kind == "Tee":
            self.locals[op[1]] = self.stack[-1]
        elif kind == "ReadFrame":
            self.stack.append(("frame",) if self.rows else NOTHING)
            writes.append(FRAME if self.rows else BYTES)
        elif kind in PUSH:
            n = number(op)
            if kind == "Variable32":
                self.stack.append(("record", self.variables.get(op[1] + (op[2] << 7) + (op[3] << 14), 0)))
            else:
                self.stack.append(NOTHING if n is None else ("number", n))
        elif kind in LOAD:
            address = self.pop()
            self.outlived |= self.crossed and address == ("frame",)
            use(address)
            if address and address[0] == "record" and address[1] in self.inline:
                self.headers.add(address[1])
            self.loaded |= kind == "Load64" and (not address or address[0] == "record")
            if self.rows and kind == "Load64" and address and address[0] == "at" and self.tables[address[1]] == "code":
                # The open buffer has no header that is read as a whole.
                writes.append(CELLS)
            if address and address[0] == "record" and address[1] in self.inline:
                part = {0: "rows", 8: "pool"}.get(displacement(op))
                self.stack.append(("at", address[1], False, part) if part else NOTHING)
            elif self.rows and address and address[0] == "at":
                # The header leads to the rows and to the arena. A column is a number.
                part = {0: "rows", 8: "pool"}.get(displacement(op)) if len(address) == 3 else None
                self.stack.append((*address[:2], False, part) if part else
                                  (*address[:2], False, "cursor") if address[3:] == ("pool",) else NOTHING)
            elif address and address[0] == "record":
                field = address[1] + (displacement(op) or 0)
                # A packed slice contains its row address, not the address of another header.
                if self.tables.get(field) == "retained":
                    # This row survives a change of part. Neither rebind
                    # it as a vector header nor postpone opening a part.
                    self.stack.append(("at", field, False, "retained"))
                elif self.tables.get(field) == "slice":
                    self.stack.append(("at", field, False, "rows"))
                else:
                    self.stack.append(("at", field, False) if field in self.tables else NOTHING)
            else:
                self.stack.append(address and address[:2] + (False,) if address and address[0] == "at" else NOTHING)
        elif kind in STORE:
            value = self.pop()
            store(stored_place(op, self.pop()), value)
        elif kind == "CopyEight":
            source = self.pop()
            target = self.stack[-1] if self.stack else NOTHING
            if self.rows and source and source[0] == "frame" and target and target[0] == "at" and target[3:] == ("rows",):
                self.stack += [source, NOTHING]
                return self.follow(["Step", ["Copy"]])
            store(self.pop(), source)
            taken(source)
        elif kind == "Copy" and self.rows and self.replaces():
            _, source, target = self.pop(), self.pop(), self.pop()
            writes.append(("Placing", target[1]))
            taken(source)
            use(target)
            use(source)
            self.stored, self.published = True, target[1]
        elif kind == "Copy" and self.rows and self.copies():
            _, source, target = self.pop(), self.pop(), self.pop()
            writes.append(HOLDING)
            use(source)
            self.fresh = True
            # The row of another record lies below what the code builds in the frame later.
            self.kept, self.published = self.kept or bool(source), HOLDING
        elif kind in ("Copy", "Fill"):
            _, source, target = self.pop(), self.pop(), self.pop()
            store(target, source if kind == "Copy" else NOTHING)
            if kind == "Copy" and not (target and target[0] == "frame"):
                taken(source)
            self.foreign |= kind == "Copy" and target == ("frame",) and not source
        elif kind in POP:
            use(self.pop())
            if kind == "WriteFrame":
                writes.append(FRAME if self.rows else BYTES)
        elif kind in SAME:
            use(self.stack[-1] if self.stack else NOTHING)
        elif kind in END:
            pass
        else:
            # Every other instruction combines two operands.
            right, left = self.pop(), self.pop()
            use(left)
            use(right)
            self.stack.append(self.combine(kind, left, right))
        return writes, uses

    def replaces(self):
        """Test whether a copy moves a whole row to the place of an existing one."""
        target = self.stack[-3] if len(self.stack) > 2 else NOTHING
        return bool(target) and target[0] == "at" and target[3:] == ("rows",)

    def copies(self):
        """Test whether a copy moves a row of a table, or a record passed by value, to the frame, where later parts read it."""
        target, source, _ = self.stack[-3:] if len(self.stack) > 2 else (NOTHING,) * 3
        return bool(target) and target[0] == "frame" and (
            self.holds if not source else source[0] == "given" or source[0] == "at" and source[3:] == ("rows",))

    @staticmethod
    def combine(kind, left, right):
        if kind in ("Add32", "Add64"):
            if left and left[0] == "frame":
                return left
            if left and right and left[0] == right[0] == "number":
                return ("number", left[1] + right[1])
            for a, b in ((left, right), (right, left)):
                if a and a[0] == "record" and b and b[0] == "number":
                    return ("record", a[1] + b[1])
                if a and a[0] == "at":
                    return a
        if kind in ("Sub32", "Sub64") and left and left[0] == "at":
            if left[3:] == ("cursor",) and not right:
                # A shorter array moves the cursor back by a computed distance.
                return (*left[:2], False, "lowered")
            return ("at", left[1], bool(right and right[0] == "number"), *left[3:])
        if left and left[0] == "at" and kind in ("Or32", "Or64", "Shr64", "Shl64", "And32", "And64"):
            return left
        return NOTHING


def loops(node):
    """Whether a node contains a loop."""
    return node[0] == "Loop" or node[0] not in ("Step", "Call") and any(
        loops(inner) for body in node[1:] for inner in nodes(body))


def mentions(node):
    """The locals that a node reads and assigns, in the order of the code."""
    if node[0] == "Step":
        if node[1][0] in ("Get", "Set", "Tee"):
            yield node[1][:2]
    elif node[0] != "Call":
        for body in node[1:]:
            for inner in nodes(body):
                yield from mentions(inner)


# The source program checks an index when it names a row that can change.
LIVE = re.compile(r"G\.Share\{G\.Let\{(\d+)n, [^\n]*?, G\.Second\{G\.Pair\{G\.Index\{G\.Member\{\d+n, \d+n\}, G\.Name\{\1n\}\}, G\.Name\{\1n\}\}\}")


class Planner:
    def __init__(self, tables, callees, place, rows=False, variables=(), inline=(), looped=False):
        self.trace = Trace(tables, callees, place, rows, variables, inline)
        self.quiet = CELLS if rows else BYTES
        # The part for a use of the frame alone. The record may have no buffer.
        self.idle = READING if looped and "code" not in tables.values() else BYTES
        # Whether the current steps belong to a loop with several parts.
        self.turning = False
        self.callees = callees
        self.opened, self.stored = {}, set()
        # The array whose new length is not stored yet.
        self.fitting = None
        # The part that was open when the code last set a local.
        self.homes = {}
        # Whether a part closes while the code still needs the address of a row,
        # and whether the locals with such addresses keep them.
        self.lost = self.retains = self.gone = self.early = False
        # The locals that hold the address of one row, and not where a table starts.
        self.computed = set()
        # Locals that a part bound to the open buffer.
        self.bound = set()

    def lent(self, node):
        if node[0] != "Call":
            return None
        callee = self.callees[node[1][1] + (node[1][2] << 7)]
        return callee if isinstance(callee, dict) else None

    def calls(self, node):
        return self.lent(node) is not None or node[0] in ("Block", "Loop", "IfVoid", "IfElse", "If32", "If64") and any(
            self.calls(x) for body in node[1:] for x in nodes(body))

    @staticmethod
    def rows_only(parts):
        """Whether these parts only change scalar fields and existing rows."""
        return all(p in (SCALARS, CELLS) or p[0] == "Placing" for p in parts)

    @staticmethod
    def grows_behind_loop(node, parts):
        """Whether a table grows beside a loop, which can read the same table and so needs a part of its own."""
        return node[0] == "Block" and loops(node) and any(p[0] == "Growing" for p in parts)

    def fitted(self, parts, published):
        """The part that gives an array another length, up to the store of that length.

        A longer array fills new rows in one arm, and a shorter one moves its cursor back in the other.
        """
        field = next((p[1] for p in parts if p[0] == "Fitting"), None)
        if field is None and self.fitting is not None and parts == [("Growing", self.fitting)] and published == self.fitting:
            field = self.fitting
        if field is None:
            return parts
        self.fitting = None if published == field else field
        return list(dict.fromkeys(("Fitting", field) if p == ("Growing", field) else p for p in parts))

    def items(self, code):
        """Annotate a sequence: parts written, storage used, operands below."""
        found, last = [], None
        for node in code:
            height = len(self.trace.stack)
            trace = self.trace
            before = dict(trace.locals), list(trace.stack)
            row = trace.fresh, trace.kept
            trace.stored, trace.published, trace.loaded, trace.headers = False, None, False, set()
            writes, uses = trace.follow(node)
            parts = list(dict.fromkeys(writes))
            if HOLDING in parts and not trace.holds:
                # The frame is closed in a part of its own.
                self.idle = READING
            published, loaded, read, inside, arms = trace.published, trace.loaded, trace.headers, None, None
            fitting = self.fitting
            parts = self.fitted(parts, published)
            resizes = node[0] in ("Block", "IfVoid") and any(p[0] == "Fitting" for p in parts)
            lent = self.lent(node)
            if loops(node) and not trace.stored:
                parts = [READING]
                # What such a loop copies to the frame is gone behind it.
                trace.fresh, trace.kept = row
            elif loops(node) and self.rows_only(parts) and not self.calls(node):
                # The part of all existing rows also copies one row over another.
                parts = [CELLS]
            elif lent is None and (len(parts) > 1 or resizes or self.calls(node) or self.grows_behind_loop(node, parts)):
                if node[0] not in ("Block", "Loop", "IfVoid", "IfElse", "If32"):
                    raise Unplanned(f"a {node[0]} writes several parts")
                # The body is followed again, from the state before the node.
                trace.locals, trace.stack = before
                trace.fresh, trace.kept = row
                self.fitting = fitting
                body = nodes(node[1])
                if node[0] == "IfVoid":
                    body = [["Step", ["Eqz32"]], ["Step", ["BrIf", 0]]] + body
                kept = list(trace.stack) if node[0] == "Block" else trace.stack[:-1]
                if node[0] in ("IfElse", "If32"):
                    arms, result = [], NOTHING
                    for arm in node[1:]:
                        trace.stack = []
                        arms.append(self.items(nodes(arm)))
                        result = result or trace.pop()
                    inside = arms[0] + arms[1]
                    trace.stack = kept + [result] * (node[0] == "If32")
                else:
                    inside = self.items(body)
                    trace.stack = kept
            # The locals that hold the address of a table's header before the node.
            headers = {i: v[1] for i, v in before[0].items() if v and v[0] == "at" and v[2:] == (False,)}
            # The locals that hold the address of a row, which only the open part knows.
            rows = {i for i, v in before[0].items() if v and v[0] == "at" and v[3:] == ("rows",)}
            if node[0] == "Step" and node[1][0] in ("Set", "Tee"):
                self.stored.add(node[1][1])
                (self.computed.add if last == "Add32" else self.computed.discard)(node[1][1])
            last = node[1][0] if node[0] == "Step" else node[0]
            draft = FRAME in parts and node[0] == "Step" and node[1][0].startswith("Store")
            # A copy from a parameter has no draft in the frame. Only
            # redirect a frame that was filled before the buffer copy.
            fresh, _ = row
            copying = fresh and node == ["Step", ["Copy"]] and BYTES in parts
            found.append({"height": height, "parts": parts, "draft": draft, "buffer_copy": copying,
                          "uses": uses, "inside": inside, "arms": arms, "lent": lent,
                          "headers": headers, "rows": rows, "tables": rows - self.computed, "published": published, "loaded": loaded, "read": read, "stored": set(self.stored), "mentions": list(mentions(node)),
                          "turns": node[0] == "Loop" and inside is not None})
            if found[-1]["turns"]:
                return found  # The code behind a loop is never reached.
        if code and code[-1][0] in ("Block", "IfVoid") and loops(code[-1]):
            # The copies of a loop end in an empty block, see W.behind.
            found.append({"height": len(self.trace.stack), "parts": [], "uses": set(), "inside": None, "lent": None,
                          "headers": {}, "rows": set(), "tables": set(), "published": None, "loaded": False, "mentions": [], "turns": False})
        return found

    def place_frame(self, items, following):
        """Give each use of the frame to the next table that grows, or else to the bytes."""
        for item in reversed(items):
            if item["inside"] is not None:
                following = self.place_frame(item["inside"], following)
                continue
            # A resize consumes the draft, while the prologue and epilogue
            # that move the frame pointer still belong to the byte writer.
            mode = following or self.idle
            if mode[0] == "Fitting" and not item.get("draft"):
                mode = self.idle
            item["parts"] = list(dict.fromkeys(mode if p == FRAME else p for p in item["parts"]))
            # A literal copied into the code buffer can occupy the same
            # scratch frame as an event recorded later. Give its draft
            # to the byte writer before opening the event table.
            if item.get("buffer_copy") and following and following[0] == "Growing":
                following = BYTES
            else:
                following = next((p for p in item["parts"] if p[0] in (
                    "Growing", "Fitting", "Placing", "Reading", "Holding")), following)
        return following

    @staticmethod
    def first(items):
        """The first part that a sequence writes, looking into blocks."""
        for item in items:
            if item["inside"] is not None:
                part = Planner.first(item["inside"])
            else:
                part = item["parts"][0] if item["parts"] else None
            if part:
                # The part of a new length opens at the draft row or the length comparison.
                return None if part[0] == "Fitting" else part
            if item["lent"]:
                return None
        return None

    @staticmethod
    def turns(item):
        """Whether an item is or holds a loop with several parts."""
        return item["turns"] or any(map(Planner.turns, item["inside"] or ()))

    @staticmethod
    def field(part, code):
        return code if part == BYTES else part[1] if part and len(part) > 1 else None

    def header(self, items, after, part, code):
        """A local with the address of a header in the new part that is read again, and the field."""
        first = {}
        for kind, i in [m for item in items for m in item["mentions"]] + after:
            first.setdefault(i, kind)
        for i, at in items[0]["headers"].items():
            # The buffer's own switch already binds a local that the buffer's part stored.
            if part == BYTES and (i in items[0]["stored"] and self.homes.get(i, BYTES) == BYTES or i in self.bound):
                continue
            if first.get(i) == "Get" and (part in (CELLS, READING) or at == self.field(part, code)):
                return i, at
        return None

    @staticmethod
    def takes_buffer(item):
        """Whether an item is a call that takes the open buffer and not the record."""
        return bool(item["lent"]) and item["lent"]["name"] in ("LendBytes", "LendConstant", "LendAnswer")

    def leads(self, run, item, code):
        """Whether these items load the address of the buffer that the next block writes to first."""
        if item["inside"] is None or self.first(item["inside"]) != BYTES:
            return False
        first = {}
        for kind, i in item["mentions"]:
            first.setdefault(i, kind)
        loaded = {i for x in run for kind, i in x["mentions"] if kind != "Get"}
        return any(at == code and i in loaded and first.get(i) == "Get" for i, at in item["headers"].items())

    @staticmethod
    def forgets(items, after, which="rows"):
        """Whether a switch before these items loses the address of a row, or of a table's rows, that they read."""
        first = {}
        for kind, i in [m for item in items for m in item["mentions"]] + after:
            first.setdefault(i, kind)
        return any(first.get(i) == "Get" for i in items[0][which])

    def wanted(self, run, k, part):
        """The next item that needs another part than the open one, and that part."""
        # A part replaces one row. The next one needs a part of its own.
        done = (k > 0 and part is not None and part[0] == "Placing" and run[k - 1]["published"] == part[1]
                and next((i["parts"][0] for i in run[k:] if i["parts"]), None) == part)
        done |= self.trace.holds and k > 0 and part == HOLDING == run[k - 1]["published"]
        for n in range(k, len(run)):
            item = run[n]
            # A kept row stays open until its last change.
            done = done and not (part == HOLDING and next((i["parts"][0] for i in run[n:] if i["parts"]), None) == part)
            if item["parts"] and (item["parts"][0] != part or done):
                return n, item["parts"][0]
            if self.early and part and part[0] in ("Growing", "Reading", "Holding") and n + 1 < len(run) and run[n + 1]["rows"] - item["rows"]:
                # These parts don't say which row the address leads to.
                return n, CELLS
            # The part of a finished push can't read another table.
            if done and (part == HOLDING or item["loaded"] or item["uses"] - {part[1]}):
                # The part that replaces a row has to see the header of its table.
                following = next((i["parts"][0] for i in run[n:] if i["parts"]), CELLS)
                return n, following if following[0] == "Placing" else CELLS
            done |= self.trace.rows and part is not None and (
                part[0] in ("Growing", "Placing") and item["published"] == part[1] or part == HOLDING == item["published"])
        return None, None

    def steps(self, items, part, code, after=()):
        """A list of steps and the part that is open after them.

        A part stays open while its addresses are in use. The next one
        opens at the first later point that leaves no operands behind.
        """
        steps, i = [], 0

        def keep(start, stop):
            n = stop - start
            for item in items[start:stop]:
                changed = {i for kind, i in item["mentions"] if kind != "Get"}
                self.homes.update((i, part) for i in changed)
                self.bound -= changed
            if n:
                if steps and steps[-1][0] == "Keep":
                    steps[-1][1] += n
                else:
                    steps.append(["Keep", n])

        def switch(new, at):
            held = self.header(items[at:], list(after), new, code) if at < len(items) else None
            forgets = at < len(items) and self.forgets(items[at:], list(after))
            self.lost |= forgets
            self.gone |= forgets and any((self.homes.get(i, CELLS) or CELLS)[0] in ("Growing", "Reading", "Holding") for i in items[at]["rows"])
            # A local bound to the buffer follows it as long as only the buffer's parts are open.
            self.bound = (self.bound | {held[0]} if held else self.bound) if new == BYTES else set()
            steps.append(["Rebind", (new, *held)] if held else ["Retain" if self.retains else "Switch", new])
            if new[0] == "Growing":
                self.opened[new[1]] = self.opened.get(new[1], 0) + 1

        while i < len(items):
            # The stretch up to the next block or call that is entered.
            j = i
            while j < len(items) and items[j]["inside"] is None and not items[j]["lent"]:
                j += 1
            run = items[i:j]
            k = 0
            while k < len(run):
                want, new = self.wanted(run, k, part)
                if want is None:
                    following = None
                    if part is None:
                        following = self.first(items[j:]) if j < len(items) and items[j]["inside"] is not None else None
                        # A call to a separately proved byte writer needs an
                        # open buffer even if the caller only loads its address.
                        if j < len(items) and items[j]["lent"] and items[j]["lent"]["name"] == "LendAnswer":
                            following = BYTES
                        if following and following[0] == "Growing" and (self.turning or any(map(self.turns, items[j:]))):
                            # Opening an array to a new row uses that row up, and not every round adds one.
                            following = None
                        part = following or self.quiet
                        if part == CELLS and j < len(items) and self.takes_buffer(items[j]):
                            part = BYTES
                        held = self.header(items[i + k:], list(after), part, code)
                        if not following and held and held[1] == code and held[0] in items[i + k]["stored"]:
                            # Only the buffer's own part keeps a local that the code set to its header.
                            part = BYTES
                        switch(part, i + k)
                    elif j < len(items) and part == CELLS and self.takes_buffer(items[j]):
                        written = max((n + 1 for n in range(k, len(run)) if run[n]["parts"]), default=k)
                        cut = next((n for n in range(len(run) - 1, written - 1, -1) if not run[n]["height"]), None)
                        if cut is not None:
                            keep(i + k, i + cut)
                            switch(BYTES, i + cut)
                            part, k = BYTES, cut
                    elif j < len(items) and (part == SCALARS and items[j]["lent"] or part != BYTES and self.leads(run[k:], items[j], code)):
                        # A callee takes the record itself, not the open fields. A block
                        # that writes bytes takes the buffer that the code before it loaded.
                        written = max((n + 1 for n in range(k, len(run)) if run[n]["parts"]), default=k)
                        cut = next((n for n in range(written, len(run)) if not run[n]["height"]), None)
                        if cut is not None:
                            keep(i + k, i + cut)
                            switch(BYTES, i + cut)
                            part, k = BYTES, cut
                    keep(i + k, j)
                    k = len(run)
                    break
                if new == READING and next((x["parts"][0] for x in run[want + 1:] if x["parts"]), None) == CELLS and self.forgets(
                        items[i + want + 1:], list(after)):
                    # The part of the next store reads as well, and keeps the address of the rows.
                    new = CELLS
                cut = k
                if new[0] == "Fitting":
                    # Open at the first draft store or where the old length is loaded.
                    # The part cannot read the rows of other tables.
                    last = next((n for n in range(want - 1, k, -1) if new[1] in run[n]["read"]), k)
                    if run[want].get("draft"):
                        last = want
                    cut = next((n for n in range(last, k, -1) if not run[n]["height"]), k)
                    if part is None and cut > k:
                        part = self.quiet
                        switch(part, i + k)
                elif part is not None:
                    # Nothing that the part of a new length computes is used behind the store of the length.
                    old = None if part[0] == "Fitting" else self.field(part, code)
                    for n in range(k, want):
                        if run[n]["parts"] or old in run[n]["uses"] and self.field(new, code) != old:
                            cut = n + 1
                    while cut < want and run[cut]["height"]:
                        cut += 1
                    # The locals keep the address of a row, but not where a table starts.
                    which = "tables" if self.early else "rows"
                    if self.forgets(items[i + cut:], list(after), which):
                        # Open the part before the address of the row is computed.
                        start = max((n + 1 for n in range(k, cut) if run[n]["parts"]), default=k)
                        # If the open part computed that address, it stays open until the last use.
                        cut = next((n for n in [*range(cut - 1, start - 1, -1), *range(cut + 1, want + 1)] if not run[n]["height"]
                                    and not self.forgets(items[i + n:], list(after), which)), cut)
                keep(i + k, i + cut)
                switch(new, i + cut)
                part = new
                # Go past the write that asked for this part.
                keep(i + cut, i + want + 1)
                k = want + 1
            if (self.trace.rows and part == HOLDING and run and run[-1]["published"] == HOLDING and j < len(items)
                    and items[j]["inside"] is not None and not items[j]["height"] and self.first(items[j:]) != HOLDING):
                # The block behind a finished copy can read the row from it.
                part = CELLS
                switch(part, j)
            i = j
            if i < len(items):
                item = items[i]
                if item["lent"]:
                    steps.append(["Lend", item["lent"]])
                    for field, n in item["lent"]["rows"].items():
                        self.opened[field] = self.opened.get(field, 0) + n
                elif item["turns"]:
                    # No part stays open between two rounds, and the next round reads the locals again.
                    outer, self.turning = self.turning, True
                    steps.append(["Turns", self.steps(item["inside"], None, code, [*item["mentions"], *after])[0]])
                    self.turning = outer
                    return steps, None
                elif item["arms"]:
                    # Only an open part decides. Both arms start with it.
                    if part is None:
                        part = self.first(item["inside"]) or self.quiet
                        switch(part, i)
                    later = [m for x in items[i + 1:] for m in x["mentions"]] + list(after)
                    steps.append(["Between", [self.steps(arm, part, code, later)[0] for arm in item["arms"]]])
                else:
                    later = [m for x in items[i + 1:] for m in x["mentions"]] + list(after)
                    inner, _ = self.steps(item["inside"], part, code, later)
                    steps.append(["Within", inner])
                part = None
                i += 1
        return steps, part


def positions_of_values(fn):
    """The parameters that hold a record passed by value."""
    positions = record_positions(fn)
    return [(i, positions[i]) for i, record in enumerate(projected_records(fn)) if by_value(record)]


def natural(n):
    return f"{n}n"


def opening(part):
    return f"W.{part[0]}{{{', '.join(natural(x) for x in part[1:])}}}"


def vector(xs):
    return "[" + ", ".join(natural(x) for x in xs) + "]"


def term(steps):
    """Render steps as nested constructors."""
    out = "W.Arrived{}"
    for step in reversed(steps):
        kind, value = step
        if kind == "Keep":
            out = f"W.Keep{{{value}n, {out}}}"
        elif kind == "Switch":
            out = f"W.Switch{{{opening(value)}, {out}}}"
        elif kind == "Retain":
            part = ("Borrowing",) if value == CELLS else value
            out = f"W.Retain{{{opening(part)}, {out}}}"
        elif kind == "Rebind":
            part, i, at = value
            out = f"W.Rebind{{{opening(part)}, {natural(i)}, {natural(at)}, {out}}}"
        elif kind == "Within":
            out = f"W.Within{{{term(value)}, {out}}}"
        elif kind == "Turns":
            out = f"W.Turns{{{term(value)}}}"
        elif kind == "Between":
            out = f"W.Between{{{term(value[0])}, {term(value[1])}, {out}}}"
        else:
            out = f"W.{value['name']}{{{', '.join([*value['operands'], out])}}}"
            if value.get("slices"):
                out = f"W.LendSlices{{{vector(value['slices'])}, {out}}}"
    return out


def rebuild(blocks, offset):
    """Split a copy, clear, fill and scan at the two length stores and the cursor store."""
    for before, node in enumerate(blocks):
        if node[0] != "Block":
            continue
        body = nodes(node[1])
        if not any(x[0] == "Step" and x[1][0] == "OpenList" for x in body):
            continue
        try:
            copy = body.index(["Step", ["Copy"]])
            length = body.index(["Step", ["Store32", 4]], copy)
            clear = next(i + 1 for i in range(length, len(body)) if body[i][0] == "Block")
            fill = body.index(["Step", ["Store32", 0]], clear) + 1
            publish = body.index(["Step", ["Store32", 4]], fill)
            scan = next(i + 1 for i in range(publish, len(body)) if body[i][0] == "Block")
        except (ValueError, StopIteration):
            continue
        return [["Switch", ("Rebuilding", offset)], ["Keep", before],
                ["Within", [["Keep", clear], ["Keep", fill - clear], ["Keep", scan - fill], ["Keep", len(body) - scan]]],
                ["Keep", len(blocks) - before - 1]]


def plan(captured, bodies, located, indices, main, space, frames, moved=None):
    """The plan of a procedure with its nesting depth, reserved bytes, rows and stack.

    The code names a module variable by its address. The machine's record
    holds it at another offset, which `moved` gives.
    """
    own, peaks = frames
    hidden = moved is not None
    if not captured.records[captured.written].get("variables"):
        moved = None  # They are only read. Another record is written.
    functions = captured.evidence["functions"]
    checked = {n["id"]: n for n in captured.evidence["nodes"]}
    texts = {t["id"]: t["text"] for t in captured.evidence["tokens"]}
    offsets = {f["ordinal"]: moved[1024 + f["offset"]] if moved else f["offset"] for f in captured.written_fields}
    back = {offsets[f["ordinal"]]: f["offset"] for f in captured.written_fields}
    names = {i: located[i][1]["name"] for i in bodies}

    def compiled_calls(emission, called):
        """The calls that the compiled body makes, also those from a callee that the compiler inlined."""
        for item in emission["calls"]:
            callee = functions[item["function"]]
            if indices.get(callee["root"]) in called:
                yield item
            elif item["kind"] == "whole":
                yield from compiled_calls(callee["emission"], called)

    def effect(fn, compiled):
        """The plan of one function, over the fields that it uses itself."""
        emission = fn["emission"]
        code = offsets[emission["code"]] if "code" in emission else None
        retained = vector_probe(captured.evidence)
        tables = {offsets[f["ordinal"]]: "code" if offsets[f["ordinal"]] == code else
                  "retained" if retained and f["table"]["mode"] == "slice" else
                  "slice" if f["table"]["mode"] == "mutable" else "rows"
                  for f in captured.written_fields if f.get("table")}
        callees, depth, stack = {}, 0, 0
        for item in compiled_calls(emission, dict(bodies[compiled].calls)):
            callee = functions[item["function"]]
            index = indices[callee["root"]]
            if "known" in callee:
                callees[index], used = borrow(item, callee, index)
                stack = max(stack, used)
                continue
            callees[index], below, used = lend(item, callee, index)
            depth, stack = max(depth, below), max(stack, used)
        for index, _ in bodies[compiled].calls:
            if index not in callees:
                name = names[index]
                callees[index] = inlined(index) or (
                    "query" if "known" in located[index][1] else "resolve" if name.startswith("$resolve") else "none")
        fits = emission.get("fits", [])
        if len(fits) == 1 and fits == emission.get("clears") == emission.get("revises"):
            steps = rebuild(nodes(parse(bodies[compiled].code)), offsets[fits[0]])
            if steps:
                return term(steps), reserved(emission), {}, depth, max(peaks[compiled], own[compiled] + stack)
        positions = record_positions(fn)
        keep = holds = False
        while True:
            planner = Planner(tables, callees, positions[record_output(fn)] - hidden, "steps" in emission, (moved or {}).items(),
                              {offsets[f["ordinal"]] for f in captured.written_fields if f.get("table", {}).get("mode") == "inline"},
                              bool(functions[0].get("loops")))
            if "same" in fn:
                planner.trace.locals[fn["same"][0]] = ("at", offsets[fn["same"][1]], False)
            for i in joined_records(fn):
                planner.trace.locals[positions[i]] = ("record", offset_base(fn, i))
            for i, position in positions_of_values(fn):
                planner.trace.locals[position] = ("given",)
            planner.trace.kept, planner.trace.holds = keep, holds
            items = planner.items(nodes(parse(bodies[compiled].code)))
            # A row that the function builds once and copies twice has a part of its own,
            # and so has a row of another record that the code reads again after a call.
            again = keep or planner.trace.reused, holds or planner.trace.outlived
            if again == (keep, holds):
                break
            keep, holds = again
        planner.place_frame(items, None)
        opened = dict(planner.opened)
        steps, _ = planner.steps(items, None, code)
        named = any(LIVE.search(text) for text in captured.definitions)
        first = steps, dict(planner.opened)
        if planner.lost and (named or not fn.get("loops")):
            # The code keeps the address of a named row for a later part.
            planner.retains, planner.opened, planner.homes, planner.bound = True, dict(opened), {}, set()
            steps, _ = planner.steps(items, None, code)
            if planner.gone:
                # The address of the row has to be known before the part of a push opens.
                planner.early, planner.opened, planner.homes, planner.bound = True, dict(opened), {}, set()
                for item in items:
                    if item["inside"] is not None:
                        break
                    # The prologue alone doesn't need the new row.
                    item["parts"] = [READING if p[0] == "Growing" and not item["published"] else p for p in item["parts"]]
                steps, _ = planner.steps(items, None, code)
            if not named and planner.opened != first[1]:
                # A table can't take more new rows than its proof reserves.
                steps, planner.opened = first
        steps = term(steps)
        room = reserved(emission)
        # A callee runs above the frame of its caller.
        return steps, room, planner.opened, depth, max(peaks[compiled], own[compiled] + stack)

    def inlined(index):
        """A writer that is called from the inlined body of another callee."""
        fn = next((f for f in functions if indices.get(f["root"]) == index), None)
        if fn is None or fn["results"] or fn.get("emission") or fn.get("writer", {}).get("name") != "u8[>..]&":
            return None
        if "known" in fn:
            return borrow({"kind": "bytes"}, fn, index)[0]
        # A writer of signed constants needs a larger frame than the one for sizes.
        kind = "constant" if len(fn["params"]) == 2 and peaks[index] >= 56 else "bytes"
        spare, lengths = space(fn["index"])
        return None if lengths else lend({"kind": kind, "function": fn["index"]}, fn, index)[0]

    def reserved(emission):
        """Bytes appended by the source, over every call that it makes."""
        total = 0
        for item in emission["calls"]:
            callee = functions[item["function"]]
            if "known" in callee:
                total += located[indices[callee["root"]]][1]["known"]["room"]
            elif item["kind"] == "whole":
                total += reserved(callee["emission"])
            elif item["kind"] != "local":
                total += capacity(item, callee)
        return total

    def capacity(item, callee):
        if "known" in callee:
            return located[indices[callee["root"]]][1]["known"]["room"]
        part = callee.get("emission") or {}
        writer = functions[part["writer"]] if "writer" in part else callee
        if "branches" in part:
            return part["capacity"]
        spare, lengths = space(writer["index"])
        return spare + sum(longest(writer, i) for i in lengths)

    def longest(callee, position, seen=()):
        """The most bytes of a text that any call hands to this parameter."""
        if callee is functions[0] or type(position) is not int or callee["index"] in seen:
            raise Unplanned("a call appends a slice of unknown length")
        found = [0]
        for call in checked.values():
            if call["kind"] != 20 or call["symbol"] != checked[callee["root"]]["symbol"]:
                continue
            given = checked[call["first"]]
            for _ in range(position):
                given = checked[given["next"]]
            if given["kind"] == 14:
                found.append(len(output_bytes(texts[given["token"]])))
                continue
            # A text that the caller got itself.
            names = {(f["index"], i): f for f in functions for i, p in enumerate(parameters(f)) if p["symbol"] == given["symbol"]}
            if given["kind"] != 17 or len(names) != 1:
                raise Unplanned("a call appends a slice of unknown length")
            (_, i), caller = *names, *names.values()
            found.append(longest(caller, i, (*seen, callee["index"])))
        return max(found)

    def parameters(function):
        found, at = [], checked[function["root"]]["first"]
        while at >= 0:
            found.append(checked[at])
            at = checked[at]["next"]
        return found

    def borrow(item, callee, index):
        """A call of a function with its own proof, which needs the free bytes and rows that its proof assumes."""
        known = located[index][1]["known"]
        if "writer" in callee:
            return {"name": "LendAnswer", "operands": [natural(known["room"])], "rows": {}, "results": 0}, known["stack"]
        if item["kind"] != "whole":
            raise Unplanned("a called function with its own proof changes only one kind of field")
        if item["fields"] != known["keys"]:
            raise Unplanned("a call lends other fields than the called function uses")
        operands = [*map(vector, (known["offsets"], known["keys"], known["rows"])), natural(known["room"]), "W.Arrived{}"]
        return {"name": "LendWhole", "operands": operands, "rows": {at: n for at, n in zip(known["offsets"], known["rows"]) if n}, "results": len(callee["results"])}, known["stack"]

    def lend(item, callee, index):
        kind, results = item["kind"], len(callee["results"])
        want = [offsets[k] for k in item.get("fields", ())]
        part = callee.get("emission") or {}
        rows, depth, stack = {}, 0, peaks[index]
        if kind in ("record", "events", "saved"):
            events = offsets[part["events"]]
            rows[events] = 1
            operands = [vector(want)]
            if kind == "saved":
                locals_ = offsets[part["locals"]]
                rows[locals_] = 1
            operands.append(natural(capacity(item, callee)))
            name = "LendSaved" if kind == "saved" else "LendEvents"
        elif kind == "local":
            field = next(f for f in captured.written_fields if f["offset"] in want and f.get("table"))["offset"]
            rows[field], name, operands = 1, "LendLocal", [natural(field)]
        elif kind in ("bytes", "constant"):
            name = "LendBytes" if kind == "bytes" else "LendConstant"
            operands = [natural(capacity(item, callee))]
        elif kind == "choice":
            name, operands = "LendChoice", []
        else:
            steps, room, rows, depth, stack = effect(callee, index)
            depth += 1
            name = "LendWhole"
            operands = [vector(want), vector(item["fields"]), vector(rows.get(k, 0) for k in want), natural(room), steps]
            slices = [len(callee["params"]) - 1 - i for i in part.get("appends", ())]
            return {"name": name, "operands": operands, "rows": rows, "results": results, "slices": slices}, depth, stack
        return {"name": name, "operands": operands, "rows": rows, "results": results}, depth, stack

    steps, room, rows, depth, stack = effect(functions[0], main)
    return {"plan": steps, "depth": depth, "room": room, "stack": stack,
            "rows": [[back.get(k, k), n] for k, n in sorted(rows.items()) if n]}
