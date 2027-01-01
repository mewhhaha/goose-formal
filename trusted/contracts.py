"""Translate explicit parameter conditions into closed Goose AST terms.

Use the same small expression language in the proof and in the receipt.
The kernel audit checks the exact definitions against these terms.
"""

from dataclasses import dataclass
import json
import re

from .capture import packed_bytes, projected_records, record_positions, slice_tables


BINARY = {"&&": "And", "||": "Or", "==": "Eq", "!=": "Ne",
          "<": "Lt", "<=": "Le", ">": "Gt", ">=": "Ge"}
SCALAR_DOMAINS = {1: "bit", 3: "i16", 4: "i32", 5: "i64", 6: "word", 7: "word", 8: "word", 9: "word"}
# A projected row can carry a signed byte unchanged between two
# tables. This does not give the contract language signed-byte arithmetic.
COLUMN_DOMAINS = {**SCALAR_DOMAINS, 2: "i8"}
MODULES = {"G": "Goose", "S": "Semantics", "K": "Contracts"}


def require(ok, message):
    if not ok:
        raise ValueError(f"contract: {message}")


def link_column(args, table, column):
    require(type(column) is str, "expected a link column name")
    target = (table, column) if type(table) is str else (*table[1:], column)
    require(target in args and args[target][0] in ("i32", "i64"),
            f"expected an observed signed column {column!r}")
    kind, ordinal = args[target]
    return ordinal, ("True" if kind == "i32" else "False",)


def row_test(test, args, table):
    """Build a predicate on a single projected row and its index."""
    if test is True:
        return ("S.Always",)
    require(isinstance(test, list) and test and type(test[0]) is str, "expected a row test")
    op, *parts = test
    if op in ("&&", "||") and len(parts) == 2:
        return "S.Both" if op == "&&" else "S.Either", *(row_test(p, args, table) for p in parts)
    if op == "positive" and parts == ["$index"]:
        return ("S.AboveZero",)
    if op == "!=" and len(parts) == 2 and parts[1] == "$index":
        return "S.Different", *link_column(args, table, parts[0])
    if op == "nonnegative" and len(parts) == 1:
        return "S.Nonnegative", *link_column(args, table, parts[0])
    if op in ("==", "!=", "bit-set", "bit-clear") and len(parts) == 2:
        ordinal, narrow = link_column(args, table, parts[0])
        value = parts[1]
        if op in ("bit-set", "bit-clear"):
            require(narrow == ("False",) and type(value) is int and 0 <= value < 64,
                    f"{op} expects an i64 column and bit position 0 through 63")
            return "S.BitSet" if op == "bit-set" else "S.BitClear", ordinal, value
        require(type(value) is int and 0 <= value <= 8191, "expected a row tag from 0 through 8191")
        return "S.TagIs" if op == "==" else "S.NotEqual", ordinal, narrow, value
    raise ValueError(f"contract: invalid row test {test!r}")


def ranked_layout(expr, args):
    """Check the two tables and resolve every ordinal against the captured projection."""
    clone = expr[0] == "ranked-clone"
    if clone:
        require(len(expr) == 11, "ranked-clone expects a depth, image rules, tuple and owner modes")
        depth, items, modes = expr[4], expr[9], expr[10]
        require(type(depth) is str and depth in args and args[depth][0] == "i64" and depth != expr[3],
                "expected a distinct signed depth parameter")
        expr = expr[:4] + expr[5:9]
    if expr[0] == "ranked-frame":
        require(len(expr) == 13 and isinstance(expr[12], list) and len(expr[12]) == 9 and expr[12][0] == "frame",
                "ranked-frame expects the parts of ranked-tail and a frame rule")
        _, size, tag, width, bit, answer, sort, owner, mark = expr[12]
        *head, memo, tails = ranked_layout(["ranked-tail", *expr[1:12]], args)[1]
        columns = [link_column(args, expr[1], name) for name in (size, tag, width)]
        require(all(narrow == ("False",) for _, narrow in columns), "expected i64 size, tag and frame columns")
        require(all(type(k) is int and 0 <= k < 32 for k in (bit, answer)) and len({bit, answer, memo[3]}) == 3,
                "expected two flag bits apart from the width bit")
        kind, narrow = link_column(args, expr[2], sort)
        require(narrow == ("True",) and type(owner) is int and 0 <= owner <= 8191,
                "expected an i32 declaration kind and its tag")
        require(isinstance(mark, list) and len(mark) == 3 and mark[0] == "bit-set" and mark[1] == expr[6][1],
                "expected a bit test on the flags of the declaration")
        spot = row_test(mark, args, expr[2])[2]
        return "bit", ("G.RankedFrame", *head[1:], memo, tails,
                       ("S.FrameColumns", *(ordinal for ordinal, _ in columns), bit, answer, kind, owner, spot))
    ending = expr[0] == "ranked-tail"
    if ending:
        require(len(expr) == 12, "ranked-tail expects storage rules, a width cache and tail modes")
        cache, ends = expr[10:]
        *head, product, column, fixed = ranked_layout(["ranked-storage", *expr[1:10]], args)[1]
        memo = ranked_layout(["ranked-region", *expr[1:9], cache], args)[1][-1]
        require(isinstance(ends, list) and len(ends) == 4 and ends[0] == "tail"
                and all(type(m) is int and 0 <= m <= 8191 for m in ends[2:])
                and len({*ends[2:], *expr[7][3:5], fixed}) == 5,
                "expected a tail column and two distinct growing array modes")
        ordinal, narrow = link_column(args, expr[1], ends[1])
        require(narrow == ("False",), "expected an i64 tail column")
        return "bit", ("G.RankedTail", *head[1:], product, column, fixed, memo,
                       ("S.TailColumns", ordinal, *ends[2:]))
    region = expr[0] == "ranked-region"
    storage = expr[0] == "ranked-storage"
    image = clone or region or storage or expr[0] in ("ranked-image", "ranked-prefix")
    require(len(expr) == 7 + image + 2 * (region or storage),
            f"{expr[0]} expects types, nodes, key, containers, links and padding" +
            (", followed by an array rule" if image else "") +
            (", tuple and width cache" if region else "") +
            (", tuple and fixed mode" if storage else ""))
    _, types, nodes, key, tags, links, pad = expr[:7]
    ty, ts = condition(types, args)
    ny, ns = condition(nodes, args)
    require(ty == ny == "table" and ts[0] == ns[0] == "G.Member" and ts[1] == ns[1] and ts != ns,
            f"{expr[0]} expects two distinct projected tables of the same record")
    require(type(key) is str and key in args and args[key][0] == "i64",
            f"{expr[0]} expects a signed i64 key parameter")
    require(isinstance(tags, list) and len(tags) == 5 and tags[0] == "containers"
            and all(type(k) is int and 0 <= k <= 8191 for k in tags[2:4]),
            "expected containers with a kind column, two kind tags and a declaration column")
    require(isinstance(links, list) and len(links) == 4 and links[0] == "links",
            "expected links with first, next and child columns")
    require(isinstance(pad, list) and len(pad) == 3 and pad[0] == "bit-set",
            "expected a padding bit test")
    _, flags, bit = row_test(pad, args, nodes)

    def column(table, name, narrow):
        ordinal, width = link_column(args, table, name)
        require(width == ("True" if narrow else "False",),
                f"expected {'i32' if narrow else 'i64'} column {name!r}")
        return ordinal

    shape = ("S.Columns", column(types, tags[1], False), *tags[2:4], column(types, tags[4], False),
             *(column(nodes, field, True) for field in links[1:]), flags, bit)
    if image:
        rule = expr[7]
        require(isinstance(rule, list) and len(rule) == 7 and rule[0] == "arrays"
                and all(type(rule[i]) is int and 0 <= rule[i] <= 8191 for i in (1, 3, 4))
                and rule[1] not in tags[2:4] and rule[3] != rule[4],
                "expected arrays with a separate kind tag, mode column, two mode tags, count and element")
        arrays = ("S.Elements", shape[1], rule[1], column(types, rule[2], False), *rule[3:5],
                  column(types, rule[5], False), column(types, rule[6], False))
        if region:
            product, cache = expr[8:]
            require(isinstance(product, list) and len(product) == 3 and product[0] == "tuple"
                    and type(product[1]) is int and 0 <= product[1] <= 8191
                    and len({*tags[2:4], rule[1], product[1]}) == 4,
                    "expected tuple with a separate kind tag and a first column")
            require(isinstance(cache, list) and len(cache) == 5 and cache[0] == "width-cache"
                    and type(cache[2]) is str and type(cache[3]) is int and 0 <= cache[3] < 32,
                    "expected width-cache with a tag, u32 flags, bit position and width")
            flag = (*types[1:], cache[2])
            require(flag in args and args[flag][0] == "word"
                    and args.get((*flag, None)) == 8 and cache[1] != cache[4],
                    "expected a u32 flags column and distinct tag and width columns")
            memo = ("S.WidthColumns", column(types, cache[1], True), args[flag][1],
                    cache[3], column(types, cache[4], True))
            return "bit", ("G.RankedRegion", *ts[1:], ns[2], args[key][1], shape, arrays,
                           product[1], column(types, product[2], False), memo)
        if storage:
            product, fixed = expr[8:]
            require(isinstance(product, list) and len(product) == 3 and product[0] == "tuple"
                    and type(product[1]) is int and 0 <= product[1] <= 8191
                    and len({*tags[2:4], rule[1], product[1]}) == 4,
                    "expected tuple with a separate kind tag and a first column")
            require(isinstance(fixed, list) and len(fixed) == 2 and fixed[0] == "fixed"
                    and type(fixed[1]) is int and 0 <= fixed[1] <= 8191 and fixed[1] not in rule[3:5],
                    "expected a distinct fixed array mode")
            return "bit", ("G.RankedStorage", *ts[1:], ns[2], args[key][1], shape, arrays,
                           product[1], column(types, product[2], False), fixed[1])
        if clone:
            require(isinstance(items, list) and len(items) == 3 and items[0] == "tuple"
                    and type(items[1]) is int and 0 <= items[1] <= 8191
                    and items[1] not in (*tags[2:4], rule[1]), "expected a distinct tuple kind and first column")
            require(isinstance(modes, list) and len(modes) == 3 and modes[0] == "owners"
                    and all(type(m) is int and 0 <= m <= 8191 for m in modes[1:])
                    and len(set(modes[1:] + rule[3:5])) == 4, "expected two distinct owner modes")
            return "bit", ("G.RankedClone", *ts[1:], ns[2], args[key][1], args[depth][1], shape, arrays,
                           items[1], column(types, items[2], False), *modes[1:])
        label = "G.RankedPrefix" if expr[0] == "ranked-prefix" else "G.RankedImage"
        return "bit", (label, *ts[1:], ns[2], args[key][1], shape, arrays)
    return "bit", ("G.RankedLayout", *ts[1:], ns[2], args[key][1], shape)


def counted_prefix(expr, args):
    """Check exactly count links, including the initial and final row."""
    require(len(expr) == 6, "counted-prefix expects table, index, first, next and count")
    _, field, index, first, link, count = expr
    domain, table = condition(field, args)
    require(domain == "table" and table[0] == "G.Member", "counted-prefix expects an observed table")
    kind, key = condition(index, args)
    require(kind == "i64" and key[0] == "G.Name", "counted-prefix expects an i64 index parameter")
    start, a = link_column(args, field, first)
    successor, b = link_column(args, field, link)
    require(a == b == ("True",), "counted-prefix expects signed i32 links")
    kind, bound = condition(count, args)
    require(kind == "i64", "counted-prefix expects a signed i64 count")

    # Both private bindings are local to the predicate. The count is
    # evaluated once, before binding the mathematical counter and cursor.
    limit = 1 + max(args[name][1] for name in args if isinstance(name, str))
    state = limit + 1
    i, j = ("G.First", ("G.Name", state)), ("G.Second", ("G.Name", state))
    zero, one = ("G.Integer", 0), ("G.Integer", 1)
    yes, no = ("G.Boolean", ("True",)), ("G.Boolean", ("False",))

    def inside(x, op="S.Lt"):
        return ("G.If", ("G.Binary", ("S.SignedGe",), x, zero),
                ("G.Binary", (op,), x, ("G.Length", table)), no)

    def read(x, column):
        return ("G.Widen32", ("G.Column", table, ("G.Pair", x, ("G.Integer", column))))

    stop = ("G.Not", ("G.Binary", ("S.Lt",), i, ("G.Name", limit)))
    step = ("G.Pair", ("G.Endpoint", one, i), read(j, successor))
    walk = ("G.Walk", *table[1:], state, inside(j), stop, yes, step, no)
    begin = ("G.Let", state, ("G.Pair", zero, read(key, start)), walk)
    check = ("G.If", inside(("G.Name", limit), "S.Le"), ("G.If", inside(key), begin, no), no)
    return "bit", ("G.Let", limit, bound, check)


def slice_chain(expr, args):
    """Follow one link through a slice of records until it is negative.

    No record holds the table, so the budget comes from the slice itself.
    It allows one test for each row and a final one. A repeated or missing
    row therefore never gives true.
    """
    _, name, column, start, test = expr
    require(test is True, "a path through a slice expects the test true")
    table = condition(name, args)[1]
    key, narrow = link_column(args, name, column)
    kind, first = condition(start, args)
    require(kind in ("i32", "i64"), "acyclic expects a signed start index")
    if kind == "i32":
        first = ("G.Widen32", first)
    # The cursor is private to the predicate.
    at = 1 + max(args[n][1] for n in args if isinstance(n, str))
    here = ("G.Name", at)
    link = ("G.Column", table, ("G.Pair", here, ("G.Integer", key)))
    if narrow == ("True",):
        link = ("G.Widen32", link)
    visit = ("G.If", ("G.Binary", ("S.Lt",), here, ("G.Length", table)),
             ("G.Let", at, link, ("G.Recur",)), ("G.Boolean", ("False",)))
    walk = ("G.If", ("G.Binary", ("S.SignedGe",), here, ("G.Integer", 0)), visit, ("G.Boolean", ("True",)))
    return "bit", ("G.Let", at, first, ("G.Across", table[1], walk))


def route_list(routes, table, nodes, args, op):
    """Bind the gate and the steps of each route from a table, and name the table where it leads."""
    require(isinstance(routes, list) and routes, f"{op} expects a list of routes")
    found = []
    for route in routes:
        require(isinstance(route, list) and len(route) > 1, "a route needs a row test and at least one step")
        test, *steps = route
        taken, at = [], table
        for step in steps:
            require(isinstance(step, list) and (len(step) == 2 or len(step) == 3 and step[2] == "required"),
                    "a step needs a link column and its target table")
            column, at = link_column(args, at, step[0]), step[1]
            domain, target = condition(at, args)
            require(domain == "table" and target[:2] == nodes[:2], "a step leaves the record of its table")
            taken.append(("S.Step" if len(step) == 2 else "S.Need", target[2], *column))
        path = ("Nil",)
        for step in reversed(taken):
            path = ("Con", step, path)
        found.append((("S.Route", row_test(test, args, table), path), at))
    return found


def tours(table, start, routes, second, args, last=None, depth=None):
    """Bind the rows of two tables that a recursive query can visit, such as types and their fields."""
    op = "ends" if last is None else "visits"
    require(isinstance(second, list) and len(second) == 2, f"{op} expects a second table and its routes")
    other, more = second
    (domain, nodes), (kind, rows) = condition(table, args), condition(other, args)
    require(domain == kind == "table" and nodes[0] == rows[0] == "G.Member" and nodes[1] == rows[1] and nodes[2] != rows[2],
            f"{op} expects two observed tables of the same record")
    require(type(start) is str and start in args and args[start][0] == "i64", f"{op} expects i64 parameters")
    hops = []
    for origin, given in ((table, routes), (other, more)):
        require(isinstance(given, list), f"{op} expects a list of routes")
        # A route that stops only asks for its rows, and the path goes no further.
        stops = [isinstance(route, list) and route[-1:] == ["stop"] for route in given]
        found = route_list([route[:-1] if stop else route for route, stop in zip(given, stops)], origin, nodes, args, op)
        hops += [(origin, route, None if stop else at) for (route, at), stop in zip(found, stops)]
    require(any(origin == table and at == other for origin, _, at in hops), "expected a route into the second table")
    bit = lambda b: ("True" if b else "False",)
    found = ("Nil",)
    for origin, route, at in reversed(hops):
        found = ("Con", ("S.Hop", bit(origin == other), bit(at == other), (*route, bit(at in (table, other)))), found)
    if last is not None:
        return "bit", ("G.VisitsTwo", *nodes[1:], rows[2], found, last, args[start][1], depth)
    return "bit", ("G.Tours", *nodes[1:], rows[2], found, args[start][1])


def visits(expr, args):
    """Bind the rows that a recursive query can visit, and the links it follows."""
    op, bounded = expr[0], expr[0] == "visits"
    if bounded:
        require(len(expr) in (6, 7), "visits expects a table, a start index, a depth, a last depth and routes")
        _, table, start, depth, last, routes, *second = expr
        require(start != depth, "visits expects a depth other than the start index")
        require(type(last) is int and 0 <= last < 254, "expected a last depth from 0 through 253")
    else:
        require(len(expr) in (4, 5), "ends expects a table, a start index and routes")
        _, table, start, routes, *second = expr
        if second:
            return tours(table, start, routes, second[0], args)
    domain, nodes = condition(table, args)
    require(domain == "table" and nodes[0] == "G.Member", f"{op} expects an observed table")
    # A caller without a depth can only enter such a query at zero.
    entry = bounded and type(depth) is int and depth == 0
    for name in (start, depth) if bounded and not entry else (start,):
        require(type(name) is str and name in args and args[name][0] == "i64", f"{op} expects i64 parameters")
    if bounded and second:
        return tours(table, start, routes, second[0], args, last, ("None",) if entry else ("Some", args[depth][1]))
    found = ("Nil",)
    for route, at in reversed(route_list(routes, table, nodes, args, op)):
        found = ("Con", (*route, ("True" if at == table else "False",)), found)
    if bounded:
        return "bit", ("G.Reaches", *nodes[1:], found, last, args[start][1],
                       ("None",) if entry else ("Some", args[depth][1]))
    return "bit", ("G.Ends", *nodes[1:], found, args[start][1])


def leb(value):
    """Seven-bit groups, least significant first."""
    groups = ("Nil",)
    for shift in reversed(range(0, value.bit_length(), 7)):
        groups = ("Con", value >> shift & 127, groups)
    return groups


def fnv1a32(expr, args):
    """Fold a byte parameter with 32-bit XOR and wrapping multiplication."""
    require(len(expr) == 2 and type(expr[1]) is str and args.get(expr[1], (None,))[0] == "bytes",
            "fnv1a32 expects a byte slice parameter")
    # Keep both constants in seven-bit groups, just like captured u32
    # literals. Each round keeps the input view, hash and next index.
    data = 1 + max(args[key][1] for key in args if isinstance(key, str))
    acc, at, item = data + 1, data + 2, data + 3
    source, previous, pos = ("G.Name", data), ("G.Name", acc), ("G.Name", at)
    test = ("G.Binary", ("S.Lt",), pos, ("G.Length", source))
    byte = ("G.WidenUnsigned", 8, 32, ("G.Name", item))
    mixed = ("G.Binary", ("S.BitXor", 32), previous, byte)
    product = ("G.Binary", ("S.Multiply", 32), mixed, ("G.Literal32", leb(16777619)))
    step = ("G.Compute", ("S.Plus",), ("False",), pos, ("G.Integer", 1))
    finished = ("G.Return", ("G.WidenUnsigned", 32, 64, previous))

    def frame(index, body):
        return "G.Let", data, source, ("G.Let", acc, previous, ("G.Let", at, index, body))

    more = ("G.Let", item, ("G.Index", source, pos), ("G.Let", acc, product, frame(step, ("G.Recur",))))
    walk = ("G.Across", data, ("G.If", test, more, finished))
    begin = ("G.Let", acc, ("G.Literal32", leb(2166136261)), frame(("G.Integer", 0), walk))
    return "i64", ("G.Let", data, ("G.Name", args[expr[1]][1]), ("G.Block", begin))


def fits_word(expr):
    """Whether an unsigned expression has at most 64 bits by its form. A sum with `+` may have more."""
    if type(expr) is list and expr[0] == "u64.shr":
        return fits_word(expr[1])  # It shifts out low bits and cuts nothing at the top.
    return type(expr) is str or type(expr) is list and expr[0] in (
        "cell", "byte", "unsigned", "u64.add", "u64.cast", "u64.mul", "u64.shl")


def probe(expr, args):
    """Follow the slots of a table round, as a hash probe does."""
    require(len(expr) == 8, "probe expects slots, rows, column, key, start and two conditions")
    _, slots, rows, column, key, start, free, found = expr
    tables = [condition(e, args) for e in (slots, rows)]
    require(all(kind == "table" and table[0] == "G.Member" for kind, table in tables)
            and args.get((*slots[1:], "value")) == ("i32", 0), "probe expects an observed i32 slot table and rows")
    (_, slots), (_, target) = tables
    ordinal, narrow = link_column(args, rows, column)
    (key_kind, key), (start_kind, start) = condition(key, args), condition(start, args)
    require(narrow == ("False",) and key_kind == start_kind == "i64", "probe expects an i64 column, key and start")

    # $slot is the current slot, $entry the row number that it holds.
    at = 1 + max(args[name][1] for name in args if isinstance(name, str))
    one, position = ("G.Integer", 1), ("G.Name", at)
    held = ("G.Column", slots, ("G.Pair", position, ("G.Integer", 0)))
    inside = {**args, "$slot": ("i64", at)}
    free_kind, free = condition(free, inside)
    found_kind, found = condition(found, {**inside, "$entry": ("i64", at + 1)})
    require(free_kind == found_kind == "bit", "probe expects two Boolean conditions")

    def entry(body):
        return "G.Let", at + 1, ("G.Widen32", held), body

    match = ("G.Binary", ("S.Eq",), ("G.Column", target, ("G.Pair", ("G.Name", at + 1), ("G.Integer", ordinal))), key)
    last = ("G.Compute", ("S.Minus",), ("False",), ("G.Length", slots), one)
    step = ("G.Binary", ("S.BitAnd", 64), ("G.Compute", ("S.Plus",), ("False",), position, one), last)
    test = ("G.Binary", ("S.SignedGe32",), held, ("G.Integer", 0))
    return "bit", ("G.Let", at, start, ("G.Walk", *slots[1:], at, test, entry(match), entry(found), step, free))


def known_call(expr, args):
    """A call of a function with its own proof, as it stands in the body.

    The term reads the same list of answers. Also return the bindings of
    its arguments, the function and the first free slot.
    """
    require(isinstance(expr, list) and expr and type(expr[0]) is str and ("", "answers", expr[0]) in args,
            "expected a called function with its own proof")
    name, *given = expr
    fn, flags = args["", "answers", name]
    known = fn["known"]
    require(len(given) == len(fn["params"]), f"{name} expects {len(fn['params'])} arguments")
    fresh = 1 + max(args[key][1] for key in args if isinstance(key, str))
    values, places, keys, receiver = [], [], dict(known["keys"]), None
    for value, ty in zip(given, fn["params"], strict=True):
        if ty in keys:
            # The name of a borrowed record stands for its slot.
            require(type(value) is str and args.get(("", "record", value)) == ty, f"{name} expects the name of a record")
            places.append(("G.Borrowed", args[value][1], listing(keys[ty])))
            if ty == known.get("written"):
                receiver = args[value][1]
            continue
        require(ty != 2, f"{name} takes an i8, which a condition can't ask about")
        kind, term = condition(value, args)
        if "writer" in fn and not places:
            # Byte writers use the complete buffer as the first part of
            # their answer key. Ordinary byte arguments use a view.
            require(ty == fn["writer"]["id"] and known["shape"] == "S.Octets{}"
                    and kind == "bytes" and term[0] == "G.Member",
                    f"{name} expects a byte buffer field")
            receiver = term[1:]
            values.append((fresh, term))
            places.append(("G.Filled", fresh))
            fresh += 1
            continue
        if "writer" in fn and ty == 6:
            require(type(value) is not int or 0 <= value < 256, f"{name} expects a byte")
            if type(value) is not int:
                term = ("G.CheckedNarrow", 8, term)
        wanted = {1: "bit", 4: "i32", 5: "i64", 12: "bytes"}.get(ty, "word")
        require(kind == wanted or wanted == "i64" and type(value) is int and 0 <= value < 1 << 63,
                f"{name} expects an argument of kind {wanted}")
        values.append((fresh, term))
        places.append(("G.Whole", fresh))
        fresh += 1
    frame = ("G.Complete",)
    for place in reversed([*places, *(("G.Whole", flags[symbol]) for symbol in known["flags"])]):
        frame = (*place, frame)
    return values, ("G.Known", frame, shape_term(known["shape"]), known["answers"]), fn, receiver, fresh


def bound(values, term):
    for slot, value in reversed(values):
        term = ("G.Let", slot, value, term)
    return term


def known_answer(expr, args):
    """The number that a called function with its own proof returns."""
    require(len(expr) == 2, "answer expects one call")
    values, call, fn, _, fresh = known_call(expr[1], args)
    require(fn["results"], "answer expects a function with a result")
    if "written" in fn["known"]:
        call = ("G.Let", fresh, ("G.Share", call), ("G.First", ("G.Name", fresh)))
    return SCALAR_DOMAINS[fn["results"][0]], bound(values, call)


def after_call(expr, args):
    """A condition on the state after a call. The record then has the changed fields, and a name can stand for the result."""
    require(len(expr) in (3, 4), "after expects a call, a name for its result and a condition")
    _, call, *name, test = expr
    values, call, fn, receiver, fresh = known_call(call, args)
    require(receiver is not None, "after expects a function that changes a record")
    if "writer" in fn:
        require(not name and not fn["results"], "a buffer writer takes no result name")
        kind, term = condition(test, args)
        require(kind == "bit", "after expects a Boolean condition")
        record, ordinal = receiver
        update = ("G.Update", record, ordinal, ("G.Settle", call))
        return "bit", bound([*values, (record, update)], term)
    known, inner, parts, steps = fn["known"], dict(args), fresh, [(fresh, ("G.Share", call))]
    if fn["results"]:
        parts = fresh + 1
        steps.append((parts, ("G.Share", ("G.Second", ("G.Name", fresh)))))
    steps += [(receiver, ("G.Update", receiver, k, ("G.Member", parts, k))) for k in known["changes"]]
    if name:
        require(fn["results"] and type(name[0]) is str and name[0].isidentifier() and name[0] not in ("true", "false")
                and name[0] not in args, "after expects a new name for a result")
        steps.append((parts + 1, ("G.First", ("G.Name", fresh))))
        inner[name[0]] = SCALAR_DOMAINS[fn["results"][0]], parts + 1
    kind, term = condition(test, inner)
    require(kind == "bit", "after expects a Boolean condition")
    return "bit", bound([*values, *steps], term)


def listing(numbers):
    found = ("Nil",)
    for n in reversed(numbers):
        found = ("Con", n, found)
    return found


def shape_term(text):
    """The captured form of an answer as a term."""
    tokens = iter(re.findall(r"S\.[A-Za-z]+|\d+n|[{}]", text))

    def value(token):
        if token.endswith("n") and token[:-1].isdigit():
            return int(token[:-1])
        items = [token]
        require(next(tokens) == "{", "invalid form of an answer")
        while (following := next(tokens)) != "}":
            items.append(value(following))
        return tuple(items)

    return value(next(tokens))


def after_row_push(expr, args):
    """Check a condition after appending one complete row in declaration order."""
    require(len(expr) == 4 and type(expr[2]) is list, "after-row-push expects a table, named cells and a condition")
    _, table, cells, check = expr
    kind, member = condition(table, args)
    require(kind == "table" and member[0] == "G.Member" and type(table) is list and table[0] == "field",
            "after-row-push expects a table field")
    columns = args.get(("", "append", *table[1:]))
    require(columns and len(columns) == len(cells), "expected a complete row of an appendable table")
    row = ("G.EmptyRow",)
    for (name, ty), cell in zip(reversed(columns), reversed(cells), strict=True):
        require(type(cell) is list and len(cell) == 2 and cell[0] == name,
                "after-row-push expects named cells in declaration order")
        domain, value = condition(cell[1], args)
        if ty == 4:
            require(domain == "i64" or type(cell[1]) is int and 0 <= cell[1] < 1 << 31,
                    "expected an i64 value for an i32 column")
            value = ("G.Cast32", value)
        else:
            require(ty == 6 and domain == "word" and (type(cell[1]) is not int or 0 <= cell[1] < 256),
                    "expected an unsigned byte for a u8 column")
            value = ("G.CheckedNarrow", 8, value)
        row = ("G.RowCell", value, row)
    domain, result = condition(check, args)
    require(domain == "bit", "after-row-push expects a Boolean condition")
    update = ("G.Update", *member[1:], ("G.PushRow", member, row))
    return "bit", ("G.Let", member[1], ("G.Share", update), result)


def condition(expr, args):
    if type(expr) is bool:
        return "bit", ("G.Boolean", ("True" if expr else "False",))
    if type(expr) is int:
        if -(1 << 63) <= expr < 0 and (-expr) & (-expr - 1) == 0:
            return "i64", ("G.Boundary", ("True",), (-expr).bit_length() - 1)
        if 8191 < expr < (1 << 63) and expr & (expr + 1) == 0:
            return "word", ("G.Boundary", ("False",), expr.bit_length())
        if 8191 < expr < (1 << 63) and expr & (expr - 1) == 0:
            return "word", ("G.Power", expr.bit_length() - 1)
        if 8191 < expr < (1 << 63):
            return "word", ("G.Magnitude", leb(expr))
        require(0 <= expr <= 8191, "expected a nonnegative i64 or -2^k for k <= 63")
        return "word", ("G.Integer", expr)
    if type(expr) is str:
        require(expr in args, f"unknown parameter {expr!r}")
        if (expr, "") in args:
            # A borrowed array is a record with one unnamed field.
            return condition(["field", expr, ""], args)
        domain, slot = args[expr]
        return domain, ("G.Name", slot)
    require(isinstance(expr, list) and expr and isinstance(expr[0], str), "expected an expression")
    op = expr[0]
    if (literal := ["i32"]) in [e[:1] for e in expr[1:] if isinstance(e, list)]:
        # The bit pattern equals an i32 only at that width, and the ordered
        # comparisons read it only on the right.
        require(op in ("==", "!=", "signed<", "signed<=", "signed>", "signed>=") and len(expr) == 3
                and (not isinstance(expr[1], list) or expr[1][:1] != literal)
                and condition(expr[1], args)[0] == "i32",
                "an i32 literal must be the right operand of a comparison with an i32")
    if op == "fnv1a32":
        return fnv1a32(expr, args)
    if op == "answer":
        return known_answer(expr, args)
    if op == "after":
        return after_call(expr, args)
    if op == "counted-prefix":
        return counted_prefix(expr, args)
    if op == "probe":
        return probe(expr, args)
    if op in ("ranked-layout", "ranked-image", "ranked-region", "ranked-clone", "ranked-storage", "ranked-prefix",
              "ranked-tail", "ranked-frame"):
        return ranked_layout(expr, args)
    if op == "mask":
        require(len(expr) == 4 and type(expr[1]) is int and expr[1] in (8, 16, 32, 64),
                "mask expects a bit width of 8, 16, 32 or 64 and two words")
        operands = [condition(e, args) for e in expr[2:]]
        require(all(k in ("i32", "i64", "word") for k, _ in operands), "mask expects words")
        return "word", ("G.Binary", ("S.BitAnd", expr[1]), *(term for _, term in operands))
    if op == "u64.mul":
        # The low 64 bits, as a hash multiplies. The factor may use all 64.
        require(len(expr) == 3 and type(expr[2]) is int and 0 < expr[2] < 1 << 64,
                "u64.mul expects an unsigned word and a constant factor below 2^64")
        kind, term = condition(expr[1], args)
        require(kind == "word" and type(expr[1]) is not int, "u64.mul expects an unsigned word")
        return "word", ("G.Binary", ("S.Multiply", 64), term, ("G.Magnitude", leb(expr[2])))
    if op == "i32":
        # A negative i32 is compared through its bit pattern, as in a body.
        require(len(expr) == 2 and type(expr[1]) is int and -(1 << 31) <= expr[1] < 0,
                "i32 expects a negative literal that fits an i32")
        return "i32", ("G.Literal32", leb((1 << 32) + expr[1]))
    if op == "field":
        require(len(expr) == 3 and all(isinstance(s, str) for s in expr[1:]),
                "field expects a parameter and field name")
        key = tuple(expr[1:])
        require(len(args.get(key, ())) == 3, f"unknown or unobserved field {expr[1]}.{expr[2]}")
        kind, slot, ordinal = args[key]
        return kind, ("G.Member", slot, ordinal)
    if op == "bitmap":
        require(len(expr) == 4, "bitmap expects data, summary and after")
        (dk, data), (sk, summary), (ak, after) = [condition(e, args) for e in expr[1:]]
        require(dk == sk == "table" and data[0] == summary[0] == "G.Member"
                and data[1] == summary[1] and data[2] != summary[2]
                and all(args.get((*e[1:], "value")) == ("word", 0)
                        and args.get((*e[1:], None)) == 9 for e in expr[1:3])
                and ak == "i64" and after[0] == "G.Name",
                "bitmap expects distinct observed word arrays of one record and an i64 parameter")
        return "bit", ("G.Bitmap", *data[1:], summary[2], after[1])
    if op == "linear-table":
        require(len(expr) == 3, "linear-table expects a slot table and a target table")
        tables = [condition(e, args) for e in expr[1:]]
        require(all(kind == "table" and table[0] == "G.Member" for kind, table in tables),
                "linear-table expects two observed tables")
        require(args.get((*expr[1][1:], "value")) == ("i32", 0),
                "linear-table expects an observed i32 slot column")
        return "bit", ("G.OpenTable", *tables[0][1][1:], *tables[1][1][1:])
    if op == "with-key":
        # Bind only the key of the enclosing predicate. The column
        # is read in the outer environment and the receiver is unchanged.
        require(len(expr) == 4 and type(expr[1]) is str and expr[1] in args
                and args[expr[1]][0] == "i64", "with-key expects an i64 key parameter")
        _, name, cell, predicate = expr
        require(type(cell) is list and len(cell) == 4 and cell[0] == "cell" and cell[2] == name,
                "with-key expects a cell indexed by that key")
        kind, selected = condition(cell, args)
        require(kind == "i64", "with-key expects an observed i64 column")
        kind, test = condition(predicate, args)
        require(kind == "bit", "with-key expects a Boolean condition")
        return "bit", ("G.Let", args[name][1], selected, test)
    if op == "along":
        # Visit the keys of a cross-table chain, with the i64 parameter
        # rebound to each. The table bounds the number of visits, plus one
        # final test. Exhaustion is a fault, so a cycle is never accepted.
        # With a start expression the key is a fresh name, local to the walk.
        require(len(expr) in (6, 7) and type(expr[1]) is str, "along expects an i64 key parameter")
        _, name, table, test, predicate, step, *start = expr
        kind, bound = condition(table, args)
        require(kind == "table" and bound[0] == "G.Member", "along expects an observed table")
        if start:
            require(name.isidentifier() and name not in ("true", "false") and name not in args,
                    "along expects a new name for a key with its own start")
            domain, first = condition(start[0], args)
            require(domain == "i64", "along expects an i64 start")
            slot = 1 + max(args[key][1] for key in args if isinstance(key, str))
            args = {**args, name: ("i64", slot)}
        else:
            require(name in args and args[name][0] == "i64", "along expects an i64 key parameter")
        (test_kind, test), (kind, predicate), (step_kind, step) = (condition(e, args) for e in (test, predicate, step))
        require(test_kind == kind == "bit", "along expects two Boolean conditions")
        require(step_kind == "i64", "along expects an i64 successor")
        walk = ("G.Walk", *bound[1:], args[name][1], test, ("G.Not", predicate),
                ("G.Boolean", ("False",)), step, ("G.Boolean", ("True",)))
        return "bit", ("G.Let", slot, first, walk) if start else walk
    if op == "each":
        # Every index of a half-open range meets a condition.
        require(len(expr) == 6 and type(expr[1]) is str, "each expects a name, table, start, end and condition")
        _, name, table, start, end, predicate = expr
        require(condition(end, args)[0] == "i64" or type(end) is int and 0 <= end <= 8191, "each expects i64 bounds")
        return condition(["while", name, table, start, ["signed<", name, end], ["i64.add", name, 1], predicate], args)
    if op == "while":
        # New names get their starts, and as long as a test holds, a condition
        # holds too and each name gets its step. A step sees the new values of
        # the names before it. The last values can have a condition of their
        # own. The rows of the table bound the rounds, plus one final test, and
        # a longer run is a fault. Each round binds all names again, as a loop
        # in a body does, so that a proof can follow both.
        require(len(expr) in (7, 8), "while expects names, a table, starts, a test, steps and a condition")
        _, names, table, starts, going, steps, predicate, *last = expr
        if type(names) is str:
            names, starts, steps = [names], [starts], [steps]
        require(all(type(x) is list for x in (names, starts, steps)) and 0 < len(names) == len(starts) == len(steps),
                "while expects a start and a step for each name")
        kind, bound = condition(table, args)
        # The bound is a table or text of a record, or a slice parameter.
        require(kind in ("table", "bytes") and bound[0] in ("G.Member", "G.Name"),
                "while expects an observed table or a slice parameter")
        rounds = ("G.LimitedRows" if bound[0] == "G.Member" else "G.Across", *bound[1:])
        require(len(set(names)) == len(names)
                and all(type(x) is str and x.isidentifier() and x not in ("true", "false") and x not in args for x in names),
                "while expects new names for its values")
        live = sorted({args[key][1] for key in args if isinstance(key, str)})
        # The answers of called functions stay readable in every round.
        kept = sorted(args[key][0]["known"]["answers"] for key in args if key[:2] == ("", "answers"))
        slots = [1 + live[-1] + i for i in range(len(names))]
        inner = {**args, **{x: ("i64", slot) for x, slot in zip(names, slots)}}
        firsts, following = [condition(e, args) for e in starts], [condition(e, inner) for e in steps]
        require(all(kind == "i64" or type(e) is int and 0 <= e <= 8191
                    for (kind, _), e in zip(firsts + following, starts + steps)), "while expects i64 starts and steps")
        going, test, end = (condition(e, inner) for e in (going, predicate, *(last or [True])))
        require(going[0] == test[0] == end[0] == "bit", "while expects Boolean conditions")

        def rebind(values, tree):
            for slot, (_, value) in reversed(list(zip(slots, values))):
                tree = ("G.Let", slot, value, tree)
            for old in reversed([*live, *kept]):
                tree = ("G.Let", old, ("G.Name", old), tree)
            return tree

        more = ("G.If", test[1], rebind(following, ("G.Recur",)), ("G.Boolean", ("False",)))
        return "bit", rebind(firsts, (*rounds, (
            "G.If", going[1], more, end[1])))
    if op == "after-row-push":
        return after_row_push(expr, args)
    if op == "after-push":
        require(len(expr) >= 4, "after-push expects a buffer, at least one byte and a condition")
        domain, buf = condition(expr[1], args)
        require(domain == "bytes" and buf[0] == "G.Member", "after-push expects a byte buffer field")
        record, ordinal = buf[1:]
        for byte in expr[2:-1]:
            ty, value = condition(byte, args)
            require(ty == "word" and (type(byte) is not int or 0 <= byte < 256),
                    "after-push expects unsigned bytes")
            buf = ("G.Push", buf, ("G.CheckedNarrow", 8, value))
        result, check = condition(expr[-1], args)
        require(result == "bit", "after-push expects a Boolean condition")
        update = ("G.Update", record, ordinal, ("G.Settle", buf))
        return "bit", ("G.Let", record, update, check)
    if op == "after-i32-store":
        require(len(expr) == 6, "after-i32-store expects table, index, column, value and condition")
        domain, table = condition(expr[1], args)
        require(domain == "table" and table[0] == "G.Member", "expected an observed table")
        column, narrow = link_column(args, expr[1], expr[3])
        index_ty, index = condition(expr[2], args)
        ty, value = condition(expr[4], args)
        result, check = condition(expr[5], args)
        require(narrow == ("True",) and index_ty in ("i32", "i64") and ty == "i64" and result == "bit",
                "expected an i32 field, signed index, i64 value and Boolean condition")
        if index_ty == "i32":
            index = ("G.Widen32", index)
        change = ("G.Pair", index, ("G.Pair", ("G.Integer", column), ("G.Cast32", value)))
        update = ("G.Update", *table[1:], ("G.Revise", table, change))
        return "bit", ("G.Let", table[1], update, check)
    if op == "valid-views":
        require(len(expr) == 5, "valid-views expects a table, start and end columns and a byte view")
        domain, table = condition(expr[1], args)
        kind, data = condition(expr[4], args)
        require(domain == "table" and table[0] == "G.Member" and kind == "bytes"
                and data[0] == "G.Member" and data[1] == table[1],
                "valid-views expects an observed table and byte field of the same record")
        lo, left = link_column(args, expr[1], expr[2])
        hi, right = link_column(args, expr[1], expr[3])
        require(left == right == ("True",), "valid-views expects two signed i32 columns")
        return "bit", ("G.ValidViews", *table[1:], lo, hi, data[2])
    if op == "short-cells":
        require(len(expr) == 3, "short-cells expects a table and a column")
        domain, table = condition(expr[1], args)
        require(domain == "table" and table[0] == "G.Member", "short-cells expects an observed table")
        column, signed = link_column(args, expr[1], expr[2])
        require(signed == ("True",), "short-cells expects a signed i32 column")
        return "bit", ("G.ShortCells", *table[1:], column)
    if op == "single-cells":
        require(len(expr) == 2, "single-cells expects a table")
        domain, table = condition(expr[1], args)
        require(domain == "table" and table[0] == "G.Member", "single-cells expects an observed table")
        observed = [key for key in args if type(key) is tuple and key[:-1] == tuple(expr[1][1:])
                    and key[-1] is not None]
        require(observed == [(*expr[1][1:], "value")], "single-cells expects an array of numbers")
        return "bit", ("G.SingleCells", *table[1:])
    if op in ("visits", "ends"):
        return visits(expr, args)
    if op == "valid-runs":
        require(len(expr) == 5, "valid-runs expects a table, first and count columns and a target table")
        tables = [condition(e, args) for e in (expr[1], expr[4])]
        require(all(domain == "table" and table[0] == "G.Member" for domain, table in tables)
                and tables[0][1][1] == tables[1][1][1],
                "valid-runs expects two observed tables of the same record")
        first, count = [link_column(args, expr[1], key) for key in expr[2:4]]
        require(first[1] == count[1] == ("True",) and first[0] != count[0],
                "valid-runs expects two distinct signed i32 columns")
        return "bit", ("G.ValidRuns", *tables[0][1][1:], first[0], count[0], tables[1][1][2])
    if op == "child-lists":
        require(len(expr) == 5 and isinstance(expr[4], list),
                "child-lists expects a table, first and next columns and a list of other child columns")
        domain, table = condition(expr[1], args)
        require(domain == "table" and table[0] == "G.Member", "child-lists expects an observed table")
        links = [link_column(args, expr[1], key) for key in (*expr[2:4], *expr[4])]
        require(all(narrow == ("True",) for _, narrow in links), "child-lists expects i32 link columns")
        first, following, *more = [ordinal for ordinal, _ in links]
        require(len({first, following, *more}) == len(links), "child-lists expects distinct columns")
        others = ("Nil",)
        for ordinal in reversed(more):
            others = ("Con", ordinal, others)
        return "bit", ("G.ChildLists", *table[1:], first, following, others)
    if op in ("earlier", "rows-within", "acyclic", "follow", "linked-rows", "guarded-rows", "search-via"):
        arity = {"earlier": 3, "rows-within": 4, "linked-rows": 6, "guarded-rows": 7, "search-via": 7}.get(op, 5)
        require(len(expr) == arity, f"wrong operand count for {op}")
        domain, table = condition(expr[1], args)
        if op == "acyclic" and domain == "table" and table[0] == "G.Name":
            return slice_chain(expr, args)
        require(domain == "table" and table[0] == "G.Member", f"{op} expects an observed table")
        column = link_column(args, expr[1], expr[2])
        if op == "earlier":
            return "bit", ("G.Earlier", *table[1:], *column)
        if op == "rows-within":
            target_kind, target = condition(expr[3], args)
            require(target_kind == "table" and target[0] == "G.Member",
                    "rows-within expects an observed target table")
            return "bit", ("G.RowsWithin", *table[1:], *column, *target[1:])
        kind, start = condition(expr[3], args)
        require(kind in ("i32", "i64"), f"{op} expects a signed start index")
        if kind == "i32":
            start = ("G.Widen32", start)
        if op == "search-via":
            target_kind, target = condition(expr[4], args)
            require(target_kind == "table" and target[0] == "G.Member",
                    "search-via expects an observed target table")
            successor = link_column(args, expr[4], expr[5])
            wanted = expr[6]
            require(isinstance(wanted, list) and len(wanted) == 2 and wanted[0] == "param"
                    and type(wanted[1]) is str and wanted[1] in args and args[wanted[1]][0] == "i64",
                    "search-via expects an i64 parameter for the search value")
            return "bit", ("G.SearchVia", *table[1:], *column, *target[1:], *successor, args[wanted[1]][1], start)
        if op in ("linked-rows", "guarded-rows"):
            index = link_column(args, expr[1], expr[4])
            target_kind, target = condition(expr[5], args)
            require(target_kind == "table" and target[0] == "G.Member",
                    f"{op} expects an observed target table")
            if op == "guarded-rows":
                rule = expr[6]
                if rule == "direct":
                    check = ("S.DirectChild",)
                else:
                    require(isinstance(rule, list) and len(rule) == 3 and rule[0] == "via",
                            "guarded-rows expects direct or a via test and signed column")
                    check = ("S.ViaChild", row_test(rule[1], args, expr[5]), *link_column(args, expr[5], rule[2]))
                return "bit", ("G.GuardedRows", *table[1:], *column, *index, *target[1:], check, start)
            return "bit", ("G.LinkedRows", *table[1:], *column, *index, *target[1:], start)
        test = expr[4]
        if op == "follow":
            gate = row_test(test, args, expr[1])
            return "i64", ("G.Follow", *table[1:], *column, gate, start)
        if test == "while-link-nonnegative":
            require(column[1] == ("True",), "expected an i32 successor field")
            return "bit", ("G.Chain", *table[1:], *column, ("S.WhileLink32", column[0]), start)
        if (isinstance(test, list) and len(test) == 3 and test[0] == "!="
                and isinstance(test[2], list) and len(test[2]) == 2 and test[2][0] == "param"):
            name = test[2][1]
            require(type(name) is str and name in args and args[name][0] == "i64",
                    "expected an i64 parameter for the search value")
            compared = link_column(args, expr[1], test[1])
            return "bit", ("G.Search", *table[1:], *column, *compared, args[name][1], start)
        gate = row_test(test, args, expr[1])
        return "bit", ("G.Chain", *table[1:], *column, gate, start)
    if op == "negatives":
        require(len(expr) == 3, "negatives expects a table and a column")
        domain, table = condition(expr[1], args)
        require(domain == "table" and table[0] == "G.Member", "negatives expects an observed table")
        column, signed = link_column(args, expr[1], expr[2])
        require(signed == ("True",), "negatives expects a signed i32 column")
        return "i64", ("G.Negatives", *table[1:], column)
    if op == "below":
        require(len(expr) == 4, "below expects a table, a column and an i64 limit")
        domain, table = condition(expr[1], args)
        kind, limit = condition(expr[3], args)
        require(domain == "table" and table[0] == "G.Member" and kind == "i64",
                "below expects an observed table and an i64 limit")
        return "bit", ("G.Below", *table[1:], *link_column(args, expr[1], expr[2]), limit)
    if op == "cell":
        require(len(expr) == 4 and type(expr[3]) is str, "cell expects a table, index and column")
        tab, field = condition(expr[1], args)
        if tab == "table" and type(expr[1]) is str:
            require((expr[1], expr[3]) in args, f"unknown or unobserved column {expr[3]!r}")
            domain, ordinal = args[(expr[1], expr[3])]
        else:
            require(tab == "table" and isinstance(expr[1], list) and expr[1][0] == "field",
                    "cell expects an observed table field or slice")
            column = (*expr[1][1:], expr[3])
            require(column in args, f"unknown or unobserved column {expr[3]!r}")
            domain, ordinal = args[column]
        require(domain != "i8", "cell cannot read a copied signed byte")
        kind, key = condition(expr[2], args)
        # An unsigned column can hold an index as well.
        indirect = kind == "word" and isinstance(expr[2], list) and expr[2][0] == "cell"
        literal = type(expr[2]) is int and 0 <= expr[2] < 1 << 63
        require(kind in ("i32", "i64") or indirect or literal,
                "cell expects a signed row index, an unsigned column or a literal")
        if kind == "i32":
            key = ("G.Widen32", key)
        cell = ("G.Column", field, ("G.Pair", key, ("G.Integer", ordinal)))
        if domain == "bit":
            return "bit", ("G.Binary", ("S.Ne",), cell, ("G.Integer", 0))
        if domain == "i16":
            return "i16", ("G.WrapI16", cell)
        return domain, cell
    operands = [condition(e, args) for e in expr[1:]]
    kinds = [t for t, _ in operands]
    terms = [v for _, v in operands]
    if op == "if" and len(kinds) == 3 and kinds[0] == "bit":
        if kinds[1] == kinds[2] and kinds[1] in ("bit", "i32", "i64", "word"):
            return kinds[1], ("G.If", *terms)
        if all(k in ("i32", "i64", "word") for k in kinds[1:]):
            return "word", ("G.If", *terms)
    if op in ("==", "!=") and kinds == ["bit", "bit"]:
        yes, no = terms[1], ("G.Not", terms[1])
        return "bit", ("G.If", terms[0], yes, no) if op == "==" else ("G.If", terms[0], no, yes)
    if op == "fits-i32" and (kinds == ["i64"] or (kinds == ["word"] and terms[0][0] == "G.Endpoint")):
        # A future row index can be stated as an untruncated sum of the
        # input length and the number of preceding appends.
        # State the range test independently of the checked cast.
        low = ("G.Narrow", 32, *terms)
        return "bit", ("G.Binary", ("S.Eq",), ("G.Widen32", low), *terms)
    if op == "i32.cast":
        require(kinds == ["i64"], "i32.cast expects one i64")
        # Outside the i32 range the cast faults, as it does in the source.
        return "i32", ("G.Cast32", *terms)
    if op == "widen" and kinds == ["i16"]:
        return "i32", ("G.Widen16", *terms)
    if op == "widen" and kinds == ["i32"]:
        return "i64", ("G.Widen32", *terms)
    if op == "ordered":
        require(kinds == ["f64"], "ordered expects one f64")
        return "bit", ("G.Ordered", *terms)
    if op == "u64.ctz":
        require(kinds == ["word"], "u64.ctz expects one unsigned operand")
        return "i64", ("G.Ctz64", *terms)
    if op in ("u64.shl", "u64.shr"):
        require(len(kinds) == 2 and (kinds[0] == "word" or (op == "u64.shl" and expr[1] == -1))
                and (0 <= expr[2] < 64 if type(expr[2]) is int else kinds[1] == "i64"),
                f"{op} expects an unsigned word and an i64 count from 0 to 63")
        count = ("G.Narrow", 6, ("G.CheckedSigned", 6, terms[1])) if kinds[1] == "i64" else terms[1]
        if op == "u64.shl":
            return "word", ("G.Binary", ("S.ShiftLeft", 64), terms[0], count)
        return "word", ("G.Shr", terms[0], count)
    if op == "i32.shr":
        require(kinds == ["i32", "word"] and type(expr[2]) is int and 0 <= expr[2] < 32,
                "i32.shr expects a signed i32 and a constant count from 0 to 31")
        return "i32", ("G.Narrow", 32, ("G.SignedShr", ("G.Widen32", terms[0]), terms[1]))
    if op == "i32.not":
        require(kinds == ["i32"], "i32.not expects a signed i32")
        return "i32", ("G.Binary", ("S.BitXor", 32), terms[0], ("G.Literal32", leb((1 << 32) - 1)))
    if op == "i32.and":
        require(kinds == ["i32", "i32"], "i32.and expects two signed i32 operands")
        return "i32", ("G.Binary", ("S.BitAnd", 32), *terms)
    if op in ("i64.shr", "i64.shl"):
        require(kinds == ["i64", "word"] and type(expr[2]) is int and 0 <= expr[2] < 64,
                f"{op} expects a signed i64 and a constant count from 0 to 63")
        if op == "i64.shl":
            return "i64", ("G.Binary", ("S.ShiftLeft", 64), *terms)
        return "i64", ("G.SignedShr", *terms)
    if op in ("i64.and", "i64.or", "i64.xor"):
        require(len(kinds) == 2 and all(kind == "i64" or type(arg) is int
                                       for kind, arg in zip(kinds, expr[1:])),
                f"{op} expects two signed i64 operands")
        return "i64", ("G.Binary", ({"i64.and": "S.BitAnd", "i64.or": "S.BitOr", "i64.xor": "S.BitXor"}[op], 64), *terms)
    if op in ("u64.div", "u64.rem"):
        require(kinds == ["word", "word"], f"{op} expects two unsigned operands")
        residue = ("True" if op == "u64.rem" else "False",)
        return "word", ("G.Binary", ("S.UnsignedDiv", residue), *terms)
    if op in ("mul-safe", "i64.mul", "div-safe", "i64.div", "i64.rem"):
        require(len(kinds) == 2 and all(kind == "i64" or type(arg) is int
                                       for kind, arg in zip(kinds, expr[1:])),
                f"{op} expects two signed i64 operands")
        check = op in ("mul-safe", "div-safe")
        kind = "bit" if check else "i64"
        test = ("True" if check else "False",)
        if op == "i64.rem":
            return kind, ("G.Binary", ("S.SignedRem",), *terms)
        if op in ("div-safe", "i64.div"):
            return kind, ("G.Binary", ("S.SignedDiv", test), *terms)
        # Match the checked lowering of 2 * name. Reading a bound
        # parameter twice has no effects and no additional precondition.
        if expr[1] == 2 and terms[1][0] == "G.Name":
            return kind, ("G.Compute", ("S.Plus",), test, terms[1], terms[1])
        return kind, ("G.Binary", ("S.SignedMul", test), *terms)
    if op in ("add-safe", "sub-safe", "i64.add", "i64.sub"):
        require(len(kinds) == 2 and all(kind == "i64" or type(arg) is int
                                       for kind, arg in zip(kinds, expr[1:])),
                f"{op} expects two signed i64 operands")
        check = op.endswith("-safe")
        math = "S.Plus" if op in ("add-safe", "i64.add") else "S.Minus"
        return ("bit" if check else "i64"), ("G.Compute", (math,), ("True" if check else "False",), *terms)
    if op == "signed":
        # An argument, a cell, a byte and these operations fit their width. A sum of magnitudes may not.
        require(kinds == ["word"] and fits_word(expr[1]),
                "signed expects an unsigned argument, cell, byte, product or shift that fits 64 bits")
        return "i64", *terms
    if op == "unsigned":
        require(kinds == ["i64"], "unsigned expects one i64")
        return "word", ("G.WrapU64", *terms)
    if op == "u64.add":
        require(kinds == ["word", "word"] and any(type(e) is not int for e in expr[1:]),
                "u64.add expects two unsigned operands")
        return "word", ("G.Binary", ("S.WrapAdd", 64), *terms)
    if op == "u64.cast":
        require(kinds == ["i64"], "u64.cast expects one i64")
        # A negative number faults, as it does in the source.
        return "word", ("G.CheckedSigned", 63, *terms)
    if op == "i64.cast":
        require(kinds == ["word"] and (fits_word(expr[1]) or type(expr[1]) is list and expr[1][0] == "mask"),
                "i64.cast expects an unsigned word that fits 64 bits")
        # A word of 2^63 or more faults, as it does in the source.
        return "i64", ("G.CheckedSigned", 63, *terms)
    if op == "defined":
        # A checked expression that overflows has no value, and then the
        # comparison has none either. The condition is not met.
        require(kinds in (["i32"], ["i64"]), "defined expects a signed integer")
        return "bit", ("G.Binary", ("S.Eq",), *terms, *terms)
    if op in ("i32.add", "i32.sub", "i32.mul"):
        require(len(kinds) == 2 and "i32" in kinds
                and all(kind == "i32" or type(arg) is int and 0 <= arg < 1 << 31
                        for kind, arg in zip(kinds, expr[1:])),
                f"{op} expects two signed i32 operands")
        if op == "i32.mul":
            # The signed product expects words. Decode any large literal
            # from its 32 bits instead of passing a symbolic limit or mask.
            terms = [("G.WidenUnsigned", 32, 64, ("G.Literal32", leb(arg)))
                     if type(arg) is int and arg > 8191 else term
                     for arg, term in zip(expr[1:], terms)]
            return "i32", ("G.Binary", ("S.SignedMul32",), *terms)
        return "i32", ("G.Compute32", ("S.Plus" if op == "i32.add" else "S.Minus",), *terms)
    if op in ("signed<", "signed<=", "signed>", "signed>=") and len(kinds) == 2:
        for i in range(2):
            if type(expr[i + 1]) is int and kinds[1 - i] in ("i32", "i64"):
                kinds[i] = kinds[1 - i]
        if kinds[0] == kinds[1] and kinds[0] in ("i32", "i64"):
            suffix = "32" if kinds[0] == "i32" else ""
            return "bit", ("G.Binary", ("S.Signed" + BINARY[op[6:]] + suffix,), *terms)
    if op in ("negative", "positive") and kinds in (["i32"], ["i64"]):
        name = ("S.SignedLt" if op == "negative" else "S.SignedGt") + ("32" if kinds[0] == "i32" else "")
        return "bit", ("G.Binary", (name,), *terms, ("G.Integer", 0))
    if op == "view" and len(kinds) == 2 and kinds[0] == "views":
        require(kinds[1] in ("i32", "i64", "word"), "view expects an integer index")
        key = ("G.Widen32", terms[1]) if kinds[1] == "i32" else terms[1]
        return "bytes", ("G.AsSlice", ("G.Index", terms[0], key))
    kinds = ["word" if k in ("i32", "i64") else k for k in kinds]
    if op in BINARY:
        kind = "bit" if op in ("&&", "||") else "word"
        require(kinds == [kind, kind], f"{op} expects two {kind} arguments")
        return "bit", ("G.Binary", ("S." + BINARY[op],), *terms)
    # Addition in a contract is mathematical, never truncated.
    if op == "+" and kinds == ["word", "word"]:
        return "word", ("G.Endpoint", *terms)
    if op == "!" and kinds == ["bit"]:
        return "bit", ("G.Not", *terms)
    if op == "len" and kinds in (["bytes"], ["table"], ["views"]):
        return "i64", ("G.Length", *terms)
    if op == "byte" and len(kinds) == 2 and kinds[0] == "bytes":
        require(kinds[1] in ("i32", "i64", "word"), "byte expects an integer index")
        key = ("G.Widen32", terms[1]) if kinds[1] == "i32" else terms[1]
        return "word", ("G.Index", terms[0], key)
    if op == "data" and kinds == ["cursor"]:
        return "bytes", ("G.First", *terms)
    if op == "position" and kinds == ["cursor"]:
        return "word", ("G.Second", *terms)
    raise ValueError(f"contract: unsupported operation {op!r} on {kinds}")


def render(expr, kernel=None):
    if type(expr) is int:
        return kernel[0](expr) if kernel else f"{expr}n"
    tag, *items = expr
    fields = [render(v, kernel) for v in items]
    if kernel:
        if "." in tag:
            module, name = tag.split(".")
            tag = MODULES[module] + "_3a_" + name
        return kernel[1](tag, *fields)
    return tag + "{" + ", ".join(fields) + "}"


def describe(expr):
    """Display the checked condition in familiar infix notation."""
    if isinstance(expr, str):
        return expr
    if not isinstance(expr, list):
        return json.dumps(expr)
    op = expr[0]
    if op in ("visits", "ends"):
        def paths(routes):
            return "; ".join(f"{describe(test)}: " + ", ".join(
                step if step == "stop" else " ".join([step[0], *step[2:], "in", describe(step[1])]) for step in steps)
                for test, *steps in routes)

        second = len(expr) == (5 if op == "ends" else 7)
        table, start, *limit, routes = expr[1:-1] if second else expr[1:]
        bound = f", {limit[0]} <= {limit[1]}" if limit else ""
        if second:
            other, more = expr[-1]
            return f"{op}({describe(table)}[{start}]{bound}, {paths(routes)}; from {describe(other)}: {paths(more)})"
        return f"{op}({describe(table)}[{start}]{bound}, {paths(routes)})"
    if op == "after-row-push":
        fields = ", ".join(f"{key} = {describe(value)}" for key, value in expr[2])
        return f"after({describe(expr[1])}.push({{{fields}}}), {describe(expr[3])})"
    if op in ("answer", "after"):
        name, *given = expr[1]
        call = f"{name}({', '.join(describe(e) for e in given)})"
        first = f"{expr[2]} = " if len(expr) == 4 else ""
        return call if op == "answer" else f"(after {first}{call}: {describe(expr[-1])})"
    if op == "while":
        _, names, _, starts, _, steps, _, *last = expr
        if type(names) is str:
            names, starts, steps = [names], [starts], [steps]
        moves = ", ".join(f"{x} from {describe(a)} by {describe(b)}" for x, a, b in zip(names, starts, steps))
        tab, test, check = (describe(expr[i]) for i in (2, 4, 6))
        end = f"; then {describe(last[0])}" if last else ""
        return f"while({moves}; {test}; at most {tab}: {check}{end})"
    operands = [describe(e) for e in expr[1:4 if op == "child-lists" else None]]
    if op in ("fnv1a32", "u64.ctz", "u64.shl", "u64.shr", "ranked-layout", "ranked-image", "containers",
              "bitmap", "links", "arrays", "ranked-region", "tuple", "width-cache", "ranked-clone", "owners",
              "ranked-storage", "ranked-prefix", "fixed", "ranked-tail", "tail", "ranked-frame", "frame", "i32", "defined", "signed", "unsigned", "u64.cast", "i64.cast",
              "counted-prefix", "guarded-rows", "search-via", "via", "i32.shr", "i32.and", "i32.not"):
        return f"{op}({', '.join(operands)})"
    if op in ("add-safe", "sub-safe", "mul-safe", "div-safe", "i64.add", "i64.sub", "i64.mul", "i64.div", "i64.rem", "u64.div", "u64.rem", "i64.shr", "i64.and", "i64.xor",
              "i32.add", "i32.sub", "i32.mul", "u64.add", "u64.mul"):
        return f"{op}({operands[0]}, {operands[1]})"
    if op == "cursor-result":
        return f"({operands[0]}, advance({operands[1]}, {operands[2]}, {operands[3]}))"
    if op == "mask":
        return f"mask{operands[0]}({operands[1]}, {operands[2]})"
    if op == "field":
        return ".".join(operands)
    if op == "linked-rows":
        tab, link, start, key, target = operands
        return f"linked_rows({tab}.{link}, {start}, {tab}.{key}, {target})"
    if op in ("acyclic", "follow"):
        return f"{op}({operands[0]}.{operands[1]}, {operands[2]}, {operands[3]})"
    if op == "with-key":
        key, selected, test = operands
        return f"(let {key} = {selected} in {test})"
    if op == "along":
        key, tab, test, check, following, *start = operands
        first = f"{key} from {start[0]}" if start else key
        return f"along({first} = {following} while {test}, at most {tab}: {check})"
    if op == "each":
        key, tab, start, end, check = operands
        return f"each({key} in {start}..{end}, at most {tab}: {check})"
    if op == "probe":
        slots, rows, column, key, start, free, found = operands
        return (f"probe({slots} from {start} for {rows}[$entry].{column} == {key}, "
                f"if free: {free}, if found: {found})")
    if op == "after-push":
        return f"(after {operands[0]}.push({', '.join(operands[1:-1])}): {operands[-1]})"
    if op == "after-i32-store":
        tab, index, field, value, check = operands
        return f"after({tab}[{index}].{field} = i32({value}), {check})"
    if op in ("bit-set", "bit-clear"):
        return f"{op.replace('-', '_')}({operands[0]}, {operands[1]})"
    if op == "linear-table":
        return f"linear_table({operands[0]}, {operands[1]})"
    if op == "valid-views":
        tab, lo, hi, data = operands
        return f"valid_views({tab}.{lo}, {tab}.{hi}, {data})"
    if op == "negatives":
        return f"negatives({operands[0]}.{operands[1]})"
    if op == "short-cells":
        return f"short_cells({operands[0]}.{operands[1]})"
    if op == "single-cells":
        return f"single_cells({operands[0]})"
    if op == "valid-runs":
        return f"valid_runs({operands[0]}.{operands[1]}, {operands[0]}.{operands[2]}, {operands[3]})"
    if op == "child-lists":
        return f"child_lists({operands[0]}.{operands[1]}, {operands[2]}, [{', '.join(expr[4])}])"
    if op == "earlier":
        return f"earlier({operands[0]}.{operands[1]})"
    if op == "below":
        return f"below({operands[0]}.{operands[1]}, {operands[2]})"
    if op == "rows-within":
        return f"rows_within({operands[0]}.{operands[1]}, {operands[2]})"
    if op == "cell":
        return f"{operands[0]}[{operands[1]}].{operands[2]}"
    if op in ("byte", "view"):
        return f"{operands[0]}[{operands[1]}]"
    if op == "if":
        return f"(if {operands[0]} then {operands[1]} else {operands[2]})"
    if len(operands) == 2:
        return f"({operands[0]} {op} {operands[1]})"
    if op == "!":
        return f"!{operands[0]}"
    return f"{op}({operands[0]})"


@dataclass
class Contracts:
    entry: tuple | None
    calls: tuple | None
    scope: dict
    summaries: tuple | None = None
    effect: tuple | None = None

    def definitions(self):
        if self.entry is not None:
            yield "entry", "G.Expr", "Goose_3a_Expr", self.entry
        if self.calls is not None:
            yield "rules", "K.Rules", "Contracts_3a_Rules", self.calls
        if self.effect is not None:
            yield "effect", "G.Expr", "Goose_3a_Expr", self.effect
        if self.summaries is not None:
            yield "summaries", "K.Rules", "Contracts_3a_Rules", self.summaries

    def program(self):
        imports = ("import Base\nimport ./Goose.bend as G\nimport ./Semantics.bend as S\n"
                   "import ./Contracts.bend as K\n")
        return imports + "".join(f"\ndef {name}() -> {ty}:\n  {render(value)}\n"
                                 for name, ty, _, value in self.definitions())

    def audit(self, kernel, nat, constructor):
        for name, _, ty, value in self.definitions():
            body = render(value, (nat, constructor))
            require(f"\nRequires_3a_{name} : {ty} =\n  {body}\n" in kernel,
                    f"unexpected {name} definition in BendTT")


def unique_keys(items):
    result = dict(items)
    require(len(items) == len(result), "duplicate JSON key")
    return result


def argument_types(fn, params, capture):
    args = {}
    records = dict(zip(record_positions(fn), projected_records(fn)))
    # Two types can share a name, so find a slice's columns by type ID.
    rows = slice_tables(fn)
    for position, param in enumerate(params):
        ty = param["type"]
        kind = {"bool": "bit", "const u8[:]": "bytes", "u8[:]": "bytes", "i64": "i64",
                "i16": "i16", "i32": "i32", "u8": "word", "u16": "word", "u32": "word", "u64": "word", "f64": "f64"}.get(ty)
        if fn.get("reference") and ty == fn["reference"]["name"]:
            kind = "cursor"
        table = rows.get(fn["params"][position])
        if table:
            kind = "views" if table.get("texts") else "table"
        if ty == "i64&" and ((fn.get("link") == "cells" and position in (1, 2))
                              or ("offset_ref" in fn and position == 1)
                              or ("word_cell" in fn and position == fn["word_cell"][0])):
            kind = "i64"
        require(param["owner"] == fn["root"] and param["name"] not in args,
                "invalid parameter binding")
        if position in fn.get("same", [])[:1]:
            continue  # This table has no input of its own. Conditions name the field of the record.
        args[param["name"]] = (kind, param["slot"])
        for col in table["columns"] if table else []:
            args[(param["name"], col.get("name", "value"))] = (COLUMN_DOMAINS[col["type"]], col["ordinal"])
        if position in records and ty == records[position]["name"]:
            for field in records[position]["observed"]:
                member = (param["name"], field["name"])
                require(member not in args, "ambiguous projected field")
                if "record" in field:
                    continue  # Conditions cannot name the fields of an embedded record.
                domain = ("bytes" if packed_bytes(field.get("table", {})) else
                          "table" if "table" in field else SCALAR_DOMAINS[field["type"]])
                args[member] = (domain, param["slot"], field["ordinal"])
                if "table" in field:
                    # A record with a word column is not a scalar u64 array.
                    args[(*member, None)] = field["table"]["row"]
                    layout = field["table"]
                    effect = fn.get("emission") or {}
                    if (layout.get("append") is True and layout.get("fields") and layout.get("mode") == "dynamic"
                            and field["ordinal"] in effect.get("pushes", ())
                            and tuple(records).index(position) == effect.get("written", 0)):
                        columns = layout["columns"]
                        if [col["ordinal"] for col in columns] == list(range(len(layout["fields"]))):
                            args["", "append", *member] = [(col["name"], col["type"]) for col in columns]
                for col in field.get("table", {}).get("columns", []):
                    key = (*member, col["name"])
                    require(key not in args, "ambiguous projected column")
                    args[key] = (COLUMN_DOMAINS[col["type"]], col["ordinal"])
                    # The width cache distinguishes u32 from other unsigned columns.
                    args[(*key, None)] = col["type"]
    for flag in capture.get("globals", []):
        # A parameter in this declaration can shadow a module name.
        args.setdefault(flag["name"], ("bit", flag["slot"]))
    # What `answer` and `after` need. No parameter has an empty name.
    flags = {flag["symbol"]: flag["slot"] for flag in capture.get("globals", [])}
    for called in capture["functions"]:
        if "known" in called:
            args["", "answers", called["function"]] = called, flags
            # Such a flag counts as a name even if a parameter hides it, so no new name takes its slot.
            args.update({f"module flag {symbol}": ("bit", flags[symbol]) for symbol in called["known"]["flags"]})
    if capture.get("known"):
        for position, record in records.items():
            args["", "record", params[position]["name"]] = record["id"]
    return args


def built_result(expr, built, args, capture):
    """Specify a returned record by one value for each field, in declaration order."""
    nodes, tokens = ({r["id"]: r for r in capture[k]} for k in ("nodes", "tokens"))
    names = [tokens[nodes[i]["token"]]["text"] for i in built["fields"]]
    require(isinstance(expr, list) and expr[:1] == ["record"]
            and all(isinstance(e, list) and len(e) == 2 for e in expr[1:])
            and [e[0] for e in expr[1:]] == names,
            f"a returned record must give every field in order: {', '.join(names)}")
    term = ("G.EmptyFields",)
    for i, ty in reversed(list(enumerate(built["types"]))):
        value = expr[i + 1][1]
        kind, field = condition(value, args)
        kinds = {1: ("bit",), 4: ("i32",), 5: ("i64",)}.get(ty, ("word",))
        require(kind in kinds or ty in (4, 5) and type(value) is int and 0 <= value < 1 << (31 if ty == 4 else 63),
                f"unexpected type of the value for {names[i]}")
        term = ("G.Fields", i, field, term)
    return term


def return_value(expr, capture, index=0):
    """Build the expected result independently of the function body."""
    root = capture["functions"][index]
    slots = {p["slot"]: p for p in capture["symbols"].values()}
    params = [slots[i] for i in root["slots"]]
    if "built" in root:
        require(index == 0, "a returned record needs its own proof")
        return built_result(expr, root["built"], argument_types(root, params, capture), capture)
    require(not root.get("reference") and root.get("revision") is None
            and root.get("receiver") is None and len(root["results"]) == 1,
            "returns expects one scalar result without updated receiver state")
    result = root["results"][0]
    kind, term = condition(expr, argument_types(root, params, capture))
    if result == 1:
        require(kind == "bit", "expected a Boolean result expression")
    else:
        require(result in (4, 5, 6, 7, 8, 9) and kind in ("word", "i32", "i64"),
                "expected an integer word result expression")
    return term


def cursor_result(expr, fn, params, args):
    """Specify both the returned flag and the updated cursor in one value."""
    require(isinstance(expr, list) and len(expr) == 5 and expr[0] == "cursor-result"
            and fn["results"] == [1] and fn["params"][0] == fn["reference"]["id"]
            and all(t in (1, 5) for t in fn["params"][1:]),
            "a cursor call must specify its flag and conditional position update")
    _, flag, record, guard, amount = expr
    require(record == params[0]["name"] and type(flag) is str
            and any(p["name"] == flag and p["type"] == "bool" for p in params[1:]),
            "cursor-result expects a Boolean parameter and the borrowed cursor")
    test, ok = condition(guard, args)
    kind, size = condition(amount, args)
    require(test == "bit" and (kind == "i64" or type(amount) is int and amount >= 0),
            "expected a Boolean guard and i64 cursor increment")
    slot = params[0]["slot"]
    cell = ("G.Name", slot)
    updated = ("G.If", ok, ("G.Advance", cell, size), cell)
    return ("G.Let", slot, updated, ("G.Pair", condition(flag, args)[1], cell))


def read_contracts(path, capture):
    return parse_contracts(path.read_bytes(), capture)


def parse_contracts(raw, capture):
    requests = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_keys)
    require(isinstance(requests, list) and requests, "expected a nonempty list")
    # A callee with a frame of its own can repeat the slots of its caller.
    slots = {(s["owner"], s["slot"]): s for s in capture["symbols"].values()}
    selected = {}
    conditions = {}
    results = {}
    for rule in requests:
        require(isinstance(rule, dict) and {"function", "requires"} <= rule.keys()
                and not rule.keys() - {"function", "params", "requires", "returns", "checked"}
                and rule.get("checked", "entry") == "entry"
                and isinstance(rule["function"], str) and isinstance(rule.get("params", ""), str),
                "expected function, optional params and requires")
        matches = []
        for fn in capture["functions"]:
            if rule["function"] != fn["function"] or fn["index"] and fn["root"] == capture["functions"][0]["root"]:
                continue  # The second copy is the checked function inside its own recursion.
            params = [slots[fn["root"], i] for i in fn["slots"]]
            if "params" in rule:
                labels = [p.strip() for p in rule["params"].split(",")] if rule["params"].strip() else []
                if labels != [p["type"] for p in params]:
                    continue
            matches.append((fn, params))
        require(len(matches) == 1, f"expected one captured declaration for {rule['function']!r}")
        fn, params = matches[0]
        index = fn["index"]
        require(index not in selected, f"duplicate precondition for {rule['function']}")
        args = argument_types(fn, params, capture)
        kind, term = condition(rule["requires"], args)
        require(kind == "bit", "precondition must return bool")
        require("checked" not in rule or index != 0 and "returns" not in rule,
                "only a callee without a return summary can be checked on entry")
        if "returns" in rule and fn.get("reference"):
            results[index] = cursor_result(rule["returns"], fn, params, args)
        elif "returns" in rule:
            require(index != 0, "use the plan or --returns for the entry result")
            require(not fn.get("reference") and not projected_records(fn)
                    and all(t in (1, 3, 4, 5, 6, 7, 8, 9) for t in fn["params"]),
                    "call summaries require scalar parameters without reference effects")
            results[index] = return_value(rule["returns"], capture, index)
        selected[index] = rule
        conditions[index] = term
    entry = conditions.pop(0, None)
    effect = results.pop(0, None)
    calls = None
    summaries = None
    for index in reversed(sorted(conditions)):
        # A backedge always reenters the recursion that contains it.
        check = "K.CheckEntry" if "checked" in selected[index] else "K.CheckCall"
        if results:
            tail = summaries or ("K.NoChecks",)
            summaries = (("K.Summarize", index, conditions[index], results[index], tail)
                         if index in results else (check, index, conditions[index], tail))
        calls = (check, index, conditions[index], calls or ("K.NoChecks",))
    scope = {"entry": selected.get(0),
             "calls": [{"index": k, **selected[k]} for k in sorted(conditions)]}
    return Contracts(entry, calls, scope, summaries, effect)
