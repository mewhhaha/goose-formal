"""Check the generic helper that fills a spare table slot or appends one.

The checker instantiates `inline fn f<T>(arr: T[>..]&, len: i64&, item: T)`
for each element type. Projection expands its body at the call, so accept
one exact body: store at the count or push, then increment the count.
"""

ITEM = 5  # i64
CHECKED = 256
GENERIC = 128

TEMPLATE = ("fn {name} < {T} > ( {arr} : {T} [ > .. ] & , {len} : i64 & , {item} : {T} ) "
            "{{ if {len} < {arr} . len {{ {arr} [ {len} ] = {item} ; }} "
            "else {{ {arr} . push ( {item} ) ; }} {len} ++ ; }}")


def expect(ok, why):
    if not ok:
        raise ValueError(f"slot helper: {why}")


def operands(get, first, count):
    """Follow a list of known length without assuming that it ends."""
    items = []
    while first != -1:
        expect(len(items) < count, "too many operands")
        items.append(get(first))
        first = items[-1]["next"]
    expect(len(items) == count, "missing operand")
    return items


def body(get, text, types, fn, array, word):
    """Check every node of one instance.

    `get` returns a node by its ID and `types` a type by its ID.
    """
    element = types(array["element"])["element"]
    def plain(i, kind, ty, op=0):
        n = get(i)
        expect((n["kind"], n["type_id"], n["integer"]) == (kind, ty, op)
               and n["coerced_type"] == n["captures"] == -1, "unexpected operation")
        return n

    def name(i, param):
        n = get(i)
        expect(n["kind"] == 17 and (n["symbol"], n["type_id"]) == (param["symbol"], param["type_id"])
               and n["coerced_type"] == n["captures"] == -1, "wrong operand")

    def read(i, param, ty):
        n = plain(i, 18, ty, 23)
        name(n["left"], param)

    def builtin(i, ty, spelling, count):
        n = plain(i, 20, ty)
        expect(text(n) == spelling, f"expected the {spelling} builtin")
        return operands(get, n["first"], count)

    expect(fn["kind"] == 3 and fn["flags"] & (8 | GENERIC | CHECKED | 65536) == CHECKED
           and fn["left"] == fn["third"] == fn["captures"] == -1 and fn["origin"] >= 0, "wrong instance")
    arr, length, item = params = operands(get, fn["first"], 3)
    expect([p["type_id"] for p in params] == [array["id"], word["id"], element]
           and all(p["kind"] == 4 and p["right"] == -1 for p in params)
           and len({p["symbol"] for p in params}) == 3 and all(p["symbol"] >= 0 for p in params), "wrong parameters")
    # Both borrows are exclusive, so the caller has to pass two fields.
    expect((array["kind"], array["flags"], array["size"], array["storage"]) == (7, 0, 4, 0)
           and (word["kind"], word["element"], word["flags"], word["size"], word["storage"]) == (7, ITEM, 0, 4, 0),
           "expected exclusive references")
    block = plain(fn["right"], 11, 0)
    choice, step = operands(get, block["first"], 2)
    plain(choice["id"], 27, 0)
    test = plain(choice["left"], 19, 1, 39)
    expect(text(test) == "<" and test["symbol"] == -1, "expected a signed length test")
    read(test["left"], length, ITEM)
    size, = builtin(test["right"], ITEM, "len", 1)
    read(size["id"], arr, array["element"])
    reuse, append = plain(choice["right"], 11, 0), plain(choice["third"], 11, 0)
    store, = operands(get, reuse["first"], 1)
    plain(store["id"], 36, 0, 36)
    expect(text(store) == "=" and store["symbol"] == -1, "expected a plain store")
    place = plain(store["left"], 22, element)
    expect(place["first"] == place["third"] == place["symbol"] == -1, "expected one index")
    read(place["left"], arr, array["element"])
    read(place["right"], length, ITEM)
    name(store["right"], item)
    push, = operands(get, append["first"], 1)
    # The unused result is an exclusive reference to the new row.
    added = types(push["type_id"])
    expect((added["kind"], added["element"], added["flags"], added["size"], added["storage"]) == (7, element, 0, 4, 0),
           "expected a reference to the appended row")
    target, value = builtin(push["id"], added["id"], "push", 2)
    name(target["id"], arr)
    name(value["id"], item)
    plain(step["id"], 36, 0, 34)
    expect(text(step) == "++" and step["right"] == step["symbol"] == -1, "expected one increment")
    name(step["left"], length)
    return params


def arguments(get, call, receiver):
    """Match a call on two different fields of one borrowed record.

    The item is a local, or the constructor of a row for a record table.
    """
    def field(i):
        n = get(i)
        base = get(n["left"])
        owner = get(base["left"])
        expect(n["kind"] == 21 and base["kind"] == 18 and base["integer"] == 23
               and owner["kind"] == 17 and owner["symbol"] == receiver
               and all(v["coerced_type"] == v["captures"] == -1 for v in (n, base, owner)),
               "expected a field of the same record")
        return n

    expect(call["kind"] == 20 and call["type_id"] == 0
           and call["coerced_type"] == call["captures"] == -1, "expected a void call")
    table, borrow, item = operands(get, call["first"], 3)
    expect(borrow["kind"] == 18 and borrow["integer"] == 49
           and borrow["coerced_type"] == borrow["captures"] == -1, "expected a borrowed count")
    data, count = field(table["id"]), field(borrow["left"])
    expect(data["symbol"] != count["symbol"] and count["type_id"] == ITEM
           and (item["kind"] == 26 or item["kind"] == 17 and item["type_id"] == ITEM),
           "expected a table, its count and a local item")
    return data, count, item, borrow["type_id"]


def spelling(tokens, start):
    """Compare the declaration with the template token by token."""
    names = ("name", "T", "arr", "len", "item")
    pattern = TEMPLATE.format(**{k: "{" + k + "}" for k in names}).split()
    words = [t[1] for t in tokens[start:start + len(pattern)]]
    expect(len(words) == len(pattern), "missing declaration")
    bound = {}
    for want, got in zip(pattern, words, strict=True):
        if want[0] == "{" and want[-1] == "}" and len(want) > 1:
            expect(got.isidentifier() and bound.setdefault(want, got) == got, "helper uses another name")
        else:
            expect(want == got, "helper source differs from the checked body")
    expect(len(set(bound.values())) == len(names), "helper reuses a name")
    return bound["{name}"]


def row_write(get, text, statements, receiver):
    """Match a new row that reuses the row at a count or is appended.

    let {item} = Row { ... };
    if {table}.len == {count} { {table}.push({item}); } else { {table}[{count}] = {item}; }
    {count} += 1;

    The test may also be `{count} < {table}.len` with its arms exchanged. Returns
    None for another shape. The caller still checks each node it translates.
    """
    if len(statements) != 3 or [n["kind"] for n in statements] != [10, 27, 36]:
        return None
    local, choice, step = statements
    literal = get(local["right"]) if local["right"] >= 0 else None
    if literal is None or literal["kind"] != 26 or choice["third"] < 0:
        return None

    def bare(n):
        return n["coerced_type"] == n["captures"] == -1

    def field(i):
        """A field of the receiver. A dynamic table has one more dereference."""
        n = get(i)
        if n["kind"] == 18 and n["integer"] == 23:
            expect(bare(n), "converted table")
            n = get(n["left"])
        base = get(n["left"])
        expect(n["kind"] == 21 and base["kind"] == 18 and base["integer"] == 23 and bare(n) and bare(base),
               "expected a field of the record")
        owner = get(base["left"])
        expect(owner["kind"] == 17 and owner["symbol"] == receiver and bare(owner), "expected a field of the same record")
        return n

    def arm(i):
        block = get(i)
        expect(block["kind"] == 11 and block["type_id"] == 0 and bare(block), "expected a void block")
        return operands(get, block["first"], 1)[0]

    def item(n):
        expect(n["kind"] == 17 and n["symbol"] == local["symbol"] and n["type_id"] == local["type_id"] and bare(n),
               "expected the new row")

    def builtin(n, name, count):
        label = get(n["left"])
        expect(n["kind"] == 20 and text(n) == name and bare(n) and label["kind"] == 17 and text(label) == name,
               f"expected the {name} builtin")
        return operands(get, n["first"], count)

    expect(local["flags"] & ((1 << 23) | 1) == 0 and local["left"] == -1 and bare(local) and bare(literal)
           and literal["type_id"] == local["type_id"] and local["symbol"] >= 0, "expected an immutable new row")
    test = get(choice["left"])
    expect(choice["type_id"] == 0 and text(choice) == "if" and bare(choice) and test["kind"] == 19
           and test["type_id"] == 1 and test["symbol"] == -1 and bare(test)
           and (test["integer"], text(test)) in ((37, "=="), (39, "<")), "expected a test of the count")
    count = field(test["left"])
    size, = builtin(get(test["right"]), "len", 1)
    table = field(size["id"])
    equal = test["integer"] == 37
    push, store = (arm(choice[k]) for k in (("right", "third") if equal else ("third", "right")))
    target, value = builtin(push, "push", 2)
    item(value)
    place = get(store["left"])
    expect(store["kind"] == 36 and store["type_id"] == 0 and store["integer"] == 36 and text(store) == "="
           and store["symbol"] == -1 and bare(store) and place["kind"] == 22 and bare(place)
           and place["first"] == place["third"] == place["symbol"] == -1, "expected a plain row store")
    item(get(store["right"]))
    one = get(step["right"]) if step["right"] >= 0 else None
    expect(step["type_id"] == 0 and step["symbol"] == -1 and bare(step)
           and ((step["integer"], text(step)) == (34, "++") and one is None
                or (step["integer"], text(step)) == (26, "+=") and one is not None and one["kind"] == 12
                and one["integer"] == 1 and one["type_id"] == ITEM and bare(one)), "expected one increment")
    expect(all(field(i)["symbol"] == table["symbol"] for i in (target["id"], place["left"]))
           and all(field(i)["symbol"] == count["symbol"] for i in (place["right"], step["left"]))
           and count["symbol"] != table["symbol"] and count["type_id"] == ITEM, "expected one table and its count")
    return {"local": local, "literal": literal, "choice": choice, "test": test, "table": table, "count": count,
            "push": push, "store": store, "place": place, "step": step, "equal": equal}
