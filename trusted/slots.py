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
