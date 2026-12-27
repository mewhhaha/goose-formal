"""Cross-check the pinned declarations and quote isolated row expressions for tests."""
from trusted import capture, syntax


def checked(ir, files):
    # The two declarations are adjacent. Stop at their boundaries while
    # following all children, including synthesized receivers for .len.
    declarations = (89451, 89472)
    todo, nodes = list(declarations), {}
    while todo:
        i = todo.pop()
        if i < 0 or i in nodes:
            continue
        node = nodes[i] = dict(ir["nodes"][i])
        todo.extend(node[k] for k in ("left", "right", "third", "first"))
        if i not in declarations:
            todo.append(node["next"])
    symbols = {n["symbol"]: ir["symbols"][n["symbol"]] for n in nodes.values() if n["symbol"] >= 0}
    ids = {n["token"] for n in nodes.values() if n["token"] >= 0}
    ids.update(s["name_token"] for s in symbols.values() if s["flags"] & 64)
    tokens = {i: ir["tokens"][i] for i in ids}
    types = {n["type_id"]: ir["types"][n["type_id"]] for n in nodes.values() if n["type_id"] >= 0}
    functions = [dict(root=i, function=tokens[nodes[i]["token"]]["text"],
                      params=[p["type_id"] for p in capture.chain(ir["nodes"], nodes[i]["first"])],
                      results=[nodes[nodes[i]["left"]]["type_id"]]) for i in declarations]
    assert [(f["function"], f["params"], f["results"]) for f in functions] == [
        ("diag_lower_byte", [6], [6]), ("diag_edit_distance", [12, 12, 5], [5])]
    evidence = dict(nodes=list(nodes.values()), functions=functions, symbols={})
    rows = dict(symbols=list(symbols.values()), tokens=list(tokens.values()), types=list(types.values()))
    sources = {i: syntax.source_file(files[i]) for i in syntax.indices(rows)}

    def compare():
        reader = syntax.Checked(evidence, rows, sources)
        for f in functions:
            reader.check_function(f)

    compare()
    # Deliberately stale checked IR. The source and helper remain fixed.
    for index, field, changed in ((89547, "integer", 64), (89569, "integer", 0),
                                  (89732, "integer", 1),
                                  (89785, "symbol", nodes[89559]["symbol"]), (89788, "next", -1)):
        prior = nodes[index][field]
        assert prior != changed
        nodes[index][field] = changed
        try:
            compare()
        except ValueError as exc:
            assert "differs from checked syntax" in str(exc) or "different binding" in str(exc), exc
        else:
            raise AssertionError(f"accepted stale checked row {index}.{field}")
        finally:
            nodes[index][field] = prior
    compare()
    print("Matched both declarations against", len(nodes), "checked nodes and rejected five stale row edits")
    return nodes, tokens, types, symbols


def fragments(ir, files):
    """Project individual expressions only. The compiler plan still requires a full reader."""
    nodes, tokens, types, symbols = checked(ir, files)
    locals_ = [n for i, n in sorted(nodes.items()) if i > 89472 and n["kind"] in (4, 10, 48)]
    names = [tokens[n["token"]]["text"] for n in locals_]
    assert names == "a b limit m n diff prev2 prev curr j i row_min ca ca_prev j cb cost best j".split()
    slots = {n["symbol"]: i for i, n in enumerate(locals_)}
    assert len(slots) == len(locals_)
    for n in locals_:
        s = symbols[n["symbol"]]
        assert (s["owner"], s["node"], s["type_id"]) == (89472, n["id"], n["type_id"])
    word_array = nodes[89541]["type_id"]
    row = types[word_array]
    assert (row["kind"], row["element"], row["count"], row["size"]) == (5, 5, 65, 520)
    assert row["array_kind"] == row["flags"] == row["storage"] == 0
    assert [n["id"] for n in locals_ if n["type_id"] == word_array] == [89541, 89550, 89559]
    for i in (89541, 89550, 89559):
        assert symbols[nodes[i]["symbol"]]["flags"] & 8

    def constructor(name, *args):
        return "G." + name + "{" + ",".join(args) + "}"

    def slot(index):
        n = nodes[index]
        s = symbols[n["symbol"]]
        assert n["kind"] == 17 and n["type_id"] == s["type_id"]
        return str(slots[n["symbol"]]) + "n"

    def element(n):
        base, sub = nodes[n["left"]], nodes[n["right"]]
        assert n["kind"] == 22 and n["type_id"] == types[base["type_id"]]["element"]
        assert sub["type_id"] == 5 and base["type_id"] in (12, word_array)
        return expr(base["id"]), expr(sub["id"])

    def expr(index):
        n = nodes[index]
        kind, ty = n["kind"], n["type_id"]
        text = tokens[n["token"]]["text"]
        assert n["coerced_type"] == n["captures"] == -1
        if kind == 12:
            assert ty in (5, 6) and 0 <= n["integer"] <= 65
            return constructor("Integer", str(n["integer"]) + "n")
        if kind == 17:
            return constructor("Name", slot(index))
        if kind == 18:
            assert text == "-" and n["integer"] == 22 and ty == nodes[n["left"]]["type_id"] == 5
            return constructor("Compute", "S.Minus{}", "False{}", "G.Integer{0n}", expr(n["left"]))
        if kind == 19:
            x, y = expr(n["left"]), expr(n["right"])
            assert nodes[n["left"]]["type_id"] == nodes[n["right"]]["type_id"]
            if text in ("+", "-"):
                op, tag = {"+": ("Plus", 21), "-": ("Minus", 22)}[text]
                assert n["integer"] == tag and ty == nodes[n["left"]]["type_id"] == 5
                return constructor("Compute", "S." + op + "{}", "False{}", x, y)
            op, tag = {"==": ("Eq", 37), "<": ("SignedLt", 39), ">": ("SignedGt", 40),
                       "&&": ("And", 52), "||": ("Or", 53)}[text]
            assert n["integer"] == tag and ty == 1
            return constructor("Binary", "S." + op + "{}", x, y)
        if kind == 20 and text == "len":
            symbol = symbols[n["symbol"]]
            assert n["symbol"] == nodes[n["left"]]["symbol"] == 17978
            assert symbol["flags"] & 64 and tokens[symbol["name_token"]]["text"] == "len"
            assert ty == 5 and nodes[n["first"]]["type_id"] == 12 and nodes[n["first"]]["next"] == -1
            return constructor("Length", expr(n["first"]))
        if kind == 20:
            assert n["symbol"] == nodes[89451]["symbol"] and ty == 6
            assert nodes[n["first"]]["next"] == -1 and nodes[n["first"]]["type_id"] == 6
            return constructor("Call", "1n", constructor("Let", "0n", expr(n["first"]), "C.tree()"))
        if kind == 22:
            base, sub = element(n)
            if ty == 6:
                return constructor("Index", base, sub)
            return constructor("Column", base, constructor("Pair", sub, "G.Integer{0n}"))
        if kind == 25:
            assert ty == word_array and nodes[n["first"]]["next"] == -1
            cell = constructor("RowCell", expr(n["first"]), "G.EmptyRow{}")
            return constructor("Resize", "G.NoRows{}", constructor("Pair", expr(n["right"]), cell))
        if kind == 33:
            assert nodes[n["first"]]["next"] == -1
            return constructor("Return", expr(n["first"]))
        raise AssertionError(f"unexpected expression {kind} at {index}")

    def assign(index):
        n = nodes[index]
        assert n["kind"] == 36 and n["integer"] == 36 and n["type_id"] == 0
        left = nodes[n["left"]]
        assert left["type_id"] == nodes[n["right"]]["type_id"] == 5
        base, sub = element(left)
        assert slots[nodes[left["left"]]["symbol"]] in (6, 7, 8)
        return constructor("Revise", base, constructor("Pair", sub,
                           constructor("Pair", "G.Integer{0n}", expr(n["right"]))))

    def branch(index):
        n = nodes[index]
        assert n["kind"] == 27 and n["third"] == -1
        yes, = capture.chain(ir["nodes"], nodes[n["right"]]["first"])
        return expr(n["left"]), yes

    def update(index):
        test, yes = branch(index)
        assert yes["kind"] == 36 and yes["integer"] == 36
        assert nodes[yes["left"]]["type_id"] == nodes[yes["right"]]["type_id"] == 5
        return constructor("If", test, expr(yes["right"]), expr(yes["left"]))

    def rhs(index):
        assert nodes[index]["kind"] == 10
        return expr(nodes[index]["right"])

    # Preserve both early exits and the intervening absolute difference.
    length_guard, length_exit = branch(89513)
    diff_guard, diff_exit = branch(89538)
    assert [n["id"] for n in capture.chain(ir["nodes"], nodes[89482]["first"])][:6] == [
        89485, 89490, 89513, 89516, 89529, 89538]
    initial = constructor("If", diff_guard, expr(diff_exit["id"]), "rest")
    for key, value in [(5, update(89529)), (5, rhs(89516))]:
        initial = constructor("Let", f"{key}n", value, initial)
    initial = constructor("If", length_guard, expr(length_exit["id"]), initial)
    for key, value in [(4, rhs(89490)), (3, rhs(89485))]:
        initial = constructor("Let", f"{key}n", value, initial)

    condition, exit_ = branch(89774)
    swap_guard, swap = branch(89750)
    assert swap["id"] == 89749
    assert nodes[89765]["next"] == 89774 and nodes[89774]["next"] == 89796
    assert [n["id"] for n in capture.chain(ir["nodes"], nodes[89781]["first"])] == [89788, 89795]
    items = {
        "prev2": rhs(89541), "prev": rhs(89550), "curr": rhs(89559),
        "seed_prev": assign(89577), "seed_prev2": assign(89582), "start": assign(89595),
        "ca": rhs(89602), "prior": expr(89626), "cb": rhs(89638), "older": expr(89722),
        "cost": constructor("Let", "16n", rhs(89648), update(89658)), "up": rhs(89661),
        "left": update(89686), "diagonal": update(89707), "guard": swap_guard, "swap": update(89749),
        "save": assign(89755), "minimum": update(89764),
        "rotate_prev2": assign(89788), "rotate_prev": assign(89795), "answer": expr(89801),
    }
    # Quote the range endpoints from the checked tree and keep the
    # lexical index slots distinct, even for the three source names j.
    loops = (
        ("seed", 89583, 9, [89577, 89582]),
        ("outer", 89797, 10, [89595, 89598, 89602, 89612, 89628, 89765, 89774, 89796]),
        ("inner", 89765, 14, [89638, 89648, 89658, 89661, 89686, 89707, 89750, 89755, 89764]),
        ("copy", 89796, 18, [89788, 89795]),
    )
    for name, key, index, assignments in loops:
        loop = nodes[key]
        binding, bounds, body = (nodes[loop[field]] for field in ("first", "left", "right"))
        assert (loop["kind"], binding["kind"], bounds["kind"], body["kind"]) == (29, 48, 46, 11)
        assert slots[binding["symbol"]] == index and binding["type_id"] == bounds["type_id"] == 5
        assert bounds["integer"] == 17 and nodes[bounds["left"]]["type_id"] == nodes[bounds["right"]]["type_id"] == 5
        assert [n["id"] for n in capture.chain(ir["nodes"], body["first"])] == assignments
        items[name + "_from"] = expr(bounds["left"])
        items[name + "_to"] = expr(bounds["right"])
        items[name + "_test"] = constructor("Binary", "S.SignedLt{}", constructor("Name", f"{index}n"),
                                            items[name + "_to"])

    header = ("import Base\nimport ./Goose.bend as G\nimport ./Semantics.bend as S\n"
              "import ./Capture.bend as C\n")
    return (header + "".join(f"\ndef {name}() -> G.Expr:\n  {term}\n" for name, term in items.items())
            + "\ndef initial(rest: G.Expr) -> G.Expr:\n  " + initial + "\n"
            + "\ndef cutoff(rest: G.Expr) -> G.Expr:\n  "
            + constructor("If", condition, expr(exit_["id"]), "rest") + "\n")
