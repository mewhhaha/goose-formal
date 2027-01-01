"""Limits for the loops of a read-only query and of the functions it calls.

The capture lists the loops of each function in source order. It also lists the
calls of functions with loops, because the compiler can copy a small function
into its caller:

    "loops": [{"limit": LIMIT, "loops": [...]}, {"callee": ROOT}, ...]

A call can also specify "literal", the byte length at that call when
the callee forwards one literal to several inlined comparisons.
A limit depends only on the inputs. It is one of
    ["rows", slot, field]   one more than the rows of a table in a record
    ["length", parameter]   one more than the length of a slice
    ["literal", n]          a number of rounds
    ["sum", limit, limit]
A wrong limit can only lose an answer. Both the model and the compiled code
stop with a fault at a loop that needs more rounds, and a compiled loop without
a limit gets no round at all. In a procedure, {"fill": field} marks a
compiler-generated loop that runs under the resize plan instead.
"""
import re

LITERAL = 65  # Enough to halve or shift any 64-bit integer to its end.
DEPTH = 8

# A query with any of these runs in another way.
OTHER_RUNNERS = ("nest", "deep", "fold", "descent", "descent_query", "revision", "receiver_walk", "writer", "link",
                 "output", "emission", "reference", "offset_ref", "word_cell", "product", "walks", "walk", "inner_walk",
                 "span", "rounds", "trace", "stores", "extension", "resized", "lists", "edit_append", "counter_loop")


def require(ok, why):
    if not ok:
        raise ValueError(f"loop limits: {why}")


def natural(x):
    return type(x) is int and x >= 0


def stores_words(root):
    """Whether the 32-bit arguments of a writer have to be the words that reach memory."""
    return root.get("stores") == [0] or "loops" in root and (not root["results"] or root.get("receiver") is not None)


def guarded_call(statements, nodes):
    """The sole call behind a final if, with no else and no other statements."""
    if not statements:
        return None
    last = statements[-1]
    # The checker can wrap a final void statement in a return.
    if last["kind"] == 33 and last["first"] >= 0:
        last = nodes[last["first"]]
    if last["kind"] != 27 or last["next"] != -1 or last["third"] != -1 or last["right"] < 0:
        return None
    block = nodes[last["right"]]
    if block["kind"] != 11 or block["first"] < 0:
        return None
    call = nodes[block["first"]]
    return call["id"] if call["kind"] == 20 and call["next"] == -1 else None


def loop_limits(functions, observed, lengths, texts=()):
    """Return the limits of the root and of each callee with loops, or None without such loops.

    `observed` maps [slot, field] of a table in the root's records to its
    parameter, and `lengths` maps the position of a slice to its kind,
    "rows" or "bytes", and its parameter. Each limit is given in terms of
    these parameters. The tables in `texts` hold bytes.
    A callee may only use tables of the record it shares with the root.
    """
    if not any("loops" in f for f in functions):
        return None
    root = functions[0]
    # Loops that only read can also stand in the checked function of a record
    # procedure. Its runner copies them by the same limits.
    effect = root.get("emission") or {}
    if effect.get("steps") is True:
        root = {k: v for k, v in root.items() if k != "emission"}
        functions = [root, *({k: v for k, v in f.items() if k != "emission"} for f in functions[1:])]
        # A called function without a loop needs no limit, whatever else it does.
        functions = [root, *(f if f.get("loops") else {"root": f["root"]} for f in functions[1:])]
    # A byte writer can compute a word with a bounded read-only query.
    # Only the query has a loop. The other helpers append to the one
    # output buffer, including the writer with its own proof.
    if root.get("writer") and "position" in root["writer"] and any(
            f.get("known") and f.get("writer") for f in functions[1:]):
        require(root.get("loops") and all(set(loop) == {"callee"} for loop in root["loops"])
                and all(not f.get("writer") for f in functions[1:] if "loops" in f),
                "a loop may compute a writer argument but may not write")
        functions = [{k: v for k, v in f.items() if k != "writer"} for f in functions]
        root = functions[0]
    # A query that calls itself up to a limit has a limit for its loop too.
    # It needs a caller, whose "walk" names the table of that limit.
    recursive = [f for f in functions[1:] if "deep" in f]
    other = {"loops", *OTHER_RUNNERS} - {"deep", "walk", "reference"}
    require(not any(f.get(k) is not None and f.get(k) is not False for f in recursive for k in other),
            "expected a read-only recursive query without other limits")
    functions = [f for f in functions if f not in recursive]
    if recursive:
        functions[0] = {k: v for k, v in root.items() if k != "walk"}
    # The number of a field or table can be zero, which equals False.
    require(not any(f.get(k) is not None and f.get(k) is not False for f in functions for k in OTHER_RUNNERS),
            "expected a read-only query without another kind of loop")

    def limit(item, own, depth=0):
        require(isinstance(item, list) and item and depth < DEPTH, "invalid limit")
        kind, *args = item
        if kind == "literal":
            require(len(args) == 1 and natural(args[0]) and args[0] <= LITERAL, "invalid literal")
            return "literal", args[0]
        if kind == "sum":
            require(len(args) == 2, "invalid sum")
            return "sum", limit(args[0], own, depth + 1), limit(args[1], own, depth + 1)
        if kind == "rows":
            require(len(args) == 2 and all(map(natural, args)), "invalid table")
            require(own is None or own == args[0], "a callee needs a table of the record it shares with its caller")
            at = (args[0] if own is None else root["slots"][0], args[1])
            require(at in observed, "the table is not an input")
            return "bytes" if observed[at] in texts else "rows", observed[at]
        require(kind == "length" and len(args) == 1 and natural(args[0]), "unknown limit")
        require(own is None and args[0] in lengths, "the slice is not an input of the query")
        return lengths[args[0]]

    def tree(items, own, depth=0):
        require(isinstance(items, list) and depth < DEPTH, "invalid list of loops")
        out = []
        for item in items:
            if isinstance(item, dict) and set(item) == {"fill"}:
                require(own is None and not depth and out and natural(item["fill"]) and effect.get("steps") is True
                        and effect.get("fits") == [item["fill"]] and all(k != "fill" for k, _ in out),
                        "invalid fill loop")
                out.append(("fill", item["fill"]))
                continue
            if isinstance(item, dict) and set(item) == {"callee", "literal"}:
                require(own is None and natural(item["callee"]) and item["callee"] in roots, "expected a literal call in the root")
                width = limit(["literal", item["literal"]], None)
                out.append(("literal-call", (item["callee"], width)))
                continue
            if isinstance(item, dict) and set(item) == {"callee"}:
                require(item["callee"] in roots, "unknown callee")
                out.append(("callee", item["callee"]))
                continue
            require(isinstance(item, dict) and {"limit", "loops"} <= set(item) <= {"limit", "loops", "bound"}, "invalid loop")
            # The bound restates the limit of a callee's loop over a slice for the checked function.
            require("bound" not in item or own is not None, "a bound outside a callee")
            count = limit(item["bound"], None) if "bound" in item else limit(item["limit"], own)
            out.append((count, tree(item["loops"], own, depth + 1)))
        return out

    callees, roots = {}, [f["root"] for f in functions[1:]]
    for f in functions[1:]:
        if f.get("loops"):
            # One of the two can borrow the record read-only.
            shared = (f.get("projected") and root.get("projected") and f["slots"]
                      and f["projected"]["element"] == root["projected"]["element"])
            callees[f["root"]] = tree(f["loops"], f["slots"][0] if shared else -1)
        else:
            require("loops" not in f or f["loops"] == [], "invalid list of loops")
    return tree(root.get("loops", []), None), callees


def source_shape(loops, copied):
    """The nesting of the loops in the evidence of a function.

    `copied` holds the loops of each callee that is copied into its callers.
    """
    out = []
    for item in loops:
        if "callee" in item:
            out += copied.get(item["callee"], [])
        elif "fill" in item:
            out.append([])
        else:
            out.append(source_shape(item["loops"], copied))
    return out


def compiled_shape(code):
    """The nesting of the loops in one decoded function, without its callees."""
    root = []
    # Each open constructor holds the list for its loops and the list to use
    # after its first argument, which for a loop is its body.
    stack = [(root, root)]
    for token in re.findall(r"W\.Loop\{|\{|\}|,", code):
        here, after = stack[-1]
        if token == "W.Loop{":
            body = []
            here.append(body)
            stack.append((body, here))
        elif token == "{":
            stack.append((here, here))
        elif token == "}":
            stack.pop()
        else:
            stack[-1] = after, after
    require(len(stack) == 1, "unbalanced code")
    return root


def local_width(code):
    """The number of locals that one decoded function uses, without its callees.

    Too small a number can only lose an answer, like a limit.
    """
    return max((int(i) + 1 for i in re.findall(r"W\.(?:Get|Set|Tee|Ones64)\{([0-9]+)n\}", code)), default=0)


def own_loops(entry):
    """Test whether a captured function has a loop of its own, not only calls of functions with loops."""
    return any("callee" not in item for item in entry.get("loops", ()))


def loop_writer(functions):
    """Test whether a captured function that returns nothing has a loop. Its loop can change the record."""
    return any(own_loops(fn) and not fn["results"] and fn["reference"] is None for fn in functions)


def write_limits(target, limits, callees, *, call, number, plus):
    """Write the last three arguments of W.looped: the width, W.Trips and W.Callees.

    `target` binds the compiled functions to the callees in the evidence.
    It also counts the loops of each callee that was copied into its callers.
    Such a loop has the limit of the callee, or is kept if there is none.
    `call(name, *args)` builds a constructor of Wasm.bend or a function of
    Semantics.bend, `number(n, term)` the sum of a literal and a term or
    None, and `plus` the sum of two terms.
    """
    def limit(item):
        kind, *args = item
        if kind == "literal":
            return number(args[0], None)
        if kind == "sum":
            return plus(limit(args[0]), limit(args[1]))
        return number(1, call({"rows": "S.rows", "bytes": "S.count"}[kind], f"input{args[0]}"))

    def trips(items):
        if not items:
            return call("W.NoTrips")
        (count, inside), *rest = items
        if count == "fill":
            return call("W.Kept", trips(rest))
        if count == "literal-call":
            root, width = inside
            if root not in copied:
                return trips(rest)
            # Each copied comparison consumes one flat loop in the
            # original order. A non-inlined call keeps its shared limit.
            scans = callees.get(root)
            require(scans and len(scans) == copied[root] and all(
                    tag == "callee" and copied.get(child) == 1 and len(callees.get(child, [])) == 1
                    and not callees[child][0][1] for tag, child in scans), "expected copied text scans")
            budget = ("sum", width, ("literal", 1))
            return trips([(budget, []) for _ in scans] + rest)
        if count == "callee":
            if inside not in copied:
                return trips(rest)
            if inside in callees:
                return trips([*callees[inside], *rest])
            out = trips(rest)
            for _ in range(copied[inside]):
                out = call("W.Kept", out)
            return out
        return call("W.Trip", limit(count), trips(inside), trips(rest))

    copied = dict(target["copied"])
    listed = call("W.NoCallee")
    for index, root, locals_ in reversed(target["callees"]):
        group = call("W.Groups", number(index & 127, None), number(index >> 7, None))
        listed = call("W.Callee", group, number(locals_, None), trips(callees[root]), listed)
    return number(target["width"], None), trips(limits), listed
