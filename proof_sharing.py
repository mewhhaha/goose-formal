"""Write the answer of each known call once in a proof that compares many of them.

The record that a call returns holds the record before it in every field,
and the next call reads each field. Bend's comparison of two terms opens a
definition again at every place that mentions it, so each further call
multiplies the work by the number of fields. Bend does remember that two
bound variables have the same value. So bind each answer to a variable, and
pass the variable to the definitions that read it.

    def part5(+p0: Rows) -> S.Atom:            def part5_(+p0: Rows, +seen4: S.Atom) -> S.Atom:
      S.Field{0n, rows(part4(p0)), ...}          S.Field{0n, rows(seen4), ...}

                                               def part5(+p0: Rows) -> S.Atom:
                                                 +seen1 = part1(p0)
                                                 +seen4 = part4_(p0, seen1)
                                                 part5_(p0, seen4)

The laws stay as they are, and every name still stands for the same term.
Nothing here is trusted. A wrong name only makes the kernel reject a proof.
"""

import re

RECALL, FIELD = "S.recall(", "S.Field{"
TYPES = ("S.Value", "S.Atom", "G.Env", "List<&2,List<&2,Nat>>", "List<&2, List<&2, Nat>>",
         "List<&2,Nat>", "List<&2, Nat>", "Nat", "Bool", "Cmp")
DEFINITION = re.compile(rf"^def (\w+)\((.*?)\) -> ({'|'.join(map(re.escape, TYPES))}):\n  ([^\n]*)\n(?! )", re.M)
USE = re.compile(r"(?<![\w.])(\w+)\(([^()]*)\)")
CALL = re.compile(r"(?<![\w.])(\w+)\(")
BINDER = re.compile(r"\+?(\w+): ((?:[^,<]|<(?:[^<>]|<[^<>]*>)*>)*)")
TAKEN = re.compile(r"(?m)^def (?:seen\d+|answered\d+|\w+_)\(|\+?\b(?:seen|answered)\d+\b")
# With fewer uses to follow or fewer answers, Bend compares the plain text in seconds.
MANY, ANSWERS = 1500, 10


def binders(text):
    return {m[1]: m[2].strip() for m in BINDER.finditer(text)}


def closing(text, start):
    """The position behind the bracket that closes the one at `start`."""
    depth = 0
    for at in range(start, len(text)):
        depth += (text[at] in "({[") - (text[at] in ")}]")
        if not depth:
            return at + 1
    raise ValueError("a bracket stays open")


class Definitions:
    """The one-line definitions of a script, each listed before its uses."""

    def __init__(self, script):
        self.script = script
        self.found = {m[1]: m for m in DEFINITION.finditer(script)}
        self.params = {name: list(binders(m[2])) for name, m in self.found.items()}
        self.uses = {name: list(dict.fromkeys(u[1] for u in USE.finditer(m[4]) if self.plain(u))) for name, m in self.found.items()}
        self.answers = {name for name, m in self.found.items()
                        if m[4].startswith(RECALL) and closing(m[4], len(RECALL) - 1) == len(m[4])}

    def plain(self, use):
        """Whether a use passes on the parameters under their own names."""
        return use[1] in self.found and [x.strip() for x in use[2].split(",")] == (self.params[use[1]] or [""])

    def asked(self):
        """The definitions with a use that doesn't pass on their parameters, or outside all of them."""
        found, last = set(), 0
        for m in self.found.values():
            found |= {c[1] for c in CALL.finditer(self.script, last, m.start())}
            last = m.end()
            plain = {u.start() for u in USE.finditer(m[4]) if self.plain(u)}
            found |= {c[1] for c in CALL.finditer(m[4]) if c.start() not in plain}
        return found | {c[1] for c in CALL.finditer(self.script, last)}

    def paths(self):
        """The most uses that a comparison follows below one definition."""
        sizes = {}
        for name, uses in self.uses.items():
            sizes[name] = 1 + sum(sizes.get(u, 1) for u in uses)
        return max(sizes.values(), default=0)


def named(script):
    """Define every answer, and every record in a statement or proof that reads more than one."""
    blocks = re.split(r"(?m)^(?=def )", script)
    known, out, count = {}, [], 0
    definitions = Definitions(script)
    defined = set(definitions.found)
    for name, m in definitions.found.items():
        if name in definitions.answers:
            known.setdefault(m[4], (f"{name}({', '.join(definitions.params[name])})", binders(m[2])))
    for block in blocks:
        head = re.match(r"def [\w.]+\((.*?)\) ->", block, re.S)
        if not head or (RECALL not in block and FIELD not in block):
            out.append(block)
            continue
        types, own, new = binders(head[1]), DEFINITION.match(block), []

        def name(text):
            nonlocal count
            if text not in known or not known[text][1].items() <= types.items():
                free = set(re.findall(r"(?<![.\w])(?:_|[a-z]\w*)\b(?![\w(])", text))
                free |= {c[1] for c in CALL.finditer(text)} - defined
                if not free <= types.keys():
                    # A motive's hole or a bound variable has no name outside.
                    return text
                params = [p for p in types if p in free]
                known[text] = f"answered{count}({', '.join(params)})", {p: types[p] for p in params}
                new.append(f"def answered{count}({', '.join(f'+{p}: {types[p]}' for p in params)}) -> S.Atom:\n  {text}\n\n")
                defined.add(f"answered{count}")
                count += 1
            return known[text][0]

        def rewritten(text, opening, wanted, whole=False):
            done, at = [], 0
            while (start := text.find(opening, at)) >= 0:
                end = closing(text, start + len(opening) - 1)
                part = text[start:end]
                if not wanted(part) or whole and (start, end) == (0, len(text)):
                    done.append(text[at:start + 1])
                    at = start + 1
                    continue
                if opening == RECALL:
                    part = opening + rewritten(part[len(opening):], opening, wanted)
                done += [text[at:start], name(part)]
                at = end
            return "".join(done) + text[at:]

        start, end = own.span(4) if own else (0, len(block))
        body = rewritten(block[start:end], RECALL, lambda part: True, bool(own))
        if not own:
            body = rewritten(body, FIELD, lambda part: sum(c[1] in defined for c in CALL.finditer(part)) > 1)
        out += [*new, block[:start], body, block[end:]]
    return "".join(out)


def bound(script):
    """Pass each answer to the definitions that read it."""
    all_ = Definitions(script)
    order = {name: i for i, name in enumerate(all_.found)}
    seen = {}
    for name, uses in all_.uses.items():
        read = {}
        for use in uses:
            read |= {use: None} if use in all_.answers else dict.fromkeys(seen.get(use, ()))
        seen[name] = list(read)
    variable = lambda name: f"seen{order[name]}"

    def call(name):
        return f"{name}{'_' if seen[name] else ''}({', '.join([*all_.params[name], *map(variable, seen[name])])})"

    def reading(use):
        if not all_.plain(use):
            return use[0]
        return variable(use[1]) if use[1] in all_.answers else call(use[1])

    def below(name):
        found, waiting = set(), list(seen[name])
        while waiting:
            if (answer := waiting.pop()) not in found:
                found.add(answer)
                waiting += seen[answer]
        return sorted(found, key=order.get)

    # Statements and proofs use the first names.
    asked, outside, last = all_.asked(), [], 0
    for m in all_.found.values():
        outside.append(script[last:m.start()])
        last = m.end()
    outside.append(script[last:])
    out = [outside[0]]
    for (name, m), rest in zip(all_.found.items(), outside[1:]):
        if not seen[name]:
            out += [m[0], rest]
            continue
        extra = "".join(f", +{variable(a)}: S.Atom" for a in seen[name])
        out.append(f"def {name}_({m[2]}{extra}) -> {m[3]}:\n  {USE.sub(reading, m[4])}\n")
        if name in asked:
            values = "".join(f"  +{variable(a)} = {call(a)}\n" for a in below(name))
            out.append(f"\ndef {name}({m[2]}) -> {m[3]}:\n{values}  {call(name)}\n")
        out.append(rest)
    return "".join(out)


def shared(script):
    """The script with each answer written once, if its comparisons are long enough to need it."""
    if RECALL in script and not TAKEN.search(script):
        found = Definitions(script)
        if len(found.answers) >= ANSWERS and found.paths() > MANY:
            return bound(named(script))
    return script
