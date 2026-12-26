"""The loop that writes the digits of a number, in a proof of a function with other loops.

Its ten rounds each end or go on. A run through all of them for a number that
is not known is long, and it comes again on every path of the caller. The
search keeps such a loop as one term, and so it does with the compiled writer.
An equation then gives the bytes. Both sides get the same term for them.
"""

from proof_terms import Term, Unsupported

STEP, BIND, SET = ".Goose_3a_Step", ".Goose_3a_Bind", ".Wasm_3a_SetAt"
GOOD, WORD, BUFFER = ".Semantics_3a_Good", ".Semantics_3a_Word", ".Semantics_3a_Buffer"
ENCODED = "Leb.encode"
ROUNDS = 10
MODULES = (("LebWrite", "LW"), ("Leb", "Leb"), ("LebMachine", "LM"), ("LebAlone", "Alone"), ("LebWord", "Written"), ("Immediate", "IM"), ("Digits", "Digits"))


def number(n):
    return Term("#", (n,))


def tree(name, *args):
    return Term(".Goose_3a_" + name, args)


def one_round(out, state, byte):
    """The body of the loop in wb_u, for its three locals."""
    def binary(op, width, left, right):
        return tree("Binary", Term(".Semantics_3a_" + op, (number(width),) if width else ()), left, right)

    text, rest, digit = (tree("Name", number(slot)) for slot in (out, state, byte))
    zero = tree("Integer", number(0))
    low = tree("CheckedNarrow", number(8), binary("BitAnd", 64, rest, tree("Integer", number(127))))
    marked = tree("If", binary("Ne", None, rest, zero), binary("BitOr", 8, digit, tree("Integer", number(128))), digit)
    end = tree("If", binary("Eq", None, rest, zero), tree("Block", tree("Return", text)), tree("Pair", text, rest))
    steps = ((byte, low), (state, tree("Shr", rest, tree("Integer", number(7)))), (byte, marked), (out, tree("Push", text, digit)))
    for slot, value in reversed(steps):
        end = tree("Let", number(slot), value, end)
    return tree("Block", end)


def digit_loop(term):
    """The slots of the buffer and the number, if a tree is this loop with all its rounds."""
    if term.name != STEP:
        return None
    out, state, body, _ = term.args
    if body.name != ".Goose_3a_Block" or body.args[0].name != ".Goose_3a_Let":
        return None
    if body != one_round(out.args[0], state.args[0], body.args[0].args[0].args[0]):
        return None
    for _ in range(ROUNDS):
        if term.name != STEP or term.args[:3] != (out, state, body):
            return None
        term = term.args[3]
    return (out, state) if term.name != STEP else None


def bound(chain, name, slot):
    """The bindings up to a slot, or None."""
    while chain.name == name:
        if chain.args[0] == slot:
            return chain.args[1]
        chain = chain.args[2]
    return None


def source_parts(term):
    """The buffer, the bytes behind it and the number of a source loop that waits."""
    slots = digit_loop(term.args[0])
    if not slots:
        return None
    buffer, value = (bound(term.args[1], BIND, slot) for slot in slots)
    if not buffer or not value or buffer.name != GOOD or value.name != GOOD:
        return None
    if buffer.args[0].name != BUFFER or value.args[0].name != WORD or known(value):
        return None
    return (*buffer.args[0].args, value.args[0].args[0])


def known(value):
    """Whether a value is a number that is written out."""
    return value.name == GOOD and value.args[0].name == WORD and value.args[0].args[0].name == "#"


def compiled_parts(locals_):
    """The buffer's place and bytes, the number and the locals below, for a call of the compiled writer."""
    value, output = (bound(locals_, SET, number(slot)) for slot in (1, 0))
    if not value or not output or value.name not in (".Wasm_3a_Long", ".Wasm_3a_Wide") or value.args[0].name == "#":
        return None
    return (output, value.args[0]) if output.name == ".Wasm_3a_Output" else None


def result(first, more, value):
    """The buffer with the digits behind its bytes."""
    digits = Term(ENCODED, (number(ROUNDS), value))
    return Term(GOOD, (Term(BUFFER, (first, digits if more.name == ".Nil" else Term("Semantics_3a_concat", (more, digits)))),))


def marked(term):
    """The number whose low seven bits a byte carries beside the mark that another byte follows, or None."""
    if term.name != "Bits_3a_disjoin" or term.args[0] != number(64) or term.args[2] != number(128):
        return None
    low = term.args[1]
    return low.args[1] if low.name == "Bits_3a_masked" and low.args[0] == number(64) and low.args[2] == number(127) else None


def shifted(term):
    """A number without its lowest bits, or None."""
    return term if term.name == "Bits_3a_high" and term.args[0].name == "#" else None


def instructions(tree, index):
    """The bodies of the calls of the instruction writer in a source tree, with the slots of its parameters."""
    found, todo, seen = {}, [tree], set()
    while todo:
        term = todo.pop()
        if term in seen or term.name == "#":
            continue
        seen.add(term)
        todo += term.args
        if term.name == ".Goose_3a_Call" and term.args[0] == number(index):
            slots, body = [], term.args[1]
            while len(slots) < 3:
                slots.append(body.args[0])
                body = body.args[2]
            found[body] = slots
    return found


def instruction_parts(term, bodies):
    """The buffer, the opcode and the number of a call of the instruction writer, for a buffer without pending bytes."""
    if term.args[0] not in bodies:
        return None
    buffer, tag, value = (bound(term.args[1], BIND, slot) for slot in bodies[term.args[0]])
    if not all(x and x.name == GOOD for x in (buffer, tag, value)):
        return None
    buffer, tag, value = (x.args[0] for x in (buffer, tag, value))
    if buffer.name != BUFFER or buffer.args[1].name != ".Nil" or tag.name != WORD or value.name != WORD or value.args[0].name == "#":
        return None
    return buffer.args[0], tag.args[0], value.args[0]


def instruction_waits(env, slots):
    """Whether a call of the instruction writer stays as it is: its number isn't known, or its buffer isn't yet."""
    buffer, value = (bound(env, BIND, slots[i]) for i in (0, 2))
    if not buffer or not value or known(value):
        return False
    return buffer.name != GOOD or buffer.args[0].name == BUFFER and buffer.args[0].args[1].name == ".Nil"
