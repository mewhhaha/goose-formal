"""Identify the runtime helpers of a compiled module by their code.

The compiler adds helpers that no source function describes. Their bodies
are the same in every module, apart from the indices of the functions they
call and the addresses of their messages. With both named by what they
stand for, each helper has one of the texts whose digests are listed here.
"""

import re

from .kernel import digest
from .layout import expect
from .linkage import direct_calls

CONST, CALL = 0x41, 0x10
ABORT = f"import {(b'goose', b'abort', (bytes([0x7f] * 3), b''))}"
# Digests by signature, local variables, export name and code. A new
# compiler version that changes a helper needs a review of the change.
KNOWN = {
    "1747d1b49af883f2ff91ffccfbe21df9f944423da339ce63bed1c24116999da3": "$allocate",
    "77cc7e11641c3aab7f1b5f5fd184f902e2387ab636036814f74dae09e9f764cc": "$allocate_scratch",
    "54d6da074cb14fe6413fefb76bdc59419d2d2497beb0732aca52119a18d58944": "$append_image",
    "812f05136d5d4bb22913988db0ee45880aece6d7c4743c95c5feee2b8ec13742": "$append_image_inline",
    "904732de9edd3ee3f60f5b5eabc3e8f90213235d8eee2a440e7bd419e6a709fb": "$append_pages",
    "7309f49d6514c42719bdf58f4195e192704fdec90bf665a1b19da5233b6740e4": "$append_pages_shared",
    "3bc777ca4699b2e7a0e6fe3d0416df806d026a903011e9d2a6f98528b01f75ce": "$append_uleb",
    "bf24cf93069a12a9562b50f0fc516f6f7264adc84a36b9580d83fcf03258d3ae": "$copy_from_pages",
    "1951dee4cfde7b460c7b3545a228e33590cde85fd9a9d0a9fe6c2a869fe885b8": "$copy_pages",
    "7a84e6b25a68dc7612cc7b34166be43cc70e5da5e233560bd8116d1dbabedfce": "$copy_to_pages",
    "8ca3cf85bda0eb0216e88771f27c886e99d212a9fc4ca1687ebd46c3b361c7d1": "$forward",
    "58cae8408461e5b60beae1c26289ee5776b1e897c50b90587ea976b3c7437298": "$map_pages",
    "702be882909455c8d8b6bdecc453ba3c3d7da3d80b37db20c8221579a45ac6f1": "$read_image",
    "5a4f8877fbae6afb749abd43b08c935e80f47b4d5e2f536292ba5a6ab4f96b98": "$read_image_pages",
    "69b9e15be8c64732a1ca5466e259df7c03d3ab4e422a36d42686df9742d49906": "$reserve",
    "61b3d8c6f5616d3d110156decae8ddf549bf1753af4f6a21aa60d32d3ce16d0c": "$resolve",
    "f5bee36490195deb321201379e0a52c8db755160930d6b7b1bb25a8b293dadfb": "$resolve_pages",
    "b93e049a97ca4e974e813964c295cdf3149ef14035b8017914922b3cc693895f": "$resolve_slice",
    "cbb7123d859ffef5a866d79c17c16e40693d56c0b33caee426ee833512655c1d": "$store_length",
    "c6a9dc43f0ca2da78e82a1e5af085c2a8534d1349cc3322f0ed264d141b90baa": "$truncate",
}
# Every way to fail has its own helper, which takes the source line.
FAILURE = re.compile(re.escape(repr(((b"\x7f", b""), [], []))) + r"\naddress of (.*)\nits length\n2000\ncall " + re.escape(ABORT) + r"\n00\n0b")


def constant(code, start, end):
    """Read the signed operand of an i32.const as an address or a length."""
    expect(code[start] == CONST, "computed message in a runtime helper")
    operand = code[start + 1:end]
    expect(len(operand) <= 5 and not operand[-1] & 0x40, "negative address or length in a runtime helper")
    return sum((x & 127) << 7 * n for n, x in enumerate(operand))


def message(segments, address, length):
    """Read a text from initial memory, where no two segments may share a part of it."""
    found = [(base, data) for base, data in segments if base < address + length and address < base + len(data)]
    expect(len(found) == 1, "message of a runtime helper is not in one data segment")
    (base, data), = found
    expect(base <= address and address + length <= base + len(data), "message of a runtime helper is cut off")
    return data[address - base:address - base + length]


def text(binary, segments, index, label):
    """Describe a helper without its callees' indices and message addresses."""
    body, signature, info = binary.body(index)
    code, start = body.data, body.i
    starts = []
    calls = iter(direct_calls(code, start, len(code), starts))
    spans = list(zip(starts, [*starts[1:], len(code)]))
    parts = [repr((signature, info["local_groups"], sorted(binary.exports.get(index, ()))))]
    ops = []
    for at, end in spans:
        if code[at] != CALL:
            ops.append(code[at:end].hex())
            continue
        callee = label(next(calls))
        # abort takes the address and length of a text and a line, which here
        # is always a single instruction.
        if callee == ABORT:
            expect(len(ops) >= 3, "abort without a message in a runtime helper")
            address, length = (constant(code, *spans[len(ops) - n]) for n in (3, 2))
            ops[-3:-1] = [f"address of {message(segments, address, length)!r}", "its length"]
        ops.append(f"call {callee}")
    return "\n".join(parts + ops)


def check(binary, helpers):
    """Require every function outside the source to be a known helper, once."""
    segments = list(binary.active_segments())
    names, active = {}, set()

    def label(index):
        if index < binary.imported:
            return f"import {binary.function_imports[index]}"
        return name(index)

    def name(index):
        if index not in names:
            expect(index in helpers and index not in active, "unexpected call in a runtime helper")
            active.add(index)
            described = text(binary, segments, index, label)
            found = FAILURE.fullmatch(described)
            names[index] = f"fail {found[1]}" if found else KNOWN.get(digest(described.encode()))
            expect(names[index] is not None, f"unknown runtime helper {index}")
        return names[index]

    for index in helpers:
        name(index)
    expect(len(set(names.values())) == len(names), "two copies of one runtime helper")
    # These follow a list of moved regions or a table of mapped pages, which
    # both start empty.
    found = set(names.values())
    if found & {"$forward", "$resolve"}:
        binary.check_globals(12, (11,))
    if found & {"$resolve_pages", "$map_pages"}:
        binary.check_globals(9, (5, 6, 8))
    return names
