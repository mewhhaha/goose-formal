"""Identify the runtime helpers of a compiled module by their code.

The compiler adds helpers that no source function describes. Their bodies
are the same in every module, apart from the indices of the functions they
call and the addresses of their messages. With both named by what they
stand for, each helper has one of the texts whose digests are listed here.
"""

import re

from .kernel import digest
from .layout import Reader, expect
from .linkage import direct_calls

CONST, CALL = 0x41, 0x10
# Digests by signature, local variables, export name and code. A new
# compiler version that changes a helper needs a review of the change.
KNOWN = {
    "1747d1b49af883f2ff91ffccfbe21df9f944423da339ce63bed1c24116999da3": "$allocate",
    "0c70fb0cffb144372132ee05c451e25d008321d22bd084530353de36574922a6": "$append",
    "444debae24bcd2c6c3d35eef61758325ae12be40e80687d893fd1c3e735cc7e1": "$append_image",
    "8f1e4cb85e47a68f166d71f7c51307d283ea2cd28ad2e56376897a9f775d5750": "$append_uleb",
    "7a84e6b25a68dc7612cc7b34166be43cc70e5da5e233560bd8116d1dbabedfce": "$copy_from_pages",
    "1951dee4cfde7b460c7b3545a228e33590cde85fd9a9d0a9fe6c2a869fe885b8": "$copy_pages",
    "bf24cf93069a12a9562b50f0fc516f6f7264adc84a36b9580d83fcf03258d3ae": "$copy_to_pages",
    "8ca3cf85bda0eb0216e88771f27c886e99d212a9fc4ca1687ebd46c3b361c7d1": "$forward",
    "58cae8408461e5b60beae1c26289ee5776b1e897c50b90587ea976b3c7437298": "$map_pages",
    "81aa6c41317da847a574b99e3d0793035cfebbc53f08e5d76cd59d2ebdce7063": "$read_image",
    "0584210d9c3a4a6b46fb11de371225d3fb62dd9ad154f4e925f773b01bc19494": "$read_pages",
    "bbfde171fd788bd3b9385ceaa456fd5ba4b74bfd453777fecc22cbd7a704d999": "$reserve",
    "61b3d8c6f5616d3d110156decae8ddf549bf1753af4f6a21aa60d32d3ce16d0c": "$resolve",
    "f5bee36490195deb321201379e0a52c8db755160930d6b7b1bb25a8b293dadfb": "$resolve_pages",
    "b93e049a97ca4e974e813964c295cdf3149ef14035b8017914922b3cc693895f": "$resolve_slice",
    "c6a9dc43f0ca2da78e82a1e5af085c2a8534d1349cc3322f0ed264d141b90baa": "$truncate",
}
# Every way to fail has its own helper, which takes the source line.
FAILURE = re.compile(re.escape(repr(((b"\x7f", b""), [], []))) + r"\naddress of (.*)\nits length\n2000\ncall import abort\n00\n0b")


def constant(code, start, end):
    """Read the operand of an i32.const as an address or a length."""
    if code[start] != CONST:
        return None
    reader = Reader(code[start + 1:end])
    value = reader.u32()
    expect(reader.i == end - start - 1, "constant of a runtime helper is too long")
    return value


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
        # abort and write take the address and length of a text and one more
        # operand, which here is always a single instruction.
        if callee == "import abort":
            expect(len(ops) >= 3, "abort without a message in a runtime helper")
            address, length = (constant(code, *spans[len(ops) - n]) for n in (3, 2))
            expect(address is not None and length is not None, "computed message in a runtime helper")
            found = [data[address - base:address - base + length] for base, data in segments
                     if base <= address and address + length <= base + len(data)]
            expect(len(found) == 1, "message of a runtime helper is not in one data segment")
            ops[-3:-1] = [f"address of {found[0]!r}", "its length"]
        ops.append(f"call {callee}")
    return "\n".join(parts + ops)


def check(binary, helpers):
    """Require every function outside the source to be a known helper, once."""
    segments = list(binary.active_segments())
    names, active = {}, set()

    def label(index):
        if index < binary.imported:
            return f"import {binary.function_imports[index][1].decode()}"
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
    return names
