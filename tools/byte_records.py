"""Validate the cg_byte_record entry condition and populated memo slots."""
from dataclasses import dataclass

from tools.layout_witness import REF, STRUCT, N_STRUCT, PAD, ROOT, integer, require


@dataclass(frozen=True)
class Decision:
    active: bool
    answer: bool
    fields: int


def inspect(types, nodes):
    """Check all valid IDs, including the full chain after any early hit.

    The body uses Type.first, which can differ from the declaration's
    first child. A field type outside the table is a failed scalar test.
    """
    require(0 < len(types) < (1 << 31), "bad type table size")
    used = set()

    def node(i):
        require(0 <= i < len(nodes), f"missing node {i}")
        row = nodes[i]
        require(row["id"] == i and integer(row["flags"], 64) and
                all(integer(row[k], 32) for k in ("kind", "type_id", "next")), f"malformed node {i}")
        used.add(i)
        return row

    for i, t in enumerate(types):
        require(t["id"] == i and all(integer(t[k], 64) for k in
                ("declaration", "first", "storage", "length_storage", "kind")), f"malformed type {i}")

    decisions = []
    for i, t in enumerate(types):
        if i < 13:
            decisions.append(Decision(False, False, 0))
            continue
        decl = node(t["declaration"]) if t["declaration"] >= 0 else None
        root = decl is not None and decl["kind"] == N_STRUCT and bool(decl["flags"] & ROOT)
        j = t["first"]
        seen = set()
        encoded = False
        while j >= 0:
            require(j not in seen, f"cyclic chain for type {i}")
            seen.add(j)
            field = node(j)
            ty = field["type_id"]
            if not field["flags"] & PAD and 0 <= ty < len(types):
                item = types[ty]
                encoded |= item["storage"] == 1 or (item["kind"] == REF and item["length_storage"] == 0)
            j = field["next"]
        active = t["kind"] == STRUCT
        decisions.append(Decision(active, active and not root and encoded, len(seen)))
    return decisions, used


def verify(decisions, memos):
    """Return all usable slots. An unrelated key is a miss even with the presence bit set."""
    require(len(memos) == len(decisions), "wrong memo count")
    hits = set()
    for i, (decision, word) in enumerate(zip(decisions, memos)):
        require(integer(word, 64), f"invalid signed memo {i}")
        if decision.active and (word >> 16) == i + 1 and word & 1:
            require(bool(word & 2) == decision.answer, f"stale byte record {i}")
            hits.add(i)
    return hits
