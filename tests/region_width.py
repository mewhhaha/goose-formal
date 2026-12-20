"""Compare the optimized cc_region_width with a ranked table and cache oracle."""
import ctypes
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import layout_witness as L
from trusted import layout
from trusted.kernel import digest
from layouts import examples, packed, reject

VALID = 1 << 20
COLD = (-1, 0xffffffff, -1)
KEEP = 0xa0040000


def ranked(rows, ranks):
    # Check every occurrence, including shared children and the wide tuples
    # outside the fresh-layout witness's signed i32 result range.
    for i, (row, rank) in enumerate(zip(rows, ranks, strict=True)):
        if not 0 <= rank < len(rows) or any(ranks[j] >= rank for j in row.edges()):
            raise ValueError(f"non-decreasing rank at {i}")


def cases(work):
    types, nodes, _, _ = examples()
    grow, = (t["id"] for t in types if t["kind"] == L.ARRAY and t["array_kind"] == L.GROW
             and t["element"] == L.U8)

    def add(kind, children=(), **kwargs):
        first = -1
        for child in reversed(children):
            index = len(nodes)
            nodes.append(dict(id=index, kind=4, flags=L.PAD if child is None else 0,
                              next=first, first=-1, type_id=grow if child is None else child))
            first = index
        decl = -1
        if kind in (L.STRUCT, L.ENUM):
            decl = len(nodes)
            nodes.append(dict(id=decl, kind=5 if kind == L.STRUCT else 6, flags=0,
                              next=-1, first=first, type_id=-1))
        index = len(types)
        types.append(dict(types[0], id=index, kind=kind, first=first, declaration=decl, **kwargs))
        return index

    add(L.ARRAY, array_kind=L.LIMITED, count=3, element=L.U8)
    add(L.ARRAY, array_kind=L.SHRINK, element=L.U8)
    pair = add(L.TUPLE, [grow, grow])
    record = add(L.STRUCT, [pair, None, grow, pair])
    choice = add(L.ENUM, [grow, record, pair], length_storage=2)
    parent = add(L.TUPLE, [choice, pair, choice])
    padded_tuple = add(L.TUPLE, [None])
    padded_variant = add(L.ENUM, [None], length_storage=1)
    rows = L.graph(types, nodes)
    witness = L.build(rows)
    answers = L.verify(types, nodes, witness, [(-1, 0xffffffff, -1, -1)] * len(rows))
    assert [answers[i].region for i in (pair, record, choice, parent)] == [2, 5, 5, 12]

    assert [answers[i].region for i in (padded_tuple, padded_variant)] == [1, 1]

    # Raw Wasm only. The second occurrence of a child sees the cache
    # populated by the first. The final 2^31 miss exceeds the exact source
    # conversion domain and narrows to the signed i32 minimum in Wasm.
    ranks = [w.rank for w in witness]
    wide = pair
    for _ in range(30):
        ranks.append(ranks[wide] + 1)
        wide = add(L.TUPLE, [wide, wide])
    mixed = add(L.TUPLE, [wide, wide, grow])
    ranks.append(ranks[wide] + 1)
    rows = L.graph(types, nodes)
    ranked(rows, ranks)
    reject("non-decreasing rank", ranked, rows, ranks[:-1] + [ranks[wide]])
    field = types[mixed]["first"]
    changed = nodes.copy()
    changed[field] = dict(nodes[field], type_id=mixed)
    reject("non-decreasing rank", ranked, L.graph(types, changed), ranks)
    changed[field] = dict(nodes[field], next=field)
    reject("cycle in fields", L.graph, types, changed)
    reject("stale region", L.cache_ok, record, answers[record], record, VALID, -1, 4)
    packed(work, rows, nodes, set())

    def sequence(ids, initial=None):
        # Count only writes implied by these queries. A warm sibling or
        # unrelated row is never allowed to change just because it is valid.
        cache = [COLD] * len(rows)
        for i, memo in (initial or {}).items():
            L.cache_ok(i, answers[i], memo[0], memo[1], -1, memo[2])
            cache[i] = memo

        def flags(i):
            return cache[i][1] if cache[i][0] == i else 0

        def size(i):
            if flags(i) & 3:
                return
            row = rows[i]
            if row.kind == L.STRUCT or row.kind == L.ENUM and row.flags & L.VARIABLE:
                for f in row.fields:
                    if not f.padding:
                        size(f.child)
            cache[i] = (i, flags(i) | (answers[i].size_class + 1), cache[i][2])

        def width(i):
            if not 0 <= i < len(rows):
                return 0
            if flags(i) & VALID:
                return cache[i][2]
            row = rows[i]
            # Extra wide rows are tuples, so they never use a size query
            # and never classify as an image.
            image = i < len(answers) and answers[i].image
            if not flags(i) & 12:
                if row.kind in (L.STRUCT, L.ENUM):
                    size(i)
                cache[i] = (i, flags(i) | (8 if image else 4), cache[i][2])
            if image:
                result = 1
            elif row.kind == L.ARRAY:
                result = int(row.array_kind not in (L.FIXED, L.VAR, L.LIMITED))
            else:
                children = [width(j) for j in row.edges()]
                result = max([0, *children]) if row.kind == L.ENUM else sum(children)
            if i < len(answers):
                assert result == answers[i].region
            assert L.integer(result, 64)
            cache[i] = (i, flags(i) | VALID, ctypes.c_int32(result).value)
            return result

        steps = []
        for key in ids:
            before = cache.copy()
            result = width(key)
            writes = [[i, *m] for i, m in enumerate(cache) if m != before[i]]
            steps.append([str(key), str(result), writes])
        return dict(initial=[[i, *v] for i, v in (initial or {}).items()], steps=steps)

    plans = [sequence([-1, -(1 << 63), len(rows), 1 << 32, (1 << 63) - 1])]
    for i in range(len(answers)):
        plans.append(sequence([i, i]))
        plans.append(sequence([i, i], {i: (i, KEEP, -7)}))
    plans.append(sequence([parent, record, choice, pair], {
        parent: (parent, KEEP, -11),
        choice: (choice, KEEP | 4, -12),  # image false
        pair: (pair, KEEP | VALID, 2),   # ready width
        record: (record, KEEP | 3, -9),  # known size class 2
    }))
    for ids, expected in [
        ([wide, wide, mixed, mixed], [2**31, -2**31, 1 - 2**32, 1]),
        ([mixed, mixed, wide], [1, 1, -2**31]),
    ]:
        plan = sequence(ids)
        assert [int(answer) for _, answer, _ in plan["steps"]] == expected
        plans.append(plan)
    return plans


def check(path):
    folder = path if path.is_dir() else path.parent
    manifest = folder / "module.json"
    archive = json.loads(manifest.read_bytes()) if manifest.exists() else None

    def read(name, key):
        data = (folder / name).read_bytes()
        if archive is not None:
            assert archive["optimization"] == 2 and digest(data) == archive[key], name
        return data

    raw = read("Module.wasm", "wasm_sha256")
    binary = layout.layout(raw)
    if (folder / "receipt.json").exists():
        receipt = json.loads((folder / "receipt.json").read_bytes())
        assert receipt["function"] == "cc_region_width" and receipt["wasm"]["optimization"] == 2
        assert digest(raw) == receipt["artifacts_sha256"]["Module.wasm"]
        _, signature, body = binary.body(receipt["wasm"]["function_index"])
        for key in ("instruction_offset", "end_offset"):
            assert body[key] == receipt["wasm"][key]
    else:
        stats = json.loads(read("Stats.json", "stats_sha256"))
        indices = layout.checked_indices(json.loads(read("Checked.json", "ir_sha256")), binary, stats)
        entry, = (e for e in stats["function_names"] if e["name"] == "cc_region_width")
        assert Path(entry["source"]).name == "codegen_c_storage.goose"
        _, signature, body = binary.body(indices[entry["id"]])
    assert signature == (b"\x7f\x7e", b"\x7e")
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as tmp:
        plans = cases(Path(tmp))
        config = dict(body=body, wasm_sha256=digest(raw), plans=plans)
        subprocess.run(["node", Path(__file__).with_suffix(".mjs"), folder / "Module.wasm", tmp],
                       input=json.dumps(config), text=True, check=True, timeout=90)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
