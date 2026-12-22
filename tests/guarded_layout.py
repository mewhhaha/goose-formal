"""Exercise guarded layout scans in an optimized compiler, batch or member receipt."""
from functools import cache
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import layout_witness as L
from trusted import layout
from trusted.kernel import VERDICT, digest
from layouts import packed, reject

SIZE, IMAGE, SELF, FLAT, RELATIVE, FIXED, PREFIX, REGION, FRAME, TAIL = 0, 2, 4, 6, 10, 12, 14, 20, 21, 24
NAMES = {SELF: "cc_self_relative_image", FLAT: "cc_flat_relative_image",
         TAIL: "cc_relative_tail_struct", PREFIX: "cc_variable_prefix_frame"}
RUN = "cc_self_run"
ENTRIES = (*NAMES.values(), RUN)
COLD = (-1, 0xffffffff, -1, -1)
KEEP = 0xa0000000


def fixtures():
    types, nodes = [], []
    cases = {bit: {} for bit in NAMES}

    def add(kind, fields=(), *, size=32, tail=False, root=False, **kwargs):
        first = end = -1
        for child in reversed(fields):
            # A skipped field has a valid but unsuitable child. Reading it
            # instead of continuing changes the decision without a trap.
            pad = isinstance(child, tuple)
            nodes.append(dict(id=len(nodes), flags=L.PAD if pad else 0, kind=4, first=-1,
                              next=first, type_id=child[0] if pad else child))
            first = len(nodes) - 1
            if end < 0:
                end = first
        decl = -1
        if kind in (L.STRUCT, L.ENUM):
            decl = len(nodes)
            nodes.append(dict(id=decl, flags=L.ROOT if root else 0, kind=5 if kind == L.STRUCT else 6,
                              first=first, next=-1, type_id=-1))
        i = len(types)
        types.append(dict(dict(id=i, kind=kind, element=-1, count=0, declaration=decl, first=first,
                               flags=0, size=size, array_kind=0, storage=0, length_storage=-1,
                               pool=-1, tail=end if tail else -1), **kwargs))
        return i

    small = add(L.INT, size=4)
    code = add(L.INT, storage=1, size=0)
    boolean = add(L.BOOL, size=1)
    plain = add(L.REF, element=small)
    link = add(L.REF, element=small, length_storage=1)
    empty = add(L.STRUCT)
    byte = add(L.INT, size=1)
    assert byte == L.U8
    text = add(L.ARRAY, element=byte, array_kind=L.VAR)
    other = add(L.ARRAY, element=small, array_kind=L.VAR)
    grow = add(L.ARRAY, element=byte, array_kind=L.GROW)

    def record(fields, **ref):
        own = add(L.REF, element=len(types) + 1, **dict(dict(length_storage=1), **ref))
        return add(L.STRUCT, [own, *fields])

    cell = record([(code,), small, boolean, (plain,), text])
    cases[SELF].update(skip=(cell, True), stop=(record([code, text]), False),
                       trailing_pad=(record([text, (plain,)]), False),
                       text_first=(record([text, small]), False), wrong_byte=(record([other]), False),
                       optional=(record([text], flags=L.OPTIONAL), False),
                       pooled=(record([text], pool=0), False), zero_length=(record([text], length_storage=0), False),
                       foreign=(add(L.STRUCT, [link, text]), False), missing_text=(record([small]), False))

    def pooled(target):
        return add(L.REF, element=target, length_storage=0, pool=1)

    fixed, image, dynamic = map(pooled, (small, text, grow))
    cases[FLAT].update(skip=(add(L.STRUCT, [(plain,), fixed, boolean, image]), True),
                       stop=(add(L.STRUCT, [image, plain, fixed]), False),
                       unfixed=(add(L.STRUCT, [dynamic, fixed]), False),
                       no_pool=(add(L.STRUCT, [code, link]), False),
                       encoded=(add(L.STRUCT, [code, fixed]), True))

    def tail(*fields):
        return add(L.STRUCT, fields, tail=True)

    relative = tail((code,), link, grow)
    run = add(L.ARRAY, element=cell, array_kind=L.GROW)
    shrink = add(L.ARRAY, element=link, array_kind=L.SHRINK)
    cases[TAIL].update(skip=(relative, True), stop=(tail(link, code, small, grow), False),
                       nested=(tail(small, relative), True), no_link=(tail(small, grow), False),
                       self_run=(tail(link, run), False), array_child=(tail(small, shrink), True),
                       root=(add(L.STRUCT, [link, grow], tail=True, root=True), False))

    prefix = add(L.STRUCT, [grow, code, small])
    cases[PREFIX].update(skip=(add(L.STRUCT, [(code,), grow]), False), stop=(prefix, True),
                         nested=(add(L.STRUCT, [small, prefix]), True),
                         variable_enum=(add(L.ENUM, [grow, code], flags=L.VARIABLE, length_storage=1), True),
                         image_only=(add(L.STRUCT, [grow, cell]), False),
                         root=(add(L.STRUCT, [grow, code], root=True), False))
    for tests in cases.values():
        tests.update(empty=(empty, False), scalar=(small, False))
    # For the wrong-kind case, even the unused array tag and element
    # would pass both subsequent tests if the first guard disappeared.
    runs = dict(active=run, stopped=add(L.ARRAY, element=cases[SELF]["stop"][0], array_kind=L.GROW),
                scalar=grow, wrong_kind=add(L.REF, element=cell, array_kind=L.GROW),
                shrink=add(L.ARRAY, element=cell, array_kind=L.SHRINK),
                variable=add(L.ARRAY, element=cell, array_kind=L.VAR), last=add(L.ARRAY, element=cell))
    return types, nodes, cases, runs


def plans(work):
    types, nodes, cases, runs = fixtures()
    rows = L.graph(types, nodes)
    answers = L.verify(types, nodes, L.build(rows), [COLD] * len(rows))
    packed(work, rows, nodes, set())

    def members(i):
        return (f.child for f in rows[i].fields if not f.padding)

    # Pure answers do not depend on the order in which the memo is filled.
    @cache
    def answer(i, bit):
        if bit in L.SLOTS:
            return getattr(answers[i], L.SLOTS[bit])
        t = rows[i]
        if bit == PREFIX:
            return (answers[i].size_class == 2 and not t.root and t.kind in (L.STRUCT, L.ENUM) and
                    any(answers[j].size_class == 1 and not answers[j].image or answer(j, PREFIX)
                        for j in members(i)))
        assert bit == FLAT
        fields = [rows[j] for j in members(i)]
        refs = [x for x in fields if x.kind == L.REF]
        return (t.kind == L.STRUCT and answers[i].size_class == 1 and bool(refs) and
                all(x.kind in (L.INT, L.BOOL, L.REF) for x in fields) and
                all(x.pool >= 0 and x.length_storage >= 0 and
                    (answers[x.element].image or answers[x.element].fixed and
                     answers[x.element].region == 0 and answers[x.element].frame == rows[x.element].size)
                    for x in refs))

    def validate(i, bit, flags):
        if (flags >> bit) & 3 not in (0, 1 + answer(i, bit)):
            raise ValueError("stale guard")
        L.cache_ok(i, answers[i], i, flags, -1, -1)

    def sequence(bit, key, flags=None):
        memo = [COLD] * len(rows)
        if flags is not None:
            validate(key, bit, flags)
            memo[key] = (key, flags, -1, -1)

        def bits(i):
            return memo[i][1] if memo[i][0] == i else 0

        # Trace only the calls that can publish, including short-circuit
        # exits. Check each guarded trace against the independent answer.
        def query(i, slot):
            if not 0 <= i < len(rows):
                return False
            t = rows[i]
            if slot in (REGION, FRAME):
                # In these fixtures the numeric helpers only see scalars.
                assert t.kind in (L.INT, L.REF)
                result = answers[i].region if slot == REGION else answers[i].frame
                if not bits(i) & (1 << slot):
                    query(i, IMAGE)
                    if slot == FRAME:
                        query(i, TAIL)
                    memo[i] = (i, bits(i) | 1 << slot, result if slot == FRAME else memo[i][2],
                               result if slot == REGION else memo[i][3])
                return result
            hit = bits(i) >> slot & 3
            result = answer(i, slot)
            if hit:
                assert hit == 1 + result
                return result
            record = t.kind in (L.STRUCT, L.ENUM)
            if slot == SIZE and (t.kind == L.STRUCT or t.kind == L.ENUM and t.flags & L.VARIABLE):
                for j in members(i):
                    query(j, SIZE)
            elif slot == IMAGE and record or slot == SELF and t.kind == L.STRUCT:
                query(i, SIZE)
            elif slot == FLAT and t.kind == L.STRUCT and query(i, SIZE) == 1:
                for j in members(i):
                    x = rows[j]
                    if x.kind == L.REF and x.length_storage >= 0 and x.pool >= 0:
                        k = x.element
                        if not query(k, IMAGE) and (not query(k, FIXED) or query(k, REGION) or
                                                    query(k, FRAME) != rows[k].size):
                            break
                    elif x.kind not in (L.INT, L.BOOL):
                        break
            elif slot == PREFIX and query(i, SIZE) == 2 and not t.root and record:
                for j in members(i):
                    if query(j, SIZE) == 1 and not query(j, IMAGE) or query(j, PREFIX):
                        break
            elif slot == TAIL and t.kind == L.STRUCT and not t.root and t.tail >= 0 and query(i, SIZE) == 2:
                *prefix, last = members(i)
                x = rows[last]
                array = (x.kind == L.ARRAY and x.array_kind in (L.GROW, L.SHRINK) and
                         not (x.array_kind == L.GROW and query(x.element, SELF)))
                nested = not array and query(last, TAIL)
                if (array or nested) and all(query(j, FIXED) and not query(j, REGION) for j in prefix):
                    if not nested:
                        query(x.element, RELATIVE)
                    query(i, RELATIVE)
            elif slot == RELATIVE and record:
                for j in members(i):
                    if query(j, RELATIVE):
                        break
            elif slot == FIXED:
                assert t.kind in (L.REF, L.INT, L.ARRAY) and not (t.kind == L.ARRAY and t.fixed_array())
            memo[i] = (i, bits(i) | (1 + result) << slot, *memo[i][2:])
            return result

        before = memo.copy()
        actual = query(key, bit)
        writes = [[i, *v] for i, v in enumerate(memo) if v != before[i]]
        return dict(key=str(key), initial=[] if flags is None else [[key, *before[key]]],
                    result=int(actual), writes=writes)

    result = {}
    for bit, tests in cases.items():
        suite = {}
        for name, (i, expected) in tests.items():
            assert answer(i, bit) is expected, (name, i)
            suite[name] = sequence(bit, i)
        for name in ("skip", "stop"):
            i, expected = tests[name]
            suite[name + "_partial"] = sequence(bit, i, KEEP | (answers[i].size_class + 1))
            suite[name + "_hit"] = sequence(bit, i, KEEP | ((1 + expected) << bit))
            reject("stale guard", validate, i, bit, KEEP | ((2 - expected) << bit))
        for key in (-1, -(1 << 63), len(rows), 1 << 32, (1 << 63) - 1):
            suite[str(key)] = sequence(bit, key)
        result[NAMES[bit]] = suite

    def caller(key, flags=None):
        # A nonnegative caller key needs a row. Only the callee accepts
        # both signed sides of the table as ordinary false results.
        if key >= len(rows):
            raise ValueError("missing caller row")
        plan = dict(key=str(key), result=0, initial=[], writes=[])
        if key < 0:
            return plan
        t = rows[key]
        if t.kind == L.ARRAY and t.array_kind == L.GROW:
            plan = sequence(SELF, t.element, flags)
            plan["key"] = str(key)
            # The caller has a valid, unrelated negative self-image hit.
            # A lookup on this row must never replace the element lookup.
            decoy = KEEP | (1 << SELF)
            validate(key, SELF, decoy)
            plan["initial"].append([key, key, decoy, -1, -1])
        assert plan["result"] == answers[key].run
        return plan

    suite = {name: caller(i) for name, i in runs.items()}
    for name in ("active", "stopped"):
        key = runs[name]
        child = rows[key].element
        suite[name + "_hit"] = caller(key, KEEP | ((1 + answers[child].self_image) << SELF))
        suite[name + "_partial"] = caller(key, KEEP | (1 + answers[child].size_class))
    for key in (-1, -(1 << 63), runs["active"] - (1 << 32)):
        suite[str(key)] = caller(key)
    for key in (len(rows), (1 << 32) + runs["active"], (1 << 63) - 1):
        reject("missing caller row", caller, key)
    # Override just the selected argument for the callee's boundary
    # cases, including a wide key that truncates to a positive hit.
    active = runs["active"]
    for key in (-1, -(1 << 63), len(rows), (1 << 32) + rows[active].element, (1 << 63) - 1):
        plan = sequence(SELF, key)
        suite["element_" + str(key)] = dict(plan, key=str(active), element=str(key))
    result[RUN] = suite
    return result


def check(path):
    path = Path(path)
    folder = path if path.is_dir() else path.parent
    member = folder / "receipt.json"
    manifest = folder / "module.json"
    module = folder / "Module.wasm"
    raw = module.read_bytes()
    sha = digest(raw)
    binary = layout.layout(raw)

    def body(index):
        _, signature, info = binary.body(index)
        assert signature == (b"\x7f\x7e", b"\x7f")
        return info

    if member.exists():
        # Standalone receipts bind only their own entry, without a full
        # checked IR or statistics file. Never infer nearby function IDs.
        receipt = json.loads(member.read_bytes())
        name = receipt["function"]
        assert name in ENTRIES and receipt["verdict"] == VERDICT
        assert Path(receipt.get("module", receipt["source"])).name == "codegen_c_storage.goose"
        assert receipt["artifacts_sha256"]["Module.wasm"] == sha
        target = receipt["wasm"]
        assert target["optimization"] == 2
        entry = body(target["function_index"])
        assert all(target[k] == v for k, v in entry.items())
        bodies = {name: entry}
    else:
        # A full compiler archive can exercise unproved siblings too.
        # Calling a body is not a proof or replay receipt for it.
        archive = json.loads(manifest.read_bytes()) if manifest.exists() else None
        if archive is not None:
            assert archive["optimization"] == 2 and archive["wasm_sha256"] == sha

        def read(filename, key):
            data = (folder / filename).read_bytes()
            if archive is not None:
                assert digest(data) == archive[key]
            return json.loads(data)

        stats = read("Stats.json", "stats_sha256")
        indices = layout.checked_indices(read("Checked.json", "ir_sha256"), binary, stats)
        bodies = {}
        for name in ENTRIES:
            entry, = (e for e in stats["function_names"] if e["name"] == name)
            assert Path(entry["source"]).name == "codegen_c_storage.goose"
            bodies[name] = body(indices[entry["id"]])

    with tempfile.TemporaryDirectory(dir=ROOT / "build") as tmp:
        config = dict(bodies=bodies, wasm_sha256=sha, plans=plans(Path(tmp)))
        subprocess.run(["node", Path(__file__).with_suffix(".mjs"), module, tmp],
                       input=json.dumps(config), text=True, check=True, timeout=90)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
