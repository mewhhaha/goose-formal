"""Exercise cc_needs_clone in an optimized compiler archive or member receipt."""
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
from layouts import packed

SIZE, IMAGE, CLONE = 0, 2, 18
COLD = (-1, 0xffffffff, -1, -1)
KEEP = 0xa0000000
NAME = "cc_needs_clone"


def plans(work):
    types, nodes = [], []

    def add(kind, children=(), *, declaration=True, **extra):
        first = decl = -1
        for child in reversed(children):
            padded = isinstance(child, tuple)
            nodes.append(dict(id=len(nodes), flags=L.PAD if padded else 0, kind=4, first=-1,
                              next=first, type_id=child[0] if padded else child))
            first = len(nodes) - 1
        if declaration and kind in (L.STRUCT, L.ENUM):
            decl = len(nodes)
            nodes.append(dict(id=decl, flags=0, kind=5 if kind == L.STRUCT else 6, first=first,
                              next=-1, type_id=-1))
        i = len(types)
        types.append(dict(dict(id=i, kind=kind, element=-1, count=0, declaration=decl, first=first,
                               flags=0, size=4, array_kind=0, storage=0, length_storage=1 if kind == L.ENUM else -1,
                               pool=-1, tail=-1), **extra))
        return i

    def array(child, kind=L.FIXED, count=1):
        return add(L.ARRAY, element=child, array_kind=kind, count=count)

    small, other, sibling = add(L.INT), add(L.BOOL), add(L.INT)
    owner, shrink = array(sibling, L.GROW), array(sibling, L.SHRINK)
    image = array(sibling, L.VAR)
    finite, dynamic = array(other, L.LIMITED), array(other, L.LIMITED, -1)
    encoded = add(L.INT, storage=1, size=0)
    record_image = add(L.STRUCT, [small, encoded, sibling])
    enum_image = add(L.ENUM, [small], flags=L.VARIABLE, length_storage=1)
    skip = add(L.STRUCT, [(owner,), small])
    nested = array(add(L.TUPLE, [other, add(L.ENUM, [add(L.STRUCT, [owner])])]))
    singles = {"array": array(small)}
    exits, empty, missing = {}, {}, {}
    for name, kind in (("struct", L.STRUCT), ("enum", L.ENUM), ("tuple", L.TUPLE)):
        singles[name] = add(kind, [small])
        exits[name] = add(kind, [small, owner, sibling])
        empty[name] = add(kind)
        if kind != L.TUPLE:
            missing[name] = add(kind, declaration=False)
    # Only a struct skips padding. A tuple or enum still visits that child.
    padded = {name: add(kind, [(owner,), sibling]) for name, kind in (("enum", L.ENUM), ("tuple", L.TUPLE))}
    chain = small
    for _ in range(64):
        chain = array(chain)
    deeper = array(chain)

    rows = L.graph(types, nodes)
    answers = L.verify(types, nodes, L.build(rows), [COLD] * len(rows))
    packed(work, rows, nodes, set())
    cases = {}

    def case(name, steps, initial=None):
        # A live sibling has size, region and frame entries but no image
        # or clone result. An eager query after an early exit changes it.
        memo = [COLD] * len(rows)
        memo[sibling] = (sibling, KEEP | (3 << 20) | 1, answers[sibling].frame, answers[sibling].region)
        for i, value in (initial or {}).items():
            memo[i] = value
        for i, value in enumerate(memo):
            L.cache_ok(i, answers[i], *value)

        def flags(i):
            return memo[i][1] if memo[i][0] == i else 0

        def publish(i, bit, code):
            bits = (flags(i) & ~(3 << bit)) | (code << bit)
            memo[i] = (i, bits, *memo[i][2:])

        def classify(i, bit):
            # Independent bottom-up answers give the numeric class and
            # image predicate. Trace only which missing entries they fill.
            t = rows[i]
            code = 1 + (answers[i].image if bit == IMAGE else answers[i].size_class)
            hit = flags(i) >> bit & 3
            if hit:
                assert hit == code
            else:
                if bit == IMAGE and t.kind in (L.STRUCT, L.ENUM):
                    classify(i, SIZE)
                if bit == SIZE and (t.kind == L.STRUCT or t.kind == L.ENUM and t.flags & L.VARIABLE):
                    for field in t.fields:
                        if not field.padding:
                            classify(field.child, SIZE)
                publish(i, bit, code)
            return code - 1

        def query(i, depth):
            if not 0 <= i < len(rows):
                return False
            hit = flags(i) >> CLONE & 3
            if hit:
                return hit == 2
            t = rows[i]
            if classify(i, IMAGE) or depth > 64:
                result = True
            elif t.kind == L.ARRAY:
                result = t.array_kind in (L.GROW, L.SHRINK) or query(t.element, depth + 1)
            else:
                result = any(query(j, depth + 1) for j in t.edges())
            if depth == 0:
                publish(i, CLONE, 1 + result)
            return result

        seed = [[i, *v] for i, v in enumerate(memo) if v != COLD]
        actions = []
        for key, depth, expected in steps:
            before = memo.copy()
            result = query(key, depth)
            assert result is expected, (name, key, depth, result)
            assert memo[sibling] == before[sibling], name
            changes = [[i, *v] for i, v in enumerate(memo) if v != before[i]]
            actions.append(dict(key=str(key), depth=str(depth), result=int(expected), writes=changes))
        assert name not in cases
        cases[name] = dict(initial=seed, actions=actions)

    for name, i in singles.items():
        # The same miss is true at depth 64, false at depth 0, then
        # a false cache hit even above the cutoff.
        case("increment_" + name, [(i, 64, True), (i, 0, False), (i, 65, False)])
        case("negative_" + name, [(i, -1, False), (i, 0, False)])
    for group, result in ((exits, True), (empty, False), (missing, False), (padded, True)):
        for kind, i in group.items():
            case(kind + "_" + str(i), [(i, 0, result)])
    for name, i, expected in (
        ("grow", owner, True), ("shrink", shrink, True), ("limited", finite, False),
        ("dynamic", dynamic, True), ("skip", skip, False), ("nested", nested, True),
        ("struct_image", record_image, True), ("enum_image", enum_image, True),
    ):
        case(name, [(i, 0, expected)])
    case("image", [(image, 65, True), (image, 0, True)])
    case("cutoff", [(small, 64, False), (small, 65, True), (small, 0, False)])
    case("signed", [(small, -(1 << 63), False), (small, (1 << 63) - 1, True)])
    case("chain", [(chain, 1, True), (chain, 0, False), (chain, 1, False)])
    case("deeper", [(deeper, 0, True)])
    case("bad_key", [(i, 65, False) for i in (-1, -(1 << 63), len(rows), 1 << 32, (1 << 63) - 1)])
    case("false_hit", [(small, 65, False)], {small: (small, KEEP | (1 << CLONE), -1, -1)})
    case("true_hit", [(owner, 0, True)], {owner: (owner, KEEP | (2 << CLONE), -1, -1)})
    # A matching nonzero clone code overrides an otherwise true image.
    # Even code 3 returns false, without populating the missing image.
    for code in (1, 3):
        case(f"preempt_image_{code}", [(image, 0, False), (image, 65, False)],
             {image: (image, KEEP | (code << CLONE), -1, -1)})
    case("child_hit", [(singles["array"], 64, False)], {small: (small, KEEP | (1 << CLONE), -1, -1)})
    case("tag_miss", [(small, 0, False)], {small: (other, KEEP | (2 << CLONE), 711, 73)})
    case("image_hit", [(image, 0, True)], {image: (image, KEEP | (2 << IMAGE), -1, -1)})
    case("size_hit", [(record_image, 0, True)], {record_image: (record_image, KEEP | 2, -1, -1)})
    return cases


def check(path):
    path = Path(path)
    folder = path if path.is_dir() else path.parent
    module = folder / "Module.wasm"
    raw = module.read_bytes()
    sha = digest(raw)
    binary = layout.layout(raw)
    member = folder / "receipt.json"
    manifest = folder / "module.json"
    if member.exists():
        record = json.loads(member.read_bytes())
        assert record["function"] == NAME and record["verdict"] == VERDICT
        assert Path(record.get("module", record["source"])).name == "codegen_c.goose"
        assert record["artifacts_sha256"]["Module.wasm"] == sha
        target = record["wasm"]
        assert target["optimization"] == 2
        index = target["function_index"]
    else:
        archive = json.loads(manifest.read_bytes()) if manifest.exists() else None
        if archive is not None:
            assert archive["optimization"] == 2 and archive["wasm_sha256"] == sha

        def read(file, key):
            data = (folder / file).read_bytes()
            if archive is not None:
                assert digest(data) == archive[key]
            return json.loads(data)

        stats = read("Stats.json", "stats_sha256")
        indices = layout.checked_indices(read("Checked.json", "ir_sha256"), binary, stats)
        entry, = (e for e in stats["function_names"] if e["name"] == NAME)
        assert Path(entry["source"]).name == "codegen_c.goose"
        index = indices[entry["id"]]
    _, signature, body = binary.body(index)
    assert signature == (b"\x7f\x7e\x7e", b"\x7f")
    if member.exists():
        assert all(target[k] == v for k, v in body.items())

    with tempfile.TemporaryDirectory() as tmp:
        config = dict(body=body, wasm_sha256=sha, cases=plans(Path(tmp)))
        subprocess.run(["node", Path(__file__).with_suffix(".mjs"), module, tmp],
                       input=json.dumps(config), text=True, check=True, timeout=90)


if __name__ == "__main__":
    check(sys.argv[1])
