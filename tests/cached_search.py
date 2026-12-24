"""Capture cached recursive searches and refuse near misses.

Each edited copy is a valid program. Both the capture and the extractor
have to refuse it, because their loop result carries only the answer and
the receiver.
"""
import json
from pathlib import Path
import subprocess
import tempfile

from trusted import capture

ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path(__file__).with_suffix(".goose")
PLAIN = [(", deep: bool)", ")"), ("t.element, deep)", "t.element)"), ("n.type_id, deep)", "n.type_id)")]
ARRAY = """    else if t.kind == 5 { res = t.element >= 0 && fixed(p, t.element, deep); }\n"""
LOOP = """    else {
        var field = t.first;
        while field >= 0 {
            let n: const Node& = p.nodes[field];
            if n.flags == 0 && !fixed(p, n.type_id, deep) { res = false; break; }
            field = n.next;
        }
    }
"""
FIELDS = [(ARRAY, ""), ("n.type_id, deep)", "n.type_id)"), (", deep: bool)", ")")]
# Declare the cursor one block out, where a later statement can read it.
OUTER = lambda state: [("        var field = t.first;\n", "        let zero: i64 = 0;\n"), (state, state + "\n    var field = t.first;")]
MOST = "if one > most { most = one; }"
SEARCH, FOLD = "    var res = true;", "    var result: i64 = 0;"
ACCEPTED = [("fixed", []), ("fixed", PLAIN), ("fixed", FIELDS), ("width", []),
            ("width", [("        }\n    }\n    save", "        }\n        if result > 1 { result = 2; }\n    }\n    save")]),
            ("frame", []),
            ("frame", [("size += frame(p, n.type_id) - p.types[n.type_id].first;", "size += p.types[n.type_id].first - frame(p, n.type_id);")]),
            ("frame", [(MOST, "if one > most { most = field; }"), ("let one = frame(", "let one = 1 + frame(")]),
            # The helper's body is part of the tree, so it may do more than call back.
            ("frame", [("return frame(p, id);", "return frame(p, p.types[id].first);")]),
            ("frame", [("return frame(p, id);", "prepare(p, id); return frame(p, id);")]),
            ("component", []),
            ("component", [("return frame(p, id);", "return frame(p, p.types[id].first);")])]
REFUSED = [
    ("fixed", OUTER(SEARCH), "loop cursor outlives its loop"),
    ("fixed", [*FIELDS, *OUTER(SEARCH)], "loop cursor outlives its loop"),
    ("fixed", [(LOOP, "")], "expected a recursive field loop"),
    ("fixed", [*OUTER(SEARCH), ("return res;", "return res || field == 1;")], "loop cursor outlives its loop"),
    ("width", [*OUTER(FOLD), ("return result;", "return field;")], "loop cursor outlives its loop"),
    ("width", [("        }\n    }\n    save", "        }\n        if field < 0 { result = 2; }\n    }\n    save")],
     "loop cursor outlives its loop"),
    ("fixed", [("t.element, deep)", "t.element, !deep)")], "changed recursive search mode"),
    ("fixed", [("n.type_id, deep)", "n.type_id, !deep)")], "changed recursive search mode"),
    ("fixed", [("res = false; break;", "res = deep; break;")], "expected a literal search result"),
    ("fixed", [("res = false; break;", "res = false; continue;")], "expected an assignment and a break on a hit"),
    ("fixed", [("field = n.next;\n        }", "field = n.next;\n        }\n        while field >= 0 { field = 0 - 1; }")], None),
    ("fixed", [("while field >= 0", "while false && field >= 0")], None),
    ("frame", [("size = t.first + most;", "size = field + most;")], "loop cursor outlives its loop"),
    ("frame", [(MOST, "if one > most { most = one; size = one; }")], "expected one outer branch result"),
    ("frame", [(MOST, "if one > most { most = one; field = 0; }")], "expected one outer branch result"),
    ("frame", [(MOST, "if one > most { most = one; break; }")], "expected a single unconverted local update"),
    ("frame", [("size += component(", "size -= component(")], "expected an ordinary query assignment"),
    ("frame", [("while field >= 0 {\n                if p", "while frame(p, field) >= 0 {\n                if p")],
     "recursive call graph"),
    ("frame", [("return frame(p, id);", "return 1 + frame(p, id);")], None),
    ("component", [("return frame(p, id);", "return 1 + frame(p, id);")], None),
    ("component", [("return frame(p, id);", "return component(p, id);")], None),
    ("frame", [("width(p, id) == 90", "p.types[id].kind == 1")], "expected a cached query before the frame queries"),
]


def edited(name, changes):
    before, head, text = SOURCE.read_text().partition(f"recursive fn {name}(")
    text, end, after = text.partition("\n}\n")
    for old, new in changes:
        # The helper of the frame query stands behind it.
        inside = text.count(old)
        assert (inside or after.count(old)) == 1, old
        text, after = (text.replace(old, new), after) if inside else (text, after.replace(old, new))
    return before + head + text + end + after


def check(goosew):
    for name, changes, *reason in [*ACCEPTED, *REFUSED]:
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "search.goose"
            path.write_text(edited(name, changes))
            ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", path]))
            words = {t["id"]: t["text"] for t in ir["tokens"]}
            root, = (n["id"] for n in ir["nodes"] if n["kind"] == 3 and words[n["token"]] == name)
            model = subprocess.run([ROOT / "gooxedo", "model", "--library", path, name], capture_output=True, text=True)
            try:
                capture.capture_root(ir, root)
            except ValueError as error:
                assert reason and (reason[0] or "") in str(error), (name, changes, str(error))
                assert model.returncode, (name, changes, "accepted by the extractor")
            else:
                assert not reason, (name, changes, "accepted by the capture")
                assert not model.returncode, model.stderr
    print("Captured", len(ACCEPTED), "cached queries and refused", len(REFUSED), "edited copies")
