"""Re-encode mutations of the inlined guard or result, then run the proof."""
import json
from pathlib import Path
import sys

from integer_slices import check
from trusted import capture

CHANGES = {
    # Replace the EOF/zero result by one.
    "parse_ahead": ("530d004200", "530d004201", "Target.execution"),
    "lex_peek": ("530d004100", "530d004101", "Target.execution"),
    # Compare against a different token kind.
    "parse_word": ("200c420151", "200c420251", "entry"),
}


def reject_reverse_borrow(directory):
    rows = json.loads((directory / "CheckedRows.json").read_bytes())
    ir = {key: {row["id"]: row for row in rows[key]} for key in capture.TABLES}
    ir["pointer_bytes"] = rows["pointer_bytes"]
    evidence = json.loads((directory / "capture.json").read_bytes())
    params = {fn["function"]: fn["params"] for fn in evidence["functions"]}
    caller = ir["types"][params["parse_word"][0]]
    callee = ir["types"][params["token_is"][0]]
    assert caller["element"] == callee["element"] and (caller["flags"], callee["flags"]) == (0, 4)
    caller["flags"], callee["flags"] = 4, 0
    try:
        capture.capture_root(ir, rows["root"])
    except ValueError as exc:
        assert "reference type mismatch" in str(exc), exc
    else:
        raise AssertionError("borrowed a read-only record for an exclusive parameter")
    print("parse_word rejected a reverse borrow")


def verify(name, directory):
    if name == "parse_word":
        reject_reverse_borrow(directory)
    old, new, location = CHANGES[name]
    check(directory, [(old, new)], location=location,
          byte_result=name == "lex_peek", empty_views=name == "parse_word")


if __name__ == "__main__":
    module = Path(sys.argv[1])
    members = {r["function"]: r["root"] for r in json.loads(module.read_bytes())["functions"]}
    for name in CHANGES:
        verify(name, module.parent / f"function-{members[name]}")
