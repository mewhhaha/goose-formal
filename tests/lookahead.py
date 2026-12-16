"""Re-encode mutations of the inlined guard or result, then run the proof."""
import json
from pathlib import Path
import sys

from integer_slices import check

CHANGES = {
    # Replace the EOF/zero result by one.
    "parse_ahead": ("530d004200", "530d004201", "Target.execution"),
    "lex_peek": ("530d004100", "530d004101", "Target.execution"),
    # Compare against a different token kind.
    "parse_word": ("200c420151", "200c420251", "entry"),
}


def verify(name, directory):
    old, new, location = CHANGES[name]
    check(directory, [(old, new)], location=location,
          byte_result=name == "lex_peek", empty_views=name == "parse_word")


if __name__ == "__main__":
    module = Path(sys.argv[1])
    members = {r["function"]: r["root"] for r in json.loads(module.read_bytes())["functions"]}
    for name in CHANGES:
        verify(name, module.parent / f"function-{members[name]}")
