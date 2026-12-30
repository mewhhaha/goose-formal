"""The first equal class key stops both the chain and the entry check."""
import json

from changes import reject_body_uses, reject_wasm
from closed_terms import ClosedBook
from loop_cases import cases, cells


def frame(code, length=1, key=0, follow=-1):
    return [0] * 42 + [x % (1 << 64) for x in (key, length, code, follow)]


def entry(frames, heads, keys=(), scratch=(), length=1, code=0):
    def column(xs):
        return cells(*([x % (1 << 64)] for x in xs))

    return cells(*frames), column(heads), column(keys), column(scratch), length % (1 << 64), code % (1 << 64)


def class_frames():
    yield entry([], []), True, "absent"
    for k in (-1, -5, -(1 << 63)):
        yield entry([], [k]), True, "absent"
    for k in (0, 1, (1 << 63) - 1):
        yield entry([], [k]), False, None

    yield entry([frame(0)], [0], [3], [3]), True, 0
    yield entry([frame(0)], [0], [3], [4]), True, "absent"
    yield entry([frame(0, 0)], [0], length=0), True, 0
    yield entry([frame(0, -1)], [0], length=-1), True, 0
    yield entry([frame(0, 2)], [0]), True, "absent"
    yield entry([frame(1)], [0]), True, "absent"
    yield entry([frame(0)], [0]), None, None
    yield entry([frame(0)], [0], [2]), None, None

    # Nonmatching cycles exhaust the bound. A cycle after a hit is harmless.
    yield entry([frame(1, follow=0)], [0]), None, None
    yield entry([frame(1, follow=1), frame(2, follow=0)], [0]), None, None
    for follow in (0, 99, -1):
        yield entry([frame(0, follow=follow)], [0], [7], [7]), True, 0
        yield entry([frame(0, 2, follow=follow)], [0], [7, 4], [7, 4], 2), True, 0

    yield entry([frame(1, follow=1), frame(0)], [0], [3], [3]), True, 1
    chain = [frame(0, follow=1), frame(0, key=1)]
    yield entry(chain, [0], [2, 3], [3]), True, 1
    yield entry(chain, [0], [2, 4], [3]), True, "absent"
    # Only a matching prefix needs the next key and scratch cell.
    yield entry([frame(0, 2)], [0], [8], [3], 2), True, "absent"
    yield entry([frame(0, 2)], [0], [8], [8], 2), None, None
    yield entry([frame(0, key=-1)], [0], [7], [7]), None, None
    yield entry([frame(0, key=4)], [0], [7], [7]), None, None
    for code in (-3, -1, 1, 3, 7):
        yield entry([frame(code)], [8, 0], [4], [4], code=code), True, 0
    yield entry([frame(2)], [7, 7, 0], [8], [8], code=2), True, 0


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    reject_body_uses(folder, 40)
    cases(ClosedBook((folder / "Proof.bendtt").read_text()), class_frames)
    reject_wasm(folder, receipt, [
        ("swap the empty bucket test", "51450d00", "52450d00"),
        ("return zero on empty input", "0d00427f", "0d004200"),
        ("use the bucket count as its mask", "42017d83", "42007d83"),
        ("merge the mask with the hash", "8322042003", "8422042003"),
        ("let the bucket index equal the length", "5a0440419fc400", "560440419fc400"),
        ("discard frame zero", "530d012000", "570d012000"),
        ("allow the first missing frame", "5a044041a1c400", "56044041a1c400"),
        ("match a different hash", "520d00200b", "510d00200b"),
        ("match a different key length", "520d004101", "510d004101"),
        ("reject an equal empty key", "410141ff01", "410041ff01"),
        ("start on the second key cell", "42002105", "42012105"),
        ("read the first cell beyond the key", "590d012005", "550d012005"),
        ("subtract the key offset", "7c22092008", "7d22092008"),
        ("accept a missing key cell", "220920084220885a", "2209200842208856"),
        ("accept a missing scratch cell", "200720084220885a", "2007200842208856"),
        ("stop on equal key cells", "52450d00", "51450d00"),
        ("accept a mismatched key", "410041ff01", "410141ff01"),
        ("skip every other item", "20054201", "20054202"),
        ("test the frame address instead of the match flag", "0240200c", "0240200b"),
        ("return the key offset as the frame", "20032102", "20042102"),
        ("follow the hash as a frame link", "4186036a", "41fe026a"),
        ("report a hit at the end of the chain", "427f21020c00", "420021020c00"),
    ], goal="runs*")
