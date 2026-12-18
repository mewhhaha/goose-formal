"""Parse the value of a Goose integer token without using its checked IR row."""
import re


ESCAPES = {"0": 0, "n": 10, "t": 9, "r": 13, "'": 39, '"': 34, "\\": 92}


def require(ok, message):
    if not ok:
        raise ValueError(f"source check: {message}")


def integer(text):
    if text.startswith("'"):
        raw = text[1:-1]
        if raw.startswith("\\"):
            if re.fullmatch(r"\\x[0-9a-fA-F]{2}", raw):
                return int(raw[2:], 16)
            require(raw[1:] in ESCAPES, "invalid byte escape")
            return ESCAPES[raw[1:]]
        require(len(raw.encode()) == 1, "expected a single byte")
        return ord(raw)
    if re.fullmatch(r"0[xX][0-9a-fA-F]+(?:_[0-9a-fA-F]+)*", text):
        return int(text, 16)
    require(re.fullmatch(r"[0-9]+(?:_[0-9]+)*", text), "expected an integer")
    return int(text)
