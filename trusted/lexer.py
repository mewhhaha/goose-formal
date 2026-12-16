"""Whole-file token streams and selfhost keyword-table witnesses."""
from bisect import bisect_right
from collections import Counter
from pathlib import Path
import re

from . import syntax
from .frontend import require
from .kernel import nat, vector

FORMAT = "gooxedo-lexer-1"
SOURCE_BYTES = True
LIBRARIES = ("Signed.bend", "Bits.bend", "Semantics.bend", "Goose.bend", "Refine.bend",
             "Bounds.bend", "Sequence.bend", "Keyword.bend")

# Token numbers in the pinned parser interface. Derive neither names
# nor numbers from the keyword hash table being checked.
OPS = {s: i for i, s in enumerate("""
    ( ) [ ] { } , ; : ? :: . .. .= .== .!= + - * / % += -= *= /= %= &= |= ^= ++ -- =
    == != < > <= >= << >> <<= >>= ! ~ & | ^ && || -> =>
""".split(), 5)}
KEYS = {s: i for i, s in enumerate("""
    import namespace struct enum type fn thread_fn export simd recursive let var extern const pad reusable
    if else while for in loop block guard match return break continue as true false null self bool varint
    i8 i16 i32 i64 u8 u16 u32 u64 f32 f64
""".split(), 56)}
KEYS["defer"] = 102
FLOAT = rb"(?:[0-9][0-9_]*\.[0-9][0-9_]*(?:[eE][+-]?[0-9][0-9_]*)?|[0-9][0-9_]*[eE][+-]?[0-9][0-9_]*)"
SCAN = re.compile(FLOAT + rb"|\.=(?!=)|" + syntax.TOKEN.pattern, re.X)


def kind(text):
    if not text:
        return 0
    if text in OPS:
        return OPS[text]
    if text.startswith('"'):
        return 4
    if text.startswith("'"):
        return 2
    if text[0].isdigit():
        return 3 if re.fullmatch(FLOAT, text.encode()) else 2
    require(re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", text), f"unsupported token {text!r}")
    return KEYS.get(text, 1)


def stream(data, lines, rows):
    counts = Counter()
    consumed = 0
    for offset, text in syntax.tokenize(data, SCAN):
        line = bisect_right(lines, offset)
        column = offset - lines[line-1] + 1
        require(consumed < len(rows), f"missing token at {line}:{column}")
        t = rows[consumed]
        expected = kind(text)
        if ((t["text"], t["kind"], t["line"], t["column"]) != (text, expected, line, column)
                or t["id"] != rows[0]["id"] + consumed):
            raise ValueError(f"token mismatch at {line}:{column}, expected {text!r} kind {expected}, got {t}")
        counts[expected] += 1
        consumed += 1
    extra = rows[consumed:]
    for t in extra:
        require(t["kind"] == 1 and re.fullmatch("__goose_result[a-z]+", t["text"])
                or t["kind"] == 4 and t["text"] == "embed_file", "unexpected token after EOF")
    return dict(first=rows[0]["id"], length=consumed, kinds=dict(counts), generated=[t["id"] for t in extra])


def hash_word(word):
    h = 2166136261
    for b in word.encode("ascii"):
        h = (h ^ b) * 16777619 & 0xffffffff
    return h


def keyword_source(words):
    # Pin the source operations projected into the filter, including
    # the extra byte comparison after the hash and length checks.
    for fragment in (b"""
        inline fn lex_keyword(word: u8[:], kslot: i64) -> i64 {
            let meta = LEX_KW_META[kslot] as i64;
            let off = meta & 255;
            let klen = (meta >> 8) & 255;
            if word.len == klen && same_bytes(word, LEX_KW_TEXT[off..off + klen]) { return meta >> 16; }
            return T_IDENT;
        }
    """, b"""
        let ident = LEX_IDENT[c];
        if ident == 2 {
            let start = l.at;
            var h: u32 = (2166136261 ^ (c as u32)) * 16777619;
            var at = start + 1;
            while at < raw.len {
                let d = raw[at];
                if LEX_IDENT[d] == 0 { break; }
                h = (h ^ (d as u32)) * 16777619;
                at++;
            }
            var kw = T_IDENT;
            let kslot = (((h as u64 * 3005) as! u32) >> 25) as i64;
            if LEX_KW_HASH[kslot] == h { kw = lex_keyword(raw[start..at], kslot); }
            l.at = at;
    """):
        tokens = [text for _, text in syntax.tokenize(fragment) if text]
        require(sum(words[i:i+len(tokens)] == tokens for i, t in enumerate(words) if t == tokens[0]) == 1,
                "unexpected keyword lookup source")


def literal(words, name, prefix):
    decl = [i for i in range(len(words)-1) if words[i] == "let" and words[i+1] == name]
    require(len(decl) == 1, f"missing or duplicate lexer table {name}")
    start = decl[0] + 2
    require(words[start:start+len(prefix)] == prefix, f"wrong type for {name}")
    return start + len(prefix)


def array(words, name, ty="u32", size=128):
    pos = literal(words, name, [":", ty, "[", str(size), "]", "=", "["])
    result = []
    for i in range(size):
        if i:
            require(words[pos] == ",", f"missing separator in {name}")
            pos += 1
        require(words[pos].isdecimal(), f"expected integer in {name}")
        result.append(int(words[pos]))
        pos += 1
    pos += words[pos] == ","
    require(words[pos:pos+2] == ["]", ";"], f"wrong table size for {name}")
    return result


def byte_tables(words):
    # Reconstruct the four arrays from the token vocabulary, including
    # the bit that routes a byte to the multi-character recognizer.
    ident = array(words, "LEX_IDENT", "u8", 256)
    single = array(words, "LEX_PUNCT", "u8")
    equals = array(words, "LEX_OP_EQUAL", "u8")
    repeat = array(words, "LEX_OP_REPEAT", "u8")
    starters = {op[0] for op in OPS if len(op) > 1}
    for b in range(256):
        c = chr(b)
        expected = 1 if "0" <= c <= "9" else 2 if c == "_" or c.isascii() and c.isalpha() else 0
        require(ident[b] == expected, f"wrong identifier class for byte {b}")
        if b < 128:
            require(single[b] == OPS.get(c, 0) + (128 if c in starters else 0)
                    and equals[b] == OPS.get(c + "=", 0)
                    and repeat[b] == (0 if c == "=" else OPS.get(c + c, 0)),
                    f"wrong punctuation class for byte {b}")


def table(words):
    hashes, meta = array(words, "LEX_KW_HASH"), array(words, "LEX_KW_META")
    at = literal(words, "LEX_KW_TEXT", [":", "const", "u8", "[", ":", "]", "="])
    require(re.fullmatch('"[a-z0-9_]+"', words[at]) and words[at+1] == ";", "wrong keyword text")
    text = words[at][1:-1]
    slots = {}
    for key, tag in KEYS.items():
        h = hash_word(key)
        index = (h * 3005 & 0xffffffff) >> 25
        require(index not in slots and hashes[index] == h, f"wrong keyword hash for {key}")
        value = meta[index]
        start, size = value & 255, value >> 8 & 255
        require(size == len(key) and text[start:start+size] == key and value >> 16 == tag,
                f"wrong keyword metadata for {key}")
        slots[index] = (key, tag)
    require(all(i in slots or h == m == 0 for i, (h, m) in enumerate(zip(hashes, meta))),
            "unexpected keyword table entry")
    return slots


def collect(a, files):
    buckets = {i: [] for i in a.scope}
    for i, t in enumerate(a.tokens):
        require(t["id"] == i and 0 <= t["source"] < len(a.paths), "invalid token row")
        if t["source"] in buckets:
            buckets[t["source"]].append(t)
    streams = {}
    slots = None
    for idx, rows in buckets.items():
        try:
            source = a.sources[idx]
            streams[idx] = stream(files[idx], source.lines, rows)
            if Path(a.paths[idx]).name == "lexer.goose":
                require(slots is None, "multiple keyword tables")
                words = [word for _, word in source.tokens]
                keyword_source(words)
                byte_tables(words)
                cursor = a.members[a.records["LexCursor"]["id"]]["at"]
                require(cursor["integer"] == 8 and cursor["type_id"] == 5, "unexpected lexer cursor layout")
                slots = table(words)
        except ValueError as exc:
            raise ValueError(f"{a.paths[idx]}: {exc}") from exc
    require(slots, "expected selfhost lexer.goose in scope")
    a.counts.update(lexer_tokens=sum(r["length"] for r in streams.values()), lexer_keywords=len(slots),
                    lexer_generated=sum(len(r["generated"]) for r in streams.values()))
    return dict(streams=streams, shapes=[(i, *slots[i]) for i in sorted(slots)])


def proofs(shapes):
    lines = ["import Base", "import ./Keyword.bend as K", ""]
    for slot, key, tag in shapes:
        digits = ",".join(f"{b}n" for b in key.encode())
        args = f"~hash,[{digits}],{tag}n,query"
        lines.extend([f"def keyword{slot}(~hash: List<&2,Nat> -> Nat, +query: List<&2,Nat>) ->",
                      f"  K.Lookup({args}):", f"  K.checked({args})", ""])
    return "\n".join(lines)


def audit(shapes, proof):
    entries = {line for line in proof.read_text().splitlines() if line.startswith("keyword")}
    for slot, key, tag in shapes:
        word = vector(nat(b) for b in key.encode())
        expected = (f"keyword{slot}.qv : ∀+x0 : (List -.Q2 -Nat) -> "
                    f"(Keyword_3a_Lookup.qv +{word} +{nat(tag)} +x0) =")
        require(expected in entries, f"wrong kernel keyword at slot {slot}")
