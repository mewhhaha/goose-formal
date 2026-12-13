import Base
import ./Wasm.bend as W

# Canonical Wasm encoding for the supported instruction subset. Local
# and label indices are single-byte LEBs (<128) in the accepted profile.
# The list of bytes will be compared to the original code section.
def instr(i: W.Instr, +tail: List<&2, Nat>) -> List<&2, Nat>:
  match i:
    case W.Get{n}:
      32n <> n <> tail
    case W.Set{n}:
      33n <> n <> tail
    case W.Tee{n}:
      34n <> n <> tail
    case W.ReadSP{}:
      35n <> 1n <> tail
    case W.WriteSP{}:
      36n <> 1n <> tail
    case W.Br{d}:
      12n <> d <> tail
    case W.BrIf{d}:
      13n <> d <> tail
    case W.False32{}:
      65n <> 0n <> tail
    case W.True32{}:
      65n <> 1n <> tail
    case W.Small32{+n}:
      # Positive signed LEB128 needs a zero sign byte for 64..127.
      65n <> Bool.pick(List<&2, Nat>, Nat.is_lt(n, 64n), n <> tail, Nat.add(n, 128n) <> 0n <> tail)
    case W.Mask32{}:
      65n <> 255n <> 1n <> tail
    case W.Count64{}:
      66n <> 32n <> tail
    case W.And32{}:
      113n <> tail
    case W.Eqz32{}:
      69n <> tail
    case W.Shr64{}:
      136n <> tail
    case W.Sub64{}:
      125n <> tail
    case W.Eq32{}:
      70n <> tail
    case W.Ne32{}:
      71n <> tail
    case W.Lt32{}:
      73n <> tail
    case W.Gt32{}:
      75n <> tail
    case W.Le32{}:
      77n <> tail
    case W.Ge32{}:
      79n <> tail
    case W.Eq64{}:
      81n <> tail
    case W.Ne64{}:
      82n <> tail
    case W.Lt64{}:
      84n <> tail
    case W.Gt64{}:
      86n <> tail
    case W.Le64{}:
      88n <> tail
    case W.Ge64{}:
      90n <> tail

def emit(code: W.Code, after: List<&2, Nat>) -> List<&2, Nat>:
  match code:
    case W.End{}:
      after
    case W.Step{i, next}:
      instr(i, emit(next, after))
    case W.Block{body, next}:
      2n <> 64n <> emit(body, 11n <> emit(next, after))
    case W.If32{yes, no, next}:
      4n <> 127n <> emit(yes, 5n <> emit(no, 11n <> emit(next, after)))

def bytes(code: W.Code) -> List<&2, Nat>:
  emit(code, [11n])
