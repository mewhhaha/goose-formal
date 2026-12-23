import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z

# g_restore_regions(g_base+
def restore() -> List<&2,Nat>:
  [103n,95n,114n,101n,115n,116n,111n,114n,101n,95n,114n,101n,103n,105n,111n,110n,115n,40n,103n,95n,98n,97n,115n,101n,43n]

# ,g_watermarks+
def watermarks() -> List<&2,Nat>:
  [44n,103n,95n,119n,97n,116n,101n,114n,109n,97n,114n,107n,115n,43n]

# The call names the first released region twice and the released count.
def call(+live: Nat,+mark: Nat) -> P.Parts:
  P.PlainBytes{restore(),P.PlainNumber{mark,
    P.PlainBytes{[44n],P.PlainNumber{S.difference(64n,live,mark),
      P.PlainBytes{watermarks(),P.PlainNumber{mark,P.ClosingBytes{[41n,59n,10n]}}}}}}}

def restored(kept: Bool,+live: Nat,+mark: Nat) -> List<&2,Nat>:
  match kept:
    case True{}: Nil{}
    case False{}: P.text(call(live,mark))

# Nothing is written when no region was opened after the mark. The
# comparison is signed. Otherwise the condition says that the count of
# released regions is an i64.
law emit:
  for +xs: List<&2,Nat>
  for +live: Nat
  for +mark: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,live,mark),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,live,mark) ==
   S.Good{S.Buffer{xs,restored(Cmp.is_le(Z.compare(B.low(64n,live),B.low(64n,mark))),B.low(64n,live),B.low(64n,mark))}} : S.Value}
