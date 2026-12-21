import Base
import ./BitmapSpec.bend as F
import ./Model.bend as M
import ./Semantics.bend as S

# For every permitted cursor and consistent table pair, return the
# first eligible cell strictly after the cursor, or the -1 sentinel.
law next_cell:
  for +data: List<&2,List<&2,Nat>>
  for +summary: List<&2,List<&2,Nat>>
  for +after: Nat
  for ok: {S.bit(S.bitmap_valid(data,summary,S.bits64(after))) == S.bit(True{}) : S.Value}
  {M.run(data,summary,after) == S.Good{F.next(data,summary,S.bits64(after))} : S.Value}
