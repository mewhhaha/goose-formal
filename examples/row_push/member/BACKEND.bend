import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./NodeWrites.bend as N
import ./PROOF.bend as P
import ./Target.bend as Target

# The machine counts published rows. The source takes the length of
# the intermediate table after adding the member.
def agreement(+xs: List<&2,List<&2,Nat>>, +a: List<&2,S.Cell>, +b: List<&2,S.Cell>) ->
  {P.linked(xs,a,b,1n+S.rows(xs)) ==
   P.link(S.word(S.rows(xs)),S.put(4n,S.table(P.both(xs,a,b)),S.blank()),
          S.word(B.low(32n,S.rows(S.extend_cells(xs,a))))) : S.Value}:
  +i = S.rows(S.extend_cells(xs,a))
  +p = S.put(4n,S.table(P.both(xs,a,b)),S.blank())
  %P.length(xs,a) :
    {P.linked(xs,a,b,_) == P.link(S.word(S.rows(xs)),p,S.word(B.low(32n,i))) : S.Value}
  Equal.sym(S.Value,P.link(S.word(S.rows(xs)),p,S.word(B.low(32n,i))),P.linked(xs,a,b,i),P.commit(xs,a,b,i))

def Target.execution(xs,base,field,record,data0,header0,m):
  agreement(xs,N.empty(21n,field),N.empty(17n,base))
