import Base
import ./Semantics.bend as S
import ./DistanceCells.bend as C
import ./DistanceDifference.bend as F

# The signed computation in the query returns the natural absolute
# distance between the two slice lengths.
def gap(a:Nat,b:Nat) -> Nat:
  match a b:
    case 0n 0n: 0n
    case 0n 1n+j: 1n+j
    case 1n+i 0n: 1n+i
    case 1n+i 1n+j: gap(i,j)

def Exact(+d:Nat,+n:Nat) -> Type:
  {F.absolute(d) == S.word(n) : S.Value} & {Nat.is_lt(n,65n) == True{} : Bool}

def renamed(+d:Nat,+e:Nat,+m:Nat,+n:Nat,first:{d == e : Nat},second:{m == n : Nat},ok:Exact(e,n)) ->
  Exact(d,m):
  %Equal.sym(Nat,d,e,first) : Exact(_,m)
  %Equal.sym(Nat,m,n,second) : Exact(e,_)
  ok

def exact(+a:Nat,+b:Nat,+fa:{Nat.is_lt(a,65n) == True{} : Bool},+fb:{Nat.is_lt(b,65n) == True{} : Bool}) ->
  Exact(S.difference(64n,a,b),gap(a,b)):
  match a b:
    case 0n 0n: renamed(S.difference(64n,0n,0n),0n,gap(0n,0n),0n,{==},{==},({==},{==}))
    case 0n 1n++j:
      +d = S.difference(64n,0n,1n+j)
      renamed(d,d,gap(0n,1n+j),1n+j,{==},{==},(F.negative(j,fb),fb))
    case 1n++i 0n:
      renamed(S.difference(64n,1n+i,0n),1n+i,gap(1n+i,0n),1n+i,{==},{==},(F.positive(i,fa),fa))
    case 1n++i 1n++j:
      renamed(S.difference(64n,1n+i,1n+j),S.difference(64n,i,j),gap(1n+i,1n+j),gap(i,j),{==},{==},
              exact(i,j,C.small(i,64n,fa),C.small(j,64n,fb)))
