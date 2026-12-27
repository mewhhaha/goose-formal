import Base
import ./Semantics.bend as S
import ./DistanceCells.bend as C
import ./DistanceRotate.bend as D
import ./DistanceSweep.bend as P

# Track the exact arrays that the row-level argument will use. A loop
# leaves any columns past the active range in their original places.
def Fits(+n:Nat,+a:List<&2,List<&2,Nat>>) -> Type:
  {S.rows(a) == 65n : Nat} & {C.valid(n,a) == True{} : Bool}

def seed(n:Nat,+i:Nat,+a:List<&2,List<&2,Nat>>,+end:Nat,
         +ok:{Nat.is_lt(end,66n) == True{} : Bool},+ends:{Nat.add(i,n) == end : Nat},
         width:{S.rows(a) == 65n : Nat},valid:{C.valid(64n,a) == True{} : Bool}) ->
  Fits(64n,P.seeded(n,i,a)):
  match n:
    case 0n: (width,valid)
    case 1n++k:
      seed(k,1n+i,C.put(a,i,i),end,ok,P.continues(i,k,end,ends),D.retains(i,i,a,width),
           C.changed(64n,a,i,i,valid,P.bound(i,k,end,ok,ends)))

def initialized(+end:Nat,+ok:{Nat.is_lt(end,66n) == True{} : Bool}) ->
  Fits(64n,P.seeded(end,0n,C.zero())):
  seed(end,0n,C.zero(),end,ok,{==},C.count(),C.ready(64n))

def move(n:Nat,+limit:Nat,+a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,+i:Nat,+end:Nat,
         +ok:{Nat.is_lt(end,66n) == True{} : Bool},+ends:{Nat.add(i,n) == end : Nat},
         wa:{S.rows(a) == 65n : Nat},+wb:{S.rows(b) == 65n : Nat},+wc:{S.rows(c) == 65n : Nat},
         va:{C.valid(limit,a) == True{} : Bool},+vb:{C.valid(limit,b) == True{} : Bool},
         +vc:{C.valid(limit,c) == True{} : Bool}) ->
  Fits(limit,P.first(n,i,a,b,c)) & Fits(limit,P.second(n,i,b,c)):
  match n:
    case 0n: ((wa,va),(wb,vb))
    case 1n++k:
      +fit = P.bound(i,k,end,ok,ends)
      move(k,limit,D.row(i,a,b),D.row(i,b,c),c,1n+i,end,ok,P.continues(i,k,end,ends),
           D.retains(i,C.get(b,i),a,wa),D.retains(i,C.get(c,i),b,wb),wc,
           D.moved(i,limit,a,b,fit,wb,va,vb),D.moved(i,limit,b,c,fit,wc,vb,vc),vc)

def moved(+limit:Nat,+a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,+end:Nat,
          ok:{Nat.is_lt(end,66n) == True{} : Bool},wa:{S.rows(a) == 65n : Nat},wb:{S.rows(b) == 65n : Nat},
          wc:{S.rows(c) == 65n : Nat},va:{C.valid(limit,a) == True{} : Bool},vb:{C.valid(limit,b) == True{} : Bool},
          vc:{C.valid(1n+limit,c) == True{} : Bool}) ->
  Fits(1n+limit,P.first(end,0n,a,b,c)) & Fits(1n+limit,P.second(end,0n,b,c)):
  move(end,1n+limit,a,b,c,0n,end,ok,{==},wa,wb,wc,C.weaker(limit,a,va),C.weaker(limit,b,vb),vc)
