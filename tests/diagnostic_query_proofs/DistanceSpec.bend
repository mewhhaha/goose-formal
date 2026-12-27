import Base
import ./Semantics.bend as S
import ./DistanceLetter.bend as L
import ./DistanceCells.bend as C
import ./DistanceSweep.bend as P
import ./DistanceTrace.bend as T
import ./DistanceMinimum.bend as N
import ./DistanceGuard.bend as G
import ./DistanceGap.bend as H

# Character indices are zero-based. The current row gets its new
# position in column zero before considering any pair of characters.
def row(+xs:List<&2,Nat>,ys:List<&2,Nat>,a:List<&2,List<&2,Nat>>,b:List<&2,List<&2,Nat>>,
        c:List<&2,List<&2,Nat>>,+i:Nat) -> T.Row():
  T.measured(ys,i,L.at(xs,i),L.previous(xs,i),a,b,C.put(c,0n,1n+i))

def walk(left:Nat,+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,
         +a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,c:List<&2,List<&2,Nat>>,+i:Nat) -> Nat:
  match left:
    case 0n: C.get(b,S.count(ys))
    case 1n+k:
      +m = row(xs,ys,a,b,c,i)
      +next = T.values(m)
      +end : Nat = 1n+S.count(ys)
      G.choose(N.least(S.count(ys),next),limit,walk(k,xs,ys,limit,P.first(end,0n,a,b,next),P.second(end,0n,b,next),next,1n+i))

def continued(k:Nat,xs:List<&2,Nat>,+ys:List<&2,Nat>,limit:Nat,
              a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,i:Nat) -> Nat:
  +end : Nat = 1n+S.count(ys)
  walk(k,xs,ys,limit,P.first(end,0n,a,b,c),P.second(end,0n,b,c),c,1n+i)

def score(k:Nat,xs:List<&2,Nat>,ys:List<&2,Nat>,+limit:Nat,
          a:List<&2,List<&2,Nat>>,b:List<&2,List<&2,Nat>>,i:Nat,+m:T.Row()) -> Nat:
  G.choose(T.best(m),limit,continued(k,xs,ys,limit,a,b,T.values(m),i))

def rows(+xs:List<&2,Nat>,+ys:List<&2,Nat>,limit:Nat) -> Nat:
  +a = P.seeded(1n+S.count(ys),0n,C.zero())
  walk(S.count(xs),xs,ys,limit,a,a,C.zero(),0n)

def distance(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat) -> Nat:
  G.choose(H.gap(S.count(xs),S.count(ys)),limit,rows(xs,ys,limit))

def answer(xs:List<&2,Nat>,ys:List<&2,Nat>,+limit:Nat) -> Nat:
  match xs ys:
    case Nil{} _: G.over(limit)
    case _ Nil{}: G.over(limit)
    case x <> +tx y <> +ty:
      Bool.pick(Nat,Bool.and(Nat.is_le(1n+S.count(tx),64n),Nat.is_le(1n+S.count(ty),64n)),
                distance(x <> tx,y <> ty,limit),G.over(limit))
