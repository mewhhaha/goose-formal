import Base
import ./CloneStable.bend as C
import ./FrameCache.bend as B
import ./FrameProbe.bend as P
import ./ImageTypeRule.bend as X
import ./MemoStable.bend as K
import ./RelativeStable.bend as L
import ./RunRule.bend as U
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as H
import ./StageFrame.bend as W
import ./StorageRule.bend as F
import ./StorageStable.bend as E
import ./TailRule.bend as R

# The operations that a search can run between two region widths. Each one
# only revises memo words and frames, and none touches a cached width.
type Query is Data:
  Size{key: Nat}
  Fixed{key: Nat}
  Relative{key: Nat}
  Run{key: Nat}
  Answer{key: Nat,value: Bool}
  Frame{key: Nat,size: Nat,plan: S.Schedule}

def table(ys: List<&2,List<&2,Nat>>,r: X.Reply) -> List<&2,List<&2,Nat>>:
  match r:
    case X.Failed{}: ys
    case X.Flagged{_,zs}: zs

def sized(ys: List<&2,List<&2,Nat>>,r: D.Reply) -> List<&2,List<&2,Nat>>:
  match r:
    case D.Failed{}: ys
    case D.Sized{_,zs}: zs

def apply(op: Query,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  match op:
    case Size{i}: sized(ys,X.classify(xs,ys,i,S.Exact{}))
    case Fixed{i}: table(ys,R.fixed(R.Plain{S.Exact{}},xs,ys,i))
    case Relative{i}: table(ys,R.relative(R.Plain{S.Exact{}},xs,ys,i))
    case Run{i}: table(ys,U.run(S.Exact{},xs,ys,i))
    case Answer{i,b}: R.changed(ys,i,b)
    case Frame{i,n,_}: B.changed(ys,i,n)

def replied(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+r: X.Reply,ok: C.Held(q,H.read(q,ys),r)) ->
  {H.read(q,table(ys,r)) == H.read(q,ys) : Nat}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{_,_}: ok

def measured(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+r: D.Reply,ok: H.Held(q,H.read(q,ys),r)) ->
  {H.read(q,sized(ys,r)) == H.read(q,ys) : Nat}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{_,_}: ok

# The stored answer about a tail and the stored frame are the only entries
# that an operation changes under their own probe.
def spares(op: Query,q: H.Probe) -> Bool:
  match op:
    case Size{_}: H.observable(q)
    case Fixed{_}: H.observable(q)
    case Relative{_}: H.observable(q)
    case Run{_}: H.observable(q)
    case Answer{_,_}: K.apart(q)
    case Frame{_,_,_}: P.deep(q)

def kept(+op: Query,+q: H.Probe,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         safe: {spares(op,q) == True{} : Bool}) ->
  {H.read(q,apply(op,xs,ys)) == H.read(q,ys) : Nat}:
  match op:
    case Size{+i}:
      measured(q,ys,X.classify(xs,ys,i,S.Exact{}),
        H.observe(F.plan(xs,ys),q,S.Exact{},xs,ys,D.At{i},D.Class0{},safe))
    case Fixed{+i}:
      replied(q,ys,R.fixed(R.Plain{S.Exact{}},xs,ys,i),E.frame(F.plan(xs,ys),q,S.Exact{},xs,ys,D.At{i},safe))
    case Relative{+i}:
      replied(q,ys,R.relative(R.Plain{S.Exact{}},xs,ys,i),
        L.frame(F.plan(xs,ys),q,True{},S.Exact{},False{},xs,ys,D.At{i},safe))
    case Run{+i}: replied(q,ys,U.run(S.Exact{},xs,ys,i),W.observe(q,S.Exact{},xs,ys,i,safe))
    case Answer{+i,+b}: K.tail(q,ys,i,b,safe)
    case Frame{+i,+n,_}: P.framed(q,ys,i,n,safe)
