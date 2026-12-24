import Base
import ./FrameGraph.bend as H
import ./FrameProbe.bend as P
import ./ImageTypeRule.bend as X
import ./MemoStable.bend as K
import ./LayoutSchedule.bend as J
import ./WidthEffect.bend as Q
import ./RegionCache.bend as C
import ./RegionCacheFrame.bend as E
import ./RegionGraph.bend as G
import ./RegionRows.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeTotal.bend as U
import ./Bits.bend as B

# A proof witness, independent of the operational evaluator. The old
# table remains fixed, even across writes to a shared descendant.
# Each write is justified by the original bound for that query.
type Trace is Data:
  Start{}
  Image{prev: Trace,key: Nat}
  Query{prev: Trace,op: Q.Query}
  Write{prev: Trace,key: Nat,width: Nat,fields: S.Schedule}

def table(ys: List<&2,List<&2,Nat>>,r: X.Reply) -> List<&2,List<&2,Nat>>:
  match r:
    case X.Failed{}: ys
    case X.Flagged{_,zs}: zs

def apply(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,log: Trace) -> List<&2,List<&2,Nat>>:
  match log:
    case Start{}: ys
    case Image{prev,i}:
      +zs = apply(xs,ys,prev)
      table(zs,X.run(S.Exact{},xs,zs,i))
    case Query{prev,op}: Q.apply(op,xs,apply(xs,ys,prev))
    case Write{prev,i,w,_}: C.changed(apply(xs,ys,prev),i,w)

def limit(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,w: Nat) -> Bool:
  +valid = G.valid(S.Query{s},1n,xs,ys,D.At{i})
  +cost = G.weight(S.Query{s},1n,xs,ys,D.At{i})
  Bool.and(J.valid(s,False{}),Bool.and(valid,Nat.is_le(S.region_charge(B.low(32n,w)),cost)))

# What an operation has to respect for later queries. A stored answer that
# a type ends in a growing tail comes from a record with such a tail. A
# stored frame fits the bound that the starting table gives it.
def allows(op: Q.Query,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> Bool:
  match op:
    case Q.Size{_}: True{}
    case Q.Fixed{_}: True{}
    case Q.Relative{_}: True{}
    case Q.Run{_}: True{}
    case Q.Answer{i,b}: Bool.or(Bool.not(b),H.ends(xs,S.row_at(ys,i)))
    case Q.Frame{+i,n,+s}: Bool.and(J.valid(s,True{}),Bool.and(H.query(s,xs,ys,i),Nat.is_le(S.frame_size(n),H.score(s,xs,ys,i))))

def safe(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,log: Trace) -> Bool:
  match log:
    case Start{}: True{}
    case Image{prev,_}: safe(xs,ys,prev)
    case Query{prev,op}: Bool.and(allows(op,xs,ys),safe(xs,ys,prev))
    case Write{prev,i,w,s}: Bool.and(safe(xs,ys,prev),limit(s,xs,ys,i,w))

def Done(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,zs: List<&2,List<&2,Nat>>,log: Trace) -> Data:
  {apply(xs,ys,log) == zs : List<&2,List<&2,Nat>>}

def Safe(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,log: Trace) -> Data:
  {safe(xs,ys,log) == True{} : Bool}

def after(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+log: Trace,
          +i: Nat,+b: Bool,+ts: List<&2,List<&2,Nat>>,done: Done(xs,ys,zs,log),
          run: {X.run(S.Exact{},xs,zs,i) == X.Flagged{b,ts} : X.Reply}) ->
  Done(xs,ys,ts,Image{log,i}):
  %Equal.sym(List<&2,List<&2,Nat>>,apply(xs,ys,log),zs,done) :
    {table(_,X.run(S.Exact{},xs,_,i)) == ts : List<&2,List<&2,Nat>>}
  %run : {table(zs,X.run(S.Exact{},xs,zs,i)) == table(zs,_) : List<&2,List<&2,Nat>>}
  {==}

def stored(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+log: Trace,
           +i: Nat,+w: Nat,+s: S.Schedule,done: Done(xs,ys,zs,log)) ->
  Done(xs,ys,C.changed(zs,i,w),Write{log,i,w,s}):
  %done : {C.changed(apply(xs,ys,log),i,w) == C.changed(_,i,w) : List<&2,List<&2,Nat>>}
  {==}

def queried(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+log: Trace,
            +op: Q.Query,done: Done(xs,ys,zs,log)) -> Done(xs,ys,Q.apply(op,xs,zs),Query{log,op}):
  %done : {Q.apply(op,xs,apply(xs,ys,log)) == Q.apply(op,xs,_) : List<&2,List<&2,Nat>>}
  {==}

def image(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+q: F.Probe,+r: X.Reply,
          done: {X.run(S.Exact{},xs,ys,i) == r : X.Reply},stable: {E.stable(q) == True{} : Bool}) ->
  {F.read(q,table(ys,r)) == F.read(q,ys) : Nat}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,zs}:
      %done : M.ImageHeld(q,F.read(q,ys),_)
      M.image(q,S.Exact{},xs,ys,i,E.first(F.stable(q),E.unaltered(q),stable))

def calm_answer(+q: F.Probe,+ok: {E.stable(q) == True{} : Bool}) -> {K.apart(q) == True{} : Bool}:
  match q:
    case F.Count{}: {==}
    case F.Cell{+j,+k}: E.first(F.stable(F.Cell{j,k}),E.unaltered(F.Cell{j,k}),ok)
    case F.Width{_}: {==}
    case F.Frame{_}: {==}
    case F.Tail{_}: ok

def calm_frame(+q: F.Probe,ok: {E.stable(q) == True{} : Bool}) -> {P.deep(q) == True{} : Bool}:
  match q:
    case F.Count{}: {==}
    case F.Cell{_,_}: ok
    case F.Width{_}: {==}
    case F.Frame{_}: ok
    case F.Tail{_}: {==}

def calm(+op: Q.Query,+q: F.Probe,+stable: {E.stable(q) == True{} : Bool}) -> {Q.spares(op,q) == True{} : Bool}:
  match op:
    case Q.Size{_}: F.accepted(q,E.first(F.stable(q),E.unaltered(q),stable))
    case Q.Fixed{_}: F.accepted(q,E.first(F.stable(q),E.unaltered(q),stable))
    case Q.Relative{_}: F.accepted(q,E.first(F.stable(q),E.unaltered(q),stable))
    case Q.Run{_}: F.accepted(q,E.first(F.stable(q),E.unaltered(q),stable))
    case Q.Answer{_,_}: calm_answer(q,stable)
    case Q.Frame{_,_,_}: calm_frame(q,stable)

def holds(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+log: Trace,+q: F.Probe,
          +stable: {E.stable(q) == True{} : Bool}) ->
  {F.read(q,apply(xs,ys,log)) == F.read(q,ys) : Nat}:
  match log:
    case Start{}: {==}
    case Image{+prev,+i}:
      +zs = apply(xs,ys,prev)
      +r = X.run(S.Exact{},xs,zs,i)
      Equal.trans(Nat,F.read(q,table(zs,r)),F.read(q,zs),F.read(q,ys),
        image(xs,zs,i,q,r,{==},stable),holds(xs,ys,prev,q,stable))
    case Query{+prev,+op}:
      +zs = apply(xs,ys,prev)
      Equal.trans(Nat,F.read(q,Q.apply(op,xs,zs)),F.read(q,zs),F.read(q,ys),
        Q.kept(op,q,xs,zs,calm(op,q,stable)),holds(xs,ys,prev,q,stable))
    case Write{+prev,+i,+w,_}:
      +zs = apply(xs,ys,prev)
      Equal.trans(Nat,F.read(q,C.changed(zs,i,w)),F.read(q,zs),F.read(q,ys),
        E.changed(q,zs,i,w,stable),holds(xs,ys,prev,q,stable))

def read(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+log: Trace,
         +q: F.Probe,done: Done(xs,ys,zs,log),ok: Safe(xs,ys,log),stable: {E.stable(q) == True{} : Bool}) ->
  {F.read(q,zs) == F.read(q,ys) : Nat}:
  %done : {F.read(q,_) == F.read(q,ys) : Nat}
  holds(xs,ys,log,q,stable)
