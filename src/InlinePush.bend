import Base
import ./Bounds.bend as B
import ./Grid.bend as G
import ./InlineAppend.bend as A
import ./LebWrite.bend as Byte
import ./Residue.bend as Re
import ./Semantics.bend as S
import ./Sequence.bend as Seq
import ./Store.bend as Store
import ./Threshold.bend as H
import ./Wasm.bend as W

def count(+zs: List<&2,Nat>,+b: Nat) ->
  {S.count(S.append(zs,b)) == 1n+S.count(zs) : Nat}:
  %Equal.sym(List<&2,Nat>,S.append(zs,b),S.concat(zs,[b]),Byte.last(zs,b)) :
    {S.count(_) == 1n+S.count(zs) : Nat}
  Equal.trans(Nat,S.count(S.concat(zs,[b])),Nat.add(S.count(zs),1n),1n+S.count(zs),
    Store.count(zs,[b]),B.swap(S.count(zs),1n))

def pushed(+under: Bool,+fits: Bool,same: Bool,f: W.Flow) -> W.Flow:
  A.guard(under,A.guard(fits,A.guard(fits,A.guard(Bool.and(same,under),f))))

def one(+n: Nat,+cap: Nat,room: G.Le(1n+n,cap)) ->
  {Nat.is_le(Nat.add(n,1n),cap) == True{} : Bool}:
  %Equal.sym(Nat,Nat.add(n,1n),1n+n,B.swap(n,1n)) :
    {Nat.is_le(_,cap) == True{} : Bool}
  H.le(1n+n,cap,room)

def allowed(+n: Nat,+cap: Nat,+f: W.Flow,room: G.Le(1n+n,cap) & G.Le(1n+n,cap)) ->
  {pushed(Nat.is_lt(n,cap),Nat.is_le(Nat.add(n,1n),cap),Nat.is_eq(n,n),f) == f : W.Flow}:
  (a,b) = room
  %Equal.sym(Bool,Nat.is_lt(n,cap),True{},Re.smaller(n,cap,a)) :
    {pushed(_,Nat.is_le(Nat.add(n,1n),cap),Nat.is_eq(n,n),f) == f : W.Flow}
  %Equal.sym(Bool,Nat.is_le(Nat.add(n,1n),cap),True{},one(n,cap,b)) :
    {pushed(True{},_,Nat.is_eq(n,n),f) == f : W.Flow}
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Seq.reflexive(n)) :
    {pushed(True{},True{},_,f) == f : W.Flow}
  {==}

def longer(xs: List<&2,Nat>,+ys: List<&2,Nat>,cap: Nat,top: Nat,mem: W.Locals,b: Nat) -> W.State:
  +n = S.count(ys)
  W.Writing{W.Saved{},xs,S.append(ys,b),1n+n,Nat.add(n,1n),cap,W.Area{top,mem,W.Unknown{}}}

def counters(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+top: Nat,+mem: W.Locals,+b: Nat) ->
  {longer(xs,ys,cap,top,mem,b) == A.complete(W.Saved{},xs,S.append(ys,b),cap,top,mem) : W.State}:
  +n = S.count(ys)
  +out = S.append(ys,b)
  +area : W.Workspace = W.Area{top,mem,W.Unknown{}}
  %Equal.sym(Nat,S.count(out),1n+n,count(ys,b)) :
    {longer(xs,ys,cap,top,mem,b) == A.state(W.Saved{},xs,out,_,cap,top,mem) : W.State}
  %Equal.sym(Nat,Nat.add(n,1n),1n+n,B.swap(n,1n)) :
    {W.Writing{W.Saved{},xs,out,1n+n,_,cap,area} == A.state(W.Saved{},xs,out,1n+n,cap,top,mem) : W.State}
  {==}

def checked(+b: Bool,v: S.Value) -> S.Value:
  S.choose(S.bit(Bool.and(b,b)),v,S.Fault{})

def observed(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat) ->
  {W.observe_write(W.Unknown{},xs,ys,S.count(ys),S.count(ys),cap) == S.Good{S.Buffer{xs,ys}} : S.Value}:
  +v : S.Value = S.Good{S.Buffer{xs,ys}}
  +n = S.count(ys)
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Seq.reflexive(n)) :
    {checked(_,v) == v : S.Value}
  {==}
