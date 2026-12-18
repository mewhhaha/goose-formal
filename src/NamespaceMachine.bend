import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./LAWS.bend as L
import ./Wasm.bend as W
import ./Iteration.bend as I
import ./Backedge.bend as B
import ./LinkFrame.bend as F
import ./Target.bend as T
import ./GuardedMachine.bend as U

def ops() -> W.Code:
  B.body(T.code())

def record(ys: List<&2,List<&2,Nat>>, xs: List<&2,List<&2,Nat>>, p: Nat, a: Nat, h: Nat, b: Nat, g: Nat) -> W.Slot:
  W.get(T.inputs(ys,xs,0n,p,a,h,b,g),0n)

def header(p: W.Slot, symbol: Bool) -> W.Slot:
  match p symbol:
    case W.Record{_,_,W.Cell{_,head,_}} False{}: head
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,head,_}}} True{}: head
    case _ _: W.Unknown{}

def rows(h: W.Slot) -> W.Slot:
  match h:
    case W.Header{_,data}: data
    case _: W.Unknown{}

def entry(p: W.Slot, +i: Nat) -> W.Locals:
  W.SetAt{3n,W.Long{i},W.SetAt{6n,W.Saved{},W.SetAt{1n,W.Long{i},W.SetAt{0n,p,W.BaseLocals{}}}}}

def ready(p: W.Slot, j: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.Saved{},
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{j},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,p,ls}}}}}}}}}

def finish(limit: Nat, f: W.Flow, m: Nat) -> S.Value:
  miss : W.Code = W.Step{W.Boundary64{True{},0n},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}
  F.leave(limit,f,miss,6n,2n,m)

def run(+limit: Nat, n: Nat, p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  finish(limit,I.run(n,ops(),ready(p,j,ls),m),m)

def start(+limit: Nat, n: Nat, p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  f = I.run(n,ops(),ready(p,j,ls),m)
  finish(limit,W.limited(W.End{},f,m,limit),m)

def load(+ys: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(ys,xs,i,p,a,h,b,g),m,xs) ==
   start(1n+S.rows(xs),S.rows(xs),record(ys,xs,p,a,h,b,g),i,entry(record(ys,xs,p,a,h,b,g),i),m) : S.Value}:
  {==}

def link(xs: List<&2,List<&2,Nat>>, j: Nat) -> Nat:
  D.value(xs,j,6n)

def child(xs: List<&2,List<&2,Nat>>, j: Nat) -> Nat:
  D.value(xs,j,2n)

def saw(+h: W.Slot, k: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{k,rows(h),W.SetAt{7n,h,ls}}

def back(+xs: List<&2,List<&2,Nat>>, +p: W.Slot, +j: Nat, ls: W.Locals, used: Bool) -> W.Locals:
  +h = header(p,True{})
  +base : W.Locals = W.SetAt{4n,W.Long{child(xs,j)},saw(h,4n,ready(p,j,ls))}
  +tail = Bool.pick(W.Locals,used,saw(header(p,False{}),5n,base),base)
  W.SetAt{3n,W.Long{link(xs,j)},W.SetAt{5n,W.Long{j},saw(h,4n,tail)}}

def hit(ys: List<&2,List<&2,Nat>>, r: Nat) -> Bool:
  Nat.is_eq(D.wide(D.value(ys,r,2n)),2n)

def one(+ys: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +j: Nat, yes: S.Value, no: S.Value) -> S.Value:
  +r = child(xs,j)
  U.branch(Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),Z.compare(r,0n),Nat.cmp(r,S.rows(ys)),
    hit(ys,r),True{},j,yes,no)

def stop(+ys: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat,
         +m: Nat, +limit: Nat, +ls: W.Locals) ->
  {run(limit,0n,record(ys,xs,p,a,h,b,g),j,ls,m) == one(ys,xs,j,S.Fault{},S.Fault{}) : S.Value}:
  {==}

def next(+ys: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat,
         +m: Nat, +limit: Nat, +ls: W.Locals, +n: Nat) ->
  {run(limit,1n+n,record(ys,xs,p,a,h,b,g),j,ls,m) ==
   one(ys,xs,j,run(limit,n,record(ys,xs,p,a,h,b,g),link(xs,j),back(xs,record(ys,xs,p,a,h,b,g),j,ls,True{}),m),
            run(limit,n,record(ys,xs,p,a,h,b,g),link(xs,j),back(xs,record(ys,xs,p,a,h,b,g),j,ls,False{}),m)) : S.Value}:
  {==}

def branch(+n: Nat, +ys: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +j: Nat,
           +yes: S.Value, +no: S.Value, a: {yes == L.scan(n,ys,xs,link(xs,j)) : S.Value},
           b: {no == L.scan(n,ys,xs,link(xs,j)) : S.Value}) ->
  {one(ys,xs,j,yes,no) == L.scan(1n+n,ys,xs,j) : S.Value}:
  +r = child(xs,j)
  U.choose(Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),Z.compare(r,0n),Nat.cmp(r,S.rows(ys)),
    hit(ys,r),True{},j,yes,no,L.scan(n,ys,xs,link(xs,j)),a,b)

def simulate(n: Nat, +ys: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat,
             +m: Nat, +limit: Nat, +ls: W.Locals) ->
  {run(limit,n,record(ys,xs,p,a,h,b,g),j,ls,m) == L.scan(1n+n,ys,xs,j) : S.Value}:
  match n:
    case 0n:
      Equal.trans(S.Value,run(limit,0n,record(ys,xs,p,a,h,b,g),j,ls,m),one(ys,xs,j,S.Fault{},S.Fault{}),L.scan(1n,ys,xs,j),
        stop(ys,xs,j,p,a,h,b,g,m,limit,ls),branch(0n,ys,xs,j,S.Fault{},S.Fault{},{==},{==}))
    case 1n+ +k:
      +r = record(ys,xs,p,a,h,b,g)
      +u = back(xs,r,j,ls,True{})
      +v = back(xs,r,j,ls,False{})
      +succ = link(xs,j)
      +yes = run(limit,k,r,succ,u,m)
      +no = run(limit,k,r,succ,v,m)
      Equal.trans(S.Value,run(limit,1n+k,r,j,ls,m),one(ys,xs,j,yes,no),L.scan(1n+(1n+k),ys,xs,j),
        next(ys,xs,j,p,a,h,b,g,m,limit,ls,k),
        branch(1n+k,ys,xs,j,yes,no,simulate(k,ys,xs,succ,p,a,h,b,g,m,limit,u),simulate(k,ys,xs,succ,p,a,h,b,g,m,limit,v)))

def resume(+limit: Nat, +f: W.Flow, +m: Nat) ->
  {finish(limit,W.limited(W.End{},f,m,limit),m) == finish(limit,f,m) : S.Value}:
  %I.ended_with(f,m,limit) :
    {finish(limit,W.limited(W.End{},f,m,limit),m) == finish(limit,_,m) : S.Value}
  {==}

def compiled(+ys: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat,
             +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(ys,xs,i,p,a,h,b,g),m,xs) == L.result(ys,xs,i) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +r = record(ys,xs,p,a,h,b,g)
  +ls = entry(r,i)
  +first = start(n,S.rows(xs),r,i,ls,m)
  +mid = run(n,S.rows(xs),r,i,ls,m)
  +out = L.scan(n,ys,xs,i)
  Equal.trans(S.Value,W.walk(T.code(),T.inputs(ys,xs,i,p,a,h,b,g),m,xs),first,out,load(ys,xs,i,p,a,h,b,g,m),
    Equal.trans(S.Value,first,mid,out,resume(n,I.run(S.rows(xs),ops(),ready(r,i,ls),m),m),
      simulate(S.rows(xs),ys,xs,i,p,a,h,b,g,m,n,ls)))
