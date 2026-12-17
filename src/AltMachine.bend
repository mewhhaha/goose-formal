import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Query.bend as Q
import ./Iteration.bend as I
import ./Backedge.bend as B
import ./Cursor32.bend as D
import ./LinkFrame.bend as F
import ./Target.bend as T
import ./LAWS.bend as L
import ./LinkedGuard.bend as J
import ./Sentinel.bend as N

def ops() -> W.Code:
  B.body(T.code())

def record(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, p: Nat, a: Nat, b: Nat) -> W.Slot:
  W.get(T.inputs(xs,ys,0n,p,a,b),0n)

def entry(+p: W.Slot, i: Nat, j: Nat) -> W.Locals:
  ls : W.Locals = W.SetAt{3n,W.Saved{},W.SetAt{1n,W.Long{i},W.SetAt{0n,p,W.BaseLocals{}}}}
  W.SetAt{4n,W.Full32{j},W.SetAt{6n,F.base(p),W.SetAt{4n,F.field(p,160n),ls}}}

def ready(p: W.Slot, j: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Full32{j},W.SetAt{3n,W.Saved{},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,p,ls}}}}}}}}}

def run(+limit: Nat, n: Nat, p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  F.alt(limit,I.run(n,ops(),ready(p,j,ls),m),m)

def start(+limit: Nat, n: Nat, p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  f = I.run(n,ops(),ready(p,j,ls),m)
  F.alt(limit,W.limited(W.End{},f,m,limit),m)

def load(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,i,p,a,b),m,ys) ==
   Q.load(1n,Nat.cmp(i,S.rows(xs)),start(1n+S.rows(ys),S.rows(ys),record(xs,ys,p,a,b),D.value(xs,i,0n),
     entry(record(xs,ys,p,a,b),i,D.value(xs,i,0n)),m)) : S.Value}:
  {==}

def saw(+p: W.Slot, j: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Long{D.wide(j)},W.SetAt{6n,F.next(p),W.SetAt{5n,F.field(p,184n),ls}}}

def link(+ys: List<&2,List<&2,Nat>>, j: Nat) -> Nat:
  D.value(ys,D.wide(j),4n)

def back(+ys: List<&2,List<&2,Nat>>, +p: W.Slot, +j: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Full32{link(ys,j)},saw(p,j,saw(p,j,ready(p,j,ls)))}

def step(sign: Cmp, +order: Cmp, hit: Bool, again: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),S.bit(False{}),
    Q.load(1n,order,S.choose(S.bit(Bool.not(hit)),Q.load(0n,order,again),S.bit(True{}))))

def one(+ys: List<&2,List<&2,Nat>>, +j: Nat, again: S.Value) -> S.Value:
  +i = D.wide(j)
  step(Z.compare32(j,0n),Nat.cmp(i,S.rows(ys)),Nat.is_ne(D.value(ys,i,L.key()),0n),again)

def next(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +b: Nat,
         +m: Nat, +limit: Nat, +ls: W.Locals, +n: Nat) ->
  {run(limit,1n+n,record(xs,ys,p,a,b),j,ls,m) ==
   one(ys,j,run(limit,n,record(xs,ys,p,a,b),link(ys,j),back(ys,record(xs,ys,p,a,b),j,ls),m)) : S.Value}:
  {==}

def stop(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +b: Nat,
         +m: Nat, +limit: Nat, +ls: W.Locals) ->
  {run(limit,0n,record(xs,ys,p,a,b),j,ls,m) == one(ys,j,S.Fault{}) : S.Value}:
  {==}

def choose(+sign: Cmp, +order: Cmp, +hit: Bool, +again: S.Value, +out: S.Value, ok: {again == out : S.Value}) ->
  {step(sign,order,hit,again) ==
   N.step(Cmp.is_lt(sign),Cmp.is_lt(order),hit,S.bit(True{}),S.bit(False{}),out) : S.Value}:
  match sign order hit:
    case LT{} _ _: {==}
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}
    case EQ{} LT{} True{}: {==}
    case GT{} LT{} True{}: {==}
    case EQ{} LT{} False{}: ok
    case GT{} LT{} False{}: ok

def branch(+n: Nat, +ys: List<&2,List<&2,Nat>>, +j: Nat, +again: S.Value,
           ok: {again == L.scan(n,ys,link(ys,j)) : S.Value}) ->
  {one(ys,j,again) == L.scan(1n+n,ys,j) : S.Value}:
  +i = D.wide(j)
  +order = Nat.cmp(i,S.rows(ys))
  +hit = Nat.is_ne(D.value(ys,i,L.key()),0n)
  +out = L.scan(n,ys,link(ys,j))
  %J.zero(j) : {one(ys,j,again) ==
    N.step(Cmp.is_lt(_),Cmp.is_lt(order),hit,S.bit(True{}),S.bit(False{}),out) : S.Value}
  choose(Z.compare32(j,0n),order,hit,again,out,ok)

def simulate(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat,
             +b: Nat, +m: Nat, +limit: Nat, +ls: W.Locals) ->
  {run(limit,n,record(xs,ys,p,a,b),j,ls,m) == L.scan(1n+n,ys,j) : S.Value}:
  match n:
    case 0n:
      Equal.trans(S.Value,run(limit,0n,record(xs,ys,p,a,b),j,ls,m),one(ys,j,S.Fault{}),L.scan(1n,ys,j),
        stop(xs,ys,j,p,a,b,m,limit,ls),branch(0n,ys,j,S.Fault{},{==}))
    case 1n+ +k:
      +r = record(xs,ys,p,a,b)
      +rest = back(ys,r,j,ls)
      +succ = link(ys,j)
      +again = run(limit,k,r,succ,rest,m)
      +out = L.scan(1n+(1n+k),ys,j)
      Equal.trans(S.Value,run(limit,1n+k,r,j,ls,m),one(ys,j,again),out,
        next(xs,ys,j,p,a,b,m,limit,ls,k),
        branch(1n+k,ys,j,again,simulate(k,xs,ys,succ,p,a,b,m,limit,rest)))

def compiled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,i,p,a,b),m,ys) == L.result(xs,ys,i) : S.Value}:
  +limit : Nat = 1n+S.rows(ys)
  +r = record(xs,ys,p,a,b)
  +j = D.value(xs,i,0n)
  +ls = entry(r,i,j)
  +code = W.walk(T.code(),T.inputs(xs,ys,i,p,a,b),m,ys)
  +first = start(limit,S.rows(ys),r,j,ls,m)
  +mid = run(limit,S.rows(ys),r,j,ls,m)
  +out = L.scan(limit,ys,j)
  +order = Nat.cmp(i,S.rows(xs))
  Equal.trans(S.Value,code,Q.load(1n,order,first),L.result(xs,ys,i),
    load(xs,ys,i,p,a,b,m),
    F.terminal(order,first,out,Equal.trans(S.Value,first,mid,out,
      F.resume(limit,I.run(S.rows(ys),ops(),ready(r,j,ls),m),m),
      simulate(S.rows(ys),xs,ys,j,p,a,b,m,limit,ls))))
