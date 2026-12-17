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
import ./ClassPath.bend as H

def ops() -> W.Code:
  B.body(T.code())

def record(zs: List<&2,List<&2,Nat>>, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, p: Nat, c: Nat, a: Nat, b: Nat) -> W.Slot:
  W.get(T.inputs(zs,xs,ys,0n,p,c,a,b),0n)

def entry(+p: W.Slot, i: Nat, j: Nat) -> W.Locals:
  ls : W.Locals = W.SetAt{3n,W.Saved{},W.SetAt{1n,W.Long{i},W.SetAt{0n,p,W.BaseLocals{}}}}
  W.SetAt{4n,W.Full32{j},W.SetAt{6n,F.next(p),W.SetAt{4n,F.field(p,160n),ls}}}

def ready(p: W.Slot, j: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Full32{j},W.SetAt{3n,W.Saved{},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,p,ls}}}}}}}}}

def run(+limit: Nat, n: Nat, p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  F.alt(limit,I.run(n,ops(),ready(p,j,ls),m),m)

def start(+limit: Nat, n: Nat, p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  f = I.run(n,ops(),ready(p,j,ls),m)
  F.alt(limit,W.limited(W.End{},f,m,limit),m)

def load(+zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +c: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(zs,xs,ys,i,p,c,a,b),m,ys) ==
   Q.load(1n,Nat.cmp(i,S.rows(xs)),start(1n+S.rows(ys),S.rows(ys),record(zs,xs,ys,p,c,a,b),D.value(xs,i,0n),
     entry(record(zs,xs,ys,p,c,a,b),i,D.value(xs,i,0n)),m)) : S.Value}:
  {==}

def alts(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,_,W.Cell{_,W.Inline{rows},_}}}}: rows
    case _: W.Unknown{}

def link(+ys: List<&2,List<&2,Nat>>, j: Nat) -> Nat:
  D.value(ys,D.wide(j),4n)

def root(+ys: List<&2,List<&2,Nat>>, j: Nat) -> Nat:
  D.wide(D.value(ys,D.wide(j),0n))

# The root table is loaded first. The inner address calculation
# leaves the root ID in local 7 and the widened cursor in local 8.
def back(+ys: List<&2,List<&2,Nat>>, +p: W.Slot, +j: Nat, ls: W.Locals) -> W.Locals:
  l1 : W.Locals = W.SetAt{6n,F.base(p),W.SetAt{5n,F.field(p,64n),ready(p,j,ls)}}
  l2 : W.Locals = W.SetAt{8n,W.Long{D.wide(j)},W.SetAt{7n,alts(p),W.SetAt{5n,F.field(p,184n),l1}}}
  l3 : W.Locals = W.SetAt{7n,W.Long{root(ys,j)},l2}
  l4 : W.Locals = W.SetAt{7n,W.Long{D.wide(j)},W.SetAt{6n,alts(p),W.SetAt{5n,F.field(p,184n),l3}}}
  W.SetAt{4n,W.Full32{link(ys,j)},l4}

def step(sign: Cmp, +order: Cmp, root_order: Cmp, hit: Bool, again: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),S.bit(False{}),Q.load(1n,order,Q.load(1n,root_order,
    S.choose(S.bit(Bool.not(hit)),Q.load(0n,order,again),S.bit(True{})))))

def one(+zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, again: S.Value) -> S.Value:
  +r = root(ys,j)
  step(Z.compare32(j,0n),Nat.cmp(D.wide(j),S.rows(ys)),Nat.cmp(r,S.rows(zs)),H.hit(zs,r),again)

def next(+zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +c: Nat, +a: Nat, +b: Nat,
         +m: Nat, +limit: Nat, +ls: W.Locals, +n: Nat) ->
  {run(limit,1n+n,record(zs,xs,ys,p,c,a,b),j,ls,m) ==
   one(zs,ys,j,run(limit,n,record(zs,xs,ys,p,c,a,b),link(ys,j),back(ys,record(zs,xs,ys,p,c,a,b),j,ls),m)) : S.Value}:
  {==}

def stop(+zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +c: Nat, +a: Nat, +b: Nat,
         +m: Nat, +limit: Nat, +ls: W.Locals) ->
  {run(limit,0n,record(zs,xs,ys,p,c,a,b),j,ls,m) == one(zs,ys,j,S.Fault{}) : S.Value}:
  {==}

def choose(+sign: Cmp, +order: Cmp, +access: Cmp, +hit: Bool, +again: S.Value, +out: S.Value,
           ok: {again == out : S.Value}) ->
  {step(sign,order,access,hit,again) ==
   H.step(Cmp.is_lt(sign),Cmp.is_lt(order),Cmp.is_lt(access),hit,out) : S.Value}:
  match sign order access hit:
    case LT{} _ _ _: {==}
    case EQ{} EQ{} _ _: {==}
    case EQ{} GT{} _ _: {==}
    case GT{} EQ{} _ _: {==}
    case GT{} GT{} _ _: {==}
    case EQ{} LT{} EQ{} _: {==}
    case EQ{} LT{} GT{} _: {==}
    case GT{} LT{} EQ{} _: {==}
    case GT{} LT{} GT{} _: {==}
    case EQ{} LT{} LT{} True{}: {==}
    case GT{} LT{} LT{} True{}: {==}
    case EQ{} LT{} LT{} False{}: ok
    case GT{} LT{} LT{} False{}: ok

def branch(+n: Nat, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +again: S.Value,
           ok: {again == L.scan(n,zs,ys,link(ys,j)) : S.Value}) ->
  {one(zs,ys,j,again) == L.scan(1n+n,zs,ys,j) : S.Value}:
  +order = Nat.cmp(D.wide(j),S.rows(ys))
  +r = root(ys,j)
  +access = Nat.cmp(r,S.rows(zs))
  +hit = H.hit(zs,r)
  +out = L.scan(n,zs,ys,link(ys,j))
  %J.zero(j) : {one(zs,ys,j,again) == H.step(Cmp.is_lt(_),Cmp.is_lt(order),Cmp.is_lt(access),hit,out) : S.Value}
  choose(Z.compare32(j,0n),order,access,hit,again,out,ok)

def simulate(n: Nat, +zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +c: Nat, +a: Nat,
             +b: Nat, +m: Nat, +limit: Nat, +ls: W.Locals) ->
  {run(limit,n,record(zs,xs,ys,p,c,a,b),j,ls,m) == L.scan(1n+n,zs,ys,j) : S.Value}:
  match n:
    case 0n:
      Equal.trans(S.Value,run(limit,0n,record(zs,xs,ys,p,c,a,b),j,ls,m),one(zs,ys,j,S.Fault{}),L.scan(1n,zs,ys,j),
        stop(zs,xs,ys,j,p,c,a,b,m,limit,ls),branch(0n,zs,ys,j,S.Fault{},{==}))
    case 1n+ +k:
      +r = record(zs,xs,ys,p,c,a,b)
      +rest = back(ys,r,j,ls)
      +succ = link(ys,j)
      +again = run(limit,k,r,succ,rest,m)
      +out = L.scan(1n+(1n+k),zs,ys,j)
      Equal.trans(S.Value,run(limit,1n+k,r,j,ls,m),one(zs,ys,j,again),out,
        next(zs,xs,ys,j,p,c,a,b,m,limit,ls,k),
        branch(1n+k,zs,ys,j,again,simulate(k,zs,xs,ys,succ,p,c,a,b,m,limit,rest)))

def compiled(+zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +c: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(zs,xs,ys,i,p,c,a,b),m,ys) == L.result(zs,xs,ys,i) : S.Value}:
  +limit : Nat = 1n+S.rows(ys)
  +r = record(zs,xs,ys,p,c,a,b)
  +j = D.value(xs,i,0n)
  +ls = entry(r,i,j)
  +code = W.walk(T.code(),T.inputs(zs,xs,ys,i,p,c,a,b),m,ys)
  +first = start(limit,S.rows(ys),r,j,ls,m)
  +mid = run(limit,S.rows(ys),r,j,ls,m)
  +out = L.scan(limit,zs,ys,j)
  +order = Nat.cmp(i,S.rows(xs))
  Equal.trans(S.Value,code,Q.load(1n,order,first),L.result(zs,xs,ys,i),
    load(zs,xs,ys,i,p,c,a,b,m),
    F.terminal(order,first,out,Equal.trans(S.Value,first,mid,out,
      F.resume(limit,I.run(S.rows(ys),ops(),ready(r,j,ls),m),m),
      simulate(S.rows(ys),zs,xs,ys,j,p,c,a,b,m,limit,ls))))
