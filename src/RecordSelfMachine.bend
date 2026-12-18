import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./LinkedGuard.bend as J
import ./GuardedPath.bend as H
import ./LAWS.bend as L
import ./GuardedSource.bend as P
import ./Wasm.bend as W
import ./Query.bend as Q
import ./Iteration.bend as I
import ./Backedge.bend as B
import ./LinkFrame.bend as F
import ./Target.bend as T
import ./GuardedMachine.bend as U

def ops() -> W.Code:
  B.body(T.code())

def record(xs: List<&2,List<&2,Nat>>, p: Nat, a: Nat, h: Nat) -> W.Slot:
  W.get(T.inputs(xs,0n,p,a,h),0n)

def header(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,head,_}}: head
    case _: W.Unknown{}

def rows(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,W.Header{_,data},_}}: data
    case _: W.Unknown{}

def entry(+p: W.Slot, i: Nat, j: Nat) -> W.Locals:
  +ls : W.Locals = W.SetAt{3n,W.Saved{},W.SetAt{1n,W.Long{i},W.SetAt{0n,p,W.BaseLocals{}}}}
  +base : W.Locals = W.SetAt{7n,rows(p),W.SetAt{4n,header(p),ls}}
  W.SetAt{4n,W.Full32{j},W.SetAt{7n,rows(p),W.SetAt{4n,header(p),base}}}

def ready(p: W.Slot, j: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Full32{j},W.SetAt{3n,W.Saved{},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,p,ls}}}}}}}}}

def run(+limit: Nat, n: Nat, p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  F.alt(limit,I.run(n,ops(),ready(p,j,ls),m),m)

def start(+limit: Nat, n: Nat, p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  f = I.run(n,ops(),ready(p,j,ls),m)
  F.alt(limit,W.limited(W.End{},f,m,limit),m)

def root(sign: Cmp, +order: Cmp, skip: Bool, v: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),S.bit(False{}),
    Q.load(1n,order,S.choose(S.bit(Bool.not(skip)),Q.load(1n,order,v),S.bit(False{}))))

def load(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,i,p,a,h),m,xs) ==
   root(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),L.skip(xs,i),
     start(1n+S.rows(xs),S.rows(xs),record(xs,p,a,h),D.value(xs,i,4n),
       entry(record(xs,p,a,h),i,D.value(xs,i,4n)),m)) : S.Value}:
  {==}

def link(xs: List<&2,List<&2,Nat>>, j: Nat) -> Nat:
  D.value(xs,D.wide(j),6n)

def child(xs: List<&2,List<&2,Nat>>, j: Nat) -> Nat:
  D.value(xs,D.wide(j),8n)

def saw(+p: W.Slot, +i: Nat, k: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Long{i},W.SetAt{7n,rows(p),W.SetAt{k,header(p),ls}}}

def back(+xs: List<&2,List<&2,Nat>>, +p: W.Slot, +j: Nat, ls: W.Locals, used: Bool) -> W.Locals:
  +r = child(xs,j)
  +base : W.Locals = W.SetAt{5n,W.Full32{r},saw(p,D.wide(j),5n,ready(p,j,ls))}
  +tail = Bool.pick(W.Locals,used,saw(p,D.wide(r),6n,base),base)
  W.SetAt{4n,W.Full32{link(xs,j)},saw(p,D.wide(j),5n,tail)}

def hit(xs: List<&2,List<&2,Nat>>, r: Nat) -> Bool:
  Nat.is_eq(D.wide(D.value(xs,D.wide(r),2n)),57n)

def one(+xs: List<&2,List<&2,Nat>>, +j: Nat, yes: S.Value, no: S.Value) -> S.Value:
  +r = child(xs,j)
  U.branch(Z.compare32(j,0n),Nat.cmp(D.wide(j),S.rows(xs)),Z.compare32(r,0n),
    Nat.cmp(D.wide(r),S.rows(xs)),hit(xs,r),False{},D.wide(j),yes,no)

def stop(+xs: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +h: Nat,
         +m: Nat, +limit: Nat, +ls: W.Locals) ->
  {run(limit,0n,record(xs,p,a,h),j,ls,m) == one(xs,j,S.Fault{},S.Fault{}) : S.Value}:
  {==}

def next(+xs: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +h: Nat,
         +m: Nat, +limit: Nat, +ls: W.Locals, +n: Nat) ->
  {run(limit,1n+n,record(xs,p,a,h),j,ls,m) ==
   one(xs,j,run(limit,n,record(xs,p,a,h),link(xs,j),back(xs,record(xs,p,a,h),j,ls,True{}),m),
            run(limit,n,record(xs,p,a,h),link(xs,j),back(xs,record(xs,p,a,h),j,ls,False{}),m)) : S.Value}:
  {==}

def branch(+n: Nat, +xs: List<&2,List<&2,Nat>>, +j: Nat, +yes: S.Value, +no: S.Value,
           a: {yes == L.scan(n,xs,link(xs,j)) : S.Value}, b: {no == L.scan(n,xs,link(xs,j)) : S.Value}) ->
  {one(xs,j,yes,no) == L.scan(1n+n,xs,j) : S.Value}:
  +i = D.wide(j)
  +r = child(xs,j)
  +order = Nat.cmp(i,S.rows(xs))
  +access = Nat.cmp(D.wide(r),S.rows(xs))
  +out = L.scan(n,xs,link(xs,j))
  %J.zero(j) :
    {one(xs,j,yes,no) == H.step(Cmp.is_lt(_),Cmp.is_lt(order),H.probe(xs,D.wide(r),L.test(),L.tag()),False{},i,out) : S.Value}
  %J.zero(r) :
    {one(xs,j,yes,no) == H.step(Cmp.is_lt(Z.compare32(j,0n)),Cmp.is_lt(order),
      H.read(Cmp.is_lt(_),Cmp.is_lt(access),S.bit(hit(xs,r))),False{},i,out) : S.Value}
  U.choose(Z.compare32(j,0n),order,Z.compare32(r,0n),access,hit(xs,r),False{},i,yes,no,out,a,b)

def simulate(n: Nat, +xs: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +h: Nat,
             +m: Nat, +limit: Nat, +ls: W.Locals) ->
  {run(limit,n,record(xs,p,a,h),j,ls,m) == L.scan(1n+n,xs,j) : S.Value}:
  match n:
    case 0n:
      Equal.trans(S.Value,run(limit,0n,record(xs,p,a,h),j,ls,m),one(xs,j,S.Fault{},S.Fault{}),L.scan(1n,xs,j),
        stop(xs,j,p,a,h,m,limit,ls),branch(0n,xs,j,S.Fault{},S.Fault{},{==},{==}))
    case 1n+ +k:
      +r = record(xs,p,a,h)
      +u = back(xs,r,j,ls,True{})
      +v = back(xs,r,j,ls,False{})
      +succ = link(xs,j)
      +yes = run(limit,k,r,succ,u,m)
      +no = run(limit,k,r,succ,v,m)
      Equal.trans(S.Value,run(limit,1n+k,r,j,ls,m),one(xs,j,yes,no),L.scan(1n+(1n+k),xs,j),
        next(xs,j,p,a,h,m,limit,ls,k),
        branch(1n+k,xs,j,yes,no,simulate(k,xs,succ,p,a,h,m,limit,u),simulate(k,xs,succ,p,a,h,m,limit,v)))

def decide(+sign: Cmp, +order: Cmp, +skip: Bool, +v: S.Value, +out: S.Value, ok: {v == out : S.Value}) ->
  {root(sign,order,skip,v) == P.start(Cmp.is_lt(sign),Cmp.is_lt(order),skip,out) : S.Value}:
  match sign order skip:
    case LT{} _ _: {==}
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}
    case EQ{} LT{} True{}: {==}
    case EQ{} LT{} False{}: ok
    case GT{} LT{} True{}: {==}
    case GT{} LT{} False{}: ok

def compiled(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,i,p,a,h),m,xs) == L.result(xs,i) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +r = record(xs,p,a,h)
  +j = D.value(xs,i,4n)
  +ls = entry(r,i,j)
  +first = start(n,S.rows(xs),r,j,ls,m)
  +mid = run(n,S.rows(xs),r,j,ls,m)
  +out = L.scan(n,xs,j)
  +order = Nat.cmp(i,S.rows(xs))
  +sign = Z.compare(i,0n)
  Equal.trans(S.Value,W.walk(T.code(),T.inputs(xs,i,p,a,h),m,xs),root(sign,order,L.skip(xs,i),first),L.result(xs,i),
    load(xs,i,p,a,h,m),decide(sign,order,L.skip(xs,i),first,out,Equal.trans(S.Value,first,mid,out,
      F.resume(n,I.run(S.rows(xs),ops(),ready(r,j,ls),m),m),simulate(S.rows(xs),xs,j,p,a,h,m,n,ls))))
