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
import ./KeySearch.bend as K

def ops() -> W.Code:
  B.body(T.code())

def record(xs: List<&2,List<&2,Nat>>, p: Nat, a: Nat, h: Nat) -> W.Slot:
  W.get(T.inputs(xs,0n,0n,p,a,h),0n)

def header(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,head,_}}: head
    case _: W.Unknown{}

def rows(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,W.Header{_,data},_}}: data
    case _: W.Unknown{}

def entry(+p: W.Slot, i: Nat, key: Nat, j: Nat) -> W.Locals:
  ls : W.Locals = W.SetAt{6n,W.Saved{},W.SetAt{2n,W.Long{key},W.SetAt{1n,W.Long{i},W.SetAt{0n,p,W.BaseLocals{}}}}}
  W.SetAt{7n,W.Full32{j},W.SetAt{4n,rows(p),W.SetAt{7n,header(p),ls}}}

def ready(p: W.Slot, key: Nat, j: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.Full32{j},W.SetAt{6n,W.Saved{},
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.get(ls,3n),
    W.SetAt{2n,W.Long{key},W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,p,ls}}}}}}}}}

def finish(limit: Nat, f: W.Flow, m: Nat) -> S.Value:
  miss : W.Code = W.Step{W.Boundary64{True{},0n},W.Step{W.Set{3n},W.Step{W.Br{0n},W.End{}}}}
  F.leave(limit,f,miss,6n,3n,m)

def run(limit: Nat, n: Nat, p: W.Slot, key: Nat, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  finish(limit,I.run(n,ops(),ready(p,key,j,ls),m),m)

def start(+limit: Nat, n: Nat, p: W.Slot, key: Nat, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  f = I.run(n,ops(),ready(p,key,j,ls),m)
  finish(limit,W.limited(W.End{},f,m,limit),m)

def guard(child: Bool, sign: Cmp, +result: S.Value) -> S.Value:
  Bool.pick(S.Value,child,S.choose(S.bit(Cmp.is_ge(sign)),result,K.missing()),result)

def load(+xs: List<&2,List<&2,Nat>>, +i: Nat, +key: Nat, +p: Nat, +a: Nat, +h: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,i,key,p,a,h),m,xs) ==
   guard(L.child(),Z.compare(i,0n),Q.load(1n,Nat.cmp(i,S.rows(xs)),
     start(1n+S.rows(xs),S.rows(xs),record(xs,p,a,h),key,D.value(xs,i,4n),
       entry(record(xs,p,a,h),i,key,D.value(xs,i,4n)),m))) : S.Value}:
  {==}

def saw(+p: W.Slot, j: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{5n,W.Long{D.wide(j)},W.SetAt{4n,rows(p),W.SetAt{8n,header(p),ls}}}

def link(+xs: List<&2,List<&2,Nat>>, j: Nat) -> Nat:
  D.value(xs,D.wide(j),6n)

def back(+xs: List<&2,List<&2,Nat>>, +p: W.Slot, key: Nat, +j: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Full32{link(xs,j)},saw(p,j,saw(p,j,ready(p,key,j,ls)))}

def step(sign: Cmp, +order: Cmp, hit: Bool, child: Bool, value: Nat, again: S.Value) -> S.Value:
  +out = S.word(value)
  answer = Bool.pick(S.Value,child,Q.load(0n,order,out),out)
  S.choose(S.bit(Cmp.is_lt(sign)),K.missing(),
    Q.load(1n,order,S.choose(S.bit(Bool.not(hit)),Q.load(0n,order,again),answer)))

def one(+xs: List<&2,List<&2,Nat>>, key: Nat, +j: Nat, again: S.Value) -> S.Value:
  +i = D.wide(j)
  +row = S.row_at(xs,i)
  step(Z.compare32(j,0n),Nat.cmp(i,S.rows(xs)),K.hit(row,key),L.child(),K.value(L.child(),i,row),again)

def next(+xs: List<&2,List<&2,Nat>>, +key: Nat, +j: Nat, +p: Nat, +a: Nat, +h: Nat,
         +m: Nat, +limit: Nat, +ls: W.Locals, +n: Nat) ->
  {run(limit,1n+n,record(xs,p,a,h),key,j,ls,m) ==
   one(xs,key,j,run(limit,n,record(xs,p,a,h),key,link(xs,j),back(xs,record(xs,p,a,h),key,j,ls),m)) : S.Value}:
  {==}

def stop(+xs: List<&2,List<&2,Nat>>, +key: Nat, +j: Nat, +p: Nat, +a: Nat, +h: Nat,
         +m: Nat, +limit: Nat, +ls: W.Locals) ->
  {run(limit,0n,record(xs,p,a,h),key,j,ls,m) == one(xs,key,j,S.Fault{}) : S.Value}:
  {==}

def choose(+sign: Cmp, +order: Cmp, +hit: Bool, +child: Bool, +value: Nat,
           +again: S.Value, +out: S.Value, ok: {again == out : S.Value}) ->
  {step(sign,order,hit,child,value,again) ==
   K.step(Cmp.is_lt(sign),Cmp.is_lt(order),hit,value,out) : S.Value}:
  match sign order hit child:
    case LT{} _ _ _: {==}
    case EQ{} EQ{} _ _: {==}
    case EQ{} GT{} _ _: {==}
    case GT{} EQ{} _ _: {==}
    case GT{} GT{} _ _: {==}
    case EQ{} LT{} True{} True{}: {==}
    case GT{} LT{} True{} True{}: {==}
    case EQ{} LT{} True{} False{}: {==}
    case GT{} LT{} True{} False{}: {==}
    case EQ{} LT{} False{} _: ok
    case GT{} LT{} False{} _: ok

def branch(+n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +j: Nat, +again: S.Value,
           ok: {again == L.scan(n,xs,key,link(xs,j)) : S.Value}) ->
  {one(xs,key,j,again) == L.scan(1n+n,xs,key,j) : S.Value}:
  +i = D.wide(j)
  +order = Nat.cmp(i,S.rows(xs))
  +row = S.row_at(xs,i)
  +hit = K.hit(row,key)
  +value = K.value(L.child(),i,row)
  +out = L.scan(n,xs,key,link(xs,j))
  %J.zero(j) : {one(xs,key,j,again) == K.step(Cmp.is_lt(_),Cmp.is_lt(order),hit,value,out) : S.Value}
  choose(Z.compare32(j,0n),order,hit,L.child(),value,again,out,ok)

def simulate(n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +j: Nat, +p: Nat, +a: Nat,
             +h: Nat, +m: Nat, +limit: Nat, +ls: W.Locals) ->
  {run(limit,n,record(xs,p,a,h),key,j,ls,m) == L.scan(1n+n,xs,key,j) : S.Value}:
  match n:
    case 0n:
      Equal.trans(S.Value,run(limit,0n,record(xs,p,a,h),key,j,ls,m),one(xs,key,j,S.Fault{}),L.scan(1n,xs,key,j),
        stop(xs,key,j,p,a,h,m,limit,ls),branch(0n,xs,key,j,S.Fault{},{==}))
    case 1n+ +k:
      +r = record(xs,p,a,h)
      +rest = back(xs,r,key,j,ls)
      +succ = link(xs,j)
      +again = run(limit,k,r,key,succ,rest,m)
      +out = L.scan(1n+(1n+k),xs,key,j)
      Equal.trans(S.Value,run(limit,1n+k,r,key,j,ls,m),one(xs,key,j,again),out,
        next(xs,key,j,p,a,h,m,limit,ls,k),
        branch(1n+k,xs,key,j,again,simulate(k,xs,key,succ,p,a,h,m,limit,rest)))

def resume(+limit: Nat, +f: W.Flow, +m: Nat) ->
  {finish(limit,W.limited(W.End{},f,m,limit),m) == finish(limit,f,m) : S.Value}:
  %I.ended_with(f,m,limit) :
    {finish(limit,W.limited(W.End{},f,m,limit),m) == finish(limit,_,m) : S.Value}
  {==}

def guarded(+child: Bool, +sign: Cmp, +v: S.Value, +out: S.Value, eq: {v == out : S.Value}) ->
  {guard(child,sign,v) == K.guard(child,sign,out) : S.Value}:
  match child sign:
    case False{} _: eq
    case True{} LT{}: {==}
    case True{} EQ{}: eq
    case True{} GT{}: eq

def compiled(+xs: List<&2,List<&2,Nat>>, +i: Nat, +key: Nat, +p: Nat, +a: Nat, +h: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,i,key,p,a,h),m,xs) == L.result(xs,i,key) : S.Value}:
  +limit : Nat = 1n+S.rows(xs)
  +r = record(xs,p,a,h)
  +j = D.value(xs,i,4n)
  +ls = entry(r,i,key,j)
  +code = W.walk(T.code(),T.inputs(xs,i,key,p,a,h),m,xs)
  +first = start(limit,S.rows(xs),r,key,j,ls,m)
  +mid = run(limit,S.rows(xs),r,key,j,ls,m)
  +out = L.scan(limit,xs,key,j)
  +order = Nat.cmp(i,S.rows(xs))
  +sign = Z.compare(i,0n)
  +v = Q.load(1n,order,first)
  Equal.trans(S.Value,code,guard(L.child(),sign,v),L.result(xs,i,key),
    load(xs,i,key,p,a,h,m),
    guarded(L.child(),sign,v,S.within(Cmp.is_lt(order),out),
      F.terminal(order,first,out,Equal.trans(S.Value,first,mid,out,
        resume(limit,I.run(S.rows(xs),ops(),ready(r,key,j,ls),m),m),
        simulate(S.rows(xs),xs,key,j,p,a,h,m,limit,ls)))))
