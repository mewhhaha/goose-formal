import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./LAWS.bend as L
import ./Wasm.bend as W
import ./Query.bend as Q
import ./Iteration.bend as I
import ./Backedge.bend as B
import ./LinkFrame.bend as F
import ./Target.bend as T

def ops() -> W.Code:
  B.body(T.code())

def entry(xs: List<&2,List<&2,Nat>>, +i: Nat, p: Nat, a: Nat, h: Nat) -> W.Locals:
  W.SetAt{5n,W.Long{i},W.SetAt{3n,W.Saved{},T.inputs(xs,i,p,a,h)}}

def ready(xs: List<&2,List<&2,Nat>>, i: Nat, p: Nat, a: Nat, h: Nat, +ls: W.Locals) -> W.Locals:
  record = W.get(T.inputs(xs,0n,p,a,h),0n)
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.Long{i},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Saved{},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,record,ls}}}}}}}}}

def run(+limit: Nat, n: Nat, xs: List<&2,List<&2,Nat>>, i: Nat, p: Nat, a: Nat, h: Nat,
        +m: Nat, ls: W.Locals) -> S.Value:
  F.alt(limit,I.run(n,ops(),ready(xs,i,p,a,h,ls),m),m)

def load(+k: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +m: Nat) ->
  {W.run_with(T.code(),T.inputs(xs,i,p,a,h),m,1n+k) ==
   run(1n+k,k,xs,i,p,a,h,m,entry(xs,i,p,a,h)) : S.Value}:
  +ls = ready(xs,i,p,a,h,entry(xs,i,p,a,h))
  %I.ended_with(I.run(k,ops(),ls,m),m,1n+k) :
    {W.run_with(T.code(),T.inputs(xs,i,p,a,h),m,1n+k) == F.alt(1n+k,_,m) : S.Value}
  {==}

# The packed table is in local 6. The pointer in local 4 changes
# from the array header to the selected 64-byte Node.
def back(+xs: List<&2,List<&2,Nat>>, +i: Nat, p: Nat, +a: Nat, +h: Nat, ls: W.Locals) -> W.Locals:
  +cols : W.Slot = W.Column{0n,0n,W.Word{},W.Column{16n,2n,W.Dword{},W.Column{36n,7n,W.Dword{},W.Unknown{}}}}
  +rows : W.Slot = W.Rows{a,64n,cols,xs}
  addr : W.Slot = W.Record{Nat.add(a,Nat.mul(i,64n)),0n,W.RowData{64n,W.project(cols,S.row_at(xs,i))}}
  W.SetAt{5n,W.Long{L.link(xs,i)},W.SetAt{4n,addr,W.SetAt{6n,rows,
    W.SetAt{4n,W.Header{h,rows},ready(xs,i,p,a,h,ls)}}}}

def jump(name: Bool, unary: Bool, mul: Bool, member: Bool, index: Bool, +more: S.Value) -> S.Value:
  +follow = S.choose(S.bit(member),more,S.choose(S.bit(index),more,S.bit(False{})))
  S.choose(S.bit(name),S.choose(S.bit(unary),follow,S.choose(S.bit(mul),follow,S.bit(True{}))),S.bit(True{}))

def one(+xs: List<&2,List<&2,Nat>>, +i: Nat, more: S.Value) -> S.Value:
  +tag = D.wide(D.value(xs,i,2n))
  S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(False{}),
    Q.load(1n,Nat.cmp(i,S.rows(xs)),jump(Nat.is_ne(tag,17n),Nat.is_ne(tag,18n),
      Nat.is_ne(D.value(xs,i,0n),23n),Nat.is_eq(tag,21n),Nat.is_eq(tag,22n),more)))

def stop(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat,
         +m: Nat, +ls: W.Locals) ->
  {run(limit,0n,xs,i,p,a,h,m,ls) == one(xs,i,S.Fault{}) : S.Value}:
  {==}

def next(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat,
         +h: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,xs,i,p,a,h,m,ls) ==
   one(xs,i,run(limit,n,xs,L.link(xs,i),p,a,h,m,back(xs,i,p,a,h,ls))) : S.Value}:
  {==}

def choice(+name: Bool, +unary: Bool, +mul: Bool, +member: Bool, +index: Bool, +more: S.Value) ->
  {jump(Bool.not(name),Bool.not(unary),Bool.not(mul),member,index,more) ==
   Bool.pick(S.Value,Bool.or(name,Bool.and(unary,mul)),S.bit(True{}),
     Bool.pick(S.Value,Bool.or(member,index),more,S.bit(False{}))) : S.Value}:
  match name unary mul member index:
    case True{} _ _ _ _: {==}
    case False{} True{} True{} _ _: {==}
    case False{} True{} False{} True{} _: {==}
    case False{} True{} False{} False{} True{}: {==}
    case False{} True{} False{} False{} False{}: {==}
    case False{} False{} _ True{} _: {==}
    case False{} False{} _ False{} True{}: {==}
    case False{} False{} _ False{} False{}: {==}

def enter(+neg: Bool, +order: Cmp, +v: S.Value, +out: S.Value, ok: {v == out : S.Value}) ->
  {S.choose(S.bit(neg),S.bit(False{}),Q.load(1n,order,v)) ==
   Bool.pick(S.Value,neg,S.bit(False{}),S.within(Cmp.is_lt(order),out)) : S.Value}:
  match neg:
    case True{}: {==}
    case False{}: F.terminal(order,v,out,ok)

def step(+xs: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat, +v: S.Value,
         ok: {v == L.scan(n,xs,L.link(xs,i)) : S.Value}) ->
  {one(xs,i,v) == L.scan(1n+n,xs,i) : S.Value}:
  +tag = D.wide(D.value(xs,i,2n))
  +mul = D.value(xs,i,0n)
  %ok : {one(xs,i,v) == L.step(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i),_) : S.Value}
  enter(Cmp.is_lt(Z.compare(i,0n)),Nat.cmp(i,S.rows(xs)),
    jump(Nat.is_ne(tag,17n),Nat.is_ne(tag,18n),Nat.is_ne(mul,23n),Nat.is_eq(tag,21n),Nat.is_eq(tag,22n),v),
    L.decide(tag,mul,v),choice(Nat.is_eq(tag,17n),Nat.is_eq(tag,18n),Nat.is_eq(mul,23n),
      Nat.is_eq(tag,21n),Nat.is_eq(tag,22n),v))

def simulate(n: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat,
             +m: Nat, +ls: W.Locals) ->
  {run(limit,n,xs,i,p,a,h,m,ls) == L.scan(1n+n,xs,i) : S.Value}:
  match n:
    case 0n:
      %step(xs,i,0n,S.Fault{},{==}) : {run(limit,0n,xs,i,p,a,h,m,ls) == _ : S.Value}
      stop(limit,xs,i,p,a,h,m,ls)
    case 1n+ +k:
      +tail = back(xs,i,p,a,h,ls)
      +j = L.link(xs,i)
      +v = run(limit,k,xs,j,p,a,h,m,tail)
      %step(xs,i,1n+k,v,simulate(k,limit,xs,j,p,a,h,m,tail)) :
        {run(limit,1n+k,xs,i,p,a,h,m,ls) == _ : S.Value}
      next(limit,k,xs,i,p,a,h,m,ls)

def compiled(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,i,p,a,h),m,xs) == L.result(xs,i) : S.Value}:
  %simulate(S.rows(xs),1n+S.rows(xs),xs,i,p,a,h,m,entry(xs,i,p,a,h)) :
    {W.walk(T.code(),T.inputs(xs,i,p,a,h),m,xs) == _ : S.Value}
  load(S.rows(xs),xs,i,p,a,h,m)
