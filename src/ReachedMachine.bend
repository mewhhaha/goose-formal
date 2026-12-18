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

import ./ChildFrame.bend as P

def ops() -> W.Code:
  B.body(T.code())

def record(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, p: Nat, a: Nat, h: Nat, b: Nat, g: Nat) -> W.Slot:
  W.get(T.inputs(xs,ys,0n,False{},p,a,h,b,g),0n)

def ready(r: W.Slot, dst: Nat, slot: Bool, i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Flag{slot},W.SetAt{7n,W.Saved{},W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Long{i},W.SetAt{3n,W.get(ls,3n),
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{dst},W.SetAt{0n,r,ls}}}}}}}}}

def miss() -> W.Code:
  W.Step{W.Boundary64{True{},0n},W.Step{W.Set{3n},W.Step{W.Br{0n},W.End{}}}}

def run(+limit: Nat, n: Nat, r: W.Slot, dst: Nat, slot: Bool, i: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  F.leave(limit,I.run(n,ops(),ready(r,dst,slot,i,ls),m),miss(),7n,3n,m)

def entry(r: W.Slot, +i: Nat, +slot: Bool) -> W.Locals:
  +ls : W.Locals = W.SetAt{2n,W.Flag{slot},W.SetAt{1n,W.Long{i},W.SetAt{0n,r,W.BaseLocals{}}}}
  W.SetAt{4n,W.Long{i},W.SetAt{8n,W.Flag{slot},W.SetAt{7n,W.Saved{},ls}}}

def load(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +slot: Bool, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,i,slot,p,a,h,b,g),m,xs) ==
    run(1n+S.rows(xs),S.rows(xs),record(xs,ys,p,a,h,b,g),i,slot,i,entry(record(xs,ys,p,a,h,b,g),i,slot),m) : S.Value}:
  +r = record(xs,ys,p,a,h,b,g)
  +ls = ready(r,i,slot,i,entry(r,i,slot))
  +limit : Nat = 1n+S.rows(xs)
  %I.ended_with(I.run(S.rows(xs),ops(),ls,m),m,limit) :
    {W.walk(T.code(),T.inputs(xs,ys,i,slot,p,a,h,b,g),m,xs) == F.leave(limit,_,miss(),7n,3n,m) : S.Value}
  {==}

def base(sign: Bool, +order: Cmp, +ref: Bool, slice: Bool, elem: Nat, direct: S.Value, checked: S.Value) -> S.Value:
  +hit = Q.load(1n,order,S.word(elem))
  S.choose(S.bit(sign),Q.load(1n,order,S.choose(S.bit(ref),hit,
    Q.load(1n,order,S.choose(S.bit(Bool.not(slice)),checked,hit)))),direct)

def descend(a: Bool, b: Bool, sign: Bool, order: Cmp, v: S.Value) -> S.Value:
  +go = S.choose(S.bit(sign),Q.load(1n,order,v),L.miss())
  S.choose(S.bit(a),go,S.choose(S.bit(Bool.not(b)),L.miss(),go))

def path(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, direct: S.Value, checked: S.Value) -> S.Value:
  +tag = D.wide(D.value(xs,i,2n))
  +sign = Cmp.is_ge(Z.compare32(D.value(xs,i,7n),0n))
  +j = L.link(xs,i)
  +id = D.value(xs,j,10n)
  +k = D.wide(id)
  +kind = D.value(ys,k,0n)
  descend(Nat.is_eq(tag,21n),Nat.is_eq(tag,22n),sign,Nat.cmp(j,S.rows(xs)),
    base(Cmp.is_ge(Z.compare32(id,0n)),Nat.cmp(k,S.rows(ys)),Nat.is_eq(kind,7n),Nat.is_eq(kind,6n),D.value(ys,k,1n),direct,checked))

def target(slot: Bool, sign: Bool, +order: Cmp, ref: Bool, first: Bool, elem: Nat, +direct: S.Value, +checked: S.Value) -> S.Value:
  S.choose(S.bit(Bool.not(slot)),S.choose(S.bit(sign),Q.load(1n,order,S.choose(S.bit(ref),
    S.choose(S.bit(Bool.not(first)),checked,Q.load(1n,order,S.word(elem))),checked)),direct),direct)

def deref(unary: Bool, mul: Bool, id: Nat, +v: S.Value) -> S.Value:
  S.choose(S.bit(Bool.not(unary)),v,S.choose(S.bit(Bool.not(mul)),v,S.word(id)))

def visit(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +dst: Nat, +slot: Bool, +i: Nat, v: S.Value, w: S.Value, y: S.Value, z: S.Value) -> S.Value:
  +id = D.value(xs,i,10n)
  +k = D.wide(id)
  deref(Nat.is_eq(D.wide(D.value(xs,i,2n)),18n),Nat.is_eq(D.value(xs,i,0n),23n),k,
    target(slot,Cmp.is_ge(Z.compare32(id,0n)),Nat.cmp(k,S.rows(ys)),Nat.is_eq(D.value(ys,k,0n),7n),
      Nat.is_eq(i,dst),D.value(ys,k,1n),path(xs,ys,i,v,w),path(xs,ys,i,y,z)))

def one(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +dst: Nat, +slot: Bool, +i: Nat, v: S.Value, w: S.Value, y: S.Value, z: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),L.miss(),Q.load(1n,Nat.cmp(i,S.rows(xs)),visit(xs,ys,dst,slot,i,v,w,y,z)))

def stop(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +dst: Nat, +slot: Bool, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,0n,record(xs,ys,p,a,h,b,g),dst,slot,i,ls,m) ==
   one(xs,ys,dst,slot,i,S.Fault{},S.Fault{},S.Fault{},S.Fault{}) : S.Value}:
  {==}

def probe(+r: W.Slot, reg: Nat, id: Nat, ls: W.Locals) -> W.Locals:
  +head = P.second(r)
  W.SetAt{6n,W.Long{id},W.SetAt{5n,P.data(head),W.SetAt{reg,head,ls}}}

# The type reads at the destination and the child are independent.
# Account for the locals they leave in each of the four cases.
def back(+xs: List<&2,List<&2,Nat>>, +r: W.Slot, dst: Nat, slot: Bool, +i: Nat, ls: W.Locals, first: Bool, second: Bool) -> W.Locals:
  +j = L.link(xs,i)
  +k = D.value(xs,j,10n)
  +base = P.rows(r)
  +row : W.Locals = W.SetAt{9n,P.address(base,i),W.SetAt{5n,base,W.SetAt{9n,P.header(r),ready(r,dst,slot,i,ls)}}}
  visit = Bool.pick(W.Locals,first,probe(r,10n,D.wide(D.value(xs,i,10n)),row),row)
  +child : W.Locals = W.SetAt{10n,W.Full32{k},W.SetAt{6n,W.Long{j},W.SetAt{5n,base,W.SetAt{10n,P.header(r),visit}}}}
  read = probe(r,11n,D.wide(k),probe(r,11n,D.wide(k),child))
  W.SetAt{4n,W.Long{j},Bool.pick(W.Locals,second,read,child)}

def next(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +dst: Nat, +slot: Bool, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,record(xs,ys,p,a,h,b,g),dst,slot,i,ls,m) ==
   one(xs,ys,dst,slot,i,
     run(limit,n,record(xs,ys,p,a,h,b,g),dst,slot,L.link(xs,i),
       back(xs,record(xs,ys,p,a,h,b,g),dst,slot,i,ls,False{},False{}),m),
     run(limit,n,record(xs,ys,p,a,h,b,g),dst,slot,L.link(xs,i),
       back(xs,record(xs,ys,p,a,h,b,g),dst,slot,i,ls,False{},True{}),m),
     run(limit,n,record(xs,ys,p,a,h,b,g),dst,slot,L.link(xs,i),
       back(xs,record(xs,ys,p,a,h,b,g),dst,slot,i,ls,True{},False{}),m),
     run(limit,n,record(xs,ys,p,a,h,b,g),dst,slot,L.link(xs,i),
       back(xs,record(xs,ys,p,a,h,b,g),dst,slot,i,ls,True{},True{}),m)) : S.Value}:
  {==}

def field(+sign: Bool, +order: Cmp, +ref: Bool, +slice: Bool, +elem: Nat, +v: S.Value) ->
  {base(sign,order,ref,slice,elem,v,v) == L.query(sign,Cmp.is_lt(order),Bool.or(ref,slice),elem,v) : S.Value}:
  match sign order ref slice:
    case False{} _ _ _: {==}
    case True{} LT{} True{} _: {==}
    case True{} LT{} False{} True{}: {==}
    case True{} LT{} False{} False{}: {==}
    case True{} EQ{} _ _: {==}
    case True{} GT{} _ _: {==}

def walk(+a: Bool, +b: Bool, +sign: Cmp, +order: Cmp, +v: S.Value, +out: S.Value, ok: {v == out : S.Value}) ->
  {descend(a,b,Cmp.is_ge(sign),order,v) == L.descend(Bool.or(a,b),Cmp.is_lt(sign),Cmp.is_lt(order),out) : S.Value}:
  match a b sign:
    case False{} False{} _: {==}
    case True{} _ LT{}: {==}
    case True{} _ EQ{}: F.terminal(order,v,out,ok)
    case True{} _ GT{}: F.terminal(order,v,out,ok)
    case False{} True{} LT{}: {==}
    case False{} True{} EQ{}: F.terminal(order,v,out,ok)
    case False{} True{} GT{}: F.terminal(order,v,out,ok)

def child(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value) -> {path(xs,ys,i,v,v) == L.child(xs,ys,i,v) : S.Value}:
  +tag = D.wide(D.value(xs,i,2n))
  +j = L.link(xs,i)
  +id = D.value(xs,j,10n)
  +k = D.wide(id)
  +order = Nat.cmp(k,S.rows(ys))
  +kind = D.value(ys,k,0n)
  +sign = Cmp.is_ge(Z.compare32(id,0n))
  +ref = Nat.is_eq(kind,7n)
  +slice = Nat.is_eq(kind,6n)
  +elem = D.value(ys,k,1n)
  walk(Nat.is_eq(tag,21n),Nat.is_eq(tag,22n),Z.compare32(D.value(xs,i,7n),0n),Nat.cmp(j,S.rows(xs)),
    base(sign,order,ref,slice,elem,v,v),L.base(ys,id,v),field(sign,order,ref,slice,elem,v))

def current(+slot: Bool, +sign: Bool, +order: Cmp, +ref: Bool, +first: Bool, +elem: Nat, +v: S.Value) ->
  {target(slot,sign,order,ref,first,elem,v,v) ==
   L.query(Bool.and(Bool.not(slot),sign),Cmp.is_lt(order),Bool.and(ref,first),elem,v) : S.Value}:
  match slot sign order ref first:
    case True{} _ _ _ _: {==}
    case False{} False{} _ _ _: {==}
    case False{} True{} EQ{} _ _: {==}
    case False{} True{} GT{} _ _: {==}
    case False{} True{} LT{} False{} _: {==}
    case False{} True{} LT{} True{} False{}: {==}
    case False{} True{} LT{} True{} True{}: {==}

def direct(+unary: Bool, +mul: Bool, +id: Nat, +v: S.Value, +out: S.Value, ok: {v == out : S.Value}) ->
  {deref(unary,mul,id,v) == Bool.pick(S.Value,Bool.and(unary,mul),S.word(id),out) : S.Value}:
  match unary mul:
    case False{} _: ok
    case True{} False{}: ok
    case True{} True{}: {==}

def checked(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +dst: Nat, +slot: Bool, +i: Nat, +v: S.Value) ->
  {visit(xs,ys,dst,slot,i,v,v,v,v) == L.visit(xs,ys,dst,slot,i,v) : S.Value}:
  +id = D.value(xs,i,10n)
  +k = D.wide(id)
  +unary = Nat.is_eq(D.wide(D.value(xs,i,2n)),18n)
  +mul = Nat.is_eq(D.value(xs,i,0n),23n)
  +sign = Cmp.is_ge(Z.compare32(id,0n))
  +order = Nat.cmp(k,S.rows(ys))
  +ref = Nat.is_eq(D.value(ys,k,0n),7n)
  +first = Nat.is_eq(i,dst)
  +elem = D.value(ys,k,1n)
  +rest = path(xs,ys,i,v,v)
  %child(xs,ys,i,v) : {visit(xs,ys,dst,slot,i,v,v,v,v) ==
    Bool.pick(S.Value,Bool.and(unary,mul),S.word(k),L.target(ys,id,slot,first,_)) : S.Value}
  direct(unary,mul,k,target(slot,sign,order,ref,first,elem,rest,rest),L.target(ys,id,slot,first,rest),
    current(slot,sign,order,ref,first,elem,rest))

def start(+neg: Bool, +order: Cmp, +v: S.Value, +out: S.Value, ok: {v == out : S.Value}) ->
  {S.choose(S.bit(neg),L.miss(),Q.load(1n,order,v)) == L.start(neg,Cmp.is_lt(order),out) : S.Value}:
  match neg:
    case True{}: {==}
    case False{}: F.terminal(order,v,out,ok)

def step(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +dst: Nat, +slot: Bool, +i: Nat, +n: Nat, +v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value,
         p0: {v0 == L.scan(n,xs,ys,dst,slot,L.link(xs,i)) : S.Value},
         p1: {v1 == L.scan(n,xs,ys,dst,slot,L.link(xs,i)) : S.Value},
         p2: {v2 == L.scan(n,xs,ys,dst,slot,L.link(xs,i)) : S.Value},
         p3: {v3 == L.scan(n,xs,ys,dst,slot,L.link(xs,i)) : S.Value}) ->
  {one(xs,ys,dst,slot,i,v0,v1,v2,v3) == L.scan(1n+n,xs,ys,dst,slot,i) : S.Value}:
  +v = L.scan(n,xs,ys,dst,slot,L.link(xs,i))
  %Equal.sym(S.Value,v0,v,p0) :
    {one(xs,ys,dst,slot,i,_,v1,v2,v3) == L.scan(1n+n,xs,ys,dst,slot,i) : S.Value}
  %Equal.sym(S.Value,v1,v,p1) :
    {one(xs,ys,dst,slot,i,v,_,v2,v3) == L.scan(1n+n,xs,ys,dst,slot,i) : S.Value}
  %Equal.sym(S.Value,v2,v,p2) :
    {one(xs,ys,dst,slot,i,v,v,_,v3) == L.scan(1n+n,xs,ys,dst,slot,i) : S.Value}
  %Equal.sym(S.Value,v3,v,p3) :
    {one(xs,ys,dst,slot,i,v,v,v,_) == L.scan(1n+n,xs,ys,dst,slot,i) : S.Value}
  start(Cmp.is_lt(Z.compare(i,0n)),Nat.cmp(i,S.rows(xs)),visit(xs,ys,dst,slot,i,v,v,v,v),L.visit(xs,ys,dst,slot,i,v),checked(xs,ys,dst,slot,i,v))

def simulate(n: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +dst: Nat, +slot: Bool, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,n,record(xs,ys,p,a,h,b,g),dst,slot,i,ls,m) == L.scan(1n+n,xs,ys,dst,slot,i) : S.Value}:
  match n:
    case 0n:
      %step(xs,ys,dst,slot,i,0n,S.Fault{},S.Fault{},S.Fault{},S.Fault{},{==},{==},{==},{==}) :
        {run(limit,0n,record(xs,ys,p,a,h,b,g),dst,slot,i,ls,m) == _ : S.Value}
      stop(limit,xs,ys,dst,slot,i,p,a,h,b,g,m,ls)
    case 1n+ +k:
      +r = record(xs,ys,p,a,h,b,g)
      +j = L.link(xs,i)
      +ls0 = back(xs,r,dst,slot,i,ls,False{},False{})
      +v0 = run(limit,k,r,dst,slot,j,ls0,m)
      +ls1 = back(xs,r,dst,slot,i,ls,False{},True{})
      +v1 = run(limit,k,r,dst,slot,j,ls1,m)
      +ls2 = back(xs,r,dst,slot,i,ls,True{},False{})
      +v2 = run(limit,k,r,dst,slot,j,ls2,m)
      +ls3 = back(xs,r,dst,slot,i,ls,True{},True{})
      +v3 = run(limit,k,r,dst,slot,j,ls3,m)
      %step(xs,ys,dst,slot,i,1n+k,v0,v1,v2,v3,
        simulate(k,limit,xs,ys,dst,slot,j,p,a,h,b,g,m,ls0),
        simulate(k,limit,xs,ys,dst,slot,j,p,a,h,b,g,m,ls1),
        simulate(k,limit,xs,ys,dst,slot,j,p,a,h,b,g,m,ls2),
        simulate(k,limit,xs,ys,dst,slot,j,p,a,h,b,g,m,ls3)) :
        {run(limit,1n+k,r,dst,slot,i,ls,m) == _ : S.Value}
      next(limit,k,xs,ys,dst,slot,i,p,a,h,b,g,m,ls)

def compiled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +slot: Bool, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,i,slot,p,a,h,b,g),m,xs) == L.result(xs,ys,i,slot) : S.Value}:
  +r = record(xs,ys,p,a,h,b,g)
  +n : Nat = 1n+S.rows(xs)
  %simulate(S.rows(xs),n,xs,ys,i,slot,i,p,a,h,b,g,m,entry(r,i,slot)) :
    {W.walk(T.code(),T.inputs(xs,ys,i,slot,p,a,h,b,g),m,xs) == _ : S.Value}
  load(xs,ys,i,slot,p,a,h,b,g,m)
