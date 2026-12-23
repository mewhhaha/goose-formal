import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./WideCast.bend as L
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
  W.get(T.inputs(xs,ys,0n,p,a,h,b,g),0n)

def ready(p: W.Slot, j: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,W.Saved{},W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{j},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,p,ls}}}}}}}}}

def miss() -> W.Code:
  W.Step{W.Get{3n},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}

def run(+limit: Nat, n: Nat, p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  F.leave(limit,I.run(n,ops(),ready(p,j,ls),m),miss(),7n,2n,m)

def entry(r: W.Slot, +i: Nat) -> W.Locals:
  W.SetAt{8n,W.Flag{False{}},W.SetAt{3n,W.Long{i},W.SetAt{7n,W.Saved{},W.SetAt{1n,W.Long{i},W.SetAt{0n,r,W.BaseLocals{}}}}}}

def load(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) ==
    run(1n+S.rows(xs),S.rows(xs),record(xs,ys,p,a,h,b,g),i,entry(record(xs,ys,p,a,h,b,g),i),m) : S.Value}:
  +r = record(xs,ys,p,a,h,b,g)
  +ls = ready(r,i,entry(r,i))
  +limit : Nat = 1n+S.rows(xs)
  %I.ended_with(I.run(S.rows(xs),ops(),ls,m),m,limit) :
    {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) == F.leave(limit,_,miss(),7n,2n,m) : S.Value}
  {==}

def compare(+su: Bool, +du: Bool, +order: Cmp, +i: Nat, +go: S.Value) -> S.Value:
  +diff = Bool.pick(Bool,su,Bool.not(du),du)
  +extra = S.choose(S.bit(Bool.not(su)),S.word(i),S.choose(S.bit(du),S.word(i),
    S.choose(S.bit(Cmp.is_le(order)),S.word(i),go)))
  S.choose(S.bit(diff),extra,S.choose(S.bit(Cmp.is_ge(order)),go,extra))

def check(dn: Bool, sn: Bool, +d: Cmp, +s: Cmp, dint: Bool, sint: Bool, +i: Nat, v: S.Value) -> S.Value:
  fields = Q.load(1n,s,Q.load(1n,d,Q.load(0n,s,Q.load(0n,d,v))))
  src = Q.load(1n,s,S.choose(S.bit(Bool.not(Bool.not(sint))),fields,S.word(i)))
  dst = Q.load(1n,d,S.choose(S.bit(Bool.not(dint)),S.word(i),src))
  S.choose(S.bit(dn),S.word(i),S.choose(S.bit(sn),S.word(i),dst))

def types(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, v: S.Value) -> S.Value:
  +dst = D.value(xs,i,10n)
  +src = D.value(xs,L.link(xs,i),10n)
  +d = D.wide(dst)
  +s = D.wide(src)
  check(Cmp.is_lt(Z.compare32(dst,0n)),Cmp.is_lt(Z.compare32(src,0n)),Nat.cmp(d,S.rows(ys)),Nat.cmp(s,S.rows(ys)),
    Nat.is_eq(D.value(ys,d,0n),3n),Nat.is_eq(D.value(ys,s,0n),3n),i,
    compare(L.unsigned(D.value(ys,s,5n)),L.unsigned(D.value(ys,d,5n)),Z.compare(D.value(ys,d,2n),D.value(ys,s,2n)),
      i,v))

def enter(sign: Cmp, +order: Cmp, cast: Bool, left: Cmp, child: Cmp, +i: Nat, v: S.Value) -> S.Value:
  go = Q.load(1n,order,Q.load(0n,order,Q.load(1n,child,v)))
  test = Q.load(1n,order,S.choose(S.bit(Bool.not(Cmp.is_ge(left))),S.word(i),go))
  S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,order,S.choose(S.bit(cast),test,S.word(i))),S.word(i))

def one(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, v: S.Value) -> S.Value:
  enter(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,i,2n)),45n),
    Z.compare32(D.value(xs,i,7n),0n),Nat.cmp(L.link(xs,i),S.rows(xs)),i,types(xs,ys,i,Q.load(0n,Nat.cmp(i,S.rows(xs)),v)))

def stop(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,0n,record(xs,ys,p,a,h,b,g),i,ls,m) == one(xs,ys,i,S.Fault{}) : S.Value}:
  {==}

def node(+r: W.Slot, ls: W.Locals) -> W.Locals:
  W.SetAt{4n,P.rows(r),W.SetAt{9n,P.header(r),ls}}

def probe(+r: W.Slot, reg: Nat, id: Nat, ls: W.Locals) -> W.Locals:
  +head = P.second(r)
  W.SetAt{5n,W.Long{id},W.SetAt{4n,P.data(head),W.SetAt{reg,head,ls}}}

def back(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +r: W.Slot, +i: Nat, ls: W.Locals) -> W.Locals:
  +j = L.link(xs,i)
  +dst = D.value(xs,i,10n)
  +src = D.value(xs,j,10n)
  +d = D.wide(dst)
  +s = D.wide(src)
  +head = P.header(r)
  +base = P.rows(r)
  +ty = P.second(r)
  start = node(r,node(r,node(r,ready(r,i,ls))))
  dest : W.Locals = W.SetAt{4n,base,W.SetAt{10n,head,W.SetAt{9n,W.Full32{dst},start}}}
  child : W.Locals = W.SetAt{5n,W.Long{j},W.SetAt{6n,W.Long{i},W.SetAt{5n,base,W.SetAt{10n,head,dest}}}}
  read : W.Locals = W.SetAt{10n,W.Full32{src},child}
  kinds = probe(r,11n,s,probe(r,11n,d,read))
  su : W.Locals = W.SetAt{11n,W.Flag{L.unsigned(D.value(ys,s,5n))},probe(r,11n,s,kinds)}
  du : W.Locals = W.SetAt{12n,W.Flag{L.unsigned(D.value(ys,d,5n))},probe(r,12n,d,su)}
  sb : W.Locals = W.SetAt{4n,W.Long{D.value(ys,s,2n)},probe(r,13n,s,du)}
  db : W.Locals = W.SetAt{5n,W.Long{D.value(ys,d,2n)},W.SetAt{6n,W.Long{d},W.SetAt{5n,P.data(ty),W.SetAt{10n,ty,sb}}}}
  W.SetAt{3n,W.Long{j},W.SetAt{5n,W.Long{i},node(r,db)}}

def next(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,record(xs,ys,p,a,h,b,g),i,ls,m) ==
   one(xs,ys,i,run(limit,n,record(xs,ys,p,a,h,b,g),L.link(xs,i),back(xs,ys,record(xs,ys,p,a,h,b,g),i,ls),m)) : S.Value}:
  {==}

def widen(+su: Bool, +du: Bool, +order: Cmp, +i: Nat, +v: S.Value) ->
  {compare(su,du,order,i,v) == Bool.pick(S.Value,L.widening(su,du,order),v,S.word(i)) : S.Value}:
  match su du order:
    case False{} False{} LT{}: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}
    case False{} True{} LT{}: {==}
    case False{} True{} EQ{}: {==}
    case False{} True{} GT{}: {==}
    case True{} False{} LT{}: {==}
    case True{} False{} EQ{}: {==}
    case True{} False{} GT{}: {==}
    case True{} True{} LT{}: {==}
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}

def decide(+dn: Bool, +sn: Bool, +d: Cmp, +s: Cmp, +a: Bool, +b: Bool, +wide: Bool, +i: Nat, +v: S.Value,
           +go: S.Value, ok: {go == Bool.pick(S.Value,wide,v,S.word(i)) : S.Value}) ->
  {check(dn,sn,d,s,a,b,i,go) == L.decide(dn,sn,Cmp.is_lt(d),Cmp.is_lt(s),a,b,wide,i,v) : S.Value}:
  match dn sn d s a b:
    case True{} _ _ _ _ _: {==}
    case False{} True{} _ _ _ _: {==}
    case False{} False{} EQ{} _ _ _: {==}
    case False{} False{} GT{} _ _ _: {==}
    case False{} False{} LT{} _ False{} _: {==}
    case False{} False{} LT{} EQ{} True{} _: {==}
    case False{} False{} LT{} GT{} True{} _: {==}
    case False{} False{} LT{} LT{} True{} False{}: {==}
    case False{} False{} LT{} LT{} True{} True{}: ok

def checked(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value) ->
  {types(xs,ys,i,v) == L.types(ys,D.value(xs,i,10n),D.value(xs,L.link(xs,i),10n),i,v) : S.Value}:
  +dst = D.value(xs,i,10n)
  +src = D.value(xs,L.link(xs,i),10n)
  +d = D.wide(dst)
  +s = D.wide(src)
  +su = L.unsigned(D.value(ys,s,5n))
  +du = L.unsigned(D.value(ys,d,5n))
  +order = Z.compare(D.value(ys,d,2n),D.value(ys,s,2n))
  decide(Cmp.is_lt(Z.compare32(dst,0n)),Cmp.is_lt(Z.compare32(src,0n)),Nat.cmp(d,S.rows(ys)),Nat.cmp(s,S.rows(ys)),
    Nat.is_eq(D.value(ys,d,0n),3n),Nat.is_eq(D.value(ys,s,0n),3n),L.cast(ys,d,s),i,v,
    compare(su,du,order,i,v),widen(su,du,order,i,v))

def start(+sign: Cmp, +order: Cmp, +cast: Bool, +left: Cmp, +child: Cmp, +i: Nat, +v: S.Value,
          f: @+x:S.Value -> S.Value, +out: S.Value, ok: {f(v) == out : S.Value}) ->
  {enter(sign,order,cast,left,child,i,f(Q.load(0n,order,v))) ==
   L.step(Cmp.is_lt(sign),Cmp.is_lt(order),cast,Cmp.is_lt(left),Cmp.is_lt(child),i,out) : S.Value}:
  match sign order cast left:
    case LT{} _ _ _: {==}
    case EQ{} EQ{} _ _: {==}
    case EQ{} GT{} _ _: {==}
    case EQ{} LT{} False{} _: {==}
    case EQ{} LT{} True{} LT{}: {==}
    case EQ{} LT{} True{} EQ{}: F.terminal(child,f(v),out,ok)
    case EQ{} LT{} True{} GT{}: F.terminal(child,f(v),out,ok)
    case GT{} EQ{} _ _: {==}
    case GT{} GT{} _ _: {==}
    case GT{} LT{} False{} _: {==}
    case GT{} LT{} True{} LT{}: {==}
    case GT{} LT{} True{} EQ{}: F.terminal(child,f(v),out,ok)
    case GT{} LT{} True{} GT{}: F.terminal(child,f(v),out,ok)

def step(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat, +v: S.Value, ok: {v == L.scan(n,xs,ys,L.link(xs,i)) : S.Value}) ->
  {one(xs,ys,i,v) == L.scan(1n+n,xs,ys,i) : S.Value}:
  +j = L.link(xs,i)
  +out = L.scan(n,xs,ys,j)
  %Equal.sym(S.Value,v,out,ok) : {one(xs,ys,i,_) == L.scan(1n+n,xs,ys,i) : S.Value}
  start(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,i,2n)),45n),
    Z.compare32(D.value(xs,i,7n),0n),Nat.cmp(j,S.rows(xs)),i,out,+x => types(xs,ys,i,x),
    L.types(ys,D.value(xs,i,10n),D.value(xs,j,10n),i,out),checked(xs,ys,i,out))

def simulate(n: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,n,record(xs,ys,p,a,h,b,g),i,ls,m) == L.scan(1n+n,xs,ys,i) : S.Value}:
  match n:
    case 0n:
      %step(xs,ys,i,0n,S.Fault{},{==}) : {run(limit,0n,record(xs,ys,p,a,h,b,g),i,ls,m) == _ : S.Value}
      stop(limit,xs,ys,i,p,a,h,b,g,m,ls)
    case 1n+ +k:
      +r = record(xs,ys,p,a,h,b,g)
      +direct = back(xs,ys,r,i,ls)
      +link = L.link(xs,i)
      +v = run(limit,k,r,link,direct,m)
      %step(xs,ys,i,1n+k,v,simulate(k,limit,xs,ys,link,p,a,h,b,g,m,direct)) :
        {run(limit,1n+k,r,i,ls,m) == _ : S.Value}
      next(limit,k,xs,ys,i,p,a,h,b,g,m,ls)

def compiled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) == L.result(xs,ys,i) : S.Value}:
  +r = record(xs,ys,p,a,h,b,g)
  +n : Nat = 1n+S.rows(xs)
  %simulate(S.rows(xs),n,xs,ys,i,p,a,h,b,g,m,entry(r,i)) :
    {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) == _ : S.Value}
  load(xs,ys,i,p,a,h,b,g,m)
