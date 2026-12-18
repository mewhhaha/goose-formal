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
  W.get(T.inputs(xs,ys,0n,0n,0n,p,0n,a,h,b,g),0n)

def ready(r: W.Slot, i: Nat, owner: Nat, token: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{10n,W.Flag{False{}},W.SetAt{9n,W.Saved{},W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),
    W.SetAt{6n,W.get(ls,6n),W.SetAt{5n,W.Long{i},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{token},
    W.SetAt{2n,W.Long{owner},W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,r,ls}}}}}}}}}}}

def miss() -> W.Code:
  W.Step{W.Get{3n},W.Step{W.Set{4n},W.Step{W.Br{0n},W.End{}}}}

def run(+limit: Nat, n: Nat, r: W.Slot, i: Nat, owner: Nat, token: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  F.leave(limit,I.run(n,ops(),ready(r,i,owner,token,ls),m),miss(),9n,4n,m)

def entry(r: W.Slot, c: Nat, +i: Nat, owner: Nat, token: Nat) -> W.Locals:
  check : W.Slot = W.Record{c,0n,W.Cell{1424n,W.Long{i},W.Unknown{}}}
  args : W.Locals = W.SetAt{3n,W.Long{token},W.SetAt{2n,W.Long{owner},W.SetAt{1n,check,W.SetAt{0n,r,W.BaseLocals{}}}}}
  W.SetAt{10n,W.Flag{False{}},W.SetAt{5n,W.Long{i},W.SetAt{9n,W.Saved{},args}}}

def load(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +owner: Nat, +token: Nat, +p: Nat, +c: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,i,owner,token,p,c,a,h,b,g),m,xs) ==
    run(1n+S.rows(xs),S.rows(xs),record(xs,ys,p,a,h,b,g),i,owner,token,
      entry(record(xs,ys,p,a,h,b,g),c,i,owner,token),m) : S.Value}:
  +r = record(xs,ys,p,a,h,b,g)
  +ls = ready(r,i,owner,token,entry(r,c,i,owner,token))
  +limit : Nat = 1n+S.rows(xs)
  %I.ended_with(I.run(S.rows(xs),ops(),ls,m),m,limit) :
    {W.walk(T.code(),T.inputs(xs,ys,i,owner,token,p,c,a,h,b,g),m,xs) == F.leave(limit,_,miss(),9n,4n,m) : S.Value}
  {==}

def visit(neg: Bool, +order: Cmp, sign: Cmp, bound: Cmp, hit: Bool, +token: Nat, value: Nat, v: S.Value) -> S.Value:
  row = S.choose(S.bit(Bool.not(hit)),v,Q.load(0n,order,S.word(value)))
  found = S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,bound,row),S.word(token))
  S.choose(S.bit(neg),S.word(token),Q.load(1n,order,found))

def one(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +owner: Nat, +token: Nat, v: S.Value) -> S.Value:
  +j = L.symbol(xs,i)
  visit(Cmp.is_lt(Z.compare(i,0n)),Nat.cmp(i,S.rows(xs)),Z.compare32(j,0n),
    Nat.cmp(D.wide(j),S.rows(ys)),Nat.is_eq(L.parent(ys,j),owner),token,D.wide(D.value(xs,i,3n)),v)

def stop(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +owner: Nat, +token: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,0n,record(xs,ys,p,a,h,b,g),i,owner,token,ls,m) == one(xs,ys,i,owner,token,S.Fault{}) : S.Value}:
  {==}

def back(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +r: W.Slot, +i: Nat, owner: Nat, token: Nat, ls: W.Locals) -> W.Locals:
  +j = L.symbol(xs,i)
  +parent = L.parent(ys,j)
  +symbols = P.second(r)
  row : W.Locals = W.SetAt{11n,W.Full32{j},W.SetAt{6n,P.rows(r),W.SetAt{11n,P.header(r),ready(r,i,owner,token,ls)}}}
  link : W.Locals = W.SetAt{7n,W.Long{D.wide(j)},W.SetAt{6n,P.data(symbols),W.SetAt{12n,symbols,row}}}
  W.SetAt{5n,W.Long{parent},W.SetAt{6n,W.Long{parent},link}}

def next(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +owner: Nat, +token: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,record(xs,ys,p,a,h,b,g),i,owner,token,ls,m) ==
   one(xs,ys,i,owner,token,run(limit,n,record(xs,ys,p,a,h,b,g),L.parent(ys,L.symbol(xs,i)),owner,token,
     back(xs,ys,record(xs,ys,p,a,h,b,g),i,owner,token,ls),m)) : S.Value}:
  {==}

def decide(+neg: Bool, +order: Cmp, +sign: Cmp, +bound: Cmp, +hit: Bool, +token: Nat, +value: Nat, +v: S.Value) ->
  {visit(neg,order,sign,bound,hit,token,value,v) ==
   L.step(neg,Cmp.is_lt(order),token,L.found(Cmp.is_lt(sign),Cmp.is_lt(bound),hit,token,value,v)) : S.Value}:
  match neg order sign bound hit:
    case True{} _ _ _ _: {==}
    case False{} EQ{} _ _ _: {==}
    case False{} GT{} _ _ _: {==}
    case False{} LT{} LT{} _ _: {==}
    case False{} LT{} EQ{} EQ{} _: {==}
    case False{} LT{} EQ{} GT{} _: {==}
    case False{} LT{} EQ{} LT{} False{}: {==}
    case False{} LT{} EQ{} LT{} True{}: {==}
    case False{} LT{} GT{} EQ{} _: {==}
    case False{} LT{} GT{} GT{} _: {==}
    case False{} LT{} GT{} LT{} False{}: {==}
    case False{} LT{} GT{} LT{} True{}: {==}

def step(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +owner: Nat, +token: Nat, +n: Nat, +v: S.Value, ok: {v == L.scan(n,xs,ys,L.parent(ys,L.symbol(xs,i)),owner,token) : S.Value}) ->
  {one(xs,ys,i,owner,token,v) == L.scan(1n+n,xs,ys,i,owner,token) : S.Value}:
  +j = L.symbol(xs,i)
  +parent = L.parent(ys,j)
  +out = L.scan(n,xs,ys,parent,owner,token)
  %Equal.sym(S.Value,v,out,ok) : {one(xs,ys,i,owner,token,_) == L.scan(1n+n,xs,ys,i,owner,token) : S.Value}
  decide(Cmp.is_lt(Z.compare(i,0n)),Nat.cmp(i,S.rows(xs)),Z.compare32(j,0n),
    Nat.cmp(D.wide(j),S.rows(ys)),Nat.is_eq(parent,owner),token,D.wide(D.value(xs,i,3n)),out)

def simulate(n: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +owner: Nat, +token: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,n,record(xs,ys,p,a,h,b,g),i,owner,token,ls,m) == L.scan(1n+n,xs,ys,i,owner,token) : S.Value}:
  match n:
    case 0n:
      %step(xs,ys,i,owner,token,0n,S.Fault{},{==}) :
        {run(limit,0n,record(xs,ys,p,a,h,b,g),i,owner,token,ls,m) == _ : S.Value}
      stop(limit,xs,ys,i,owner,token,p,a,h,b,g,m,ls)
    case 1n+ +k:
      +r = record(xs,ys,p,a,h,b,g)
      +direct = back(xs,ys,r,i,owner,token,ls)
      +link = L.parent(ys,L.symbol(xs,i))
      +v = run(limit,k,r,link,owner,token,direct,m)
      %step(xs,ys,i,owner,token,1n+k,v,simulate(k,limit,xs,ys,link,owner,token,p,a,h,b,g,m,direct)) :
        {run(limit,1n+k,r,i,owner,token,ls,m) == _ : S.Value}
      next(limit,k,xs,ys,i,owner,token,p,a,h,b,g,m,ls)

def compiled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +owner: Nat, +token: Nat, +p: Nat, +c: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,i,owner,token,p,c,a,h,b,g),m,xs) == L.result(xs,ys,i,owner,token) : S.Value}:
  +r = record(xs,ys,p,a,h,b,g)
  +n : Nat = 1n+S.rows(xs)
  %simulate(S.rows(xs),n,xs,ys,i,owner,token,p,a,h,b,g,m,entry(r,c,i,owner,token)) :
    {W.walk(T.code(),T.inputs(xs,ys,i,owner,token,p,c,a,h,b,g),m,xs) == _ : S.Value}
  load(xs,ys,i,owner,token,p,c,a,h,b,g,m)
