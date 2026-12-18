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
import ./Bits.bend as Bit

import ./ChildFrame.bend as P

def ops() -> W.Code:
  B.body(T.code())

def record(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, p: Nat, a: Nat, h: Nat, b: Nat, g: Nat) -> W.Slot:
  W.get(T.inputs(xs,ys,0n,p,a,h,b,g),0n)

def ready(p: W.Slot, j: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.Flag{False{}},W.SetAt{6n,W.Saved{},
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{j},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,p,ls}}}}}}}}}

def miss() -> W.Code:
  W.Step{W.Get{3n},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}

def run(+limit: Nat, n: Nat, p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  F.leave(limit,I.run(n,ops(),ready(p,j,ls),m),miss(),6n,2n,m)

def entry(r: W.Slot, +i: Nat) -> W.Locals:
  W.SetAt{7n,W.Flag{False{}},W.SetAt{3n,W.Long{i},W.SetAt{6n,W.Saved{},W.SetAt{1n,W.Long{i},W.SetAt{0n,r,W.BaseLocals{}}}}}}

def load(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) ==
    run(1n+S.rows(xs),S.rows(xs),record(xs,ys,p,a,h,b,g),i,entry(record(xs,ys,p,a,h,b,g),i),m) : S.Value}:
  +r = record(xs,ys,p,a,h,b,g)
  +ls = ready(r,i,entry(r,i))
  +limit : Nat = 1n+S.rows(xs)
  %I.ended_with(I.run(S.rows(xs),ops(),ls,m),m,limit) :
    {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) == F.leave(limit,_,miss(),6n,2n,m) : S.Value}
  {==}

def address(neq21: Bool, neq22: Bool, neg: Bool, order: Cmp, ref: Bool, +i: Nat, v: S.Value) -> S.Value:
  +follow = S.choose(S.bit(neg),S.word(i),Q.load(1n,order,S.choose(S.bit(Bool.not(ref)),v,S.word(i))))
  S.choose(S.bit(neq21),S.choose(S.bit(neq22),S.word(i),follow),follow)

def inspect(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, v: S.Value) -> S.Value:
  +j = L.link(xs,i)
  +tag = D.wide(D.value(xs,j,2n))
  +id = D.value(xs,j,10n)
  +k = D.wide(id)
  Q.load(1n,Nat.cmp(j,S.rows(xs)),address(Nat.is_ne(tag,21n),Nat.is_ne(tag,22n),Cmp.is_lt(Z.compare32(id,0n)),
    Nat.cmp(k,S.rows(ys)),Nat.is_eq(D.value(ys,k,0n),7n),i,v))

def dispatch(unary: Bool, sign: Cmp, mul: Bool, zero: Bool, addr: Bool, +i: Nat, direct: S.Value, checked: S.Value) -> S.Value:
  +test = S.choose(S.bit(addr),checked,S.word(i))
  S.choose(S.bit(Bool.not(unary)),S.word(i),S.choose(S.bit(Cmp.is_ge(sign)),
    S.choose(S.bit(Bool.not(mul)),test,S.choose(S.bit(zero),test,direct)),S.word(i)))

def one(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, direct: S.Value, checked: S.Value) -> S.Value:
  +op = D.value(xs,i,0n)
  S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.word(i),Q.load(1n,Nat.cmp(i,S.rows(xs)),
    dispatch(Nat.is_eq(D.wide(D.value(xs,i,2n)),18n),Z.compare32(D.value(xs,i,7n),0n),Nat.is_eq(op,23n),
      Nat.is_eq(Bit.single(34n,D.value(xs,i,1n)),0n),Nat.is_eq(op,49n),i,direct,inspect(xs,ys,i,checked))))

def stop(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,0n,record(xs,ys,p,a,h,b,g),i,ls,m) == one(xs,ys,i,S.Fault{},S.Fault{}) : S.Value}:
  {==}

def back(+xs: List<&2,List<&2,Nat>>, +r: W.Slot, +i: Nat, ls: W.Locals, via: Bool) -> W.Locals:
  +j = L.link(xs,i)
  +k = D.wide(D.value(xs,j,10n))
  +base = P.rows(r)
  +read : W.Locals = W.SetAt{8n,P.address(base,i),W.SetAt{4n,base,W.SetAt{8n,P.header(r),ready(r,i,ls)}}}
  child : W.Locals = W.SetAt{9n,P.address(base,j),W.SetAt{5n,W.Long{j},W.SetAt{4n,base,W.SetAt{9n,P.header(r),read}}}}
  +types = P.second(r)
  checked : W.Locals = W.SetAt{5n,W.Long{k},W.SetAt{4n,P.data(types),W.SetAt{10n,types,child}}}
  W.SetAt{3n,W.Long{j},Bool.pick(W.Locals,via,checked,read)}

def next(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,record(xs,ys,p,a,h,b,g),i,ls,m) ==
   one(xs,ys,i,
     run(limit,n,record(xs,ys,p,a,h,b,g),L.link(xs,i),back(xs,record(xs,ys,p,a,h,b,g),i,ls,False{}),m),
     run(limit,n,record(xs,ys,p,a,h,b,g),L.link(xs,i),back(xs,record(xs,ys,p,a,h,b,g),i,ls,True{}),m)) : S.Value}:
  {==}

def field(+neg: Bool, +order: Cmp, +ref: Bool, +i: Nat, +v: S.Value) ->
  {S.choose(S.bit(neg),S.word(i),Q.load(1n,order,S.choose(S.bit(Bool.not(ref)),v,S.word(i)))) ==
   L.base(True{},neg,Cmp.is_lt(order),ref,i,v) : S.Value}:
  match neg order ref:
    case True{} _ _: {==}
    case False{} LT{} False{}: {==}
    case False{} LT{} True{}: {==}
    case False{} EQ{} _: {==}
    case False{} GT{} _: {==}

def child(+a: Bool, +b: Bool, +neg: Bool, +order: Cmp, +ref: Bool, +i: Nat, +v: S.Value) ->
  {address(Bool.not(a),Bool.not(b),neg,order,ref,i,v) == L.base(Bool.or(a,b),neg,Cmp.is_lt(order),ref,i,v) : S.Value}:
  match a b:
    case True{} _: field(neg,order,ref,i,v)
    case False{} True{}: field(neg,order,ref,i,v)
    case False{} False{}: {==}

def checked(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value) -> {inspect(xs,ys,i,v) == L.inspect(xs,ys,i,v) : S.Value}:
  +j = L.link(xs,i)
  +tag = D.wide(D.value(xs,j,2n))
  +id = D.value(xs,j,10n)
  +neg = Cmp.is_lt(Z.compare32(id,0n))
  +order = Nat.cmp(D.wide(id),S.rows(ys))
  +ref = Nat.is_eq(D.value(ys,D.wide(id),0n),7n)
  F.terminal(Nat.cmp(j,S.rows(xs)),address(Nat.is_ne(tag,21n),Nat.is_ne(tag,22n),neg,order,ref,i,v),
    L.base(L.place(tag),neg,Cmp.is_lt(order),ref,i,v),child(Nat.is_eq(tag,21n),Nat.is_eq(tag,22n),neg,order,ref,i,v))

def branch(+unary: Bool, +sign: Cmp, +mul: Bool, +zero: Bool, +addr: Bool, +i: Nat, +v: S.Value, +out: S.Value) ->
  {dispatch(unary,sign,mul,zero,addr,i,v,out) ==
   L.branch(unary,Cmp.is_lt(sign),Bool.and(mul,Bool.not(zero)),addr,i,v,out) : S.Value}:
  match unary sign mul zero addr:
    case False{} _ _ _ _: {==}
    case True{} LT{} _ _ _: {==}
    case True{} EQ{} False{} _ True{}: {==}
    case True{} EQ{} False{} _ False{}: {==}
    case True{} EQ{} True{} False{} _: {==}
    case True{} EQ{} True{} True{} True{}: {==}
    case True{} EQ{} True{} True{} False{}: {==}
    case True{} GT{} False{} _ True{}: {==}
    case True{} GT{} False{} _ False{}: {==}
    case True{} GT{} True{} False{} _: {==}
    case True{} GT{} True{} True{} True{}: {==}
    case True{} GT{} True{} True{} False{}: {==}

def start(+neg: Bool, +order: Cmp, +i: Nat, +v: S.Value, +out: S.Value, ok: {v == out : S.Value}) ->
  {S.choose(S.bit(neg),S.word(i),Q.load(1n,order,v)) == L.start(neg,Cmp.is_lt(order),i,out) : S.Value}:
  match neg:
    case True{}: {==}
    case False{}: F.terminal(order,v,out,ok)

def step(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat, +x: S.Value, +y: S.Value,
         first: {x == L.scan(n,xs,ys,L.link(xs,i)) : S.Value}, second: {y == L.scan(n,xs,ys,L.link(xs,i)) : S.Value}) ->
  {one(xs,ys,i,x,y) == L.scan(1n+n,xs,ys,i) : S.Value}:
  +v = L.scan(n,xs,ys,L.link(xs,i))
  +unary = Nat.is_eq(D.wide(D.value(xs,i,2n)),18n)
  +sign = Z.compare32(D.value(xs,i,7n),0n)
  +mul = Nat.is_eq(D.value(xs,i,0n),23n)
  +zero = Nat.is_eq(Bit.single(34n,D.value(xs,i,1n)),0n)
  +addr = Nat.is_eq(D.value(xs,i,0n),49n)
  +go = dispatch(unary,sign,mul,zero,addr,i,v,inspect(xs,ys,i,v))
  %Equal.sym(S.Value,x,v,first) : {one(xs,ys,i,_,y) == L.scan(1n+n,xs,ys,i) : S.Value}
  %Equal.sym(S.Value,y,v,second) : {one(xs,ys,i,v,_) == L.scan(1n+n,xs,ys,i) : S.Value}
  %checked(xs,ys,i,v) :
    {one(xs,ys,i,v,v) == L.start(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),i,
      L.branch(unary,Cmp.is_lt(sign),L.synthetic(S.row_at(xs,i)),addr,i,v,_)) : S.Value}
  start(Cmp.is_lt(Z.compare(i,0n)),Nat.cmp(i,S.rows(xs)),i,go,
    L.branch(unary,Cmp.is_lt(sign),L.synthetic(S.row_at(xs,i)),addr,i,v,inspect(xs,ys,i,v)),
    branch(unary,sign,mul,zero,addr,i,v,inspect(xs,ys,i,v)))

def simulate(n: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,n,record(xs,ys,p,a,h,b,g),i,ls,m) == L.scan(1n+n,xs,ys,i) : S.Value}:
  match n:
    case 0n:
      %step(xs,ys,i,0n,S.Fault{},S.Fault{},{==},{==}) :
        {run(limit,0n,record(xs,ys,p,a,h,b,g),i,ls,m) == _ : S.Value}
      stop(limit,xs,ys,i,p,a,h,b,g,m,ls)
    case 1n+ +k:
      +r = record(xs,ys,p,a,h,b,g)
      +direct = back(xs,r,i,ls,False{})
      +via = back(xs,r,i,ls,True{})
      +link = L.link(xs,i)
      +x = run(limit,k,r,link,direct,m)
      +y = run(limit,k,r,link,via,m)
      %step(xs,ys,i,1n+k,x,y,simulate(k,limit,xs,ys,link,p,a,h,b,g,m,direct),
        simulate(k,limit,xs,ys,link,p,a,h,b,g,m,via)) : {run(limit,1n+k,r,i,ls,m) == _ : S.Value}
      next(limit,k,xs,ys,i,p,a,h,b,g,m,ls)

def compiled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) == L.result(xs,ys,i) : S.Value}:
  +r = record(xs,ys,p,a,h,b,g)
  +n : Nat = 1n+S.rows(xs)
  %simulate(S.rows(xs),n,xs,ys,i,p,a,h,b,g,m,entry(r,i)) :
    {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) == _ : S.Value}
  load(xs,ys,i,p,a,h,b,g,m)
