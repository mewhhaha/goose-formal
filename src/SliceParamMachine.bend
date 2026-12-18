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

def record(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, p: Nat, a: Nat, h: Nat, b: Nat, g: Nat) -> W.Slot:
  W.get(T.inputs(xs,ys,0n,p,a,h,b,g),0n)

def header(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,head,_}}: head
    case _: W.Unknown{}

def rows(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,W.Header{_,data},_}}: data
    case _: W.Unknown{}

def entry(+p: W.Slot, +i: Nat, j: Nat) -> W.Locals:
  +ls : W.Locals = W.SetAt{3n,W.Saved{},W.SetAt{1n,W.Long{i},W.SetAt{0n,p,W.BaseLocals{}}}}
  +base : W.Locals = W.SetAt{7n,rows(p),W.SetAt{4n,header(p),ls}}
  W.SetAt{4n,W.Full32{j},W.SetAt{8n,W.Long{i},W.SetAt{7n,rows(p),W.SetAt{4n,header(p),base}}}}

def ready(p: W.Slot, j: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Full32{j},W.SetAt{3n,W.Saved{},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,p,ls}}}}}}}}}

def run(+limit: Nat, n: Nat, p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  F.alt(limit,I.run(n,ops(),ready(p,j,ls),m),m)

def start(+limit: Nat, n: Nat, p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  f = I.run(n,ops(),ready(p,j,ls),m)
  F.alt(limit,W.limited(W.End{},f,m,limit),m)

def root(+order: Cmp, skip: Bool, v: S.Value) -> S.Value:
  Q.load(1n,order,S.choose(S.bit(Bool.not(skip)),Q.load(0n,order,v),S.bit(False{})))

def load(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) ==
   root(Nat.cmp(i,S.rows(xs)),L.skip(xs,i),
     start(1n+S.rows(xs),S.rows(xs),record(xs,ys,p,a,h,b,g),D.value(xs,i,4n),
       entry(record(xs,ys,p,a,h,b,g),i,D.value(xs,i,4n)),m)) : S.Value}:
  {==}

def link(xs: List<&2,List<&2,Nat>>, j: Nat) -> Nat:
  D.value(xs,D.wide(j),6n)

def child(xs: List<&2,List<&2,Nat>>, j: Nat) -> Nat:
  D.value(xs,D.wide(j),10n)

def saw(+p: W.Slot, +i: Nat, k: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Long{i},W.SetAt{7n,rows(p),W.SetAt{k,header(p),ls}}}

def types(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,head,_}}}: head
    case _: W.Unknown{}

def table(p: W.Slot) -> W.Slot:
  match p:
    case W.Header{_,data}: data
    case _: W.Unknown{}

def access(+h: W.Slot, k: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Long{k},W.SetAt{7n,table(h),W.SetAt{6n,h,ls}}}

# Track every local, including temporaries left by a partial lookup.
# Cases correspond to absent type, ordinary type, absent element
# and a present element that is not a slice.
def path(depth: Nat, +h: W.Slot, +k: Nat, elem: Nat, base: W.Locals) -> W.Locals:
  match depth:
    case 0n: base
    case 1n: access(h,k,base)
    case 2n: W.SetAt{7n,W.Long{elem},access(h,k,access(h,k,base))}
    case _: W.SetAt{8n,table(h),W.SetAt{5n,h,W.SetAt{7n,W.Long{elem},access(h,k,access(h,k,base))}}}

def back(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +p: W.Slot, +j: Nat, ls: W.Locals, depth: Nat) -> W.Locals:
  +r = child(xs,j)
  +base : W.Locals = W.SetAt{5n,W.Full32{r},saw(p,D.wide(j),5n,ready(p,j,ls))}
  +tail = path(depth,types(p),D.wide(r),D.value(ys,D.wide(r),1n),base)
  W.SetAt{4n,W.Full32{link(xs,j)},saw(p,D.wide(j),5n,tail)}

def element(+order: Cmp, sign: Cmp, valid: Cmp, hit: Bool, absent: S.Value, other: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,valid,
    S.choose(S.bit(Bool.not(hit)),Q.load(0n,order,other),S.bit(True{}))),Q.load(0n,order,absent))

def probe(+order: Cmp, child: Cmp, +valid: Cmp, ref: Bool, sign: Cmp, limit: Cmp, hit: Bool,
          v0: S.Value, v1: S.Value, v2: S.Value, v3: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(child)),Q.load(1n,valid,
    S.choose(S.bit(Bool.not(ref)),Q.load(0n,order,v1),Q.load(1n,valid,element(order,sign,limit,hit,v2,v3)))),
    Q.load(0n,order,v0))

def step(sign: Cmp, +order: Cmp, child: Cmp, valid: Cmp, ref: Bool, es: Cmp, limit: Cmp, hit: Bool,
         v0: S.Value, v1: S.Value, v2: S.Value, v3: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),S.bit(False{}),Q.load(1n,order,
    probe(order,child,valid,ref,es,limit,hit,v0,v1,v2,v3)))

def one(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat,
        v0: S.Value, v1: S.Value, v2: S.Value, v3: S.Value) -> S.Value:
  +r = child(xs,j)
  +a = D.wide(r)
  +e = D.value(ys,a,1n)
  step(Z.compare32(j,0n),Nat.cmp(D.wide(j),S.rows(xs)),Z.compare32(r,0n),Nat.cmp(a,S.rows(ys)),
    Nat.is_eq(D.value(ys,a,0n),7n),Z.compare(e,0n),Nat.cmp(e,S.rows(ys)),Nat.is_eq(D.value(ys,e,0n),6n),
    v0,v1,v2,v3)

def stop(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +h: Nat,
         +b: Nat, +g: Nat, +m: Nat, +limit: Nat, +ls: W.Locals) ->
  {run(limit,0n,record(xs,ys,p,a,h,b,g),j,ls,m) == one(xs,ys,j,S.Fault{},S.Fault{},S.Fault{},S.Fault{}) : S.Value}:
  {==}

def again(+limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +p: W.Slot,
          +j: Nat, ls: W.Locals, depth: Nat, m: Nat) -> S.Value:
  run(limit,n,p,link(xs,j),back(xs,ys,p,j,ls,depth),m)

def next(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +h: Nat,
         +b: Nat, +g: Nat, +m: Nat, +limit: Nat, +ls: W.Locals, +n: Nat) ->
  {run(limit,1n+n,record(xs,ys,p,a,h,b,g),j,ls,m) ==
   one(xs,ys,j,again(limit,n,xs,ys,record(xs,ys,p,a,h,b,g),j,ls,0n,m),
               again(limit,n,xs,ys,record(xs,ys,p,a,h,b,g),j,ls,1n,m),
               again(limit,n,xs,ys,record(xs,ys,p,a,h,b,g),j,ls,2n,m),
               again(limit,n,xs,ys,record(xs,ys,p,a,h,b,g),j,ls,3n,m)) : S.Value}:
  {==}

def via(ref: Bool, es: Cmp, limit: Cmp, hit: Bool) -> S.Value:
  Bool.pick(S.Value,ref,H.read(Cmp.is_lt(es),Cmp.is_lt(limit),S.bit(hit)),S.bit(False{}))

def select(+child: Cmp, +valid: Cmp, +ref: Bool, +es: Cmp, +limit: Cmp, +hit: Bool, +out: S.Value) ->
  {probe(LT{},child,valid,ref,es,limit,hit,out,out,out,out) ==
   S.choose(H.read(Cmp.is_lt(child),Cmp.is_lt(valid),via(ref,es,limit,hit)),S.bit(True{}),out) : S.Value}:
  match child valid ref:
    case LT{} _ _: {==}
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}
    case EQ{} LT{} False{}: {==}
    case GT{} LT{} False{}: {==}
    case EQ{} LT{} True{}: U.result(es,limit,hit,False{},0n,out,out,out,{==},{==})
    case GT{} LT{} True{}: U.result(es,limit,hit,False{},0n,out,out,out,{==},{==})

def choose(+sign: Cmp, +order: Cmp, +child: Cmp, +valid: Cmp, +ref: Bool, +es: Cmp, +limit: Cmp, +hit: Bool,
           +out: S.Value, +i: Nat) ->
  {step(sign,order,child,valid,ref,es,limit,hit,out,out,out,out) ==
   H.step(Cmp.is_lt(sign),Cmp.is_lt(order),H.read(Cmp.is_lt(child),Cmp.is_lt(valid),via(ref,es,limit,hit)),False{},i,out) : S.Value}:
  match sign order:
    case LT{} _: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}
    case EQ{} LT{}: select(child,valid,ref,es,limit,hit,out)
    case GT{} LT{}: select(child,valid,ref,es,limit,hit,out)

def branch(+n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value,
           a0: {v0 == L.scan(n,xs,ys,link(xs,j)) : S.Value},
           a1: {v1 == L.scan(n,xs,ys,link(xs,j)) : S.Value},
           a2: {v2 == L.scan(n,xs,ys,link(xs,j)) : S.Value},
           a3: {v3 == L.scan(n,xs,ys,link(xs,j)) : S.Value}) ->
  {one(xs,ys,j,v0,v1,v2,v3) == L.scan(1n+n,xs,ys,j) : S.Value}:
  +i = D.wide(j)
  +r = child(xs,j)
  +a = D.wide(r)
  +e = D.value(ys,a,1n)
  +order = Nat.cmp(i,S.rows(xs))
  +out = L.scan(n,xs,ys,link(xs,j))
  +goal = L.scan(1n+n,xs,ys,j)
  %Equal.sym(S.Value,v0,out,a0) : {one(xs,ys,j,_,v1,v2,v3) == goal : S.Value}
  %Equal.sym(S.Value,v1,out,a1) : {one(xs,ys,j,out,_,v2,v3) == goal : S.Value}
  %Equal.sym(S.Value,v2,out,a2) : {one(xs,ys,j,out,out,_,v3) == goal : S.Value}
  %Equal.sym(S.Value,v3,out,a3) : {one(xs,ys,j,out,out,out,_) == goal : S.Value}
  %J.zero(j) :
    {one(xs,ys,j,out,out,out,out) == H.step(Cmp.is_lt(_),Cmp.is_lt(order),H.probe(ys,a,L.test(),L.tag()),False{},i,out) : S.Value}
  %J.zero(r) :
    {one(xs,ys,j,out,out,out,out) == H.step(Cmp.is_lt(Z.compare32(j,0n)),Cmp.is_lt(order),
      H.read(Cmp.is_lt(_),Nat.is_lt(a,S.rows(ys)),H.inspect(ys,a,L.test(),L.tag())),False{},i,out) : S.Value}
  choose(Z.compare32(j,0n),order,Z.compare32(r,0n),Nat.cmp(a,S.rows(ys)),Nat.is_eq(D.value(ys,a,0n),7n),
    Z.compare(e,0n),Nat.cmp(e,S.rows(ys)),Nat.is_eq(D.value(ys,e,0n),6n),out,i)

def simulate(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +h: Nat,
             +b: Nat, +g: Nat, +m: Nat, +limit: Nat, +ls: W.Locals) ->
  {run(limit,n,record(xs,ys,p,a,h,b,g),j,ls,m) == L.scan(1n+n,xs,ys,j) : S.Value}:
  match n:
    case 0n:
      +v : S.Value = S.Fault{}
      Equal.trans(S.Value,run(limit,0n,record(xs,ys,p,a,h,b,g),j,ls,m),one(xs,ys,j,v,v,v,v),L.scan(1n,xs,ys,j),
        stop(xs,ys,j,p,a,h,b,g,m,limit,ls),branch(0n,xs,ys,j,v,v,v,v,{==},{==},{==},{==}))
    case 1n+ +k:
      +r = record(xs,ys,p,a,h,b,g)
      +succ = link(xs,j)
      +v0 = again(limit,k,xs,ys,r,j,ls,0n,m)
      +v1 = again(limit,k,xs,ys,r,j,ls,1n,m)
      +v2 = again(limit,k,xs,ys,r,j,ls,2n,m)
      +v3 = again(limit,k,xs,ys,r,j,ls,3n,m)
      Equal.trans(S.Value,run(limit,1n+k,r,j,ls,m),one(xs,ys,j,v0,v1,v2,v3),L.scan(1n+(1n+k),xs,ys,j),
        next(xs,ys,j,p,a,h,b,g,m,limit,ls,k),
        branch(1n+k,xs,ys,j,v0,v1,v2,v3,
          simulate(k,xs,ys,succ,p,a,h,b,g,m,limit,back(xs,ys,r,j,ls,0n)),
          simulate(k,xs,ys,succ,p,a,h,b,g,m,limit,back(xs,ys,r,j,ls,1n)),
          simulate(k,xs,ys,succ,p,a,h,b,g,m,limit,back(xs,ys,r,j,ls,2n)),
          simulate(k,xs,ys,succ,p,a,h,b,g,m,limit,back(xs,ys,r,j,ls,3n))))

def decide(+order: Cmp, +skip: Bool, +v: S.Value, +out: S.Value, ok: {v == out : S.Value}) ->
  {root(order,skip,v) == P.start(False{},Cmp.is_lt(order),skip,out) : S.Value}:
  match order skip:
    case EQ{} _: {==}
    case GT{} _: {==}
    case LT{} True{}: {==}
    case LT{} False{}: ok

def compiled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
             +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) == L.result(xs,ys,i) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +r = record(xs,ys,p,a,h,b,g)
  +j = D.value(xs,i,4n)
  +ls = entry(r,i,j)
  +first = start(n,S.rows(xs),r,j,ls,m)
  +mid = run(n,S.rows(xs),r,j,ls,m)
  +out = L.scan(n,xs,ys,j)
  +order = Nat.cmp(i,S.rows(xs))
  Equal.trans(S.Value,W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs),root(order,L.skip(xs,i),first),L.result(xs,ys,i),
    load(xs,ys,i,p,a,h,b,g,m),decide(order,L.skip(xs,i),first,out,Equal.trans(S.Value,first,mid,out,
      F.resume(n,I.run(S.rows(xs),ops(),ready(r,j,ls),m),m),simulate(S.rows(xs),xs,ys,j,p,a,h,b,g,m,n,ls))))
