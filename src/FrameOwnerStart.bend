import Base
import ./ByteCallCode.bend as C
import ./ByteCallEntry.bend as E
import ./ByteCallTurn.bend as T
import ./ByteClass.bend as D
import ./FrameOwner.bend as M
import ./FrameOwnerCode.bend as O
import ./FrameOwnerMachine.bend as X
import ./FrameOwnerTurn.bend as V
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./TypeQuery.bend as K
import ./Wasm.bend as W

# The registers when the first kind test has found a record.
def frame(+p: W.Slot,+i: Nat,+k: Nat,+f: Bool) -> W.Locals:
  +h = E.types(p)
  W.SetAt{9n,W.Long{i},W.SetAt{9n,W.Long{k},W.SetAt{13n,T.table(h),W.SetAt{4n,h,W.SetAt{6n,h,W.SetAt{5n,W.Flag{False{}},
    W.SetAt{12n,W.Long{i},W.SetAt{4n,p,W.SetAt{1n,W.Long{i},W.SetAt{0n,p,T.policy(f)}}}}}}}}}}

def tests(negative: Bool,past: Bool,inside: Bool,record: Bool,+no: S.Value,next: S.Value) -> S.Value:
  S.choose(S.bit(negative),no,S.choose(S.bit(Bool.not(past)),
    S.choose(S.bit(inside),S.choose(S.bit(Bool.not(Bool.not(record))),next,no),S.Fault{}),no))

def raw(+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,+m: Nat,+limit: Nat,+budget: Nat) -> S.Value:
  start = C.start(W.SetAt{1n,W.Long{i},W.SetAt{0n,T.owner(a,xs),T.policy(f)}},ys)
  W.revision_result(W.limited_in(O.whole(X.query(xs)),start,m,limit,budget),5n,V.tables(xs,T.initial(a)))

def settled(+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,+m: Nat,+limit: Nat,+budget: Nat) ->
  {raw(a,xs,ys,i,f,m,limit,budget) ==
   tests(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(T.initial(a)))),Nat.is_lt(i,S.rows(T.initial(a))),
     Nat.is_eq(D.cell(ys,i,0n),8n),M.no(xs,ys),
     O.value(W.limited_in(W.End{},W.rounds(limit,O.ops(X.query(xs)),W.Jump{0n,frame(T.owner(a,xs),i,D.cell(ys,i,0n),f),C.state(ys)},m),m,limit,budget),
       m,limit,budget,5n,V.tables(xs,T.initial(a)))) : S.Value}:
  match a f:
    case T.At{r,d,h,e,g,zs} True{}: {==}
    case T.At{r,d,h,e,g,zs} False{}: {==}

def enter(+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,+m: Nat,+limit: Nat,+budget: Nat) ->
  {raw(a,xs,ys,i,f,m,limit,budget) ==
   tests(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(T.initial(a)))),Nat.is_lt(i,S.rows(T.initial(a))),
     Nat.is_eq(D.cell(ys,i,0n),8n),M.no(xs,ys),
     X.value(limit,a,xs,W.Jump{0n,frame(T.owner(a,xs),i,D.cell(ys,i,0n),f),C.state(ys)},m,limit,budget)) : S.Value}:
  +b = X.query(xs)
  +flow = W.rounds(limit,O.ops(b),W.Jump{0n,frame(T.owner(a,xs),i,D.cell(ys,i,0n),f),C.state(ys)},m)
  %G.end_limit(flow,m,budget,limit) :
    {raw(a,xs,ys,i,f,m,limit,budget) ==
     tests(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(T.initial(a)))),Nat.is_lt(i,S.rows(T.initial(a))),
       Nat.is_eq(D.cell(ys,i,0n),8n),M.no(xs,ys),O.value(_,m,limit,budget,5n,V.tables(xs,T.initial(a)))) : S.Value}
  settled(a,xs,ys,i,f,m,limit,budget)

def running(k: Nat,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,+m: Nat,
            +limit: Nat,+budget: Nat) ->
  {X.value(1n+k,a,xs,W.Jump{0n,frame(T.owner(a,xs),i,D.cell(ys,i,0n),f),C.state(ys)},m,limit,budget) ==
   X.visit(k,a,xs,ys,i,frame(T.owner(a,xs),i,D.cell(ys,i,0n),f),m,limit,budget) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+n: {==}

def twice(+b: Bool,+no: S.Value,+v: S.Value) ->
  {S.choose(S.bit(Bool.not(Bool.not(b))),v,no) == S.choose(S.bit(Bool.not(b)),no,v) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def chosen(+negative: Bool,+past: Bool,+inside: Bool,+k: Nat,+no: S.Value,+v: S.Value) ->
  {tests(negative,past,inside,Nat.is_eq(k,8n),no,v) ==
   S.choose(S.binary(S.Ne{},S.Exact{},K.lookup(negative,past,inside,k),S.word(8n)),no,v) : S.Value}:
  match negative past inside:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} False{}: {==}
    case False{} False{} True{}: twice(Nat.is_eq(k,8n),no,v)

# The whole compiled function follows the rule from the first type on.
def execution(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,+r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.walk_framed(W.embedded(Target.code(),Target.queries(),1n+S.rows(ys),1n+S.rows(xs)),Target.inputs(xs,ys,i,f,r,d,h,e,g),m,
     ys,5n,V.tables(xs,ys),xs) == M.run(X.rule(m),xs,ys,S.bits64(i),f) : S.Value}:
  +a : T.Site = T.At{r,d,h,e,g,ys}
  +j = S.bits64(i)
  +n = S.rows(ys)
  +limit : Nat = 1n+S.rows(xs)
  +budget = W.allowance(O.whole(X.query(xs)))
  +neg = Cmp.is_lt(Z.compare(j,0n))
  +past = Cmp.is_ge(Z.compare(j,n))
  +regs = frame(T.owner(a,xs),j,D.cell(ys,j,0n),f)
  +rest = X.value(limit,a,xs,W.Jump{0n,regs,C.state(ys)},m,limit,budget)
  +walk = M.walk(limit,X.rule(m),xs,ys,j,f)
  +start = raw(a,xs,ys,j,f,m,limit,budget)
  +shown = Equal.trans(S.Value,rest,X.visit(S.rows(xs),a,xs,ys,j,regs,m,limit,budget),walk,
    running(S.rows(xs),a,xs,ys,j,f,m,limit,budget),X.simulate(S.rows(xs),a,xs,ys,j,f,regs,m,limit,budget,{==},{==}))
  %chosen(neg,past,Nat.is_lt(j,n),D.cell(ys,j,0n),M.no(xs,ys),walk) : {start == _ : S.Value}
  %shown : {start == tests(neg,past,Nat.is_lt(j,n),Nat.is_eq(D.cell(ys,j,0n),8n),M.no(xs,ys),_) : S.Value}
  enter(a,xs,ys,j,f,m,limit,budget)

def site(r: Nat,d: Nat,h: Nat,e: Nat,g: Nat,ys: List<&2,List<&2,Nat>>) -> T.Site:
  T.At{r,d,h,e,g,ys}

def budget(xs: List<&2,List<&2,Nat>>) -> Nat:
  W.allowance(O.whole(X.query(xs)))
