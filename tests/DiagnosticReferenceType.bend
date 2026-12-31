import Base
import ./Bits.bend as Bits
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./SelectedFlow.bend as F
import ./RoundFlow.bend as R
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticAccept.bend as E
import ./DiagnosticThread.bend as H
import ./DiagnosticExpectStop.bend as M
import ./DiagnosticReferenceCache.bend as Q
import ./DiagnosticReferenceAddress.bend as P
import ./Target.bend as T

def widened(t: Q.Tables,i: Nat) -> Nat:
  Bits.extend(31n,32n,P.ty(t,i))

def below(t: Q.Tables,i: Nat) -> Bool:
  Cmp.is_lt(Z.compare32(P.ty(t,i),0n))

def classed(+t: Q.Tables,+i: Nat) -> Data:
  +Sigma<{below(t,i) == False{} : Bool}, _ =>
    +Sigma<{Cmp.is_ge(Z.compare(widened(t,i),13n)) == True{} : Bool}, _ => Q.hit(t,widened(t,i))>>

def table(+t: Q.Tables,ls: W.Locals) -> W.Locals:
  +ns = Q.nodes(t)
  W.SetAt{13n,Q.tree(ns),W.SetAt{4n,H.header(ns,Q.tree(ns)),ls}}

def row(+t: Q.Tables,+i: Nat,k: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,P.node(t,i,k),table(t,ls)}

def seen(+c: N.Context,+t: Q.Tables,+i: Nat,q: Nat) -> W.Locals:
  row(t,i,22n,P.inputs(c,t,i,Q.base(q)))

def ready(+c: N.Context,+t: Q.Tables,+i: Nat,q: Nat) -> W.Locals:
  W.SetAt{13n,W.Long{widened(t,i)},W.SetAt{5n,Q.program(c,t),seen(c,t,i,q)}}

def args(+c: N.Context,+t: Q.Tables,+i: Nat,q: Nat) -> W.Flow:
  W.Run{ready(c,t,i,q),W.Push{W.Long{2n},W.Push{W.Long{widened(t,i)},W.Push{Q.program(c,t),W.EmptyStack{}}}},
    W.Plain{W.Saved{}}}

def size(c: N.Context,t: Q.Tables,i: Nat,q: Nat) -> W.Locals:
  W.SetAt{10n,W.Long{2n},ready(c,t,i,q)}

def start(c: N.Context,t: Q.Tables,+i: Nat,q: Nat) -> W.Locals:
  W.SetAt{10n,W.Long{i},size(c,t,i,q)}

def invoke(tail: W.Code) -> W.Code:
  W.Call{W.Groups{111n,3n},3n,T.callee495(),tail}

def ask() -> W.Code:
  J.emit(J.prefix(T.reference_query()),invoke(T.reference_store()))

def query() -> W.Code:
  W.Block{T.reference_small(),ask()}

def classified() -> W.Code:
  W.Block{query(),T.reference_tested()}

def widened_code() -> W.Code:
  J.emit(J.prefix(T.reference_widen()),classified())

def decide() -> W.Code:
  J.emit(J.prefix(T.reference_type()),widened_code())

def yes() -> W.Code:
  W.Block{decide(),T.reference_yes()}

def turn() -> W.Code:
  J.emit(J.prefix(T.reference_row()),T.reference_test())

def loop_body() -> W.Code:
  W.Block{turn(),T.reference_owner()}

def loop() -> W.Code:
  W.Loop{loop_body(),W.End{}}

def member() -> W.Code:
  J.emit(J.prefix(T.reference_member()),W.Block{loop(),T.reference_dead()})

def scanned() -> W.Code:
  W.Block{yes(),member()}

def body() -> W.Code:
  J.emit(J.prefix(T.reference_select()),scanned())

def split() ->
  {W.Block{body(),T.reference_result()} == T.callee549() : W.Code}:
  {==}

def fetched(+c: N.Context,+t: Q.Tables,+i: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.reference_select(),A.begin(P.inputs(c,t,i,Q.base(q))),m) ==
   H.bounded(P.xs(t),i,A.begin(row(t,i,P.kind(t,i),P.inputs(c,t,i,Q.base(q))))) : W.Flow}:
  match t:
    case Q.At{H.Table{h,d,xs},cache}: {==}

def signed(+c: N.Context,+t: Q.Tables,+i: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.reference_type(),A.begin(seen(c,t,i,q)),m) ==
   Bool.pick(W.Flow,below(t,i),H.jump(seen(c,t,i,q),0n),A.begin(seen(c,t,i,q))) : W.Flow}:
  {==}

def widened_type(+c: N.Context,+t: Q.Tables,+i: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.reference_widen(),A.begin(seen(c,t,i,q)),m) == A.begin(ready(c,t,i,q)) : W.Flow}:
  {==}

def eligible(+c: N.Context,+t: Q.Tables,+i: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.reference_small(),A.begin(ready(c,t,i,q)),m) ==
   Bool.pick(W.Flow,Cmp.is_ge(Z.compare(widened(t,i),13n)),H.jump(ready(c,t,i,q),0n),
     H.jump(W.SetAt{10n,W.Long{0n},ready(c,t,i,q)},1n)) : W.Flow}:
  {==}

def supplied(+c: N.Context,+t: Q.Tables,+i: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.reference_query(),A.begin(ready(c,t,i,q)),m) == args(c,t,i,q) : W.Flow}:
  {==}

def resumed(+c: N.Context,+t: Q.Tables,+i: Nat,+q: Nat,+m: Nat,ok: Q.hit(t,widened(t,i))) ->
  {A.run(invoke(W.End{}),args(c,t,i,q),m) == Q.returned(ready(c,t,i,q),W.Long{2n}) : W.Flow}:
  +caller = ready(c,t,i,q)
  +u = widened(t,i)
  +ls = Q.inputs(c,t,u,Q.base(q))
  %Q.completed(c,t,u,Q.base(q),m,ok) :
    {A.run(invoke(W.End{}),args(c,t,i,q),m) == F.path(W.resume(_,caller)) : W.Flow}
  M.resumed(W.exec(T.callee495(),A.begin(ls),m),caller)

def tested(+c: N.Context,+t: Q.Tables,+i: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.reference_tested(),A.begin(size(c,t,i,q)),m) == H.jump(size(c,t,i,q),1n) : W.Flow}:
  {==}

def early(+c: N.Context,+t: Q.Tables,+i: Nat,+q: Nat,+m: Nat,go: classed(t,i)) ->
  {A.run(yes(),A.begin(seen(c,t,i,q)),m) == H.jump(size(c,t,i,q),0n) : W.Flow}:
  (nonnegative,large,hit) = go
  +first = seen(c,t,i,q)
  +ls = ready(c,t,i,q)
  +end = size(c,t,i,q)
  +s : W.State = W.Plain{W.Saved{}}
  active : {A.run(T.reference_type(),A.begin(first),m) == A.begin(first) : W.Flow} =
    %nonnegative : {A.run(T.reference_type(),A.begin(first),m) ==
      Bool.pick(W.Flow,_,H.jump(first,0n),A.begin(first)) : W.Flow}
    signed(c,t,i,q,m)
  upper : {A.run(T.reference_small(),A.begin(ls),m) == H.jump(ls,0n) : W.Flow} =
    %large : {A.run(T.reference_small(),A.begin(ls),m) ==
      Bool.pick(W.Flow,_,H.jump(ls,0n),H.jump(W.SetAt{10n,W.Long{0n},ls},1n)) : W.Flow}
    eligible(c,t,i,q,m)
  asked : {A.run(ask(),A.begin(ls),m) == H.jump(end,0n) : W.Flow} =
    E.sequence(J.prefix(T.reference_query()),invoke(T.reference_store()),A.begin(ls),args(c,t,i,q),H.jump(end,0n),m,
      supplied(c,t,i,q,m),
      E.sequence(J.prefix(invoke(W.End{})),T.reference_store(),args(c,t,i,q),Q.returned(ls,W.Long{2n}),H.jump(end,0n),m,
        resumed(c,t,i,q,m,hit),{==}))
  +passed = H.jump(end,1n)
  checked : {A.run(classified(),A.begin(ls),m) == passed : W.Flow} =
    E.block(query(),T.reference_tested(),ls,s,H.jump(end,0n),passed,m,
      E.block(T.reference_small(),ask(),ls,s,H.jump(ls,0n),H.jump(end,0n),m,upper,{==},asked),{==},tested(c,t,i,q,m))
  E.block(decide(),T.reference_yes(),first,s,passed,H.jump(end,0n),m,
    E.sequence(J.prefix(T.reference_type()),widened_code(),A.begin(first),A.begin(first),passed,m,active,
      E.sequence(J.prefix(T.reference_widen()),classified(),A.begin(first),A.begin(ls),passed,m,
        widened_type(c,t,i,q,m),checked)),{==},{==})

# An indexed place is addressable, yet is neither N_NAME nor N_MEMBER.
# The false return in the first member-loop turn branches out three levels.
def initial(c: N.Context,t: Q.Tables,i: Nat,q: Nat) -> W.Locals:
  W.resume_locals(loop_body(),start(c,t,i,q))

def finish(+t: Q.Tables,ls: W.Locals) -> W.Locals:
  W.SetAt{2n,W.Flag{False{}},table(t,ls)}

def is_member(k: Nat) -> Bool:
  Bool.not(Nat.is_ne(Bits.extend(31n,32n,k),21n))

def branch(+t: Q.Tables,k: Nat,+ls: W.Locals) -> W.Flow:
  Bool.pick(W.Flow,is_member(k),H.jump(table(t,ls),0n),H.jump(finish(t,ls),3n))

def inspected(+c: N.Context,+t: Q.Tables,+i: Nat,+q: Nat,+m: Nat) ->
  {F.path(R.inner(turn(),A.begin(initial(c,t,i,q)),m)) ==
   H.bounded(P.xs(t),i,branch(t,P.kind(t,i),initial(c,t,i,q))) : W.Flow}:
  match t:
    case Q.At{H.Table{h,d,xs},cache}: {==}

def stopping(+c: N.Context,+t: Q.Tables,+i: Nat,+q: Nat,+m: Nat,ok: P.index(t,i)) ->
  {F.path(W.iteration(loop_body(),initial(c,t,i,q),W.Plain{W.Saved{}},m)) ==
   H.jump(finish(t,initial(c,t,i,q)),2n) : W.Flow}:
  (_,within,k) = ok
  +ls = initial(c,t,i,q)
  +first = R.inner(turn(),A.begin(ls),m)
  +g = H.jump(finish(t,ls),3n)
  +f = branch(t,P.kind(t,i),ls)
  guard : {F.path(first) == g : W.Flow} =
    %k : {F.path(first) == branch(t,_,ls) : W.Flow}
    Equal.trans(W.Flow,F.path(first),H.bounded(P.xs(t),i,f),f,inspected(c,t,i,q,m),H.safe(P.xs(t),i,f,within))
  R.exec(T.reference_owner(),W.leave(first),m,H.jump(finish(t,ls),2n),F.leave(first,g,guard))

def stopped(+c: N.Context,+t: Q.Tables,+i: Nat,+q: Nat,+m: Nat,ok: P.index(t,i)) ->
  {A.run(loop(),A.begin(start(c,t,i,q)),m) == H.jump(finish(t,initial(c,t,i,q)),1n) : W.Flow}:
  +ls = initial(c,t,i,q)
  +f = W.iteration(loop_body(),ls,W.Plain{W.Saved{}},m)
  R.rounds(9n,loop_body(),f,m,H.jump(finish(t,ls),2n),stopping(c,t,i,q,m,ok))

def answered(+c: N.Context,+t: Q.Tables,+i: Nat,+q: Nat,+m: Nat,+ok: P.index(t,i),go: classed(t,i)) ->
  {A.run(T.callee549(),A.begin(P.inputs(c,t,i,Q.base(q))),m) ==
   Q.returned(finish(t,initial(c,t,i,q)),W.Flag{False{}}) : W.Flow}:
  (_,inside,k) = ok
  +ls = P.inputs(c,t,i,Q.base(q))
  +next = seen(c,t,i,q)
  +end = size(c,t,i,q)
  +last = start(c,t,i,q)
  +final = finish(t,initial(c,t,i,q))
  +s : W.State = W.Plain{W.Saved{}}
  +raw = A.begin(row(t,i,P.kind(t,i),ls))
  +g = H.jump(final,0n)
  +out = Q.returned(final,W.Flag{False{}})
  read : {A.run(T.reference_select(),A.begin(ls),m) == A.begin(next) : W.Flow} =
    %k : {A.run(T.reference_select(),A.begin(ls),m) == A.begin(row(t,i,_,ls)) : W.Flow}
    Equal.trans(W.Flow,A.run(T.reference_select(),A.begin(ls),m),H.bounded(P.xs(t),i,raw),raw,
      fetched(c,t,i,q,m),H.safe(P.xs(t),i,raw,inside))
  %split() : {A.run(_,A.begin(ls),m) == out : W.Flow}
  E.block(body(),T.reference_result(),ls,s,g,out,m,
    E.sequence(J.prefix(T.reference_select()),scanned(),A.begin(ls),A.begin(next),g,m,read,
      E.block(yes(),member(),next,s,H.jump(end,0n),g,m,early(c,t,i,q,m,go),{==},
        E.sequence(J.prefix(T.reference_member()),W.Block{loop(),T.reference_dead()},A.begin(end),A.begin(last),g,m,{==},
          E.block(loop(),T.reference_dead(),last,s,H.jump(final,1n),g,m,stopped(c,t,i,q,m,ok),{==},{==})))),{==},{==})
