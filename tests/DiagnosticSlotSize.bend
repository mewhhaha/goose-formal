import Base
import ./Bits.bend as Bits
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./SelectedFlow.bend as F
import ./DiagnosticFailure.bend as A
import ./DiagnosticExpectStop.bend as M
import ./DiagnosticAccept.bend as E
import ./DiagnosticThread.bend as H
import ./DiagnosticReferenceCache.bend as Q
import ./DiagnosticReferenceAddress.bend as P
import ./DiagnosticSlotOwner.bend as O
import ./DiagnosticSlotEntry.bend as R
import ./Target.bend as T

def yes(ls: W.Locals) -> W.Flow:
  Q.returned(ls,W.Flag{True{}})

def one(code: W.Code,tail: W.Code) -> W.Code:
  W.If32{code,W.Step{W.False32{},W.End{}},tail}

def selected(+code: W.Code,+ls: W.Locals,+next: W.Locals,+m: Nat,
             ok: {A.run(code,A.begin(ls),m) == yes(next) : W.Flow}) ->
  {A.run(one(code,W.End{}),yes(ls),m) == yes(next) : W.Flow}:
  F.leave(W.exec(code,A.begin(ls),m),yes(next),ok)

def call(tail: W.Code) -> W.Code:
  W.Call{W.Groups{111n,3n},3n,T.callee495(),tail}

def args(z: O.Input,u: Nat,ls: W.Locals) -> W.Flow:
  W.Run{ls,W.Push{W.Long{2n},W.Push{W.Long{u},W.Push{O.program(z),W.EmptyStack{}}}},W.Plain{W.Saved{}}}

def wide(+t: Q.Tables,+u: Nat) -> Data:
  +Sigma<{Cmp.is_ge(Z.compare(u,13n)) == True{} : Bool}, _ => Q.hit(t,u)>

def actual(+z: O.Input) -> Nat:
  Bits.extend(31n,32n,P.ty(O.tables(z),O.node(z)))

def property(+z: O.Input,+u: Nat,+ls: W.Locals,+m: Nat,
             same: {W.shared(ls) == O.base(z) : W.Locals},go: Q.hit(O.tables(z),u)) ->
  {A.run(call(W.End{}),args(z,u,ls),m) == Q.returned(ls,W.Long{2n}) : W.Flow}:
  +c = O.with_types(z)
  +t = O.tables(z)
  +start = Q.inputs(c,t,u,O.base(z))
  %Equal.sym(W.Locals,W.shared(ls),O.base(z),same) :
    {F.path(W.resume(W.exec(T.callee495(),A.begin(Q.inputs(c,t,u,_)),m),ls)) == Q.returned(ls,W.Long{2n}) : W.Flow}
  %Q.completed(c,t,u,O.base(z),m,go) :
    {F.path(W.resume(W.exec(T.callee495(),A.begin(start),m),ls)) == F.path(W.resume(_,ls)) : W.Flow}
  M.resumed(W.exec(T.callee495(),A.begin(start),m),ls)

def first(+z: O.Input) -> W.Locals:
  W.SetAt{10n,W.Long{O.expected(z)},W.SetAt{5n,O.program(z),R.ready(z)}}

def initial(z: O.Input) -> W.Locals:
  W.SetAt{8n,W.Long{2n},first(z)}

def query() -> W.Code:
  J.emit(J.prefix(T.slot_query()),call(T.slot_save()))

def guard() -> W.Code:
  W.Block{T.slot_low(),query()}

def before() -> W.Code:
  W.Block{guard(),T.slot_positive()}

def expected() -> W.Code:
  J.emit(J.prefix(T.slot_expected()),before())

def eligible(+z: O.Input,+m: Nat) ->
  {A.run(T.slot_low(),A.begin(first(z)),m) ==
   Bool.pick(W.Flow,Cmp.is_ge(Z.compare(O.expected(z),13n)),H.jump(first(z),0n),
     H.jump(W.SetAt{8n,W.Long{0n},first(z)},1n)) : W.Flow}:
  {==}

def tested(+z: O.Input,+m: Nat,go: wide(O.tables(z),O.expected(z))) ->
  {A.run(expected(),A.begin(R.ready(z)),m) == yes(initial(z)) : W.Flow}:
  (low,hit) = go
  +ls = first(z)
  +s : W.State = W.Plain{W.Saved{}}
  +gate = H.jump(ls,0n)
  +g = H.jump(initial(z),0n)
  +a = args(z,O.expected(z),ls)
  +v = Q.returned(ls,W.Long{2n})
  ok : {A.run(T.slot_low(),A.begin(ls),m) == gate : W.Flow} =
    %low : {A.run(T.slot_low(),A.begin(ls),m) ==
      Bool.pick(W.Flow,_,gate,H.jump(W.SetAt{8n,W.Long{0n},ls},1n)) : W.Flow}
    eligible(z,m)
  E.sequence(J.prefix(T.slot_expected()),before(),A.begin(R.ready(z)),A.begin(ls),yes(initial(z)),m,{==},
    E.block(guard(),T.slot_positive(),ls,s,g,yes(initial(z)),m,
      E.block(T.slot_low(),query(),ls,s,gate,g,m,ok,{==},
        E.sequence(J.prefix(T.slot_query()),call(T.slot_save()),A.begin(ls),a,g,m,{==},
          E.sequence(J.prefix(call(W.End{})),T.slot_save(),a,v,g,m,property(z,O.expected(z),ls,m,{==},hit),{==}))),{==},{==}))

def nonref(+z: O.Input,+m: Nat) ->
  {A.run(T.slot_kind(),yes(initial(z)),m) == yes(initial(z)) : W.Flow}:
  match z:
    case O.Slot{c,t,H.Table{h,d,xs},i,u,a,q}: {==}

def addressed(+z: O.Input,+m: Nat,ready: P.index(O.tables(z),O.node(z))) ->
  {A.run(T.slot_address(),A.begin(initial(z)),m) == yes(initial(z)) : W.Flow}:
  +ls = initial(z)
  +c = O.with_types(z)
  +t = O.tables(z)
  +i = O.node(z)
  +g = O.base(z)
  %P.answered(c,t,i,g,m,ready) :
    {A.run(T.slot_address(),A.begin(ls),m) == F.path(W.resume(_,ls)) : W.Flow}
  M.resumed(W.exec(T.callee547(),A.begin(P.inputs(c,t,i,g)),m),ls)

# In this second inlining the compiler saves and restores alias global
# 11 around the query. The two locals differ from those of the first.
def second(+z: O.Input) -> W.Locals:
  +ns = Q.nodes(O.tables(z))
  W.SetAt{6n,W.Flag{False{}},W.SetAt{8n,W.Long{actual(z)},W.SetAt{8n,Q.tree(ns),
    W.SetAt{6n,H.header(ns,Q.tree(ns)),W.SetAt{5n,O.program(z),initial(z)}}}}}

def final(z: O.Input) -> W.Locals:
  W.SetAt{9n,W.Long{2n},second(z)}

def key() -> W.Code:
  J.emit(J.prefix(T.slot_key()),call(T.slot_restore()))

def upper() -> W.Code:
  W.Block{T.slot_narrow(),key()}

def after() -> W.Code:
  W.Block{upper(),T.slot_classified()}

def loaded() -> W.Code:
  J.emit(J.prefix(T.slot_actual()),after())

def type_id(+z: O.Input,+m: Nat) ->
  {A.run(T.slot_actual(),A.begin(initial(z)),m) ==
   H.bounded(P.xs(O.tables(z)),O.node(z),A.begin(second(z))) : W.Flow}:
  match z:
    case O.Slot{c,Q.At{H.Table{h,d,xs},cache},ys,i,u,a,q}: {==}

def compared(+z: O.Input,+m: Nat) ->
  {A.run(T.slot_narrow(),A.begin(second(z)),m) ==
   Bool.pick(W.Flow,Cmp.is_ge(Z.compare(actual(z),13n)),H.jump(second(z),0n),
     H.jump(W.SetAt{9n,W.Long{0n},second(z)},1n)) : W.Flow}:
  {==}

def classified(+z: O.Input,+m: Nat,inside: {H.inside(P.xs(O.tables(z)),O.node(z)) == True{} : Bool},
               go: wide(O.tables(z),actual(z))) ->
  {A.run(loaded(),A.begin(initial(z)),m) == yes(final(z)) : W.Flow}:
  (low,hit) = go
  +ls = second(z)
  +s : W.State = W.Plain{W.Saved{}}
  +gate = H.jump(ls,0n)
  +g = H.jump(final(z),0n)
  +a = args(z,actual(z),ls)
  +v = Q.returned(ls,W.Long{2n})
  +xs = P.xs(O.tables(z))
  +i = O.node(z)
  read : {A.run(T.slot_actual(),A.begin(initial(z)),m) == A.begin(ls) : W.Flow} =
    Equal.trans(W.Flow,A.run(T.slot_actual(),A.begin(initial(z)),m),
      H.bounded(xs,i,A.begin(ls)),A.begin(ls),type_id(z,m),H.safe(xs,i,A.begin(ls),inside))
  ok : {A.run(T.slot_narrow(),A.begin(ls),m) == gate : W.Flow} =
    %low : {A.run(T.slot_narrow(),A.begin(ls),m) ==
      Bool.pick(W.Flow,_,gate,H.jump(W.SetAt{9n,W.Long{0n},ls},1n)) : W.Flow}
    compared(z,m)
  E.sequence(J.prefix(T.slot_actual()),after(),A.begin(initial(z)),A.begin(ls),yes(final(z)),m,read,
    E.block(upper(),T.slot_classified(),ls,s,g,yes(final(z)),m,
      E.block(T.slot_narrow(),key(),ls,s,gate,g,m,ok,{==},
        E.sequence(J.prefix(T.slot_key()),call(T.slot_restore()),A.begin(ls),a,g,m,{==},
          E.sequence(J.prefix(call(W.End{})),T.slot_restore(),a,v,g,m,property(z,actual(z),ls,m,{==},hit),{==}))),{==},{==}))
