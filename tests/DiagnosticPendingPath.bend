import Base
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./SelectedFlow.bend as F
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticAccept.bend as E
import ./DiagnosticThread.bend as H
import ./DiagnosticThreadExit.bend as U
import ./DiagnosticPending.bend as P
import ./Target.bend as T

# Each stage runs the concrete rest of the guard if the test is
# false. A true test skips all later loads before the argument push.
def bounded(+edit: Bool,+t: H.Table,+i: Nat,+code: W.Code,+ls: W.Locals,+bad: Bool,+m: Nat,+after: W.Flow,
            ok: {H.inside(H.rows(t),i) == True{} : Bool},
            run: {A.run(code,P.flag(edit,t,P.member(t,i,ls),bad),m) == after : W.Flow}) ->
  {A.run(code,P.nested(edit,t,i,ls,True{},bad),m) == after : W.Flow}:
  +entered = P.flag(edit,t,P.member(t,i,ls),bad)
  %Equal.sym(Bool,H.inside(H.rows(t),i),True{},ok) :
    {A.run(code,Bool.pick(W.Flow,_,entered,W.Trap{}),m) == after : W.Flow}
  run

def read(+edit: Bool,+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,+old: Bool,+empty: Bool) ->
  {A.run(P.decide(W.End{}),P.flag(edit,t,P.member(t,i,P.loaded(t,P.fourth(t,i,old,P.inputs(c,t,a,i,k,q)))),empty),m) ==
   P.result(edit,P.Last{old,True{},empty},c,t,a,i,k,q) : W.Flow}:
  match old empty:
    case False{} True{}: {==}
    case True{} True{}: {==}
    case False{} False{}: {==}
    case True{} False{}: {==}

def last(+edit: Bool,+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,+old: Bool,+is_ref: Bool,+empty: Bool,
         ok: {H.inside(H.rows(t),i) == True{} : Bool}) ->
  {A.run(P.decide(W.End{}),P.nested(edit,t,i,P.loaded(t,P.fourth(t,i,old,P.inputs(c,t,a,i,k,q))),is_ref,empty),m) ==
   P.result(edit,P.Last{old,is_ref,empty},c,t,a,i,k,q) : W.Flow}:
  match old is_ref:
    case False{} False{}: {==}
    case True{} False{}: {==}
    case old True{}:
      +ls = P.loaded(t,P.fourth(t,i,old,P.inputs(c,t,a,i,k,q)))
      bounded(edit,t,i,P.decide(W.End{}),ls,empty,m,P.result(edit,P.Last{old,True{},empty},c,t,a,i,k,q),ok,
        read(edit,c,t,a,i,k,q,m,old,empty))

def reference(+edit: Bool,+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,+old: Bool,
              +ok: {H.inside(H.rows(t),i) == True{} : Bool}) ->
  {A.run(P.ref(W.End{}),P.flag(edit,t,P.fourth(t,i,old,P.inputs(c,t,a,i,k,q)),False{}),m) ==
   P.result(edit,P.end(t,i,old),c,t,a,i,k,q) : W.Flow}:
  +ls = P.fourth(t,i,old,P.inputs(c,t,a,i,k,q))
  +tag = Nat.is_eq(P.kind(t,i),7n)
  +empty = Nat.is_eq(P.element(t,i),0n)
  +v = P.nested(edit,t,i,P.loaded(t,ls),tag,empty)
  +out = P.result(edit,P.end(t,i,old),c,t,a,i,k,q)
  E.sequence(J.prefix(T.pending_ref()),P.decide(W.End{}),P.flag(edit,t,ls,False{}),v,out,m,
    Equal.trans(W.Flow,A.run(T.pending_ref(),P.flag(edit,t,ls,False{}),m),H.bounded(H.rows(t),i,v),v,
      P.four(edit,c,t,a,i,k,q,m,old),H.safe(H.rows(t),i,v,ok)),
    last(edit,c,t,a,i,k,q,m,old,tag,empty,ok))

def second(+edit: Bool,+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,+missing: Bool,
           +ok: {H.inside(H.rows(t),i) == True{} : Bool}) ->
  {A.run(P.ref(W.End{}),P.flag(edit,t,P.member(t,i,P.thrice(t,P.inputs(c,t,a,i,k,q))),missing),m) ==
   P.result(edit,P.check_array(t,i,True{},missing),c,t,a,i,k,q) : W.Flow}:
  match missing:
    case True{}: {==}
    case False{}: reference(edit,c,t,a,i,k,q,m,True{},ok)

def item(+edit: Bool,+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,+is_array: Bool,+missing: Bool,
         +ok: {H.inside(H.rows(t),i) == True{} : Bool}) ->
  {A.run(P.ref(W.End{}),P.nested(edit,t,i,P.thrice(t,P.inputs(c,t,a,i,k,q)),is_array,missing),m) ==
   P.result(edit,P.check_array(t,i,is_array,missing),c,t,a,i,k,q) : W.Flow}:
  match is_array:
    case False{}: reference(edit,c,t,a,i,k,q,m,False{},ok)
    case True{}:
      +ls = P.thrice(t,P.inputs(c,t,a,i,k,q))
      bounded(edit,t,i,P.ref(W.End{}),ls,missing,m,P.result(edit,P.check_array(t,i,True{},missing),c,t,a,i,k,q),ok,
        second(edit,c,t,a,i,k,q,m,missing,ok))

def arrays(+edit: Bool,+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,
           +ok: {H.inside(H.rows(t),i) == True{} : Bool}) ->
  {A.run(P.array(W.End{}),P.flag(edit,t,P.twice(t,P.inputs(c,t,a,i,k,q)),False{}),m) ==
   P.result(edit,P.arrays(t,i),c,t,a,i,k,q) : W.Flow}:
  +ls = P.twice(t,P.inputs(c,t,a,i,k,q))
  +tag = Nat.is_eq(P.kind(t,i),5n)
  +missing = H.negative(P.element(t,i))
  +v = P.nested(edit,t,i,P.loaded(t,ls),tag,missing)
  +out = P.result(edit,P.arrays(t,i),c,t,a,i,k,q)
  E.sequence(J.prefix(T.pending_array()),P.ref(W.End{}),P.flag(edit,t,ls,False{}),v,out,m,
    Equal.trans(W.Flow,A.run(T.pending_array(),P.flag(edit,t,ls,False{}),m),H.bounded(H.rows(t),i,v),v,
      P.three(edit,c,t,a,i,k,q,m),H.safe(H.rows(t),i,v,ok)),
    item(edit,c,t,a,i,k,q,m,tag,missing,ok))

def is_fn(+edit: Bool,+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,+yes: Bool,
          ok: {H.inside(H.rows(t),i) == True{} : Bool}) ->
  {A.run(P.array(W.End{}),P.flag(edit,t,P.twice(t,P.inputs(c,t,a,i,k,q)),yes),m) ==
   P.result(edit,P.check_fn(t,i,yes),c,t,a,i,k,q) : W.Flow}:
  match yes:
    case True{}: {==}
    case False{}: arrays(edit,c,t,a,i,k,q,m,ok)

def functions(+edit: Bool,+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,
              +ok: {H.inside(H.rows(t),i) == True{} : Bool}) ->
  {A.run(P.function(W.End{}),P.flag(edit,t,P.loaded(t,P.inputs(c,t,a,i,k,q)),False{}),m) ==
   P.result(edit,P.functions(t,i),c,t,a,i,k,q) : W.Flow}:
  +ls = P.loaded(t,P.inputs(c,t,a,i,k,q))
  +tag = Nat.is_eq(P.kind(t,i),10n)
  +v = P.flag(edit,t,P.loaded(t,ls),tag)
  +out = P.result(edit,P.functions(t,i),c,t,a,i,k,q)
  E.sequence(J.prefix(T.pending_function()),P.array(W.End{}),P.flag(edit,t,ls,False{}),v,out,m,
    Equal.trans(W.Flow,A.run(T.pending_function(),P.flag(edit,t,ls,False{}),m),H.bounded(H.rows(t),i,v),v,
      P.two(edit,c,t,a,i,k,q,m),H.safe(H.rows(t),i,v,ok)),
    is_fn(edit,c,t,a,i,k,q,m,tag,ok))

def is_void(+edit: Bool,+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,+yes: Bool,
            ok: {H.inside(H.rows(t),i) == True{} : Bool}) ->
  {A.run(P.function(W.End{}),P.flag(edit,t,P.loaded(t,P.inputs(c,t,a,i,k,q)),yes),m) ==
   P.result(edit,P.check_void(t,i,yes),c,t,a,i,k,q) : W.Flow}:
  match yes:
    case True{}: {==}
    case False{}: functions(edit,c,t,a,i,k,q,m,ok)

def positive(+edit: Bool,+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,
             +ok: {H.inside(H.rows(t),i) == True{} : Bool}) ->
  {A.run(P.void(W.End{}),P.flag(edit,t,P.inputs(c,t,a,i,k,q),False{}),m) ==
   P.result(edit,P.types_at(t,i),c,t,a,i,k,q) : W.Flow}:
  +ls = P.inputs(c,t,a,i,k,q)
  +tag = Nat.is_eq(P.kind(t,i),1n)
  +v = P.flag(edit,t,P.loaded(t,ls),tag)
  +out = P.result(edit,P.types_at(t,i),c,t,a,i,k,q)
  E.sequence(J.prefix(T.pending_void()),P.function(W.End{}),P.flag(edit,t,ls,False{}),v,out,m,
    Equal.trans(W.Flow,A.run(T.pending_void(),P.flag(edit,t,ls,False{}),m),H.bounded(H.rows(t),i,v),v,
      P.one(edit,c,t,a,i,k,q,m),H.safe(H.rows(t),i,v,ok)),
    is_void(edit,c,t,a,i,k,q,m,tag,ok))

def signed(+edit: Bool,+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,+neg: Bool,
           ok: {neg == False{} : Bool} -> {H.inside(H.rows(t),i) == True{} : Bool}) ->
  {A.run(P.void(W.End{}),P.flag(edit,t,P.inputs(c,t,a,i,k,q),neg),m) ==
   P.result(edit,P.check_sign(t,i,neg),c,t,a,i,k,q) : W.Flow}:
  match neg:
    case True{}: {==}
    case False{}: positive(edit,c,t,a,i,k,q,m,ok({==}))

def checked(+edit: Bool,+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,ok: P.valid(t,i)) ->
  {A.run(P.guard(W.End{}),E.run(P.inputs(c,t,a,i,k,q),P.state(edit,t)),m) == P.result(edit,P.path(t,i),c,t,a,i,k,q) : W.Flow}:
  +ls = P.inputs(c,t,a,i,k,q)
  E.sequence(J.prefix(T.pending_sign()),P.void(W.End{}),E.run(ls,P.state(edit,t)),P.flag(edit,t,ls,H.negative(i)),P.result(edit,P.path(t,i),c,t,a,i,k,q),m,
    P.start(edit,c,t,a,i,k,q,m),signed(edit,c,t,a,i,k,q,m,H.negative(i),ok))

# Out-of-range initial read. Unlike a valid negative element the
# nonnegative element must load kind, so the complete body traps.
def trapped(+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,
            neg: {H.negative(i) == False{} : Bool},bad: {H.inside(H.rows(t),i) == False{} : Bool}) ->
  {A.run(T.pending_code(),A.begin(P.inputs(c,t,a,i,k,q)),m) == W.Trap{} : W.Flow}:
  +ls = P.inputs(c,t,a,i,k,q)
  +pre = P.guard(P.invoke())
  +s : W.State = W.Plain{W.Saved{}}
  +v = P.flag(False{},t,P.loaded(t,ls),Nat.is_eq(P.kind(t,i),1n))
  %P.split() : {A.run(_,A.begin(ls),m) == W.Trap{} : W.Flow}
  E.block(W.Block{pre,T.pending_rest()},W.End{},ls,s,W.Trap{},W.Trap{},m,
    E.block(pre,T.pending_rest(),ls,s,W.Trap{},W.Trap{},m,
      E.sequence(J.prefix(T.pending_sign()),P.void(P.invoke()),A.begin(ls),P.flag(False{},t,ls,False{}),W.Trap{},m,
        %neg : {A.run(T.pending_sign(),A.begin(ls),m) == P.flag(False{},t,ls,_) : W.Flow}
        P.start(False{},c,t,a,i,k,q,m),
        E.sequence(J.prefix(T.pending_void()),P.function(P.invoke()),P.flag(False{},t,ls,False{}),W.Trap{},W.Trap{},m,
          Equal.trans(W.Flow,A.run(T.pending_void(),P.flag(False{},t,ls,False{}),m),H.bounded(H.rows(t),i,v),W.Trap{},
            P.one(False{},c,t,a,i,k,q,m),U.short(H.rows(t),i,v,bad)),{==})),{==},{==}),{==},{==})

def position(+t: H.Table,+i: Nat,ls: W.Locals) -> W.Locals:
  P.left(P.path(t,i),t,i,ls)

def passed(c: N.Context,t: H.Table,a: P.Aux,i: Nat,k: Nat,q: Nat,m: Nat) -> W.Flow:
  A.run(P.guard(W.End{}),A.begin(P.inputs(c,t,a,i,k,q)),m)

def chosen(+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,go: P.sends(t,i)) ->
  {passed(c,t,a,i,k,q,m) ==
   W.Run{position(t,i,P.inputs(c,t,a,i,k,q)),P.stack(c,t,k,q),W.Plain{W.Saved{}}} : W.Flow}:
  (ok,yes) = go
  +ls = position(t,i,P.inputs(c,t,a,i,k,q))
  +out : W.Flow = W.Run{ls,P.stack(c,t,k,q),W.Plain{W.Saved{}}}
  %yes : {passed(c,t,a,i,k,q,m) == Bool.pick(W.Flow,_,out,H.jump(ls,0n)) : W.Flow}
  checked(False{},c,t,a,i,k,q,m,ok)

def outer(+head: W.Code,+rest: W.Code,+start: W.Locals,+s: W.State,+after: W.Locals,+out: W.State,+m: Nat,
          ok: {A.run(head,E.run(start,s),m) == A.run(rest,E.run(after,out),m) : W.Flow}) ->
  {A.run(W.Block{head,W.End{}},E.run(start,s),m) == A.run(W.Block{rest,W.End{}},E.run(after,out),m) : W.Flow}:
  +f = W.exec(head,E.run(start,s),m)
  +g = W.exec(rest,E.run(after,out),m)
  +v = F.path(W.leave(g))
  leave = Equal.trans(W.Flow,F.path(W.leave(f)),F.path(W.leave(F.path(g))),v,
    F.leave(f,F.path(g),ok),Equal.sym(W.Flow,v,F.path(W.leave(F.path(g))),F.leaving(g)))
  Equal.trans(W.Flow,A.run(W.End{},W.leave(f),m),A.run(W.End{},v,m),A.run(W.End{},W.leave(g),m),
    F.exec(W.End{},W.leave(f),m,v,leave),
    Equal.sym(W.Flow,A.run(W.End{},W.leave(g),m),A.run(W.End{},v,m),F.through(W.End{},W.leave(g),m)))

# For an admissible element, keep the exact local state seen by the
# later assignment. This does not certify that assignment or its calls.
def falls(+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,
          ok: P.valid(t,i),no: {P.reports(P.path(t,i)) == False{} : Bool}) ->
  {A.run(T.pending_code(),A.begin(P.inputs(c,t,a,i,k,q)),m) ==
   A.run(W.Block{T.pending_rest(),W.End{}},A.begin(position(t,i,P.inputs(c,t,a,i,k,q))),m) : W.Flow}:
  +ls = P.inputs(c,t,a,i,k,q)
  +end = position(t,i,ls)
  +s : W.State = W.Plain{W.Saved{}}
  +jump = H.jump(end,0n)
  +whole = P.guard(P.invoke())
  +pre = J.prefix(P.guard(W.End{}))
  +call : W.Flow = W.Run{end,P.stack(c,t,k,q),s}
  +left = A.run(P.guard(W.End{}),A.begin(ls),m)
  +selected : {left == jump : W.Flow} =
    %no : {left == Bool.pick(W.Flow,_,call,jump) : W.Flow}
    checked(False{},c,t,a,i,k,q,m,ok)
  +arrive : {A.run(whole,A.begin(ls),m) == jump : W.Flow} =
    E.sequence(pre,P.invoke(),A.begin(ls),jump,jump,m,selected,{==})
  +after = A.run(T.pending_rest(),A.begin(end),m)
  %P.split() : {A.run(_,A.begin(ls),m) == A.run(W.Block{T.pending_rest(),W.End{}},A.begin(end),m) : W.Flow}
  outer(W.Block{whole,T.pending_rest()},T.pending_rest(),ls,s,end,s,m,
    E.block(whole,T.pending_rest(),ls,s,jump,after,m,arrive,{==},{==}))
