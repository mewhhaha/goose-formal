import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J
import ./Visit.bend as V
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticAccept.bend as E
import ./DiagnosticExpectStop.bend as R
import ./DiagnosticThread.bend as H
import ./DiagnosticPending.bend as P
import ./DiagnosticPendingPath.bend as Y
import ./DiagnosticPendingStore.bend as G
import ./Target.bend as T

# An id outside the signed interval [0, type_indexed) leaves the
# freshly changed type table in place. The negative arm skips the load.
def limit() -> W.Code:
  J.emit(J.prefix(T.index_limit()),W.Step{W.BrIf{1n},W.End{}})

def next() -> W.Code:
  W.Step{W.BrIf{0n},limit()}

def guard() -> W.Code:
  J.emit(J.prefix(T.index_sign()),next())

def stop() -> W.Code:
  W.Step{W.Br{1n},W.End{}}

def split() ->
  {W.Block{W.Block{W.Block{guard(),stop()},T.index_suffix()},W.End{}} == T.callee184() : W.Code}:
  {==}

def indexed(+c: N.Context,j: Nat) -> N.Context:
  +s = N.site(c)
  fields : W.Slot = W.Cell{76n,W.Long{j},V.others(s)}
  record : V.Site = V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    fields,V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),V.message(s),V.severity(s)}
  N.Chain{record,N.depth(c),N.stacks(c),N.data(c),N.frames(c),N.table(c),N.base(c),N.tokens(c)}

def frame(c: N.Context,t: H.Table,j: Nat,d: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{0n,P.program(indexed(c,j),t),W.SetAt{1n,W.Long{d},W.shared(ls)}}

def state(t: H.Table,d: Nat,i: Nat) -> W.State:
  W.Revising{W.Saved{},S.replaced(H.rows(t),d,1n,i),0n,W.Unknown{}}

def outside(+d: Nat,+j: Nat) -> Type:
  {H.negative(d) == False{} : Bool} -> {Cmp.is_ge(Z.compare(d,j)) == True{} : Bool}

def flag(ls: W.Locals,s: W.State,b: Bool) -> W.Flow:
  W.Run{ls,W.Push{W.Flag{b},W.EmptyStack{}},s}

def sign(+c: N.Context,+t: H.Table,+j: Nat,+d: Nat,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {A.run(T.index_sign(),E.run(frame(c,t,j,d,ls),state(t,d,i)),m) ==
   flag(frame(c,t,j,d,ls),state(t,d,i),H.negative(d)) : W.Flow}:
  {==}

def bound(+c: N.Context,+t: H.Table,+j: Nat,+d: Nat,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {A.run(T.index_limit(),E.run(frame(c,t,j,d,ls),state(t,d,i)),m) ==
   flag(frame(c,t,j,d,ls),state(t,d,i),Cmp.is_lt(Z.compare(d,j))) : W.Flow}:
  {==}

def passed(+d: Nat,+j: Nat,ok: {Cmp.is_ge(Z.compare(d,j)) == True{} : Bool}) ->
  {Cmp.is_lt(Z.compare(d,j)) == False{} : Bool}:
  %Z.reverse(Z.compare(d,j)) : {_ == False{} : Bool}
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(d,j)),True{},ok) : {Bool.not(_) == False{} : Bool}
  {==}

def stage(+ls: W.Locals,+s: W.State,neg: Bool) -> W.Flow:
  Bool.pick(W.Flow,neg,W.Jump{0n,ls,s},E.run(ls,s))

def branch(+c: N.Context,+t: H.Table,+j: Nat,+d: Nat,+i: Nat,+ls: W.Locals,+m: Nat,+neg: Bool,
           ok: {neg == False{} : Bool} -> {Cmp.is_ge(Z.compare(d,j)) == True{} : Bool}) ->
  {A.run(next(),flag(frame(c,t,j,d,ls),state(t,d,i),neg),m) ==
   stage(frame(c,t,j,d,ls),state(t,d,i),neg) : W.Flow}:
  match neg:
    case True{}: {==}
    case False{}:
      +locals = frame(c,t,j,d,ls)
      +s = state(t,d,i)
      +start = E.run(locals,s)
      read : {A.run(T.index_limit(),start,m) == flag(locals,s,False{}) : W.Flow} =
        %passed(d,j,ok({==})) : {A.run(T.index_limit(),start,m) == flag(locals,s,_) : W.Flow}
        bound(c,t,j,d,i,ls,m)
      E.sequence(J.prefix(T.index_limit()),W.Step{W.BrIf{1n},W.End{}},start,flag(locals,s,False{}),start,m,read,{==})

def leave(+ls: W.Locals,+s: W.State,+neg: Bool) ->
  {W.leave(stage(ls,s,neg)) == E.run(ls,s) : W.Flow}:
  match neg:
    case True{}: {==}
    case False{}: {==}

def jumped(+c: N.Context,+t: H.Table,+j: Nat,+d: Nat,+i: Nat,+ls: W.Locals,+m: Nat,ok: outside(d,j)) ->
  {A.run(W.Block{guard(),stop()},E.run(frame(c,t,j,d,ls),state(t,d,i)),m) ==
   W.Jump{1n,frame(c,t,j,d,ls),state(t,d,i)} : W.Flow}:
  +locals = frame(c,t,j,d,ls)
  +s = state(t,d,i)
  +b = H.negative(d)
  +out = stage(locals,s,b)
  +g : W.Flow = W.Jump{1n,locals,s}
  clean : {F.path(W.leave(out)) == W.leave(out) : W.Flow} =
    %Equal.sym(W.Flow,W.leave(out),E.run(locals,s),leave(locals,s,b)) : {F.path(_) == W.leave(out) : W.Flow}
    Equal.sym(W.Flow,W.leave(out),E.run(locals,s),leave(locals,s,b))
  jump : {A.run(stop(),W.leave(out),m) == g : W.Flow} =
    %Equal.sym(W.Flow,W.leave(out),E.run(locals,s),leave(locals,s,b)) : {A.run(stop(),_,m) == g : W.Flow}
    {==}
  E.block(guard(),stop(),locals,s,out,g,m,
    E.sequence(J.prefix(T.index_sign()),next(),E.run(locals,s),flag(locals,s,b),out,m,
      sign(c,t,j,d,i,ls,m),branch(c,t,j,d,i,ls,m,b,ok)),clean,jump)

def returned(+c: N.Context,+t: H.Table,+j: Nat,+d: Nat,+i: Nat,+ls: W.Locals,+m: Nat,ok: outside(d,j)) ->
  {A.run(T.callee184(),E.run(frame(c,t,j,d,ls),state(t,d,i)),m) ==
   E.run(frame(c,t,j,d,ls),state(t,d,i)) : W.Flow}:
  +locals = frame(c,t,j,d,ls)
  +s = state(t,d,i)
  +out = E.run(locals,s)
  +g : W.Flow = W.Jump{0n,locals,s}
  +first : W.Code = W.Block{guard(),stop()}
  skip : {A.run(T.index_suffix(),g,m) == g : W.Flow} =
    %J.jump(T.index_suffix(),m,0n,locals,s) : {F.path(_) == g : W.Flow}
    {==}
  %split() : {A.run(_,out,m) == out : W.Flow}
  E.block(W.Block{first,T.index_suffix()},W.End{},locals,s,g,out,m,
    E.block(first,T.index_suffix(),locals,s,W.Jump{1n,locals,s},g,m,
      jumped(c,t,j,d,i,ls,m,ok),{==},skip),{==},{==})

# Resume the original caller frame with no stack result. Its local
# pointers still refer to the same table, now carrying the new row.
def resumed(+c: N.Context,+t: H.Table,+j: Nat,+d: Nat,+i: Nat,+ls: W.Locals,+m: Nat,ok: outside(d,j)) ->
  {A.run(G.call(W.End{}),G.updated(indexed(c,j),t,d,i,ls),m) ==
   E.run(G.saved(t,d,i,ls),state(t,d,i)) : W.Flow}:
  +caller = G.saved(t,d,i,ls)
  +start = E.run(frame(c,t,j,d,caller),state(t,d,i))
  %returned(c,t,j,d,i,caller,m,ok) :
    {A.run(G.call(W.End{}),G.updated(indexed(c,j),t,d,i,ls),m) == F.path(W.resume(_,caller)) : W.Flow}
  R.resumed(W.exec(T.callee184(),start,m),caller)

def result(+c: N.Context,+t: H.Table,+j: Nat,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat) -> Type:
  {A.run(T.pending_code(),E.run(P.inputs(indexed(c,j),t,a,i,k,q),P.state(True{},t)),m) ==
   A.run(W.Block{T.pending_after(),W.End{}},
     E.run(G.saved(t,P.destination(a),i,Y.position(t,i,P.inputs(indexed(c,j),t,a,i,k,q))),
       state(t,P.destination(a),i)),m) : W.Flow} &
  {S.set_row(H.rows(t),P.destination(a),1n,i) == S.table(S.replaced(H.rows(t),P.destination(a),1n,i)) : S.Value}

def after_store(+c: N.Context,+t: H.Table,+j: Nat,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,
                assigned: G.Assignment(indexed(c,j),t,a,i,k,q,m),early: outside(P.destination(a),j)) ->
  result(c,t,j,a,i,k,q,m):
  (joined,run,same) = assigned
  +d = P.destination(a)
  +ls = P.inputs(indexed(c,j),t,a,i,k,q)
  +s = P.state(True{},t)
  +end = Y.position(t,i,ls)
  +args = G.updated(indexed(c,j),t,d,i,end)
  +locals = G.saved(t,d,i,end)
  +out = state(t,d,i)
  +after = A.run(T.pending_after(),E.run(locals,out),m)
  finish : {A.run(T.pending_code(),E.run(ls,s),m) == A.run(W.Block{T.pending_after(),W.End{}},E.run(locals,out),m) : W.Flow} =
    %joined : {A.run(_,E.run(ls,s),m) == A.run(W.Block{T.pending_after(),W.End{}},E.run(locals,out),m) : W.Flow}
    Y.outer(G.body(G.call(T.pending_after())),T.pending_after(),ls,s,locals,out,m,
      E.sequence(J.prefix(G.body(W.End{})),G.call(T.pending_after()),E.run(ls,s),args,after,m,run,
        E.sequence(J.prefix(G.call(W.End{})),T.pending_after(),args,E.run(locals,out),after,m,
          resumed(c,t,j,d,i,end,m,early),{==})))
  (finish,same)

def continued(+c: N.Context,+t: H.Table,+j: Nat,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,
              ok: P.valid(t,i),no: {P.reports(P.path(t,i)) == False{} : Bool},
              hit: {H.inside(H.rows(t),P.destination(a)) == True{} : Bool},early: outside(P.destination(a),j)) ->
  result(c,t,j,a,i,k,q,m):
  after_store(c,t,j,a,i,k,q,m,G.assigned(indexed(c,j),t,a,i,k,q,m,ok,no,hit),early)
