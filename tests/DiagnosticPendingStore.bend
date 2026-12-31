import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./ListLinks.bend as L
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticAccept.bend as E
import ./DiagnosticThread.bend as H
import ./DiagnosticPending.bend as P
import ./DiagnosticPendingPath.bend as Y
import ./Target.bend as T

# An exact cut just before type_reindex. All previous instructions
# run with a writable type table.
def assign(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.pending_destination()),W.Step{W.Store64{},W.Step{W.Get{0n},W.Step{W.Get{3n},tail}}})

def body(tail: W.Code) -> W.Code:
  W.Block{P.guard(P.invoke()),assign(tail)}

def call(tail: W.Code) -> W.Code:
  W.Call{W.Groups{56n,1n},2n,T.callee184(),tail}

def split() ->
  {W.Block{body(call(T.pending_after())),W.End{}} == T.pending_code() : W.Code}:
  {==}

def cell(+d: Nat) -> W.Slot:
  fields : W.Slot = W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}}
  W.Existing{d,W.RowData{180n,fields},8n}

def saved(+t: H.Table,d: Nat,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Long{i},W.SetAt{9n,cell(d),P.loaded(t,ls)}}

def updated(+c: N.Context,+t: H.Table,+d: Nat,+i: Nat,ls: W.Locals) -> W.Flow:
  final = saved(t,d,i,ls)
  +args : W.Stack = W.Push{W.Long{d},W.Push{P.program(c,t),W.EmptyStack{}}}
  W.Run{final,args,W.Revising{W.Saved{},S.replaced(H.rows(t),d,1n,i),0n,W.Unknown{}}}

def write(+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,+r: P.Path) ->
  {A.run(assign(W.End{}),E.run(P.left(r,t,i,P.inputs(c,t,a,i,k,q)),P.state(True{},t)),m) ==
   H.bounded(H.rows(t),P.destination(a),updated(c,t,P.destination(a),i,P.left(r,t,i,P.inputs(c,t,a,i,k,q)))) : W.Flow}:
  match t r:
    case H.Table{h,d,xs} P.Negative{}: {==}
    case H.Table{h,d,xs} P.Void{}: {==}
    case H.Table{h,d,xs} P.Function{}: {==}
    case H.Table{h,d,xs} P.Array{}: {==}
    case H.Table{h,d,xs} P.Last{False{},True{},_}: {==}
    case H.Table{h,d,xs} P.Last{False{},False{},_}: {==}
    case H.Table{h,d,xs} P.Last{True{},True{},_}: {==}
    case H.Table{h,d,xs} P.Last{True{},False{},_}: {==}

def skipped(+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,
            ok: P.valid(t,i),no: {P.reports(P.path(t,i)) == False{} : Bool}) ->
  {A.run(P.guard(P.invoke()),E.run(P.inputs(c,t,a,i,k,q),P.state(True{},t)),m) ==
   W.Jump{0n,Y.position(t,i,P.inputs(c,t,a,i,k,q)),P.state(True{},t)} : W.Flow}:
  +ls = P.inputs(c,t,a,i,k,q)
  +end = Y.position(t,i,ls)
  +s = P.state(True{},t)
  +call : W.Flow = W.Run{end,P.stack(c,t,k,q),s}
  +jump : W.Flow = W.Jump{0n,end,s}
  +pre = J.prefix(P.guard(W.End{}))
  +left = A.run(P.guard(W.End{}),E.run(ls,s),m)
  selected : {left == jump : W.Flow} =
    %no : {left == Bool.pick(W.Flow,_,call,jump) : W.Flow}
    Y.checked(True{},c,t,a,i,k,q,m,ok)
  E.sequence(pre,P.invoke(),E.run(ls,s),jump,jump,m,selected,{==})

def Assignment(+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat) -> Type:
  {W.Block{body(call(T.pending_after())),W.End{}} == T.pending_code() : W.Code} &
  {A.run(body(W.End{}),E.run(P.inputs(c,t,a,i,k,q),P.state(True{},t)),m) ==
   updated(c,t,P.destination(a),i,Y.position(t,i,P.inputs(c,t,a,i,k,q))) : W.Flow} &
  {S.set_row(H.rows(t),P.destination(a),1n,i) == S.table(S.replaced(H.rows(t),P.destination(a),1n,i)) : S.Value}

def assigned(+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,
             ok: P.valid(t,i),no: {P.reports(P.path(t,i)) == False{} : Bool},
             +hit: {H.inside(H.rows(t),P.destination(a)) == True{} : Bool}) ->
  Assignment(c,t,a,i,k,q,m):
  +ls = P.inputs(c,t,a,i,k,q)
  +end = Y.position(t,i,ls)
  +s = P.state(True{},t)
  +d = P.destination(a)
  +v = updated(c,t,d,i,end)
  +xs = H.rows(t)
  run : {A.run(body(W.End{}),E.run(ls,s),m) == v : W.Flow} =
    E.block(P.guard(P.invoke()),assign(W.End{}),ls,s,W.Jump{0n,end,s},v,m,
      skipped(c,t,a,i,k,q,m,ok,no),{==},
      Equal.trans(W.Flow,A.run(assign(W.End{}),E.run(end,s),m),H.bounded(xs,d,v),v,
        write(c,t,a,i,k,q,m,P.path(t,i)),H.safe(xs,d,v,hit)))
  (split(),(run,L.allowed(xs,d,1n,i,hit)))
