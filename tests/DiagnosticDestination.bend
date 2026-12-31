import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticAccept.bend as E
import ./DiagnosticThread.bend as H
import ./DiagnosticThreadExit.bend as U
import ./DiagnosticPending.bend as P
import ./DiagnosticPendingPath.bend as Y
import ./Target.bend as T

# The first instruction beyond the proved operand stack is the
# assignment. The next call after that store starts reindexing.
def write() -> W.Code:
  W.Step{W.Store64{},T.pending_reindex()}

def split() ->
  {J.emit(J.prefix(T.pending_destination()),write()) == T.pending_rest() : W.Code}:
  {==}

def address(t: H.Table,+d: Nat) -> W.Slot:
  match t:
    case H.Table{_,base,xs}:
      fields : W.Slot = W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}}
      W.Record{Nat.add(base,Nat.mul(d,180n)),8n,W.RowData{180n,W.project(fields,S.row_at(xs,d))}}

def ready(+t: H.Table,+d: Nat,+i: Nat,ls: W.Locals) -> W.Flow:
  +cell = address(t,d)
  +value : W.Slot = W.Long{i}
  final : W.Locals = W.SetAt{7n,value,W.SetAt{9n,cell,P.loaded(t,ls)}}
  W.Run{final,W.Push{value,W.Push{cell,W.EmptyStack{}}},W.Plain{W.Saved{}}}

# Every short-circuit path leaves the program and both indices intact.
def fetched(+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,+r: P.Path) ->
  {A.run(T.pending_destination(),A.begin(P.left(r,t,i,P.inputs(c,t,a,i,k,q))),m) ==
   H.bounded(H.rows(t),P.destination(a),ready(t,P.destination(a),i,P.left(r,t,i,P.inputs(c,t,a,i,k,q)))) : W.Flow}:
  match t r:
    case H.Table{h,d,xs} P.Negative{}: {==}
    case H.Table{h,d,xs} P.Void{}: {==}
    case H.Table{h,d,xs} P.Function{}: {==}
    case H.Table{h,d,xs} P.Array{}: {==}
    case H.Table{h,d,xs} P.Last{False{},True{},_}: {==}
    case H.Table{h,d,xs} P.Last{False{},False{},_}: {==}
    case H.Table{h,d,xs} P.Last{True{},True{},_}: {==}
    case H.Table{h,d,xs} P.Last{True{},False{},_}: {==}

def operands(+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,
             ok: P.valid(t,i),no: {P.reports(P.path(t,i)) == False{} : Bool},
             hit: {H.inside(H.rows(t),P.destination(a)) == True{} : Bool}) ->
  {A.run(T.pending_code(),A.begin(P.inputs(c,t,a,i,k,q)),m) ==
   A.run(W.Block{J.emit(J.prefix(T.pending_destination()),write()),W.End{}},
     A.begin(Y.position(t,i,P.inputs(c,t,a,i,k,q))),m) : W.Flow} &
  {A.run(T.pending_destination(),A.begin(Y.position(t,i,P.inputs(c,t,a,i,k,q))),m) ==
   ready(t,P.destination(a),i,Y.position(t,i,P.inputs(c,t,a,i,k,q))) : W.Flow}:
  +end = Y.position(t,i,P.inputs(c,t,a,i,k,q))
  +v = ready(t,P.destination(a),i,end)
  +d = P.destination(a)
  arrive : {A.run(T.pending_code(),A.begin(P.inputs(c,t,a,i,k,q)),m) ==
             A.run(W.Block{J.emit(J.prefix(T.pending_destination()),write()),W.End{}},A.begin(end),m) : W.Flow} =
    %Equal.sym(W.Code,J.emit(J.prefix(T.pending_destination()),write()),T.pending_rest(),split()) :
      {A.run(T.pending_code(),A.begin(P.inputs(c,t,a,i,k,q)),m) == A.run(W.Block{_,W.End{}},A.begin(end),m) : W.Flow}
    Y.falls(c,t,a,i,k,q,m,ok,no)
  (arrive,Equal.trans(W.Flow,A.run(T.pending_destination(),A.begin(end),m),H.bounded(H.rows(t),d,v),v,
    fetched(c,t,a,i,k,q,m,P.path(t,i)),H.safe(H.rows(t),d,v,hit)))

def trapped(+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,
            ok: P.valid(t,i),no: {P.reports(P.path(t,i)) == False{} : Bool},
            bad: {H.inside(H.rows(t),P.destination(a)) == False{} : Bool}) ->
  {A.run(T.pending_code(),A.begin(P.inputs(c,t,a,i,k,q)),m) == W.Trap{} : W.Flow}:
  +end = Y.position(t,i,P.inputs(c,t,a,i,k,q))
  +d = P.destination(a)
  +v = ready(t,d,i,end)
  +s : W.State = W.Plain{W.Saved{}}
  +pre = J.prefix(T.pending_destination())
  +failed : {A.run(T.pending_rest(),A.begin(end),m) == W.Trap{} : W.Flow} =
    %split() : {A.run(_,A.begin(end),m) == W.Trap{} : W.Flow}
    E.sequence(pre,write(),A.begin(end),W.Trap{},W.Trap{},m,
      Equal.trans(W.Flow,A.run(T.pending_destination(),A.begin(end),m),H.bounded(H.rows(t),d,v),W.Trap{},
        fetched(c,t,a,i,k,q,m,P.path(t,i)),U.short(H.rows(t),d,v,bad)),{==})
  Equal.trans(W.Flow,A.run(T.pending_code(),A.begin(P.inputs(c,t,a,i,k,q)),m),
    A.run(W.Block{T.pending_rest(),W.End{}},A.begin(end),m),W.Trap{},
    Y.falls(c,t,a,i,k,q,m,ok,no),
    E.block(T.pending_rest(),W.End{},end,s,W.Trap{},W.Trap{},m,failed,{==},{==}))
