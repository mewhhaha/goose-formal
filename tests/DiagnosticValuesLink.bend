import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticAvailable.bend as H
import ./DiagnosticBridge.bend as B
import ./DiagnosticThread.bend as P
import ./DiagnosticValues.bend as X
import ./DiagnosticMessage.bend as D
import ./DiagnosticPositive.bend as Y
import ./DiagnosticRevisit.bend as U
import ./DiagnosticRun.bend as Run
import ./DiagnosticNote.bend as E
import ./DiagnosticFirstNote.bend as F
import ./DiagnosticLocation.bend as L
import ./DiagnosticSpelling.bend as Spelling
import ./Record.bend as R
import ./Visit.bend as V
import ./Write.bend as O
import ./Target.bend as T

def location(c: N.Context,t: P.Table,ns: H.Nodes,node: Nat) -> N.Context:
  A.location(X.context(c,t),ns,node)

# Only the caller's 456-byte frame is live at this serial handoff.
def receive(f: W.Flow,+m: Nat) -> W.Locals:
  match f:
    case W.Run{_,stack,W.Copying{W.Saved{},456n,W.Unknown{}}}: A.through(False{},A.pop(stack),m)
    case _: W.BaseLocals{}

def call(+c: N.Context,+t: P.Table,+ns: H.Nodes,a: X.Args,first: Nat,i: Nat,node: Nat,q: Nat,+m: Nat) -> W.Locals:
  ls = X.inputs(X.program(c,t,ns),a,first,i,node,q)
  receive(X.after(ls,m),m)

def linked(+c: N.Context,+t: P.Table,+ns: H.Nodes,+a: X.Args,+first: Nat,+i: Nat,+node: Nat,+q: Nat,+m: Nat,
           send: X.sends(t,i,first)) ->
  {call(c,t,ns,a,first,i,node,q,m) == A.start(False{},X.context(c,t),ns,node,q,m) : W.Locals}:
  +p = X.program(c,t,ns)
  +ls = X.inputs(p,a,first,i,node,q)
  +flow = X.after(ls,m)
  %Equal.sym(W.Flow,flow,X.out(p,a,first,i,node,q),X.delivered(c,t,ns,a,first,i,node,q,m,send)) :
    {receive(_,m) == A.start(False{},X.context(c,t),ns,node,q,m) : W.Locals}
  {==}

def entered(+c: N.Context,+t: P.Table,+ns: H.Nodes,+a: X.Args,+first: Nat,+i: Nat,+node: Nat,+q: Nat,+m: Nat,send: X.sends(t,i,first)) ->
  {call(c,t,ns,a,first,i,node,q,m) == D.start(N.given(location(c,t,ns,node)),N.depth(c),q) : W.Locals}:
  %Equal.sym(W.Locals,call(c,t,ns,a,first,i,node,q,m),A.start(False{},X.context(c,t),ns,node,q,m),
    linked(c,t,ns,a,first,i,node,q,m,send)) :
    {_ == D.start(N.given(location(c,t,ns,node)),N.depth(c),q) : W.Locals}
  A.entered(False{},X.context(c,t),ns,node,q,m)

def recorded(+c: N.Context,+t: P.Table,+ns: H.Nodes,+a: X.Args,+first: Nat,+i: Nat,+node: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             send: X.sends(t,i,first),+skip: {Cmp.is_le(Z.compare(N.depth(c),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
             +ok: A.position(N.site(location(c,t,ns,node))),
             +room: {Nat.is_le(S.count(T.values_text()),spare) == True{} : Bool}) ->
  {R.runs(B.run(call(c,t,ns,a,first,i,node,q,m),m,V.message_at(N.site(c))),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(location(c,t,ns,node)),x),spare,m) == B.output(N.site(location(c,t,ns,node))) : O.Left}:
  +s = N.site(location(c,t,ns,node))
  %Equal.sym(W.Locals,call(c,t,ns,a,first,i,node,q,m),A.start(False{},X.context(c,t),ns,node,q,m),
    linked(c,t,ns,a,first,i,node,q,m,send)) :
    {R.runs(B.run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  A.recorded(False{},X.context(c,t),ns,node,q,x,y,spare,m,skip,small,ok,room)

def quiet(+c: N.Context,+t: P.Table,+ns: H.Nodes,+a: X.Args,+first: Nat,+i: Nat,+node: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          send: X.sends(t,i,first),+positive: {Cmp.is_le(Z.compare(N.depth(c),0n)) == False{} : Bool},
          skipped: N.Quiet(location(c,t,ns,node),N.depth(c)),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
          +ok: A.position(N.site(location(c,t,ns,node))),
          +room: {Nat.is_le(S.count(T.values_text()),spare) == True{} : Bool}) ->
  {R.runs(Y.walk(location(c,t,ns,node),call(c,t,ns,a,first,i,node,q,m),m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(location(c,t,ns,node)),x),spare,m) == B.output(N.site(location(c,t,ns,node))) : O.Left}:
  +loc = location(c,t,ns,node)
  +s = N.site(loc)
  %Equal.sym(W.Locals,call(c,t,ns,a,first,i,node,q,m),A.start(False{},X.context(c,t),ns,node,q,m),
    linked(c,t,ns,a,first,i,node,q,m,send)) :
    {R.runs(Y.walk(loc,_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  A.quiet(False{},X.context(c,t),ns,node,q,x,y,spare,m,positive,skipped,small,ok,room)

def formatted(+c: N.Context,+t: P.Table,+ns: H.Nodes,+a: X.Args,+first: Nat,+i: Nat,+node: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,send: X.sends(t,i,first),candidate: F.Candidate(location(c,t,ns,node)),
              allowed: Spelling.Allowed(L.holding(location(c,t,ns,node)),N.id(c,0n),F.prefix(location(c,t,ns,node))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
              +ok: A.position(N.site(location(c,t,ns,node))),
              +room: {Nat.is_le(S.count(F.full(location(c,t,ns,node),Y.suffix(location(c,t,ns,node)))),spare) == True{} : Bool}) ->
  {R.runs(Y.note(location(c,t,ns,node),call(c,t,ns,a,first,i,node,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(location(c,t,ns,node)),x),spare,m) == B.output(F.result(location(c,t,ns,node),Y.suffix(location(c,t,ns,node)))) : O.Left}:
  +loc = location(c,t,ns,node)
  +s = N.site(loc)
  +ys = Y.suffix(loc)
  %Equal.sym(W.Locals,call(c,t,ns,a,first,i,node,q,m),A.start(False{},X.context(c,t),ns,node,q,m),
    linked(c,t,ns,a,first,i,node,q,m,send)) :
    {R.runs(Y.note(loc,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(F.result(loc,ys)) : O.Left}
  A.formatted(False{},X.context(c,t),ns,node,q,places,ptr,i0,i1,m,x,y,spare,candidate,allowed,small,ok,room)

def repeated(+c: N.Context,+t: P.Table,+ns: H.Nodes,+a: X.Args,+first: Nat,+i: Nat,+node: Nat,+j: Nat,+q: Nat,
             +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
             send: X.sends(t,i,first),ok: U.Entry(location(c,t,ns,node),j,spare)) ->
  U.Goal(location(c,t,ns,node),j,call(c,t,ns,a,first,i,node,q,m),places,ptr,i0,i1,m,x,y,spare):
  U.linked(location(c,t,ns,node),j,call(c,t,ns,a,first,i,node,q,m),q,places,ptr,i0,i1,m,x,y,spare,
    entered(c,t,ns,a,first,i,node,q,m,send),ok)

def interleaved(+mark: Run.Marks,+c: N.Context,+t: P.Table,+ns: H.Nodes,+a: X.Args,+first: Nat,+i: Nat,+node: Nat,+base: Nat,+sites: Nat,+q: Nat,
                +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
                send: X.sends(t,i,first),ok: Run.Valid(mark,location(c,t,ns,node),base,sites,spare)) ->
  Run.Recorded(mark,location(c,t,ns,node),base,sites,call(c,t,ns,a,first,i,node,q,m),places,ptr,i0,i1,m,x,y,spare):
  Run.linked(mark,location(c,t,ns,node),base,sites,call(c,t,ns,a,first,i,node,q,m),q,places,ptr,i0,i1,m,x,y,spare,
    entered(c,t,ns,a,first,i,node,q,m,send),ok)
