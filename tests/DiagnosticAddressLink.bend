import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticAvailable.bend as H
import ./DiagnosticBridge.bend as B
import ./DiagnosticNamespaceLink.bend as M
import ./DiagnosticAddress.bend as X
import ./DiagnosticBody.bend as Body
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

def context(c: N.Context) -> N.Context:
  M.message(c,T.address_text())

def location(c: N.Context,ns: H.Nodes,i: Nat) -> N.Context:
  A.location(context(c),ns,i)

# Only the caller's 48-byte frame is live at this serial handoff.
def receive(f: W.Flow,+m: Nat) -> W.Locals:
  match f:
    case W.Run{_,stack,W.Copying{W.Saved{},48n,W.Unknown{}}}: A.through(False{},A.pop(stack),m)
    case _: W.BaseLocals{}

def call(c: N.Context,u: W.Slot,ns: H.Nodes,b: X.Body,i: Nat,q: Nat,+m: Nat) -> W.Locals:
  ls = X.inputs(A.program(context(c),ns),u,b,i,q)
  receive(A.run(X.prefix(),A.begin(ls),m),m)

def linked(+c: N.Context,+u: W.Slot,+ns: H.Nodes,+b: X.Body,+i: Nat,+q: Nat,+m: Nat,
           none: {X.high(i) == False{} : Bool}) ->
  {call(c,u,ns,b,i,q,m) == A.start(False{},context(c),ns,i,q,m) : W.Locals}:
  +n = context(c)
  +ptr = V.owner(N.site(n))
  +fields = Body.owner(A.program(n,ns))
  +p : W.Slot = W.Record{ptr,0n,fields}
  +start = A.begin(X.inputs(p,u,b,i,q))
  +flow = A.run(X.prefix(),start,m)
  %Equal.sym(W.Flow,flow,X.out(p,u,b,i,q),X.delivered(ptr,fields,u,b,i,q,m,none)) :
    {receive(_,m) == A.start(False{},n,ns,i,q,m) : W.Locals}
  {==}

def entered(+c: N.Context,+u: W.Slot,+ns: H.Nodes,+b: X.Body,+i: Nat,+q: Nat,+m: Nat,none: {X.high(i) == False{} : Bool}) ->
  {call(c,u,ns,b,i,q,m) == D.start(N.given(location(c,ns,i)),N.depth(c),q) : W.Locals}:
  %Equal.sym(W.Locals,call(c,u,ns,b,i,q,m),A.start(False{},context(c),ns,i,q,m),
    linked(c,u,ns,b,i,q,m,none)) :
    {_ == D.start(N.given(location(c,ns,i)),N.depth(c),q) : W.Locals}
  A.entered(False{},context(c),ns,i,q,m)

def recorded(+c: N.Context,+u: W.Slot,+ns: H.Nodes,+b: X.Body,+i: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             none: {X.high(i) == False{} : Bool},+skip: {Cmp.is_le(Z.compare(N.depth(c),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
             +ok: A.position(N.site(location(c,ns,i))),
             +room: {Nat.is_le(S.count(T.address_text()),spare) == True{} : Bool}) ->
  {R.runs(B.run(call(c,u,ns,b,i,q,m),m,V.message_at(N.site(c))),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(location(c,ns,i)),x),spare,m) == B.output(N.site(location(c,ns,i))) : O.Left}:
  +s = N.site(location(c,ns,i))
  %Equal.sym(W.Locals,call(c,u,ns,b,i,q,m),A.start(False{},context(c),ns,i,q,m),
    linked(c,u,ns,b,i,q,m,none)) :
    {R.runs(B.run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  A.recorded(False{},context(c),ns,i,q,x,y,spare,m,skip,small,ok,room)

def quiet(+c: N.Context,+u: W.Slot,+ns: H.Nodes,+b: X.Body,+i: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          none: {X.high(i) == False{} : Bool},+positive: {Cmp.is_le(Z.compare(N.depth(c),0n)) == False{} : Bool},
          skipped: N.Quiet(location(c,ns,i),N.depth(c)),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
          +ok: A.position(N.site(location(c,ns,i))),
          +room: {Nat.is_le(S.count(T.address_text()),spare) == True{} : Bool}) ->
  {R.runs(Y.walk(location(c,ns,i),call(c,u,ns,b,i,q,m),m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(location(c,ns,i)),x),spare,m) == B.output(N.site(location(c,ns,i))) : O.Left}:
  +loc = location(c,ns,i)
  +s = N.site(loc)
  %Equal.sym(W.Locals,call(c,u,ns,b,i,q,m),A.start(False{},context(c),ns,i,q,m),
    linked(c,u,ns,b,i,q,m,none)) :
    {R.runs(Y.walk(loc,_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  A.quiet(False{},context(c),ns,i,q,x,y,spare,m,positive,skipped,small,ok,room)

def formatted(+c: N.Context,+u: W.Slot,+ns: H.Nodes,+b: X.Body,+i: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,none: {X.high(i) == False{} : Bool},candidate: F.Candidate(location(c,ns,i)),
              allowed: Spelling.Allowed(L.holding(location(c,ns,i)),N.id(c,0n),F.prefix(location(c,ns,i))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
              +ok: A.position(N.site(location(c,ns,i))),
              +room: {Nat.is_le(S.count(F.full(location(c,ns,i),Y.suffix(location(c,ns,i)))),spare) == True{} : Bool}) ->
  {R.runs(Y.note(location(c,ns,i),call(c,u,ns,b,i,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(location(c,ns,i)),x),spare,m) == B.output(F.result(location(c,ns,i),Y.suffix(location(c,ns,i)))) : O.Left}:
  +loc = location(c,ns,i)
  +s = N.site(loc)
  +ys = Y.suffix(loc)
  %Equal.sym(W.Locals,call(c,u,ns,b,i,q,m),A.start(False{},context(c),ns,i,q,m),
    linked(c,u,ns,b,i,q,m,none)) :
    {R.runs(Y.note(loc,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(F.result(loc,ys)) : O.Left}
  A.formatted(False{},context(c),ns,i,q,places,ptr,i0,i1,m,x,y,spare,candidate,allowed,small,ok,room)

def repeated(+c: N.Context,+u: W.Slot,+ns: H.Nodes,+b: X.Body,+i: Nat,+j: Nat,+q: Nat,
             +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
             none: {X.high(i) == False{} : Bool},ok: U.Entry(location(c,ns,i),j,spare)) ->
  U.Goal(location(c,ns,i),j,call(c,u,ns,b,i,q,m),places,ptr,i0,i1,m,x,y,spare):
  U.linked(location(c,ns,i),j,call(c,u,ns,b,i,q,m),q,places,ptr,i0,i1,m,x,y,spare,
    entered(c,u,ns,b,i,q,m,none),ok)

def interleaved(+mark: Run.Marks,+c: N.Context,+u: W.Slot,+ns: H.Nodes,+b: X.Body,+i: Nat,+base: Nat,+sites: Nat,+q: Nat,
                +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
                none: {X.high(i) == False{} : Bool},ok: Run.Valid(mark,location(c,ns,i),base,sites,spare)) ->
  Run.Recorded(mark,location(c,ns,i),base,sites,call(c,u,ns,b,i,q,m),places,ptr,i0,i1,m,x,y,spare):
  Run.linked(mark,location(c,ns,i),base,sites,call(c,u,ns,b,i,q,m),q,places,ptr,i0,i1,m,x,y,spare,
    entered(c,u,ns,b,i,q,m,none),ok)
