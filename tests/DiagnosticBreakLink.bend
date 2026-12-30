import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticAvailable.bend as H
import ./DiagnosticBridge.bend as B
import ./DiagnosticNamespaceLink.bend as M
import ./DiagnosticBreak.bend as X
import ./DiagnosticBreakWalk.bend as Walk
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
  M.message(c,T.break_text())

def location(c: N.Context,ns: H.Nodes,i: Nat) -> N.Context:
  A.location(context(c),ns,i)

# An exit row may remain in the caller's 96-byte frame, including
# when the last visit branched through the nested continue test.
def receive(f: W.Flow,+m: Nat) -> W.Locals:
  match f:
    case W.Run{_,stack,W.Copying{W.Saved{},96n,_}}: A.through(False{},A.pop(stack),m)
    case _: W.BaseLocals{}

def miss(path: Walk.Route,+ns: H.Nodes,+i: Nat,+b: X.Body,test: Bool) -> Type:
  X.valid(ns,i) & Walk.scan(path,ns,i,b,test,S.rows(X.rows(b)))

def call(path: Walk.Route,c: N.Context,u: W.Slot,ns: H.Nodes,b: X.Body,i: Nat,test: Bool,q: Nat,+m: Nat) -> W.Locals:
  ls = X.inputs(A.program(context(c),ns),u,b,i,test,q)
  receive(X.run(X.code(X.turns(Walk.trips(path)),W.End{},W.End{}),A.begin(ls),m),m)

def linked(+path: Walk.Route,+c: N.Context,+u: W.Slot,+ns: H.Nodes,+b: X.Body,+i: Nat,+test: Bool,+q: Nat,+m: Nat,
           none: miss(path,ns,i,b,test)) ->
  {call(path,c,u,ns,b,i,test,q,m) == A.start(False{},context(c),ns,i,q,m) : W.Locals}:
  (exists,ok) = none
  +n = context(c)
  +p = A.program(n,ns)
  +start = A.begin(X.inputs(p,u,b,i,test,q))
  +flow = X.run(X.code(X.turns(Walk.trips(path)),W.End{},W.End{}),start,m)
  +ls = Walk.after(path,p,u,b,ns,i,test,q)
  %Equal.sym(W.Flow,flow,Walk.out(p,b,i,q,ls,Walk.image(path,b)),
    Walk.delivered(path,n,u,b,ns,i,test,q,m,exists,ok)) :
    {receive(_,m) == A.start(False{},n,ns,i,q,m) : W.Locals}
  {==}

def entered(+path: Walk.Route,+c: N.Context,+u: W.Slot,+ns: H.Nodes,+b: X.Body,+i: Nat,+test: Bool,+q: Nat,+m: Nat,none: miss(path,ns,i,b,test)) ->
  {call(path,c,u,ns,b,i,test,q,m) == D.start(N.given(location(c,ns,i)),N.depth(c),q) : W.Locals}:
  %Equal.sym(W.Locals,call(path,c,u,ns,b,i,test,q,m),A.start(False{},context(c),ns,i,q,m),
    linked(path,c,u,ns,b,i,test,q,m,none)) :
    {_ == D.start(N.given(location(c,ns,i)),N.depth(c),q) : W.Locals}
  A.entered(False{},context(c),ns,i,q,m)

def recorded(+path: Walk.Route,+c: N.Context,+u: W.Slot,+ns: H.Nodes,+b: X.Body,+i: Nat,+test: Bool,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             none: miss(path,ns,i,b,test),+skip: {Cmp.is_le(Z.compare(N.depth(c),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
             +ok: A.position(N.site(location(c,ns,i))),
             +room: {Nat.is_le(S.count(T.break_text()),spare) == True{} : Bool}) ->
  {R.runs(B.run(call(path,c,u,ns,b,i,test,q,m),m,V.message_at(N.site(c))),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(location(c,ns,i)),x),spare,m) == B.output(N.site(location(c,ns,i))) : O.Left}:
  +s = N.site(location(c,ns,i))
  %Equal.sym(W.Locals,call(path,c,u,ns,b,i,test,q,m),A.start(False{},context(c),ns,i,q,m),
    linked(path,c,u,ns,b,i,test,q,m,none)) :
    {R.runs(B.run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  A.recorded(False{},context(c),ns,i,q,x,y,spare,m,skip,small,ok,room)

def quiet(+path: Walk.Route,+c: N.Context,+u: W.Slot,+ns: H.Nodes,+b: X.Body,+i: Nat,+test: Bool,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          none: miss(path,ns,i,b,test),+positive: {Cmp.is_le(Z.compare(N.depth(c),0n)) == False{} : Bool},
          skipped: N.Quiet(location(c,ns,i),N.depth(c)),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
          +ok: A.position(N.site(location(c,ns,i))),
          +room: {Nat.is_le(S.count(T.break_text()),spare) == True{} : Bool}) ->
  {R.runs(Y.walk(location(c,ns,i),call(path,c,u,ns,b,i,test,q,m),m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(location(c,ns,i)),x),spare,m) == B.output(N.site(location(c,ns,i))) : O.Left}:
  +loc = location(c,ns,i)
  +s = N.site(loc)
  %Equal.sym(W.Locals,call(path,c,u,ns,b,i,test,q,m),A.start(False{},context(c),ns,i,q,m),
    linked(path,c,u,ns,b,i,test,q,m,none)) :
    {R.runs(Y.walk(loc,_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  A.quiet(False{},context(c),ns,i,q,x,y,spare,m,positive,skipped,small,ok,room)

def formatted(+path: Walk.Route,+c: N.Context,+u: W.Slot,+ns: H.Nodes,+b: X.Body,+i: Nat,+test: Bool,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,none: miss(path,ns,i,b,test),candidate: F.Candidate(location(c,ns,i)),
              allowed: Spelling.Allowed(L.holding(location(c,ns,i)),N.id(c,0n),F.prefix(location(c,ns,i))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
              +ok: A.position(N.site(location(c,ns,i))),
              +room: {Nat.is_le(S.count(F.full(location(c,ns,i),Y.suffix(location(c,ns,i)))),spare) == True{} : Bool}) ->
  {R.runs(Y.note(location(c,ns,i),call(path,c,u,ns,b,i,test,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(location(c,ns,i)),x),spare,m) == B.output(F.result(location(c,ns,i),Y.suffix(location(c,ns,i)))) : O.Left}:
  +loc = location(c,ns,i)
  +s = N.site(loc)
  +ys = Y.suffix(loc)
  %Equal.sym(W.Locals,call(path,c,u,ns,b,i,test,q,m),A.start(False{},context(c),ns,i,q,m),
    linked(path,c,u,ns,b,i,test,q,m,none)) :
    {R.runs(Y.note(loc,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(F.result(loc,ys)) : O.Left}
  A.formatted(False{},context(c),ns,i,q,places,ptr,i0,i1,m,x,y,spare,candidate,allowed,small,ok,room)

def repeated(+path: Walk.Route,+c: N.Context,+u: W.Slot,+ns: H.Nodes,+b: X.Body,+i: Nat,+test: Bool,+j: Nat,+q: Nat,
             +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
             none: miss(path,ns,i,b,test),ok: U.Entry(location(c,ns,i),j,spare)) ->
  U.Goal(location(c,ns,i),j,call(path,c,u,ns,b,i,test,q,m),places,ptr,i0,i1,m,x,y,spare):
  U.linked(location(c,ns,i),j,call(path,c,u,ns,b,i,test,q,m),q,places,ptr,i0,i1,m,x,y,spare,
    entered(path,c,u,ns,b,i,test,q,m,none),ok)

def interleaved(+mark: Run.Marks,+path: Walk.Route,+c: N.Context,+u: W.Slot,+ns: H.Nodes,+b: X.Body,+i: Nat,+test: Bool,+base: Nat,+sites: Nat,+q: Nat,
                +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
                none: miss(path,ns,i,b,test),ok: Run.Valid(mark,location(c,ns,i),base,sites,spare)) ->
  Run.Recorded(mark,location(c,ns,i),base,sites,call(path,c,u,ns,b,i,test,q,m),places,ptr,i0,i1,m,x,y,spare):
  Run.linked(mark,location(c,ns,i),base,sites,call(path,c,u,ns,b,i,test,q,m),q,places,ptr,i0,i1,m,x,y,spare,
    entered(path,c,u,ns,b,i,test,q,m,none),ok)
