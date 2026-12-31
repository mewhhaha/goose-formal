import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./DiagnosticFailure.bend as A
import ./DiagnosticBody.bend as Body
import ./DiagnosticSites.bend as N
import ./DiagnosticAvailable.bend as H
import ./DiagnosticBridge.bend as B
import ./DiagnosticNamespaceLink.bend as M
import ./DiagnosticBranch.bend as X
import ./DiagnosticBranchWalk.bend as Walk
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
  M.message(c,T.branch_text())

def location(c: N.Context,ns: H.Nodes,b: X.Body) -> N.Context:
  A.location(context(c),ns,X.node(b))

# Enter cg_fail from the actual stack, leaving the temporary frame
# on the caller's side. The operand proof accounts for its 24 bytes.
def receive(f: W.Flow,+m: Nat) -> W.Locals:
  match f:
    case W.Run{_,stack,W.Copying{W.Saved{},24n,W.Unknown{}}}: A.through(False{},A.pop(stack),m)
    case _: W.BaseLocals{}

type Stack is Data:
  Empty{}
  Exhausted{passes: Nat}

def trips(stack: Stack) -> Nat:
  match stack:
    case Empty{}: 0n
    case Exhausted{n}: n

def miss(stack: Stack,+b: X.Body,i: Nat) -> Type:
  match stack:
    case Empty{}: {X.rows(b) == [] : List<&2,List<&2,Nat>>}
    case Exhausted{n}: Walk.scan(n,b,i,S.rows(X.rows(b)))

def call(stack: Stack,c: N.Context,ns: H.Nodes,b: X.Body,i: Nat,test: Bool,q: Nat,+m: Nat) -> W.Locals:
  ls = X.inputs(A.program(context(c),ns),b,i,test,q)
  receive(A.run(X.code(X.turns(trips(stack)),W.End{},W.End{}),A.begin(ls),m),m)

def linked(+stack: Stack,+c: N.Context,+ns: H.Nodes,+b: X.Body,+i: Nat,+test: Bool,+q: Nat,+m: Nat,none: miss(stack,b,i)) ->
  {call(stack,c,ns,b,i,test,q,m) == A.start(False{},context(c),ns,X.node(b),q,m) : W.Locals}:
  match stack:
    case Empty{}:
      +n = context(c)
      +ptr = V.owner(N.site(n))
      +fields = Body.owner(A.program(n,ns))
      +p : W.Slot = W.Record{ptr,0n,fields}
      +start = A.begin(X.inputs(p,b,i,test,q))
      +flow = A.run(X.code(X.turns(0n),W.End{},W.End{}),start,m)
      %Equal.sym(W.Flow,flow,X.out(p,b,i,test,q),
        X.delivered(ptr,fields,b,i,test,q,m,none)) :
        {receive(_,m) == A.start(False{},n,ns,X.node(b),q,m) : W.Locals}
      {==}
    case Exhausted{k}:
      +n = context(c)
      +ptr = V.owner(N.site(n))
      +fields = Body.owner(A.program(n,ns))
      +p : W.Slot = W.Record{ptr,0n,fields}
      +start = A.begin(X.inputs(p,b,i,test,q))
      +flow = A.run(X.code(X.turns(k),W.End{},W.End{}),start,m)
      +last = Walk.after(k,p,b,i,test,q)
      %Equal.sym(W.Flow,flow,Walk.out(p,b,q,last),
        Walk.delivered(k,ptr,fields,b,i,test,q,m,none)) :
        {receive(_,m) == A.start(False{},n,ns,X.node(b),q,m) : W.Locals}
      {==}

def entered(+stack: Stack,+c: N.Context,+ns: H.Nodes,+b: X.Body,+i: Nat,+test: Bool,+q: Nat,+m: Nat,none: miss(stack,b,i)) ->
  {call(stack,c,ns,b,i,test,q,m) == D.start(N.given(location(c,ns,b)),N.depth(c),q) : W.Locals}:
  %Equal.sym(W.Locals,call(stack,c,ns,b,i,test,q,m),A.start(False{},context(c),ns,X.node(b),q,m),
    linked(stack,c,ns,b,i,test,q,m,none)) :
    {_ == D.start(N.given(location(c,ns,b)),N.depth(c),q) : W.Locals}
  A.entered(False{},context(c),ns,X.node(b),q,m)

def recorded(+stack: Stack,+c: N.Context,+ns: H.Nodes,+b: X.Body,+i: Nat,+test: Bool,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             none: miss(stack,b,i),+skip: {Cmp.is_le(Z.compare(N.depth(c),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
             +ok: A.position(N.site(location(c,ns,b))),
             +room: {Nat.is_le(S.count(T.branch_text()),spare) == True{} : Bool}) ->
  {R.runs(B.run(call(stack,c,ns,b,i,test,q,m),m,V.message_at(N.site(c))),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(location(c,ns,b)),x),spare,m) == B.output(N.site(location(c,ns,b))) : O.Left}:
  +s = N.site(location(c,ns,b))
  %Equal.sym(W.Locals,call(stack,c,ns,b,i,test,q,m),A.start(False{},context(c),ns,X.node(b),q,m),
    linked(stack,c,ns,b,i,test,q,m,none)) :
    {R.runs(B.run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  A.recorded(False{},context(c),ns,X.node(b),q,x,y,spare,m,skip,small,ok,room)

def quiet(+stack: Stack,+c: N.Context,+ns: H.Nodes,+b: X.Body,+i: Nat,+test: Bool,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          none: miss(stack,b,i),+positive: {Cmp.is_le(Z.compare(N.depth(c),0n)) == False{} : Bool},
          skipped: N.Quiet(location(c,ns,b),N.depth(c)),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
          +ok: A.position(N.site(location(c,ns,b))),
          +room: {Nat.is_le(S.count(T.branch_text()),spare) == True{} : Bool}) ->
  {R.runs(Y.walk(location(c,ns,b),call(stack,c,ns,b,i,test,q,m),m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(location(c,ns,b)),x),spare,m) == B.output(N.site(location(c,ns,b))) : O.Left}:
  +loc = location(c,ns,b)
  +s = N.site(loc)
  %Equal.sym(W.Locals,call(stack,c,ns,b,i,test,q,m),A.start(False{},context(c),ns,X.node(b),q,m),
    linked(stack,c,ns,b,i,test,q,m,none)) :
    {R.runs(Y.walk(loc,_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  A.quiet(False{},context(c),ns,X.node(b),q,x,y,spare,m,positive,skipped,small,ok,room)

def formatted(+stack: Stack,+c: N.Context,+ns: H.Nodes,+b: X.Body,+i: Nat,+test: Bool,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,none: miss(stack,b,i),candidate: F.Candidate(location(c,ns,b)),
              allowed: Spelling.Allowed(L.holding(location(c,ns,b)),N.id(c,0n),F.prefix(location(c,ns,b))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
              +ok: A.position(N.site(location(c,ns,b))),
              +room: {Nat.is_le(S.count(F.full(location(c,ns,b),Y.suffix(location(c,ns,b)))),spare) == True{} : Bool}) ->
  {R.runs(Y.note(location(c,ns,b),call(stack,c,ns,b,i,test,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(location(c,ns,b)),x),spare,m) == B.output(F.result(location(c,ns,b),Y.suffix(location(c,ns,b)))) : O.Left}:
  +loc = location(c,ns,b)
  +s = N.site(loc)
  +ys = Y.suffix(loc)
  %Equal.sym(W.Locals,call(stack,c,ns,b,i,test,q,m),A.start(False{},context(c),ns,X.node(b),q,m),
    linked(stack,c,ns,b,i,test,q,m,none)) :
    {R.runs(Y.note(loc,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(F.result(loc,ys)) : O.Left}
  A.formatted(False{},context(c),ns,X.node(b),q,places,ptr,i0,i1,m,x,y,spare,candidate,allowed,small,ok,room)

def repeated(+stack: Stack,+c: N.Context,+ns: H.Nodes,+b: X.Body,+i: Nat,+test: Bool,+j: Nat,+q: Nat,
             +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
             none: miss(stack,b,i),ok: U.Entry(location(c,ns,b),j,spare)) ->
  U.Goal(location(c,ns,b),j,call(stack,c,ns,b,i,test,q,m),places,ptr,i0,i1,m,x,y,spare):
  U.linked(location(c,ns,b),j,call(stack,c,ns,b,i,test,q,m),q,places,ptr,i0,i1,m,x,y,spare,
    entered(stack,c,ns,b,i,test,q,m,none),ok)

def interleaved(+mark: Run.Marks,+stack: Stack,+c: N.Context,+ns: H.Nodes,+b: X.Body,+i: Nat,+test: Bool,+base: Nat,+sites: Nat,+q: Nat,
                +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
                none: miss(stack,b,i),ok: Run.Valid(mark,location(c,ns,b),base,sites,spare)) ->
  Run.Recorded(mark,location(c,ns,b),base,sites,call(stack,c,ns,b,i,test,q,m),places,ptr,i0,i1,m,x,y,spare):
  Run.linked(mark,location(c,ns,b),base,sites,call(stack,c,ns,b,i,test,q,m),q,places,ptr,i0,i1,m,x,y,spare,
    entered(stack,c,ns,b,i,test,q,m,none),ok)
