import Base
import ./DiagnosticRun.bend as Run
import ./DiagnosticRevisit.bend as U
import ./CodeJoin.bend as J
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./DiagnosticFailure.bend as A
import ./DiagnosticMessage.bend as D
import ./DiagnosticSites.bend as N
import ./DiagnosticAvailable.bend as H
import ./DiagnosticPositive.bend as Y
import ./DiagnosticFirstNote.bend as F
import ./DiagnosticNote.bend as E
import ./DiagnosticLocation.bend as L
import ./DiagnosticSpelling.bend as Spelling
import ./DiagnosticBridge.bend as B
import ./Record.bend as R
import ./Visit.bend as V
import ./Write.bend as O
import ./BodySource.bend as Q
import ./Target.bend as T

# cg_body_fail owns one extra parameter, f. The branch writing
# f.failed exits the outer block without calling cg_fail.
def split() ->
  {W.Block{W.Block{T.body_choice(),J.emit(J.prefix(T.body_send()),
    W.Call{T.cg(),3n,T.failure(False{}),W.End{}})},W.End{}} == T.body_failure() : W.Code}:
  {==}

def fields(par: Bool,failed: Bool,rest: W.Slot) -> W.Slot:
  W.Entry{97n,21n,W.Flag{par},W.Entry{98n,22n,W.Flag{failed},rest}}

def arguments(p: W.Slot,addr: Nat,state: W.Slot,i: Nat,msg: W.Slot) -> W.Locals:
  W.SetAt{3n,msg,W.SetAt{2n,W.Long{i},W.SetAt{1n,W.Mutable{addr,0n,state},W.SetAt{0n,p,W.BaseLocals{}}}}}

def before(+ls: W.Locals,m: Nat) -> W.Flow:
  +st = W.prepare(ls,W.initial(W.get(ls,0n)))
  A.run(W.Block{T.body_choice(),T.body_send()},W.Run{ls,W.EmptyStack{},st},m)

def view(q: Nat,+text: List<&2,Nat>) -> W.Slot:
  W.Packed{q,S.count(text),text}

# The complete writable record is preserved except the one updated byte.
# Local 4 is still the address at offset 98 in the input record.
def exited(+ls: W.Locals,+addr: Nat,old: W.Slot,rest: W.Slot) -> W.Flow:
  locals : W.Locals = W.SetAt{5n,W.Flag{True{}},W.SetAt{4n,W.Mutable{addr,98n,old},ls}}
  W.Run{locals,W.EmptyStack{},W.Editing{W.Saved{},fields(True{},True{},rest)}}

def parallel(+p: W.Slot,+addr: Nat,+failed: Bool,+rest: W.Slot,+i: Nat,+q: Nat,+text: List<&2,Nat>,+m: Nat) ->
  {W.leave(before(arguments(p,addr,fields(True{},failed,rest),i,view(q,text)),m)) ==
   exited(arguments(p,addr,fields(True{},failed,rest),i,view(q,text)),addr,fields(True{},failed,rest),rest) : W.Flow}:
  {==}

# The projected source has a stop on the reporting branch. Only the
# parallel return can be read from this projection.
def returned(+p: W.Slot,+addr: Nat,+failed: Bool,+i: Nat,+q: Nat,+text: List<&2,Nat>,+m: Nat) ->
  {W.observe(W.leave(before(arguments(p,addr,fields(True{},failed,W.Unknown{}),i,W.Packed{q,S.count(text),text}),m))) ==
   G.eval(Q.tree(),Q.inputs(True{},failed,i,text),S.Exact{}) : S.Value}:
  +msg : W.Slot = W.Packed{q,S.count(text),text}
  +state = fields(True{},failed,W.Unknown{})
  +ls = arguments(p,addr,state,i,msg)
  %Equal.sym(W.Flow,W.leave(before(ls,m)),exited(ls,addr,state,W.Unknown{}),parallel(p,addr,failed,W.Unknown{},i,q,text,m)) :
    {W.observe(_) == G.eval(Q.tree(),Q.inputs(True{},failed,i,text),S.Exact{}) : S.Value}
  {==}

def passed(+ptr: Nat,+other: W.Slot,+addr: Nat,+failed: Bool,+rest: W.Slot,+i: Nat,+q: Nat,+text: List<&2,Nat>,+m: Nat) ->
  {before(arguments(W.Record{ptr,0n,other},addr,fields(False{},failed,rest),i,view(q,text)),m) ==
   W.Run{arguments(W.Record{ptr,0n,other},addr,fields(False{},failed,rest),i,view(q,text)),W.Push{view(q,text),W.Push{W.Long{i},W.Push{W.Record{ptr,0n,other},W.EmptyStack{}}}},
     W.Editing{W.Saved{},fields(False{},failed,rest)}} : W.Flow}:
  {==}

def owner(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,contents}: contents
    case _: W.Unknown{}

# Pop only the three operands. This is a separate call with no
# reference to f. Its writable state stays in the caller.
def receive(f: W.Flow,+m: Nat) -> W.Locals:
  match f:
    case W.Run{_,stack,W.Editing{W.Saved{},_}}: A.through(False{},A.pop(stack),m)
    case _: W.BaseLocals{}

def serial(+c: N.Context,ns: H.Nodes,addr: Nat,failed: Bool,rest: W.Slot,i: Nat,q: Nat,+m: Nat) -> W.Locals:
  ls = arguments(A.program(c,ns),addr,fields(False{},failed,rest),i,A.message(c,q))
  receive(before(ls,m),m)

def linked(+c: N.Context,+ns: H.Nodes,+addr: Nat,+failed: Bool,+rest: W.Slot,+i: Nat,+q: Nat,+m: Nat) ->
  {serial(c,ns,addr,failed,rest,i,q,m) == A.start(False{},c,ns,i,q,m) : W.Locals}:
  %passed(V.owner(N.site(c)),owner(A.program(c,ns)),addr,failed,rest,i,q,V.message(N.site(c)),m) :
    {receive(_,m) == A.start(False{},c,ns,i,q,m) : W.Locals}
  {==}

def entered(+c: N.Context,+ns: H.Nodes,+addr: Nat,+failed: Bool,+rest: W.Slot,+i: Nat,+q: Nat,+m: Nat) ->
  {serial(c,ns,addr,failed,rest,i,q,m) == D.start(N.given(A.location(c,ns,i)),N.depth(c),q) : W.Locals}:
  %Equal.sym(W.Locals,serial(c,ns,addr,failed,rest,i,q,m),A.start(False{},c,ns,i,q,m),
    linked(c,ns,addr,failed,rest,i,q,m)) :
    {_ == D.start(N.given(A.location(c,ns,i)),N.depth(c),q) : W.Locals}
  A.entered(False{},c,ns,i,q,m)

# Carry the result through every recording path of cg_fail.
def recorded(+c: N.Context,+ns: H.Nodes,+addr: Nat,+failed: Bool,+rest: W.Slot,+i: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             +skip: {Cmp.is_le(Z.compare(N.depth(c),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
             +ok: A.position(N.site(A.location(c,ns,i))),
             +room: {Nat.is_le(S.count(V.message(N.site(c))),spare) == True{} : Bool}) ->
  {R.runs(B.run(serial(c,ns,addr,failed,rest,i,q,m),m,V.message_at(N.site(c))),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(A.location(c,ns,i)),x),spare,m) == B.output(N.site(A.location(c,ns,i))) : O.Left}:
  +s = N.site(A.location(c,ns,i))
  %Equal.sym(W.Locals,serial(c,ns,addr,failed,rest,i,q,m),A.start(False{},c,ns,i,q,m),
    linked(c,ns,addr,failed,rest,i,q,m)) :
    {R.runs(B.run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  A.recorded(False{},c,ns,i,q,x,y,spare,m,skip,small,ok,room)

def quiet(+c: N.Context,+ns: H.Nodes,+addr: Nat,+failed: Bool,+rest: W.Slot,+i: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          +positive: {Cmp.is_le(Z.compare(N.depth(c),0n)) == False{} : Bool},
          skipped: N.Quiet(A.location(c,ns,i),N.depth(c)),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
          +ok: A.position(N.site(A.location(c,ns,i))),
          +room: {Nat.is_le(S.count(V.message(N.site(c))),spare) == True{} : Bool}) ->
  {R.runs(Y.walk(A.location(c,ns,i),serial(c,ns,addr,failed,rest,i,q,m),m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(A.location(c,ns,i)),x),spare,m) == B.output(N.site(A.location(c,ns,i))) : O.Left}:
  +loc = A.location(c,ns,i)
  +s = N.site(loc)
  %Equal.sym(W.Locals,serial(c,ns,addr,failed,rest,i,q,m),A.start(False{},c,ns,i,q,m),
    linked(c,ns,addr,failed,rest,i,q,m)) :
    {R.runs(Y.walk(loc,_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  A.quiet(False{},c,ns,i,q,x,y,spare,m,positive,skipped,small,ok,room)

def formatted(+c: N.Context,+ns: H.Nodes,+addr: Nat,+failed: Bool,+rest: W.Slot,+i: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,candidate: F.Candidate(A.location(c,ns,i)),
              allowed: Spelling.Allowed(L.holding(A.location(c,ns,i)),N.id(c,0n),F.prefix(A.location(c,ns,i))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
              +ok: A.position(N.site(A.location(c,ns,i))),
              +room: {Nat.is_le(S.count(F.full(A.location(c,ns,i),Y.suffix(A.location(c,ns,i)))),spare) == True{} : Bool}) ->
  {R.runs(Y.note(A.location(c,ns,i),serial(c,ns,addr,failed,rest,i,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(A.location(c,ns,i)),x),spare,m) == B.output(F.result(A.location(c,ns,i),Y.suffix(A.location(c,ns,i)))) : O.Left}:
  +loc = A.location(c,ns,i)
  +s = N.site(loc)
  +ys = Y.suffix(loc)
  %Equal.sym(W.Locals,serial(c,ns,addr,failed,rest,i,q,m),A.start(False{},c,ns,i,q,m),
    linked(c,ns,addr,failed,rest,i,q,m)) :
    {R.runs(Y.note(loc,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(F.result(loc,ys)) : O.Left}
  A.formatted(False{},c,ns,i,q,places,ptr,i0,i1,m,x,y,spare,candidate,allowed,small,ok,room)

def repeated(+c: N.Context,+ns: H.Nodes,+addr: Nat,+failed: Bool,+rest: W.Slot,+i: Nat,+j: Nat,+q: Nat,
             +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
             ok: U.Entry(A.location(c,ns,i),j,spare)) ->
  U.Goal(A.location(c,ns,i),j,serial(c,ns,addr,failed,rest,i,q,m),places,ptr,i0,i1,m,x,y,spare):
  U.linked(A.location(c,ns,i),j,serial(c,ns,addr,failed,rest,i,q,m),q,places,ptr,i0,i1,m,x,y,spare,
    entered(c,ns,addr,failed,rest,i,q,m),ok)

def interleaved(+mark: Run.Marks,+c: N.Context,+ns: H.Nodes,+addr: Nat,+failed: Bool,+rest: W.Slot,
                +i: Nat,+base: Nat,+sites: Nat,+q: Nat,
                +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
                ok: Run.Valid(mark,A.location(c,ns,i),base,sites,spare)) ->
  Run.Recorded(mark,A.location(c,ns,i),base,sites,serial(c,ns,addr,failed,rest,i,q,m),places,ptr,i0,i1,m,x,y,spare):
  Run.linked(mark,A.location(c,ns,i),base,sites,serial(c,ns,addr,failed,rest,i,q,m),q,places,ptr,i0,i1,m,x,y,spare,
    entered(c,ns,addr,failed,rest,i,q,m),ok)
