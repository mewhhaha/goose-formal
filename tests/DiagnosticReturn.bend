import Base
import ./Compare.bend as Compare
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as Path
import ./Target.bend as T
import ./CallerTarget.bend as CT
import ./DiagnosticCall.bend as C
import ./DiagnosticBridge.bend as B
import ./DiagnosticMessage.bend as D
import ./DiagnosticPositive.bend as Y
import ./DiagnosticSites.bend as N
import ./DiagnosticFailure.bend as F
import ./DiagnosticParser.bend as P
import ./DiagnosticParserLink.bend as A
import ./DiagnosticExpect.bend as X
import ./DiagnosticExpectLink.bend as L
import ./Visit.bend as V
import ./Record.bend as R
import ./Write.bend as O

# Keep the suspended diagnose frame, including the copied row. Its
# epilogue may run only after the nested invocation returns void.
def restored(f: W.Flow) -> Bool:
  match f:
    case W.Run{_,W.EmptyStack{},W.Plain{W.Saved{}}}: True{}
    case _: False{}

def close(f: W.Flow,+m: Nat) -> Bool:
  match f:
    case W.Run{ls,_,W.Copying{W.Saved{},32n,row}}:
      back = W.resume(W.Run{W.BaseLocals{},W.EmptyStack{},C.live(row)},ls)
      restored(C.ran(CT.close(),back,m))
    case _: False{}

def branches(+low: Bool,+high: Bool,+p: C.Owner,+h: Nat,+d: Nat,+xs: List<&2,List<&2,Nat>>,
             +i: Nat,+q: Nat,+text: List<&2,Nat>,+m: Nat,
             fits: {low == True{} : Bool} -> {high == True{} : Bool} -> {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {close(C.follow(C.tests(low,high,C.program(p,h,d,xs),i,C.message(q,text),C.header(h,d,xs)),m),m) == True{} : Bool}:
  match low high:
    case False{} _:
      match p:
        case C.At{_,_,_,_,_,_,_}: {==}
    case True{} False{}:
      match p:
        case C.At{_,_,_,_,_,_,_}: {==}
    case True{} True{}:
      +ls = C.visited(C.program(p,h,d,xs),i,C.message(q,text),C.header(h,d,xs))
      +out = C.sent(p,h,d,xs,i,q,text)
      %Equal.sym(W.Flow,C.ran(CT.copy(),W.Run{ls,W.EmptyStack{},C.live(W.Unknown{})},m),
        Bool.pick(W.Flow,Nat.is_lt(i,S.rows(xs)),out,W.Trap{}),C.copied(p,h,d,xs,i,q,text,m)) :
        {close(_,m) == True{} : Bool}
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},fits({==},{==})) :
        {close(Bool.pick(W.Flow,_,out,W.Trap{}),m) == True{} : Bool}
      {==}

def closed(+p: C.Owner,+h: Nat,+d: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+q: Nat,+text: List<&2,Nat>,+m: Nat) ->
  {close(C.reached(C.program(p,h,d,xs),i,C.message(q,text),m),m) == True{} : Bool}:
  +n = S.rows(xs)
  +owner = C.program(p,h,d,xs)
  +view = C.message(q,text)
  +ls = C.inputs(owner,i,view)
  %Equal.sym(W.Flow,C.ran(CT.frame(),W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}},m),
    W.Run{C.framed(ls),W.EmptyStack{},C.live(W.Unknown{})},C.allocated(ls,m)) :
    {close(C.follow(C.ran(CT.guard(),_,m),m),m) == True{} : Bool}
  %Equal.sym(W.Flow,C.ran(CT.guard(),W.Run{C.framed(ls),W.EmptyStack{},C.live(W.Unknown{})},m),
    C.tests(Cmp.is_ge(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,n)),owner,i,view,C.header(h,d,xs)),C.tested(p,h,d,xs,i,q,text,m)) :
    {close(C.follow(_,m),m) == True{} : Bool}
  branches(Cmp.is_ge(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,n)),p,h,d,xs,i,q,text,m,
    low => high => C.natural(Z.high(63n,i),Z.high(63n,n),i,n,low,high))

# The text interpreter's ordinary report exit has a 24-byte frame.
# Here the channel lives beside a 72-byte frame. Consume both saved
# channel values before forwarding the frame write to the core step.
def step(i: W.Instr,s: W.Stack,ls: W.Locals,st: W.State,m: Nat,budget: Nat) -> W.Flow:
  match i s st:
    case W.Get{n} W.EmptyStack{} state:
      +ls = ls
      W.push(W.get(ls,n),ls,W.EmptyStack{},state)
    case W.WriteChannels{} W.Push{W.Listed{W.ListChannels{}},W.EmptyStack{}}
         W.Stores{W.Revising{W.Listed{W.TextOpen{_}},Nil{},_,W.Frame{0n}},base}:
      W.Run{ls,W.EmptyStack{},W.Stores{W.Plain{W.Listed{W.ListClosed{}}},base}}
    case W.WriteChannels{} W.Push{W.Listed{W.ListChannels{}},W.EmptyStack{}}
         W.Stores{W.Plain{W.Listed{W.ListClosed{}}},base}:
      W.Run{ls,W.EmptyStack{},base}
    case W.WriteFrame{} stack W.Copying{W.Saved{},72n,W.Unknown{}}:
      W.step_with(W.WriteFrame{},stack,ls,D.base(),m,budget)
    case _ _ _: W.Trap{}

def exit(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  Path.path(W.dispatch(~step,~W.text_loop,~W.text_call,code,f,m,10n,10n,72n))

def release(f: W.Flow,+m: Nat) -> Bool:
  match f:
    case W.Run{ls,_,st}:
      back = W.resume(W.Run{W.BaseLocals{},W.EmptyStack{},st},ls)
      restored(exit(T.restore(),W.leave(exit(T.drop_channel(),back,m)),m))
    case _: False{}

def released(+s: V.Site,+d: Nat,+q: Nat,+m: Nat) ->
  {release(D.sent(s,d,q),m) == True{} : Bool}:
  {==}

# Both normal recorder exits checked the empty result stack and
# restoration of the 128-byte frame (Record.quit or Write.ended).
# A failed range check has no continuation. Keep the entire write
# result beside the caller state, including both header increments.
type ReportExit is Data:
  Stop{}
  Resumed{caller: W.Flow,changes: O.Left}

def normal(o: O.Left) -> Bool:
  match o:
    case O.Broken{}: False{}
    case _: True{}

def parent(o: P.Outcome,m: Nat) -> P.Outcome:
  match o:
    case P.Calling{_,st}:
      back = W.resume(W.Run{W.BaseLocals{},W.EmptyStack{},st},W.BaseLocals{})
      P.returned(W.leave(P.run(T.parser_return(),W.leave(back),m)))
    case _: P.Invalid{}

def outer(o: P.Outcome,+m: Nat) -> W.Flow:
  match o:
    case P.Calling{args,_}:
      frame = C.ran(CT.frame(),F.begin(F.pop(args)),m)
      C.follow(C.ran(CT.guard(),frame,m),m)
    case _: W.Trap{}

def inner(o: P.Outcome,+m: Nat) -> W.Flow:
  D.follow(D.guard(A.enter(o,m),m),m)

def unwind(f: W.Flow,+o: P.Outcome,+m: Nat,+writes: O.Left) -> ReportExit:
  Bool.pick(ReportExit,normal(writes),
    Bool.pick(ReportExit,release(inner(o,m),m),
      Bool.pick(ReportExit,close(outer(o,m),m),Resumed{X.resume(f,parent(o,m),m),writes},Stop{}),Stop{}),Stop{})

def execute(+t: X.Test,+n: N.Context,+c: P.Cursor,+q: Nat,x: Nat,y: Nat,spare: Nat,+m: Nat) -> ReportExit:
  +d = A.data(n,q)
  +s = N.site(L.location(t,n,c))
  +o = X.outcome(c,t,d,m)
  writes = R.runs(D.handoff(inner(o,m),V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m)
  unwind(X.prefix(c,t,d,m),o,m,writes)

def expected(+t: X.Test,+n: N.Context,+c: P.Cursor,+q: Nat,+writes: O.Left) -> ReportExit:
  Bool.pick(ReportExit,normal(writes),Resumed{X.result(c,t,A.data(n,q),P.written(X.cursor(c,t))),writes},Stop{})

def returned(+t: X.Test,+n: N.Context,+c: P.Cursor,+q: Nat,+m: Nat,+writes: O.Left,
             +skip: {Cmp.is_le(Z.compare(N.depth(n),0n)) == True{} : Bool}) ->
  {unwind(X.handoff(c,t,A.data(n,q)),P.Calling{P.stack(X.cursor(c,t),A.data(n,q)),P.written(X.cursor(c,t))},m,writes) ==
   expected(t,n,c,q,writes) : ReportExit}:
  +a = Y.caller(n)
  +i = P.position(X.cursor(c,t))
  +s = N.given(L.location(t,n,c))
  +d = A.data(n,q)
  +o : P.Outcome = P.Calling{P.stack(X.cursor(c,t),d),P.written(X.cursor(c,t))}
  +goal = expected(t,n,c,q,writes)
  +done : ReportExit = Resumed{X.resume(X.handoff(c,t,d),parent(o,m),m),writes}
  +back = Bool.pick(ReportExit,close(outer(o,m),m),done,Stop{})
  %Equal.sym(W.Locals,B.sent(a,i,q,m),D.start(s,N.depth(n),q),Y.entered(n,i,q,m)) :
    {Bool.pick(ReportExit,normal(writes),Bool.pick(ReportExit,release(D.follow(D.guard(_,m),m),m),back,Stop{}),Stop{}) == goal : ReportExit}
  %Equal.sym(W.Flow,D.reached(s,N.depth(n),q,m),D.sent(s,N.depth(n),q),D.passed(s,N.depth(n),q,m,skip)) :
    {Bool.pick(ReportExit,normal(writes),Bool.pick(ReportExit,release(_,m),back,Stop{}),Stop{}) == goal : ReportExit}
  %Equal.sym(Bool,release(D.sent(s,N.depth(n),q),m),True{},released(s,N.depth(n),q,m)) :
    {Bool.pick(ReportExit,normal(writes),Bool.pick(ReportExit,_,back,Stop{}),Stop{}) == goal : ReportExit}
  %Equal.sym(Bool,close(outer(o,m),m),True{},
    closed(B.owner(B.site(a),B.depth(a)),B.header(a),B.data(a),B.rows(a),i,q,V.message(N.site(n)),m)) :
    {Bool.pick(ReportExit,normal(writes),Bool.pick(ReportExit,_,done,Stop{}),Stop{}) == goal : ReportExit}
  {==}

# No premise about the callee returning. Malformed old ranges can
# produce Broken, even with ample room. Keep that outcome distinct.
def complete(+t: X.Test,+n: N.Context,+c: P.Cursor,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             +send: X.differs(t),go: A.forwards(X.cursor(c,t)),
             +skip: {Cmp.is_le(Z.compare(N.depth(n),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(n))))) == True{} : Bool},
             +ok: F.position(N.site(L.location(t,n,c))),
             +room: {Nat.is_le(S.count(V.message(N.site(n))),spare) == True{} : Bool}) ->
  {execute(t,n,c,q,x,y,spare,m) == expected(t,n,c,q,B.output(N.site(L.location(t,n,c)))) : ReportExit}:
  (+allowed,+yes) = go
  +s = N.site(L.location(t,n,c))
  +d = A.data(n,q)
  +r = X.cursor(c,t)
  +o = X.outcome(c,t,d,m)
  +out = B.output(s)
  +goal = expected(t,n,c,q,out)
  %Equal.sym(O.Left,R.runs(B.run(L.call(t,n,c,q,m),m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),
    B.line(s,x),spare,m),out,L.recorded(t,n,c,q,x,y,spare,m,send,(allowed,yes),skip,small,ok,room)) :
    {unwind(X.prefix(c,t,d,m),o,m,_) == goal : ReportExit}
  %Equal.sym(W.Flow,X.prefix(c,t,d,m),X.handoff(c,t,d),X.passed(c,t,d,m,send)) :
    {unwind(_,o,m,out) == goal : ReportExit}
  %Equal.sym(P.Outcome,o,P.called(r,d,m),X.supplied(c,t,d,m,send)) :
    {unwind(X.handoff(c,t,d),_,m,out) == goal : ReportExit}
  %Equal.sym(P.Outcome,P.called(r,d,m),P.Calling{P.stack(r,d),P.written(r)},P.passed(r,d,m,allowed,yes)) :
    {unwind(X.handoff(c,t,d),_,m,out) == goal : ReportExit}
  returned(t,n,c,q,m,out,skip)

# A sufficient precondition on input bytes alone. Check even the
# ranges in rows the search might skip or never visit.
def bad(+s: V.Site,+i: Nat) -> Bool:
  +rows = V.rows(s)
  Bool.or(W.greater(V.off(rows,i),V.stop(rows,i)),W.greater(V.stop(rows,i),S.count(V.messages(s))))

def fits(+s: V.Site,+i: Nat) -> Bool:
  +rows = V.rows(s)
  Nat.is_le(Nat.add(V.off(rows,i),V.size(rows,i)),S.count(V.messages(s)))

def ranges(r: Nat,+s: V.Site,+i: Nat) -> Bool:
  match r:
    case 0n: True{}
    case 1n+j: Bool.and(Bool.not(bad(s,i)),Bool.and(fits(s,i),ranges(j,s,1n+i)))

def safe(+t: Bool,+f: Bool,+a: Bool,+b: Bool,+l: Bool,+g: Bool,+o: O.Left,+rest: Bool,
         ok: {Bool.and(Bool.not(t),Bool.and(f,rest)) == True{} : Bool},
         tail: {rest == True{} : Bool} -> {normal(o) == True{} : Bool}) ->
  {normal(R.rule_step(a,b,t,f,l,g,o)) == True{} : Bool}:
  match t f:
    case True{} f: C.impossible({normal(R.rule_step(a,b,True{},f,l,g,o)) == True{} : Bool},ok)
    case False{} False{}: C.impossible({normal(R.rule_step(a,b,False{},False{},l,g,o)) == True{} : Bool},ok)
    case False{} True{}:
      match a b l g:
        case False{} _ _ _: tail(ok)
        case True{} False{} _ _: tail(ok)
        case True{} True{} False{} _: tail(ok)
        case True{} True{} True{} False{}: tail(ok)
        case True{} True{} True{} True{}: {==}

def source(+r: Nat,+s: V.Site,+i: Nat) -> O.Left:
  R.source(r,V.text(s),V.messages(s),V.sources(s),V.source(s),V.start(s),V.end(s),V.message(s),1n,V.rows(s),i)

def total(+r: Nat,+s: V.Site,+i: Nat,ok: {ranges(r,s,i) == True{} : Bool}) ->
  {normal(source(r,s,i)) == True{} : Bool}:
  match r:
    case 0n: {==}
    case 1n+ +j:
      +rows = V.rows(s)
      safe(bad(s,i),fits(s,i),Nat.is_eq(V.cell(rows,i,0n),V.source(s)),Nat.is_eq(V.cell(rows,i,1n),V.start(s)),
        Nat.is_eq(V.size(rows,i),S.count(V.message(s))),Compare.agree(V.size(rows,i),V.messages(s),V.off(rows,i),V.message(s),0n),
        source(j,s,1n+i),ranges(j,s,1n+i),ok,next => total(j,s,1n+i,next))

def resumed(+t: X.Test,+n: N.Context,+c: P.Cursor,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             send: X.differs(t),go: A.forwards(X.cursor(c,t)),
             +skip: {Cmp.is_le(Z.compare(N.depth(n),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(n))))) == True{} : Bool},
             +ok: F.position(N.site(L.location(t,n,c))),
             +room: {Nat.is_le(S.count(V.message(N.site(n))),spare) == True{} : Bool},
             valid: {ranges(S.rows(V.rows(N.site(n))),N.site(L.location(t,n,c)),0n) == True{} : Bool}) ->
  {execute(t,n,c,q,x,y,spare,m) ==
    Resumed{X.result(c,t,A.data(n,q),P.written(X.cursor(c,t))),B.output(N.site(L.location(t,n,c)))} : ReportExit}:
  +s = N.site(L.location(t,n,c))
  +out = B.output(s)
  +done : ReportExit = Resumed{X.result(c,t,A.data(n,q),P.written(X.cursor(c,t))),out}
  %Equal.sym(ReportExit,execute(t,n,c,q,x,y,spare,m),expected(t,n,c,q,out),complete(t,n,c,q,x,y,spare,m,send,go,skip,small,ok,room)) :
    {_ == done : ReportExit}
  %Equal.sym(Bool,normal(out),True{},total(S.rows(V.rows(s)),s,0n,valid)) :
    {Bool.pick(ReportExit,_,done,Stop{}) == done : ReportExit}
  {==}

def stopped(+f: W.Flow,+o: P.Outcome,+m: Nat) ->
  {unwind(f,o,m,O.Broken{}) == Stop{} : ReportExit}:
  {==}

def wrong_frame(+s: V.Site,+d: Nat,+q: Nat,+m: Nat) ->
  {release(W.Run{D.at_call(s,d,q),D.stack(s,d),
     W.text_state(S.Good{S.Buffer{Nil{},V.message(s)}},1n,W.Copying{W.Saved{},71n,W.Unknown{}})},m) == False{} : Bool}:
  {==}
