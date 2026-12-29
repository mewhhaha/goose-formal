import Base
import ./DiagnosticRun.bend as Run
import ./DiagnosticRevisit.bend as U
import ./Bits.bend as Bits
import ./CodeJoin.bend as J
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./SelectedFlow.bend as Path
import ./DiagnosticCall.bend as C
import ./DiagnosticBridge.bend as B
import ./DiagnosticMessage.bend as D
import ./DiagnosticSites.bend as N
import ./DiagnosticPositive.bend as Y
import ./DiagnosticAvailable.bend as H
import ./DiagnosticFirstNote.bend as F
import ./DiagnosticNote.bend as E
import ./DiagnosticLocation.bend as L
import ./DiagnosticSpelling.bend as Spelling
import ./Visit.bend as V
import ./Record.bend as R
import ./Position.bend as P
import ./Write.bend as O
import ./CallerTarget.bend as A
import ./Target.bend as T
import ./FailureSource.bend as Q

# The only visible difference is the site number passed to a resolver.
# The terminal call in each body has exactly the linked diagnose code.
def split(+cc: Bool) ->
  {W.Block{J.emit(J.prefix(T.fail_init()),W.Block{J.emit(J.prefix(T.fail_guard(cc)),T.fail_found(cc)),
    J.emit(J.prefix(T.fail_send()),W.Call{T.diagnose(),3n,A.code(),W.End{}})}),W.End{}} == T.failure(cc) : W.Code}:
  match cc:
    case True{}: {==}
    case False{}: {==}

# Keep the compact i64 constant -1 distinct from an arbitrary i32
# value read from the row. The instruction sign extends that value.
type Choice is Data:
  Missing{}
  Present{token: Nat}

def selected(+xs: List<&2,List<&2,Nat>>,+i: Nat) -> Choice:
  Present{Bits.extend(31n,32n,S.cell(S.row_at(xs,i),3n))}

def pick(low: Bool,high: Bool,xs: List<&2,List<&2,Nat>>,i: Nat) -> Choice:
  Bool.pick(Choice,Bool.and(low,high),selected(xs,i),Missing{})

def choice(+xs: List<&2,List<&2,Nat>>,+i: Nat) -> Choice:
  pick(Cmp.is_ge(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,S.rows(xs))),xs,i)

def slot(k: Choice) -> W.Slot:
  match k:
    case Missing{}: W.Limit{True{},0n}
    case Present{i}: W.Long{i}

def word(k: Choice) -> S.Atom:
  match k:
    case Missing{}: S.Limit{True{},0n}
    case Present{i}: S.Word{i}

def report(k: Choice,+text: List<&2,Nat>) -> S.Value:
  S.Good{S.Pair{S.Pair{word(k),S.View{0n,S.count(text),text}},S.Bit{True{}}}}

def input(+xs: List<&2,List<&2,Nat>>,+i: Nat,+text: List<&2,Nat>) ->
  {Q.inputs(xs,i,text) == G.Bind{2n,S.view(text),G.Bind{1n,S.word(i),G.Bind{0n,S.put(4n,S.table(xs),S.blank()),G.EmptyEnv{}}}} : G.Env}:
  {==}

def result(low: Bool,high: Bool,inside: Bool,xs: List<&2,List<&2,Nat>>,i: Nat,text: List<&2,Nat>) -> S.Value:
  column = S.widen32(S.within(inside,S.word(S.cell(S.row_at(xs,i),3n))))
  token = S.choose(S.choose(S.bit(low),S.bit(high),S.bit(False{})),column,S.boundary(True{},0n))
  S.bind(token,+t => S.apply(~S.pair,S.apply(~S.pair,t,S.view(text)),S.bit(True{})))

def chosen(+low: Bool,+high: Bool,+inside: Bool,+xs: List<&2,List<&2,Nat>>,+i: Nat,+text: List<&2,Nat>,
           fits: {low == True{} : Bool} -> {high == True{} : Bool} -> {inside == True{} : Bool}) ->
  {result(low,high,inside,xs,i,text) == report(pick(low,high,xs,i),text) : S.Value}:
  match low high:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      %Equal.sym(Bool,inside,True{},fits({==},{==})) :
        {result(True{},True{},_,xs,i,text) == report(selected(xs,i),text) : S.Value}
      {==}

def source(+xs: List<&2,List<&2,Nat>>,+i: Nat,+text: List<&2,Nat>) ->
  {G.eval(Q.tree(),Q.inputs(xs,i,text),S.Exact{}) == report(choice(xs,i),text) : S.Value}:
  +n = S.rows(xs)
  chosen(Cmp.is_ge(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,n)),Nat.is_lt(i,n),xs,i,text,
    low => high => C.natural(Z.high(63n,i),Z.high(63n,n),i,n,low,high))

def extended(+c: N.Context,ns: H.Nodes) -> N.Context:
  +s = N.site(c)
  fields : W.Slot = W.Cell{16n,H.table(ns),V.others(s)}
  record : V.Site = V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    fields,V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),V.message(s),1n}
  N.Chain{record,N.depth(c),N.stacks(c),N.data(c),N.frames(c),N.table(c),N.base(c),N.tokens(c)}

def program(c: N.Context,ns: H.Nodes) -> W.Slot:
  B.program(Y.caller(extended(c,ns)))

def message(c: N.Context,q: Nat) -> W.Slot:
  C.message(q,V.message(N.site(c)))

def run(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  Path.path(W.exec(code,f,m))

def begin(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}

def kept(+c: N.Context,ns: H.Nodes,i: Nat,q: Nat) -> W.Locals:
  W.SetAt{3n,W.Limit{True{},0n},C.inputs(program(c,ns),i,message(c,q))}

def seen(c: N.Context,+ns: H.Nodes,i: Nat,q: Nat) -> W.Locals:
  W.SetAt{6n,H.table(ns),kept(c,ns,i,q)}

def exit(ls: W.Locals) -> W.Flow:
  W.Jump{0n,ls,W.Plain{W.Saved{}}}

def tests(low: Bool,high: Bool,+c: N.Context,+ns: H.Nodes,+i: Nat,+q: Nat) -> W.Flow:
  +read = seen(c,ns,i,q)
  Bool.pick(W.Flow,low,Bool.pick(W.Flow,Bool.not(high),exit(read),begin(read)),exit(kept(c,ns,i,q)))

def test_from(cc: Bool,ls: W.Locals,+m: Nat) -> W.Flow:
  run(T.fail_guard(cc),run(T.fail_init(),begin(ls),m),m)

def test(cc: Bool,+c: N.Context,ns: H.Nodes,i: Nat,q: Nat,m: Nat) -> W.Flow:
  test_from(cc,C.inputs(program(c,ns),i,message(c,q)),m)

def tested(+cc: Bool,+c: N.Context,+ns: H.Nodes,+i: Nat,+q: Nat,+m: Nat) ->
  {test(cc,c,ns,i,q,m) == tests(Cmp.is_ge(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,S.rows(H.rows(ns)))),c,ns,i,q) : W.Flow}:
  match cc ns:
    case False{} H.Table{h,d,xs}: {==}
    case True{} H.Table{h,d,xs}: {==}

# The closing block leaves no live frame or pending update.
def sent(f: W.Flow) -> W.Stack:
  match f:
    case W.Run{_,stack,W.Plain{W.Saved{}}}: stack
    case _: W.EmptyStack{}

def send(cc: Bool,f: W.Flow,+m: Nat) -> W.Stack:
  match f:
    case W.Run{ls,s,st}: sent(run(T.fail_send(),run(T.fail_found(cc),W.Run{ls,s,st},m),m))
    case W.Jump{0n,ls,st}: sent(run(T.fail_send(),W.Run{ls,W.EmptyStack{},st},m))
    case _: W.EmptyStack{}

def args(+c: N.Context,ns: H.Nodes,k: Choice,q: Nat) -> W.Stack:
  W.Push{message(c,q),W.Push{slot(k),W.Push{program(c,ns),W.EmptyStack{}}}}

def read(+c: N.Context,+ns: H.Nodes,+i: Nat,+q: Nat) -> W.Flow:
  +got = slot(selected(H.rows(ns),i))
  begin(W.SetAt{3n,got,W.SetAt{5n,W.Long{i},W.SetAt{4n,H.data(ns),W.SetAt{6n,H.table(ns),seen(c,ns,i,q)}}}})

def found(+cc: Bool,+c: N.Context,+ns: H.Nodes,+i: Nat,+q: Nat,+m: Nat) ->
  {run(T.fail_found(cc),begin(seen(c,ns,i,q)),m) ==
   Bool.pick(W.Flow,Nat.is_lt(i,S.rows(H.rows(ns))),read(c,ns,i,q),W.Trap{}) : W.Flow}:
  match cc ns:
    case False{} H.Table{h,d,xs}: {==}
    case True{} H.Table{h,d,xs}: {==}

def dispatch(+low: Bool,+high: Bool,+cc: Bool,+c: N.Context,+ns: H.Nodes,+i: Nat,+q: Nat,+m: Nat,
             fits: {low == True{} : Bool} -> {high == True{} : Bool} -> {Nat.is_lt(i,S.rows(H.rows(ns))) == True{} : Bool}) ->
  {send(cc,tests(low,high,c,ns,i,q),m) == args(c,ns,pick(low,high,H.rows(ns),i),q) : W.Stack}:
  match low high:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      +want = args(c,ns,selected(H.rows(ns),i),q)
      +test = Nat.is_lt(i,S.rows(H.rows(ns)))
      +got = read(c,ns,i,q)
      %Equal.sym(W.Flow,run(T.fail_found(cc),begin(seen(c,ns,i,q)),m),
        Bool.pick(W.Flow,test,got,W.Trap{}),found(cc,c,ns,i,q,m)) :
        {sent(run(T.fail_send(),_,m)) == want : W.Stack}
      %Equal.sym(Bool,test,True{},fits({==},{==})) :
        {sent(run(T.fail_send(),Bool.pick(W.Flow,_,got,W.Trap{}),m)) == want : W.Stack}
      {==}

def handoff(+cc: Bool,c: N.Context,ns: H.Nodes,i: Nat,q: Nat,+m: Nat) -> W.Stack:
  send(cc,test(cc,c,ns,i,q,m),m)

def passed(+cc: Bool,+c: N.Context,+ns: H.Nodes,+i: Nat,+q: Nat,+m: Nat) ->
  {handoff(cc,c,ns,i,q,m) == args(c,ns,choice(H.rows(ns),i),q) : W.Stack}:
  +n = S.rows(H.rows(ns))
  +low = Cmp.is_ge(Z.compare(i,0n))
  +high = Cmp.is_lt(Z.compare(i,n))
  %Equal.sym(W.Flow,test(cc,c,ns,i,q,m),tests(low,high,c,ns,i,q),tested(cc,c,ns,i,q,m)) :
    {send(cc,_,m) == args(c,ns,choice(H.rows(ns),i),q) : W.Stack}
  dispatch(low,high,cc,c,ns,i,q,m,
    a => b => C.natural(Z.high(63n,i),Z.high(63n,n),i,n,a,b))

# Relate all three machine operands to the captured reporting result.
def operands(v: S.Value,p: W.Slot,q: Nat) -> W.Stack:
  match v:
    case S.Good{S.Pair{S.Pair{S.Limit{True{},0n},S.View{0n,n,xs}},S.Bit{True{}}}}:
      W.Push{W.Packed{q,n,xs},W.Push{W.Limit{True{},0n},W.Push{p,W.EmptyStack{}}}}
    case S.Good{S.Pair{S.Pair{S.Word{i},S.View{0n,n,xs}},S.Bit{True{}}}}:
      W.Push{W.Packed{q,n,xs},W.Push{W.Long{i},W.Push{p,W.EmptyStack{}}}}
    case _: W.EmptyStack{}

def agreed(+c: N.Context,+ns: H.Nodes,+k: Choice,+q: Nat) ->
  {args(c,ns,k,q) == operands(report(k,V.message(N.site(c))),program(c,ns),q) : W.Stack}:
  match k:
    case Missing{}: {==}
    case Present{i}: {==}

def delivered(+cc: Bool,+c: N.Context,+ns: H.Nodes,+i: Nat,+q: Nat,+m: Nat) ->
  {handoff(cc,c,ns,i,q,m) ==
   operands(G.eval(Q.tree(),Q.inputs(H.rows(ns),i,V.message(N.site(c))),S.Exact{}),program(c,ns),q) : W.Stack}:
  +text = V.message(N.site(c))
  +k = choice(H.rows(ns),i)
  %Equal.sym(S.Value,G.eval(Q.tree(),Q.inputs(H.rows(ns),i,text),S.Exact{}),report(k,text),source(H.rows(ns),i,text)) :
    {handoff(cc,c,ns,i,q,m) == operands(_,program(c,ns),q) : W.Stack}
  Equal.trans(W.Stack,handoff(cc,c,ns,i,q,m),args(c,ns,k,q),operands(report(k,text),program(c,ns),q),
    passed(cc,c,ns,i,q,m),agreed(c,ns,k,q))

# Pop the operands into diagnose's argument locals. In the missing-row
# case the actual compact -1 takes the fallback arm without a load.
def pop(f: W.Stack) -> W.Locals:
  match f:
    case W.Push{text,W.Push{token,W.Push{p,W.EmptyStack{}}}}:
      W.SetAt{2n,text,W.SetAt{1n,token,W.SetAt{0n,p,W.BaseLocals{}}}}
    case _: W.BaseLocals{}

def follow(f: W.Stack,+m: Nat) -> W.Locals:
  frame = C.ran(A.frame(),begin(pop(f)),m)
  B.receive(C.operands(C.follow(C.ran(A.guard(),frame,m),m)))

def fields(xs: List<&2,List<&2,Nat>>,k: Choice) -> List<&2,Nat>:
  match k:
    case Missing{}: A.otherwise()
    case Present{t}: A.source(xs,t)

def at(+c: N.Context,ns: H.Nodes,k: Choice) -> N.Context:
  Y.position(extended(c,ns),fields(N.tokens(c),k))

def received(+c: N.Context,+ns: H.Nodes,+k: Choice,+q: Nat,+m: Nat) ->
  {follow(args(c,ns,k,q),m) == D.start(N.given(at(c,ns,k)),N.depth(c),q) : W.Locals}:
  match k:
    case Missing{}: {==}
    case Present{t}: Y.entered(extended(c,ns),t,q,m)

def location(c: N.Context,+ns: H.Nodes,i: Nat) -> N.Context:
  at(c,ns,choice(H.rows(ns),i))

def through(+cc: Bool,ls: W.Locals,+m: Nat) -> W.Locals:
  follow(send(cc,test_from(cc,ls,m),m),m)

def start(cc: Bool,c: N.Context,ns: H.Nodes,i: Nat,q: Nat,+m: Nat) -> W.Locals:
  follow(handoff(cc,c,ns,i,q,m),m)

def entered(+cc: Bool,+c: N.Context,+ns: H.Nodes,+i: Nat,+q: Nat,+m: Nat) ->
  {start(cc,c,ns,i,q,m) == D.start(N.given(location(c,ns,i)),N.depth(c),q) : W.Locals}:
  +text = V.message(N.site(c))
  +k = choice(H.rows(ns),i)
  +expected = D.start(N.given(at(c,ns,k)),N.depth(c),q)
  +actual = G.eval(Q.tree(),Q.inputs(H.rows(ns),i,text),S.Exact{})
  %Equal.sym(W.Stack,handoff(cc,c,ns,i,q,m),operands(actual,program(c,ns),q),delivered(cc,c,ns,i,q,m)) :
    {follow(_,m) == expected : W.Locals}
  %Equal.sym(S.Value,actual,report(k,text),source(H.rows(ns),i,text)) :
    {follow(operands(_,program(c,ns),q),m) == expected : W.Locals}
  %agreed(c,ns,k,q) : {follow(_,m) == expected : W.Locals}
  received(c,ns,k,q,m)

# Run the three established paths of diagnose_at from those same
# locals. The start and source used by the recorder come from both
# tests, first on the node number, then on its signed token.
def position(+s: V.Site) -> Data:
  {P.valid(V.text(s),V.sources(s),V.source(s),V.start(s)) == True{} : Bool}

def recorded(+cc: Bool,+c: N.Context,+ns: H.Nodes,+i: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             +skip: {Cmp.is_le(Z.compare(N.depth(c),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
             +ok: position(N.site(location(c,ns,i))),
             +room: {Nat.is_le(S.count(V.message(N.site(c))),spare) == True{} : Bool}) ->
  {R.runs(B.run(start(cc,c,ns,i,q,m),m,V.message_at(N.site(c))),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(location(c,ns,i)),x),spare,m) == B.output(N.site(location(c,ns,i))) : O.Left}:
  +s = N.given(location(c,ns,i))
  %Equal.sym(W.Locals,start(cc,c,ns,i,q,m),D.start(s,N.depth(c),q),entered(cc,c,ns,i,q,m)) :
    {R.runs(B.run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  D.recorded(s,N.depth(c),q,x,y,spare,m,skip,small,ok,room)

def quiet(+cc: Bool,+c: N.Context,+ns: H.Nodes,+i: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          +positive: {Cmp.is_le(Z.compare(N.depth(c),0n)) == False{} : Bool},
          skipped: N.Quiet(location(c,ns,i),N.depth(c)),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
          +ok: position(N.site(location(c,ns,i))),
          +room: {Nat.is_le(S.count(V.message(N.site(c))),spare) == True{} : Bool}) ->
  {R.runs(Y.walk(location(c,ns,i),start(cc,c,ns,i,q,m),m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(location(c,ns,i)),x),spare,m) == B.output(N.site(location(c,ns,i))) : O.Left}:
  +loc = location(c,ns,i)
  +s = N.site(loc)
  %Equal.sym(W.Locals,start(cc,c,ns,i,q,m),D.start(N.given(loc),N.depth(loc),q),entered(cc,c,ns,i,q,m)) :
    {R.runs(Y.walk(loc,_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  N.recorded(loc,q,x,y,spare,m,positive,skipped,small,ok,room)

def formatted(+cc: Bool,+c: N.Context,+ns: H.Nodes,+i: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,candidate: F.Candidate(location(c,ns,i)),
              allowed: Spelling.Allowed(L.holding(location(c,ns,i)),N.id(c,0n),F.prefix(location(c,ns,i))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
              +ok: position(N.site(location(c,ns,i))),
              +room: {Nat.is_le(S.count(F.full(location(c,ns,i),Y.suffix(location(c,ns,i)))),spare) == True{} : Bool}) ->
  {R.runs(Y.note(location(c,ns,i),start(cc,c,ns,i,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(location(c,ns,i)),x),spare,m) == B.output(F.result(location(c,ns,i),Y.suffix(location(c,ns,i)))) : O.Left}:
  +loc = location(c,ns,i)
  +s = N.site(loc)
  +ys = Y.suffix(loc)
  %Equal.sym(W.Locals,start(cc,c,ns,i,q,m),D.start(N.given(loc),N.depth(loc),q),entered(cc,c,ns,i,q,m)) :
    {R.runs(Y.note(loc,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(F.result(loc,ys)) : O.Left}
  F.recorded(loc,q,places,ptr,i0,i1,m,ys,x,y,spare,candidate,
    Spelling.rendered(L.holding(loc),N.id(loc,0n),F.prefix(loc),m,allowed),small,ok,room)

def repeated(+cc: Bool,+c: N.Context,+ns: H.Nodes,+i: Nat,+j: Nat,+q: Nat,
             +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
             ok: U.Entry(location(c,ns,i),j,spare)) ->
  U.Goal(location(c,ns,i),j,start(cc,c,ns,i,q,m),places,ptr,i0,i1,m,x,y,spare):
  U.linked(location(c,ns,i),j,start(cc,c,ns,i,q,m),q,places,ptr,i0,i1,m,x,y,spare,
    entered(cc,c,ns,i,q,m),ok)

def interleaved(+mark: Run.Marks,+cc: Bool,+c: N.Context,+ns: H.Nodes,+i: Nat,+base: Nat,+sites: Nat,+q: Nat,
                +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
                ok: Run.Valid(mark,location(c,ns,i),base,sites,spare)) ->
  Run.Recorded(mark,location(c,ns,i),base,sites,start(cc,c,ns,i,q,m),places,ptr,i0,i1,m,x,y,spare):
  Run.linked(mark,location(c,ns,i),base,sites,start(cc,c,ns,i,q,m),q,places,ptr,i0,i1,m,x,y,spare,
    entered(cc,c,ns,i,q,m),ok)
