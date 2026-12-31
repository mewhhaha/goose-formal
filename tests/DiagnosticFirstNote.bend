import Base
import ./Bounds.bend as A
import ./DiagnosticChoice.bend as C
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Visit.bend as V
import ./Record.bend as R
import ./Position.bend as P
import ./Write.bend as O
import ./Target.bend as T
import ./DiagnosticMessage.bend as D
import ./DiagnosticSites.bend as N
import ./DiagnosticNote.bend as E
import ./DiagnosticAvailable.bend as H
import ./DiagnosticValue.bend as K
import ./DiagnosticLocation.bend as L
import ./LocationCases.bend as X

# Site zero emits the only note. Higher active sites all take one
# of the continues. They do not consume the eight-note budget.
def Prior(c: N.Context,n: Nat) -> Type:
  N.Skips(c,1n,n)

# The offset n counts frames before the emitting one in visit order.
def prior(n: Nat,f: W.Flow,+m: Nat) -> W.Flow:
  match n:
    case 0n: f
    case 1n+i: prior(i,N.turn(f,m),m)

# Walk a prefix of n skipped frames. At any positive base the next
# frame is base - 1. This also covers a note above still older sites.
def Goal(+base: Nat,+n: Nat,+c: N.Context,+m: Nat) -> Type:
  @+ls: W.Locals -> @ok: N.Skips(c,base,n) ->
  N.Next(c,base,prior(n,N.active(c,Nat.add(base,n),ls),m))

def next_site(+base: Nat,+i: Nat,+c: N.Context,+m: Nat,ih: Goal(base,i,c,m),+ls: W.Locals,
              step: N.Next(c,Nat.add(base,i),N.turn(N.active(c,1n+Nat.add(base,i),ls),m)),
              rest: N.Skips(c,base,i)) ->
  N.Next(c,base,prior(1n+i,N.active(c,Nat.add(base,1n+i),ls),m)):
  (+next,back) = step
  +index = Nat.add(base,i)
  %Equal.sym(Nat,Nat.add(base,1n+i),1n+index,A.right_succ(base,i)) :
    N.Next(c,base,prior(1n+i,N.active(c,_,ls),m))
  %Equal.sym(W.Flow,N.turn(N.active(c,1n+index,ls),m),N.active(c,index,next),back) :
    N.Next(c,base,prior(i,_,m))
  ih(next,rest)

def one(+base: Nat,+i: Nat,+c: N.Context,+m: Nat,ih: Goal(base,i,c,m),+ls: W.Locals,ok: N.Skips(c,base,1n+i)) ->
  N.Next(c,base,prior(1n+i,N.active(c,Nat.add(base,1n+i),ls),m)):
  (positive,below,inside,skip,rest) = ok
  next_site(base,i,c,m,ih,ls,N.counted_down(c,Nat.add(base,i),ls,m,positive,below,inside,skip),rest)

def skipped(+base: Nat,+n: Nat,+c: N.Context,+m: Nat) -> Goal(base,n,c,m):
  match n:
    case 0n: +ls => ok =>
      (ls,%Equal.sym(Nat,Nat.add(base,0n),base,A.right_zero(base)) :
        {N.active(c,_,ls) == N.active(c,base,ls) : W.Flow} {==})
    case 1n+ +i: +ls => ok => one(base,i,c,m,skipped(base,i,c,m),ls,ok)

def nonzero(+c: N.Context,+n: Nat,ok: Prior(c,n)) ->
  {Cmp.is_le(Z.compare(1n+n,0n)) == False{} : Bool} & Prior(c,n):
  match n:
    case 0n: ({==},Unit{})
    case 1n+ +i:
      (+positive,below,inside,skip,rest) = ok
      (positive,positive,below,inside,skip,rest)

def count(d: Nat) -> Nat:
  match d:
    case 0n: 0n
    case 1n+n: n

def start(+c: N.Context,+d: Nat,+q: Nat,+m: Nat) -> W.Flow:
  prior(count(d),N.active(c,d,N.initial(c,q)),m)

def positive(+c: N.Context,+n: Nat,eq: {N.depth(c) == 1n+n : Nat},
             pos: {Cmp.is_le(Z.compare(1n+n,0n)) == False{} : Bool}) ->
  {Cmp.is_le(Z.compare(N.depth(c),0n)) == False{} : Bool}:
  %Equal.sym(Nat,N.depth(c),1n+n,eq) : {Cmp.is_le(Z.compare(_,0n)) == False{} : Bool}
  pos

def arrived(+c: N.Context,+n: Nat,+q: Nat,+m: Nat,+eq: {N.depth(c) == 1n+n : Nat},
            ok: {Cmp.is_le(Z.compare(1n+n,0n)) == False{} : Bool} & Prior(c,n)) ->
  N.Next(c,1n,prior(count(N.depth(c)),N.opening(c,q,m),m)):
  (pos,rest) = ok
  %Equal.sym(W.Flow,N.opening(c,q,m),N.active(c,N.depth(c),N.initial(c,q)),N.opened(c,q,m,positive(c,n,eq,pos))) :
    N.Next(c,1n,prior(count(N.depth(c)),_,m))
  %Equal.sym(Nat,N.depth(c),1n+n,eq) : N.Next(c,1n,start(c,_,q,m))
  skipped(1n,n,c,m)(N.initial(c,q),rest)

# The final call token is usable and differs in source or start
# from the main diagnostic. Only the named or fallback cases are allowed.
def Emits(+c: N.Context,+i: Nat) -> Type:
  {Nat.is_ge(i,S.rows(N.frames(c))) == False{} : Bool} &
  {Nat.is_lt(i,S.rows(N.frames(c))) == True{} : Bool} &
  {N.low(c,i) == False{} : Bool} & {N.high(c,i) == False{} : Bool} &
  {N.previous(c,i) == False{} : Bool} &
  {Nat.is_lt(N.id(c,i),S.rows(N.tokens(c))) == True{} : Bool} &
  {Bool.or(N.different_source(c,i),N.different_start(c,i)) == True{} : Bool} &
  K.Covered(c,N.decl(c,i))

def Last(c: N.Context) -> Type:
  Emits(c,0n)

def Candidate(+c: N.Context) -> Type:
  &n: Nat -> {N.depth(c) == 1n+n : Nat} & Prior(c,n) & Last(c)

# In particular the original one-frame contract still suffices.
def single(+c: N.Context,eq: {N.depth(c) == 1n : Nat},last: Last(c)) -> Candidate(c):
  (0n,eq,Unit{},last)

def chosen(+a: Bool,+b: Bool,+emit: W.Flow,+skip: W.Flow,ok: {Bool.or(a,b) == True{} : Bool}) ->
  {Bool.pick(W.Flow,a,emit,Bool.pick(W.Flow,b,emit,skip)) == emit : W.Flow}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: P.impossible({skip == emit : W.Flow},ok)

def tested(f: W.Flow,+m: Nat) -> W.Flow:
  N.place(N.select(D.ran(T.countdown(),f,m),m),m)

def leaves(+c: N.Context,+i: Nat,+ls: W.Locals) -> W.Flow:
  W.Jump{0n,N.at_token(c,i,ls),N.token_saved(c,i)}

def selected(+c: N.Context,+i: Nat,+ls: W.Locals,+m: Nat,
             positive: {Cmp.is_le(Z.compare(1n+i,0n)) == False{} : Bool},
             below: {Nat.is_ge(i,S.rows(N.frames(c))) == False{} : Bool},
             inside: {Nat.is_lt(i,S.rows(N.frames(c))) == True{} : Bool},
             low: {N.low(c,i) == False{} : Bool},high: {N.high(c,i) == False{} : Bool},
             prev: {N.previous(c,i) == False{} : Bool},
             valid: {Nat.is_lt(N.id(c,i),S.rows(N.tokens(c))) == True{} : Bool},
             different: {Bool.or(N.different_source(c,i),N.different_start(c,i)) == True{} : Bool}) ->
  {tested(N.active(c,1n+i,ls),m) == leaves(c,i,ls) : W.Flow}:
  +entry = N.active(c,1n+i,ls)
  +end = leaves(c,i,ls)
  +left : W.Flow = W.Jump{1n,N.live(c,1n+i,ls),N.stored(c)}
  +test = Cmp.is_le(Z.compare(1n+i,0n))
  %Equal.sym(W.Flow,D.ran(T.countdown(),entry,m),Bool.pick(W.Flow,test,left,entry),N.counted(c,1n+i,ls,m)) :
    {N.place(N.select(_,m),m) == end : W.Flow}
  %Equal.sym(Bool,test,False{},positive) :
    {N.place(N.select(Bool.pick(W.Flow,_,left,entry),m),m) == end : W.Flow}
  %Equal.sym(W.Flow,N.select(entry,m),N.filtered(c,i,ls),N.selected(c,i,ls,m,below,inside)) :
    {N.place(_,m) == end : W.Flow}
  %Equal.sym(Bool,N.low(c,i),False{},low) :
    {N.place(N.choice(_,N.high(c,i),N.previous(c,i),c,i,ls),m) == end : W.Flow}
  %Equal.sym(Bool,N.high(c,i),False{},high) :
    {N.place(N.choice(False{},_,N.previous(c,i),c,i,ls),m) == end : W.Flow}
  %Equal.sym(Bool,N.previous(c,i),False{},prev) :
    {N.place(N.choice(False{},False{},_,c,i,ls),m) == end : W.Flow}
  +visit : W.Flow = W.Jump{0n,N.visited(c,i,ls),N.copied(c,i)}
  %Equal.sym(W.Flow,N.place(visit,m),N.checked(c,i,ls),N.compared(c,i,ls,m,valid)) :
    {_ == end : W.Flow}
  chosen(N.different_source(c,i),N.different_start(c,i),end,W.Jump{1n,N.at_token(c,i,ls),N.token_saved(c,i)},different)

# Bring the three operands of the header and declaration code forward
# while adding the checked data segments under the other live locals.
def begin(f: W.Flow,places: E.Images) -> W.Flow:
  match f:
    case W.Jump{0n,+ls,st}:
      W.Run{W.SetAt{16n,W.get(ls,16n),W.SetAt{15n,W.get(ls,15n),W.SetAt{9n,W.get(ls,9n),E.table(places,ls)}}},W.EmptyStack{},st}
    case _: W.Trap{}

def emit(+c: N.Context,f: W.Flow,+places: E.Images,+m: Nat) -> W.Flow:
  H.align(E.describe(begin(tested(prior(count(N.depth(c)),f,m),m),places),m),places)

def through(+c: N.Context,+q: Nat,places: E.Images,+m: Nat) -> W.Flow:
  emit(c,N.opening(c,q,m),places,m)

def prefix(c: N.Context) -> List<&2,Nat>:
  K.message(c)

def after(+c: N.Context,ls: W.Locals,+places: E.Images) -> W.Locals:
  E.table(places,E.final(places,N.id(c,0n),N.at_token(c,0n,ls)))

def fields(+c: N.Context) -> W.Slot:
  N.kept(N.decl(c,0n),N.id(c,0n),N.cells(c,0n))

def ready(+c: N.Context,+ls: W.Locals,+places: E.Images) -> W.Flow:
  L.prepared(c,N.id(c,0n),0n,after(c,ls,places),prefix(c),K.revision(K.label(c)),fields(c))

def Ready(+c: N.Context,+places: E.Images,+f: W.Flow) -> Type:
  &ls: W.Locals -> {f == ready(c,ls,places) : W.Flow}

def describe_last(+c: N.Context,+q: Nat,+places: E.Images,+m: Nat,hit: Last(c),
                  reached: N.Next(c,1n,prior(count(N.depth(c)),N.opening(c,q,m),m))) ->
  Ready(c,places,through(c,q,places,m)):
  (below,inside,low,high,prev,valid,different,covered) = hit
  (+ls,last) = reached
  +next = ready(c,ls,places)
  (ls,
    %Equal.sym(W.Flow,prior(count(N.depth(c)),N.opening(c,q,m),m),N.active(c,1n,ls),last) :
      {H.align(E.describe(begin(tested(_,m),places),m),places) == next : W.Flow}
    %Equal.sym(W.Flow,tested(N.active(c,1n,ls),m),leaves(c,0n,ls),selected(c,0n,ls,m,{==},below,inside,low,high,prev,valid,different)) :
      {H.align(E.describe(begin(_,places),m),places) == next : W.Flow}
    +t = N.id(c,0n)
    +node = N.decl(c,0n)
    +row = N.cells(c,0n)
    +xs = V.message(N.site(c))
    +locals = N.at_token(c,0n,ls)
    K.described(c,places,t,locals,node,row,xs,m,covered))

def described(+c: N.Context,+q: Nat,+places: E.Images,+m: Nat,candidate: Candidate(c)) ->
  Ready(c,places,through(c,q,places,m)):
  (+n,eq,skips,hit) = candidate
  describe_last(c,q,places,m,hit,arrived(c,n,q,m,eq,nonzero(c,n,skips)))

# The callee appends ys after the chosen label and its connector.
def full(c: N.Context,ys: List<&2,Nat>) -> List<&2,Nat>:
  S.concat(prefix(c),ys)

def with_text(+c: N.Context,xs: List<&2,Nat>) -> V.Site:
  +s = D.site(N.given(c),N.depth(c))
  V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    V.others(s),V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),xs,1n}

def result(+c: N.Context,ys: List<&2,Nat>) -> V.Site:
  with_text(c,full(c,ys))

def again_at(+c: N.Context,+ls: W.Locals,places: E.Images,ys: List<&2,Nat>,v: Nat) -> W.Flow:
  W.Jump{0n,W.SetAt{6n,W.Long{1n},L.live(c,N.id(c,0n),0n,after(c,ls,places))},L.store(full(c,ys),v,W.Unknown{})}

def again(+c: N.Context,ls: W.Locals,places: E.Images,ys: List<&2,Nat>) -> W.Flow:
  again_at(c,ls,places,ys,1n+K.revision(K.label(c)))

def resume(f: W.Flow,m: Nat) -> W.Flow:
  match f:
    case W.Jump{0n,ls,st}: D.ran(T.countdown(),W.Run{ls,W.EmptyStack{},st},m)
    case _: W.Trap{}

def exit(f: W.Flow,m: Nat) -> W.Flow:
  match f:
    case W.Jump{1n,ls,st}: D.ran(T.args(),W.Run{ls,W.EmptyStack{},st},m)
    case _: W.Trap{}

def send_at(c: N.Context,f: W.Flow,+m: Nat,v: Nat) -> W.Locals:
  D.handoff_at(v,N.returns(exit(resume(f,m),m)),V.message_at(N.site(c)))

def send(+c: N.Context,f: W.Flow,m: Nat) -> W.Locals:
  send_at(c,f,m,1n+K.revision(K.label(c)))

def finish_at(+c: N.Context,+ls: W.Locals,+places: E.Images,+ys: List<&2,Nat>,+m: Nat,+name: K.Label) ->
  {send_at(c,again_at(c,ls,places,ys,1n+K.revision(name)),m,1n+K.revision(name)) == R.inputs(result(c,ys)) : W.Locals}:
  match name:
    case K.Absent{}: {==}
    case K.Value{}: {==}
    case K.Declared{k,tok,how}:
      match how:
        case C.Quoted{}: {==}
        case C.Negative{}: {==}
        case C.Beyond{}: {==}
        case C.Different{}: {==}

# Re-enter with i = 0, leave the loop through its real countdown test
# and pass the current revision, including the location, to recording.
def finished(+c: N.Context,+ls: W.Locals,+places: E.Images,+ys: List<&2,Nat>,+m: Nat) ->
  {send(c,again(c,ls,places,ys),m) == R.inputs(result(c,ys)) : W.Locals}:
  finish_at(c,ls,places,ys,m,K.label(c))

def located(+c: N.Context,+q: Nat,places: E.Images,ptr: Nat,i0: Nat,i1: Nat,+m: Nat) -> W.Flow:
  L.finish(D.ran(T.location_args(),through(c,q,places,m),m),V.text(N.site(c)),ptr,i0,i1,m)

def Success(+c: N.Context,+ys: List<&2,Nat>) -> Type:
  {X.answer(L.holding(c),N.id(c,0n),prefix(c)) == S.Good{S.Buffer{prefix(c),ys}} : S.Value}

def handed(+c: N.Context,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+ys: List<&2,Nat>,
           reached: Ready(c,places,through(c,q,places,m)),ok: Success(c,ys)) ->
  {send(c,located(c,q,places,ptr,i0,i1,m),m) == R.inputs(result(c,ys)) : W.Locals}:
  (+ls,ready_now) = reached
  %Equal.sym(W.Flow,through(c,q,places,m),ready(c,ls,places),ready_now) :
    {send(c,L.finish(D.ran(T.location_args(),_,m),V.text(N.site(c)),ptr,i0,i1,m),m) == R.inputs(result(c,ys)) : W.Locals}
  +f = L.finish(D.ran(T.location_args(),ready(c,ls,places),m),V.text(N.site(c)),ptr,i0,i1,m)
  %Equal.sym(W.Flow,f,again(c,ls,places,ys),L.continued(c,N.id(c,0n),0n,after(c,ls,places),prefix(c),K.revision(K.label(c)),fields(c),ptr,i0,i1,m,ys,ok)) :
    {send(c,_,m) == R.inputs(result(c,ys)) : W.Locals}
  finished(c,ls,places,ys,m)

def entered(+c: N.Context,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+ys: List<&2,Nat>,
            candidate: Candidate(c),ok: Success(c,ys)) ->
  {send(c,located(c,q,places,ptr,i0,i1,m),m) == R.inputs(result(c,ys)) : W.Locals}:
  handed(c,q,places,ptr,i0,i1,m,ys,described(c,q,places,m,candidate),ok)

def recorded(+c: N.Context,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+ys: List<&2,Nat>,
             +x: Nat,+y: Nat,+spare: Nat,candidate: Candidate(c),location: Success(c,ys),
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
             +ok: {P.valid(V.text(N.site(c)),V.sources(N.site(c)),V.source(N.site(c)),V.start(N.site(c))) == True{} : Bool},
             +room: {Nat.is_le(S.count(full(c,ys)),spare) == True{} : Bool}) ->
  {R.runs(send(c,located(c,q,places,ptr,i0,i1,m),m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
     Nat.add(Nat.sub(V.start(N.site(c)),S.cell(S.row_at(V.sources(N.site(c)),V.source(N.site(c))),2n)),x),spare,m) ==
   R.source(S.rows(V.rows(N.site(c))),V.text(N.site(c)),V.messages(N.site(c)),V.sources(N.site(c)),V.source(N.site(c)),
     V.start(N.site(c)),V.end(N.site(c)),full(c,ys),1n,V.rows(N.site(c)),0n) : O.Left}:
  +s = N.site(c)
  %Equal.sym(W.Locals,send(c,located(c,q,places,ptr,i0,i1,m),m),R.inputs(result(c,ys)),entered(c,q,places,ptr,i0,i1,m,ys,candidate,location)) :
    {R.runs(_,1n+Nat.add(S.rows(V.rows(s)),y),Nat.add(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),x),spare,m) ==
     R.source(S.rows(V.rows(s)),V.text(s),V.messages(s),V.sources(s),V.source(s),V.start(s),V.end(s),full(c,ys),1n,V.rows(s),0n) : O.Left}
  R.recorded(result(c,ys),x,y,spare,m,small,ok,room)
