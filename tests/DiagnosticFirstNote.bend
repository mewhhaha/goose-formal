import Base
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
import ./DiagnosticLocation.bend as L
import ./LocationCases.bend as X

# Exactly one active frame. Its call token is usable and differs in
# source or start from the main diagnostic. A negative decl_node
# short-circuits the declaration lookup.
def Candidate(+c: N.Context) -> Type:
  {N.depth(c) == 1n : Nat} &
  {Nat.is_ge(0n,S.rows(N.frames(c))) == False{} : Bool} &
  {Nat.is_lt(0n,S.rows(N.frames(c))) == True{} : Bool} &
  {N.low(c,0n) == False{} : Bool} & {N.high(c,0n) == False{} : Bool} &
  {N.previous(c,0n) == False{} : Bool} &
  {Nat.is_lt(N.id(c,0n),S.rows(N.tokens(c))) == True{} : Bool} &
  {Bool.or(N.different_source(c,0n),N.different_start(c,0n)) == True{} : Bool} &
  {Cmp.is_ge(Z.compare(N.decl(c,0n),0n)) == False{} : Bool}

def chosen(+a: Bool,+b: Bool,+emit: W.Flow,+skip: W.Flow,ok: {Bool.or(a,b) == True{} : Bool}) ->
  {Bool.pick(W.Flow,a,emit,Bool.pick(W.Flow,b,emit,skip)) == emit : W.Flow}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: P.impossible({skip == emit : W.Flow},ok)

def tested(f: W.Flow,+m: Nat) -> W.Flow:
  N.place(N.select(D.ran(T.countdown(),f,m),m),m)

def leaves(+c: N.Context,+ls: W.Locals) -> W.Flow:
  W.Jump{0n,N.at_token(c,0n,ls),N.token_saved(c,0n)}

def selected(+c: N.Context,+ls: W.Locals,+m: Nat,
             below: {Nat.is_ge(0n,S.rows(N.frames(c))) == False{} : Bool},
             inside: {Nat.is_lt(0n,S.rows(N.frames(c))) == True{} : Bool},
             low: {N.low(c,0n) == False{} : Bool},high: {N.high(c,0n) == False{} : Bool},
             prev: {N.previous(c,0n) == False{} : Bool},
             valid: {Nat.is_lt(N.id(c,0n),S.rows(N.tokens(c))) == True{} : Bool},
             different: {Bool.or(N.different_source(c,0n),N.different_start(c,0n)) == True{} : Bool}) ->
  {tested(N.active(c,1n,ls),m) == leaves(c,ls) : W.Flow}:
  +entry = N.active(c,1n,ls)
  +end = leaves(c,ls)
  %Equal.sym(W.Flow,D.ran(T.countdown(),entry,m),entry,N.counted(c,1n,ls,m)) :
    {N.place(N.select(_,m),m) == end : W.Flow}
  %Equal.sym(W.Flow,N.select(entry,m),N.filtered(c,0n,ls),N.selected(c,0n,ls,m,below,inside)) :
    {N.place(_,m) == end : W.Flow}
  %Equal.sym(Bool,N.low(c,0n),False{},low) :
    {N.place(N.choice(_,N.high(c,0n),N.previous(c,0n),c,0n,ls),m) == end : W.Flow}
  %Equal.sym(Bool,N.high(c,0n),False{},high) :
    {N.place(N.choice(False{},_,N.previous(c,0n),c,0n,ls),m) == end : W.Flow}
  %Equal.sym(Bool,N.previous(c,0n),False{},prev) :
    {N.place(N.choice(False{},False{},_,c,0n,ls),m) == end : W.Flow}
  +visit : W.Flow = W.Jump{0n,N.visited(c,0n,ls),N.copied(c,0n)}
  %Equal.sym(W.Flow,N.place(visit,m),N.checked(c,0n,ls),N.compared(c,0n,ls,m,valid)) :
    {_ == end : W.Flow}
  chosen(N.different_source(c,0n),N.different_start(c,0n),end,W.Jump{1n,N.at_token(c,0n,ls),N.token_saved(c,0n)},different)

def positive(+d: Nat,one: {d == 1n : Nat}) -> {Cmp.is_le(Z.compare(d,0n)) == False{} : Bool}:
  %Equal.sym(Nat,d,1n,one) : {Cmp.is_le(Z.compare(_,0n)) == False{} : Bool}
  {==}

# Bring the three operands of the header and declaration code forward
# while adding the checked data segments under the other live locals.
def begin(f: W.Flow,places: E.Images) -> W.Flow:
  match f:
    case W.Jump{0n,+ls,st}:
      W.Run{W.SetAt{16n,W.get(ls,16n),W.SetAt{15n,W.get(ls,15n),W.SetAt{9n,W.get(ls,9n),E.table(places,ls)}}},W.EmptyStack{},st}
    case _: W.Trap{}

def align(f: W.Flow) -> W.Flow:
  match f:
    case W.Run{+ls,W.EmptyStack{},st}:
      W.Run{W.SetAt{15n,W.get(ls,15n),W.SetAt{9n,W.get(ls,9n),W.SetAt{6n,W.get(ls,6n),W.SetAt{0n,W.get(ls,0n),ls}}}},W.EmptyStack{},st}
    case _: W.Trap{}

def through(+c: N.Context,+q: Nat,places: E.Images,+m: Nat) -> W.Flow:
  align(E.describe(begin(tested(N.opening(c,q,m),m),places),m))

def prefix(c: N.Context) -> List<&2,Nat>:
  E.bytes(V.message(N.site(c)))

def after(+c: N.Context,q: Nat,places: E.Images) -> W.Locals:
  E.final(places,N.id(c,0n),N.at_token(c,0n,N.initial(c,q)))

def fields(+c: N.Context) -> W.Slot:
  N.kept(N.decl(c,0n),N.id(c,0n),N.cells(c,0n))

def ready(+c: N.Context,+q: Nat,+places: E.Images) -> W.Flow:
  L.prepared(c,N.id(c,0n),0n,after(c,q,places),prefix(c),4n,fields(c))

def described(+c: N.Context,+q: Nat,+places: E.Images,+m: Nat,candidate: Candidate(c)) ->
  {through(c,q,places,m) == ready(c,q,places) : W.Flow}:
  (+one,below,inside,low,high,prev,valid,different,absent) = candidate
  +ls = N.initial(c,q)
  +next = ready(c,q,places)
  %Equal.sym(W.Flow,N.opening(c,q,m),N.active(c,N.depth(c),ls),N.opened(c,q,m,positive(N.depth(c),one))) :
    {align(E.describe(begin(tested(_,m),places),m)) == next : W.Flow}
  %Equal.sym(Nat,N.depth(c),1n,one) :
    {align(E.describe(begin(tested(N.active(c,_,ls),m),places),m)) == next : W.Flow}
  %Equal.sym(W.Flow,tested(N.active(c,1n,ls),m),leaves(c,ls),selected(c,ls,m,below,inside,low,high,prev,valid,different)) :
    {align(E.describe(begin(_,places),m)) == next : W.Flow}
  +t = N.id(c,0n)
  +node = N.decl(c,0n)
  +row = N.cells(c,0n)
  +xs = V.message(N.site(c))
  +locals = N.at_token(c,0n,ls)
  +end = E.completed(places,t,locals,node,row,xs)
  %Equal.sym(W.Flow,E.describe(begin(leaves(c,ls),places),m),end,E.described(places,t,locals,node,row,xs,m,absent)) :
    {align(_) == next : W.Flow}
  {==}

# The callee writes ys to the message after the three appends.
def full(c: N.Context,ys: List<&2,Nat>) -> List<&2,Nat>:
  S.concat(prefix(c),ys)

def result(+c: N.Context,ys: List<&2,Nat>) -> V.Site:
  +s = D.site(N.given(c),N.depth(c))
  V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    V.others(s),V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),full(c,ys),1n}

def again(+c: N.Context,+q: Nat,places: E.Images,ys: List<&2,Nat>) -> W.Flow:
  W.Jump{0n,W.SetAt{6n,W.Long{1n},L.live(c,N.id(c,0n),0n,after(c,q,places))},L.store(full(c,ys),5n,W.Unknown{})}

def resume(f: W.Flow,m: Nat) -> W.Flow:
  match f:
    case W.Jump{0n,ls,st}: D.ran(T.countdown(),W.Run{ls,W.EmptyStack{},st},m)
    case _: W.Trap{}

def exit(f: W.Flow,m: Nat) -> W.Flow:
  match f:
    case W.Jump{1n,ls,st}: D.ran(T.args(),W.Run{ls,W.EmptyStack{},st},m)
    case _: W.Trap{}

def send(c: N.Context,f: W.Flow,+m: Nat) -> W.Locals:
  D.handoff_at(5n,N.returns(exit(resume(f,m),m)),V.message_at(N.site(c)))

# Re-enter with i = 0, leave the loop through its real countdown test
# and pass the current revision, including the location, to recording.
def finished(+c: N.Context,+q: Nat,+places: E.Images,+ys: List<&2,Nat>,+m: Nat) ->
  {send(c,again(c,q,places,ys),m) == R.inputs(result(c,ys)) : W.Locals}:
  {==}

def located(+c: N.Context,+q: Nat,places: E.Images,ptr: Nat,i0: Nat,i1: Nat,+m: Nat) -> W.Flow:
  L.finish(D.ran(T.location_args(),through(c,q,places,m),m),V.text(N.site(c)),ptr,i0,i1,m)

def Success(+c: N.Context,+ys: List<&2,Nat>) -> Type:
  {X.answer(L.holding(c),N.id(c,0n),prefix(c)) == S.Good{S.Buffer{prefix(c),ys}} : S.Value}

def entered(+c: N.Context,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+ys: List<&2,Nat>,
            candidate: Candidate(c),ok: Success(c,ys)) ->
  {send(c,located(c,q,places,ptr,i0,i1,m),m) == R.inputs(result(c,ys)) : W.Locals}:
  %Equal.sym(W.Flow,through(c,q,places,m),ready(c,q,places),described(c,q,places,m,candidate)) :
    {send(c,L.finish(D.ran(T.location_args(),_,m),V.text(N.site(c)),ptr,i0,i1,m),m) == R.inputs(result(c,ys)) : W.Locals}
  +f = L.finish(D.ran(T.location_args(),ready(c,q,places),m),V.text(N.site(c)),ptr,i0,i1,m)
  %Equal.sym(W.Flow,f,again(c,q,places,ys),L.continued(c,N.id(c,0n),0n,after(c,q,places),prefix(c),4n,fields(c),ptr,i0,i1,m,ys,ok)) :
    {send(c,_,m) == R.inputs(result(c,ys)) : W.Locals}
  finished(c,q,places,ys,m)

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
