import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J
import ./DiagnosticCode.bend as Q
import ./DiagnosticByte.bend as R
import ./DiagnosticFold.bend as D
import ./DiagnosticCandidate.bend as P
import ./TripJoin.bend as A
import ./TripLower.bend as L
import ./Modular.bend as M

# Keep all other registers, including the first comparison operand
# which is already on the stack during lower(b[j-2]).
def run(+s:R.Site,current:Nat,ls:W.Locals,rows:W.WordSpans,m:Nat) -> W.Flow:
  F.path(W.looped_within(R.read(s),W.Run{ls,L.stack(s,current),R.state(rows)},m,3120n))

def index(+s:R.Site,current:Nat,ls:W.Locals,rows:W.WordSpans,m:Nat,pos:W.Slot) -> W.Flow:
  F.path(W.looped_within(Q.select(R.read(s),1n,16n),W.push(pos,ls,L.stack(s,current),R.state(rows)),m,3120n))

def sub(+s:R.Site,i:Nat) -> Nat:
  S.difference(64n,i,P.distance(R.stride(s)))

def saved(s:R.Site,i:Nat,ls:W.Locals) -> W.Locals:
  W.SetAt{R.sub(s),W.Long{i},ls}

def width(+s:R.Site,+j:Nat,current:Nat,ls:W.Locals,rows:W.WordSpans,m:Nat,n:W.Slot) -> W.Flow:
  +stack : W.Stack = W.Push{W.Long{j},L.stack(s,current)}
  F.path(W.looped_within(Q.select(R.read(s),5n,12n),W.push(n,saved(s,j,ls),stack,R.state(rows)),m,3120n))

def address(+s:R.Site,+j:Nat,+n:Nat,current:Nat,ls:W.Locals,rows:W.WordSpans,m:Nat,p:W.Slot) -> W.Flow:
  +input = W.push(p,saved(s,j,ls),L.stack(s,current),R.state(rows))
  Bool.pick(W.Flow,Nat.is_ge(j,n),W.Trap{},F.path(W.looped_within(Q.select(R.read(s),8n,9n),input,m,3120n)))

def ready(+s:R.Site,+j:Nat,xs:List<&2,Nat>,current:Nat,ls:W.Locals,rows:W.WordSpans) -> W.Flow:
  L.start(s,W.byte(xs,j),current,saved(s,j,ls),rows)

def outputs(+s:R.Site,+j:Nat,+xs:List<&2,Nat>,current:Nat,ls:W.Locals,rows:W.WordSpans) -> W.Flow:
  +next = ready(s,j,xs,current,ls,rows)
  +n = S.count(xs)
  Bool.pick(W.Flow,Nat.is_ge(j,n),W.Trap{},Bool.pick(W.Flow,Nat.is_lt(j,n),next,W.Trap{}))

def initial(+s:R.Site,+current:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat) ->
  {run(s,current,ls,rows,m) == index(s,current,ls,rows,m,W.get(ls,R.position(s))) : W.Flow}:
  match s:
    case R.CurrentA{}: {==}
    case R.PriorA{}: {==}
    case R.CurrentB{}: {==}
    case R.PriorB{}: {==}

def key(+s:R.Site,+i:Nat,+current:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat) ->
  {index(s,current,ls,rows,m,W.Long{i}) == width(s,sub(s,i),current,ls,rows,m,W.get(ls,R.length(s))) : W.Flow}:
  match s:
    case R.CurrentA{}: {==}
    case R.PriorA{}: {==}
    case R.CurrentB{}: {==}
    case R.PriorB{}: {==}

def check(+s:R.Site,+j:Nat,+n:Nat,+current:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat) ->
  {width(s,j,current,ls,rows,m,W.Long{n}) == address(s,j,n,current,ls,rows,m,W.get(ls,R.ptr(s))) : W.Flow}:
  match s:
    case R.CurrentA{}: {==}
    case R.PriorA{}: {==}
    case R.CurrentB{}: {==}
    case R.PriorB{}: {==}

def load(+s:R.Site,+j:Nat,+p:Nat,+xs:List<&2,Nat>,+current:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat) ->
  {address(s,j,S.count(xs),current,ls,rows,m,W.Pointer{p,xs}) == outputs(s,j,xs,current,ls,rows) : W.Flow}:
  match s:
    case R.CurrentA{}: {==}
    case R.PriorA{}: {==}
    case R.CurrentB{}: {==}
    case R.PriorB{}: {==}

def paths(+s:R.Site,+i:Nat,+p:Nat,+xs:List<&2,Nat>,+current:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
          pos:{W.get(ls,R.position(s)) == W.Long{i} : W.Slot},
          len:{W.get(ls,R.length(s)) == W.Long{S.count(xs)} : W.Slot},
          ptr:{W.get(ls,R.ptr(s)) == W.Pointer{p,xs} : W.Slot}) ->
  {run(s,current,ls,rows,m) == outputs(s,sub(s,i),xs,current,ls,rows) : W.Flow}:
  +j = sub(s,i)
  +n = S.count(xs)
  +goal = outputs(s,j,xs,current,ls,rows)
  %Equal.sym(W.Flow,run(s,current,ls,rows,m),index(s,current,ls,rows,m,W.get(ls,R.position(s))),
             initial(s,current,ls,rows,m)) : {_ == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,R.position(s)),W.Long{i},pos) :
    {index(s,current,ls,rows,m,_) == goal : W.Flow}
  %Equal.sym(W.Flow,index(s,current,ls,rows,m,W.Long{i}),width(s,j,current,ls,rows,m,W.get(ls,R.length(s))),
             key(s,i,current,ls,rows,m)) : {_ == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,R.length(s)),W.Long{n},len) :
    {width(s,j,current,ls,rows,m,_) == goal : W.Flow}
  %Equal.sym(W.Flow,width(s,j,current,ls,rows,m,W.Long{n}),address(s,j,n,current,ls,rows,m,W.get(ls,R.ptr(s))),
             check(s,j,n,current,ls,rows,m)) : {_ == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,R.ptr(s)),W.Pointer{p,xs},ptr) :
    {address(s,j,n,current,ls,rows,m,_) == goal : W.Flow}
  load(s,j,p,xs,current,ls,rows,m)

def low(+s:R.Site,+j:Nat,+xs:List<&2,Nat>,current:Nat,ls:W.Locals,rows:W.WordSpans) -> W.Flow:
  +x = W.byte(xs,j)
  L.finish(s,L.value(x),current,L.locals(s,x,saved(s,j,ls)),rows)

def loaded(+s:R.Site,+j:Nat,+xs:List<&2,Nat>,+current:Nat,+ls:W.Locals,+rows:W.WordSpans,
           +fit:{Nat.is_lt(j,S.count(xs)) == True{} : Bool}) ->
  {outputs(s,j,xs,current,ls,rows) == ready(s,j,xs,current,ls,rows) : W.Flow}:
  +n = S.count(xs)
  +end = ready(s,j,xs,current,ls,rows)
  %Equal.sym(Bool,Nat.is_ge(j,n),False{},R.below(j,n,fit)) :
    {Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,Nat.is_lt(j,n),end,W.Trap{})) == end : W.Flow}
  %Equal.sym(Bool,Nat.is_lt(j,n),True{},fit) :
    {Bool.pick(W.Flow,_,end,W.Trap{}) == end : W.Flow}
  {==}

def trap(b:Bool) -> {Bool.pick(W.Flow,b,W.Trap{},W.Trap{}) == W.Trap{} : W.Flow}:
  match b:
    case True{}: {==}
    case False{}: {==}

def bad(+s:R.Site,+j:Nat,+xs:List<&2,Nat>,+current:Nat,+ls:W.Locals,+rows:W.WordSpans,
        fail:{Nat.is_lt(j,S.count(xs)) == False{} : Bool}) ->
  {outputs(s,j,xs,current,ls,rows) == W.Trap{} : W.Flow}:
  +n = S.count(xs)
  +end = ready(s,j,xs,current,ls,rows)
  %Equal.sym(Bool,Nat.is_lt(j,n),False{},fail) :
    {Bool.pick(W.Flow,Nat.is_ge(j,n),W.Trap{},Bool.pick(W.Flow,_,end,W.Trap{})) == W.Trap{} : W.Flow}
  trap(Nat.is_ge(j,n))

def fold(s:R.Site,f:W.Flow,m:Nat) -> W.Flow:
  F.path(W.looped_within(D.inline(s),f,m,3120n))

def invalid(s:R.Site,m:Nat) -> {fold(s,W.Trap{},m) == W.Trap{} : W.Flow}:
  match s:
    case R.CurrentA{}: {==}
    case R.PriorA{}: {==}
    case R.CurrentB{}: {==}
    case R.PriorB{}: {==}

def outcome(+s:R.Site,+j:Nat,+xs:List<&2,Nat>,+current:Nat,+ls:W.Locals,+rows:W.WordSpans) -> W.Flow:
  Bool.pick(W.Flow,Nat.is_lt(j,S.count(xs)),low(s,j,xs,current,ls,rows),W.Trap{})

def decide(+s:R.Site,+j:Nat,+xs:List<&2,Nat>,+current:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,+fits:Bool,
           +ok:{Nat.is_lt(j,S.count(xs)) == fits : Bool}) ->
  {fold(s,outputs(s,j,xs,current,ls,rows),m) ==
   Bool.pick(W.Flow,fits,low(s,j,xs,current,ls,rows),W.Trap{}) : W.Flow}:
  match fits:
    case False{}:
      %Equal.sym(W.Flow,outputs(s,j,xs,current,ls,rows),W.Trap{},bad(s,j,xs,current,ls,rows,ok)) :
        {fold(s,_,m) == W.Trap{} : W.Flow}
      invalid(s,m)
    case True{}:
      %Equal.sym(W.Flow,outputs(s,j,xs,current,ls,rows),ready(s,j,xs,current,ls,rows),
                 loaded(s,j,xs,current,ls,rows,ok)) :
        {fold(s,_,m) == low(s,j,xs,current,ls,rows) : W.Flow}
      L.inline(s,W.byte(xs,j),current,saved(s,j,ls),rows,m)

def split(+s:R.Site) -> {D.code(s) == J.emit(J.prefix(R.read(s)),D.inline(s)) : W.Code}:
  match s:
    case R.CurrentA{}: {==}
    case R.PriorA{}: {==}
    case R.CurrentB{}: {==}
    case R.PriorB{}: {==}

def completed(+s:R.Site,+i:Nat,+p:Nat,+xs:List<&2,Nat>,+current:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
              pos:{W.get(ls,R.position(s)) == W.Long{i} : W.Slot},
              len:{W.get(ls,R.length(s)) == W.Long{S.count(xs)} : W.Slot},
              ptr:{W.get(ls,R.ptr(s)) == W.Pointer{p,xs} : W.Slot}) ->
  {F.path(W.looped_within(D.code(s),W.Run{ls,L.stack(s,current),R.state(rows)},m,3120n)) ==
   outcome(s,sub(s,i),xs,current,ls,rows) : W.Flow}:
  +j = sub(s,i)
  +start : W.Flow = W.Run{ls,L.stack(s,current),R.state(rows)}
  +next = outputs(s,j,xs,current,ls,rows)
  +end = outcome(s,j,xs,current,ls,rows)
  +code = J.emit(J.prefix(R.read(s)),D.inline(s))
  %Equal.sym(W.Code,D.code(s),code,split(s)) :
    {F.path(W.looped_within(_,start,m,3120n)) == end : W.Flow}
  %Equal.sym(W.Flow,F.path(W.looped_within(code,start,m,3120n)),fold(s,next,m),
             A.step(R.read(s),D.inline(s),start,m,next,paths(s,i,p,xs,current,ls,rows,m,pos,len,ptr))) :
    {_ == end : W.Flow}
  decide(s,j,xs,current,ls,rows,m,Nat.is_lt(j,S.count(xs)),{==})

def source(+xs:List<&2,Nat>,+j:Nat,+m:Nat) -> S.Value:
  M.fn89451(m,S.apply(~S.index,S.view(xs),S.word(j)))

def read(+xs:List<&2,Nat>,+j:Nat,+m:Nat,+fit:Bool,ok:{Nat.is_lt(j,S.count(xs)) == fit : Bool}) ->
  {source(xs,j,m) == Bool.pick(S.Value,fit,S.word(L.value(W.byte(xs,j))),S.Fault{}) : S.Value}:
  match fit:
    case False{}:
      %Equal.sym(Bool,Nat.is_lt(j,S.count(xs)),False{},ok) :
        {M.fn89451(m,S.within(_,S.fetch(xs,j))) == S.Fault{} : S.Value}
      {==}
    case True{}:
      %Equal.sym(S.Value,R.byte(j,xs),S.word(W.byte(xs,j)),R.get(j,xs,ok)) :
        {M.fn89451(m,_) == S.word(L.value(W.byte(xs,j))) : S.Value}
      L.complete(W.byte(xs,j),m)
