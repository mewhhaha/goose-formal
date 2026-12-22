import Base
import ./Bits.bend as B
import ./CloneDepth.bend as H
import ./CloneModelBranch.bend as A
import ./CloneRule.bend as R
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as L
import ./LinkedGuard.bend as J
import ./Model.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D

# Struct and enum cursors remain i32 until indexing the node table.
# Tuple cursors start as i64 and widen each i32 successor on assignment.
type Group is Data:
  Structs{}
  Enums{}
  Tuples{}

def tag(g: Group) -> Nat:
  match g:
    case Structs{}: 0n
    case Enums{}: 1n
    case Tuples{}: 2n

def index(g: Group,j: Nat) -> Nat:
  match g:
    case Tuples{}: j
    case _: B.extend(31n,32n,j)

def follow(g: Group,j: Nat) -> Nat:
  match g:
    case Tuples{}: B.extend(31n,32n,j)
    case _: j

def call(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: S.Value,d: S.Value) -> S.Value:
  M.query0(s,1n,A.receiver(xs,ys),i,d,S.bit(False{}),18n,2n,1n)

def answer(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,d: Nat) -> X.Reply:
  R.run(s,S.Exact{},1n,xs,ys,D.At{i},d)

def Call(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+d: Nat ->
  {call(s,xs,ys,S.word(i),S.word(d)) == X.value(xs,answer(s,xs,ys,i,d)) : S.Value}

def walk(s: S.Schedule,g: Group,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,j: Nat,d: Nat) -> S.Value:
  M.query0(s,tag(g),A.receiver(xs,ys),S.word(j),S.word(d),S.bit(False{}),18n,2n,1n)

def reply(s: S.Schedule,+g: Group,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,j: Nat,d: Nat) -> X.Reply:
  R.run(s,S.Exact{},tag(g),xs,ys,D.At{index(g,j)},d)

def Walk(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+g: Group -> @+ys: List<&2,List<&2,Nat>> -> @+j: Nat -> @+d: Nat ->
  {walk(s,g,xs,ys,j,d) == X.value(xs,reply(s,g,xs,ys,j,d)) : S.Value}

def Goal(query: Bool,s: S.Schedule,xs: List<&2,List<&2,Nat>>) -> Type:
  match query:
    case True{}: Call(s,xs)
    case False{}: Walk(s,xs)

def invalid(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: S.Value,
            ok: {L.valid(s,True{}) == True{} : Bool}) ->
  {call(s,xs,ys,S.Fault{},d) == S.Fault{} : S.Value}:
  match s:
    case S.NoChild{}: {==}
    case S.Query{S.Visit{a,b}}: {==}
    case S.Query{S.NoChild{}}: {==}
    case S.Query{S.Exhausted{}}: {==}
    case S.Query{S.Query{t}}: {==}
    case S.Exhausted{}: {==}
    case S.Visit{a,b}:
      L.absurd({call(S.Visit{a,b},xs,ys,S.Fault{},d) == S.Fault{} : S.Value},L.impossible(ok))

def increase(d: Nat) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},S.word(d),S.word(1n))

def strict(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           ok: {L.valid(s,True{}) == True{} : Bool}) ->
  {call(s,xs,ys,S.word(i),S.Fault{}) == S.Fault{} : S.Value}:
  match s:
    case S.NoChild{}: {==}
    case S.Query{S.Visit{a,b}}: {==}
    case S.Query{S.NoChild{}}: {==}
    case S.Query{S.Exhausted{}}: {==}
    case S.Query{S.Query{t}}: {==}
    case S.Exhausted{}: {==}
    case S.Visit{a,b}:
      L.absurd({call(S.Visit{a,b},xs,ys,S.word(i),S.Fault{}) == S.Fault{} : S.Value},L.impossible(ok))

def increment(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,
              +safe: Bool,ok: {L.valid(s,True{}) == True{} : Bool},ih: Call(s,xs)) ->
  {call(s,xs,ys,S.word(i),S.checked(safe,H.next(d))) ==
   X.value(xs,Bool.pick(X.Reply,safe,answer(s,xs,ys,i,H.next(d)),X.Failed{})) : S.Value}:
  match safe:
    case True{}: ih(ys,i,H.next(d))
    case False{}: strict(s,xs,ys,i,ok)

def child(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,
          ok: {L.valid(s,True{}) == True{} : Bool},ih: Call(s,xs)) ->
  {call(s,xs,ys,S.word(i),increase(d)) == X.value(xs,A.element(s,S.Exact{},xs,ys,i,d)) : S.Value}:
  increment(s,xs,ys,i,d,H.safe(d),ok,ih)

def gate(+g: Group,r: S.Value,+j: Nat,d: Nat) ->
  {M.test0(tag(g),r,S.word(j),S.word(d),S.bit(False{})) == S.bit(D.nonnegative(index(g,j))) : S.Value}:
  match g:
    case Structs{}:
      %J.zero(j) : {S.bit(Cmp.is_ge(Z.compare32(j,0n))) == S.bit(Cmp.is_ge(_)) : S.Value}
      {==}
    case Enums{}:
      %J.zero(j) : {S.bit(Cmp.is_ge(Z.compare32(j,0n))) == S.bit(Cmp.is_ge(_)) : S.Value}
      {==}
    case Tuples{}: {==}

def step(g: Group,row: List<&2,Nat>,ok: Bool,new: S.Value,old: S.Value) -> S.Value:
  match g:
    case Structs{}:
      flags = S.within(ok,S.word(S.cell(row,1n)))
      S.choose(S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},flags,S.power(19n)),S.word(0n)),new,old)
    case _: new

def pick(+xs: List<&2,List<&2,Nat>>,+test: Bool,+yes: X.Reply,+no: X.Reply) ->
  {S.choose(S.bit(test),X.value(xs,yes),X.value(xs,no)) ==
   X.value(xs,Bool.pick(X.Reply,test,yes,no)) : S.Value}:
  match test:
    case True{}: {==}
    case False{}: {==}

def selected(+g: Group,+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+yes: X.Reply,+no: X.Reply) ->
  {step(g,row,True{},X.value(xs,yes),X.value(xs,no)) ==
   X.value(xs,Bool.pick(X.Reply,R.active(tag(g),row),yes,no)) : S.Value}:
  match g:
    case Structs{}: pick(xs,D.active(row),yes,no)
    case Enums{}: {==}
    case Tuples{}: {==}

def next(g: Group,r: S.Value,i: Nat) -> S.Value:
  match g:
    case Tuples{}: S.widen32(A.column(r,4n,S.word(i),6n))
    case _: A.column(r,4n,S.word(i),6n)

def back(t: S.Schedule,+g: Group,d: Nat,v: S.Value) -> S.Value:
  S.chain(v,+step => S.choose(S.first(S.first(step)),S.first(step),
    S.bind(S.second(step),+j => S.bind(S.second(S.first(step)),+r =>
      M.query0(t,tag(g),r,j,S.word(d),S.bit(False{}),18n,2n,1n)))))

# On a positive result the generated scan returns the pair immediately.
# Only a negative result reads the successor through the new owner.
def push(t: S.Schedule,+g: Group,+j: Nat,d: Nat,v: S.Value) -> S.Value:
  back(t,g,d,S.chain(v,+step => S.bind(S.second(step),+owner =>
    S.apply(~S.pair,step,S.choose(S.first(step),S.word(j),next(g,owner,index(g,j)))))))

def onward(t: S.Schedule,g: Group,+xs: List<&2,List<&2,Nat>>,row: List<&2,Nat>,d: Nat,r: X.Reply) -> X.Reply:
  R.onward(r,row,+ys => +j => R.run(t,S.Exact{},tag(g),xs,ys,j,d))

def successor(+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {next(g,A.receiver(xs,ys),i) == S.word(follow(g,S.cell(S.row_at(xs,i),6n))) : S.Value}:
  match g:
    case Structs{}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) :
        {S.within(_,S.word(S.cell(S.row_at(xs,i),6n))) == S.word(S.cell(S.row_at(xs,i),6n)) : S.Value}
      {==}
    case Tuples{}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) :
        {S.widen32(S.within(_,S.word(S.cell(S.row_at(xs,i),6n)))) == S.widen32(S.word(S.cell(S.row_at(xs,i),6n))) : S.Value}
      {==}
    case Enums{}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) :
        {S.within(_,S.word(S.cell(S.row_at(xs,i),6n))) == S.word(S.cell(S.row_at(xs,i),6n)) : S.Value}
      {==}

def resume(+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,
           +d: Nat,ih: Walk(t,xs)) ->
  {walk(t,g,xs,ys,follow(g,S.cell(row,6n)),d) ==
   X.value(xs,onward(t,g,xs,row,d,X.Flagged{False{},ys})) : S.Value}:
  match g:
    case Structs{}: ih(Structs{},ys,S.cell(row,6n),d)
    case Enums{}: ih(Enums{},ys,S.cell(row,6n),d)
    case Tuples{}: ih(Tuples{},ys,D.wide(row,6n),d)

def forward(+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+j: Nat,+d: Nat,+r: X.Reply,
            inside: {Nat.is_lt(index(g,j),S.rows(xs)) == True{} : Bool},ih: Walk(t,xs)) ->
  {push(t,g,j,d,X.value(xs,r)) == X.value(xs,onward(t,g,xs,S.row_at(xs,index(g,j)),d,r)) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},ys}: {==}
    case X.Flagged{False{},+ys}:
      +i = index(g,j)
      +row = S.row_at(xs,i)
      +k = follow(g,S.cell(row,6n))
      +v : X.Reply = X.Flagged{False{},ys}
      %Equal.sym(S.Value,next(g,A.receiver(xs,ys),i),S.word(k),successor(g,xs,ys,i,inside)) :
        {back(t,g,d,S.apply(~S.pair,X.value(xs,v),_)) == X.value(xs,onward(t,g,xs,row,d,v)) : S.Value}
      resume(t,g,xs,ys,row,d,ih)

def use_child(+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +j: Nat,+d: Nat,+ok: Bool,v: S.Value) -> S.Value:
  push(t,g,j,d,step(g,S.row_at(xs,index(g,j)),ok,v,X.value(xs,X.Flagged{False{},ys})))

def turn(+s: S.Schedule,+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +j: Nat,+d: Nat,+ok: Bool) -> S.Value:
  k = S.widen32(S.within(ok,S.word(S.cell(S.row_at(xs,index(g,j)),10n))))
  use_child(t,g,xs,ys,j,d,ok,call(s,xs,ys,k,increase(d)))

def change(+s: S.Schedule,+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+d: Nat) -> X.Reply:
  +row = S.row_at(xs,i)
  +r = A.element(s,S.Exact{},xs,ys,D.wide(row,10n),d)
  onward(t,g,xs,row,d,Bool.pick(X.Reply,R.active(tag(g),row),r,X.Flagged{False{},ys}))

def taken(+s: S.Schedule,+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +j: Nat,+d: Nat,inside: {Nat.is_lt(index(g,j),S.rows(xs)) == True{} : Bool},
          valid: {L.valid(s,True{}) == True{} : Bool},ih: Call(s,xs),more: Walk(t,xs)) ->
  {turn(s,t,g,xs,ys,j,d,True{}) == X.value(xs,change(s,t,g,xs,ys,index(g,j),d)) : S.Value}:
  +row = S.row_at(xs,index(g,j))
  +k = D.wide(row,10n)
  +r = A.element(s,S.Exact{},xs,ys,k,d)
  +v = X.value(xs,r)
  +want = X.value(xs,change(s,t,g,xs,ys,index(g,j),d))
  +old : X.Reply = X.Flagged{False{},ys}
  +out = Bool.pick(X.Reply,R.active(tag(g),row),r,old)
  %Equal.sym(S.Value,call(s,xs,ys,S.word(k),increase(d)),v,child(s,xs,ys,k,d,valid,ih)) :
    {use_child(t,g,xs,ys,j,d,True{},_) == want : S.Value}
  %Equal.sym(S.Value,step(g,row,True{},v,X.value(xs,old)),X.value(xs,out),selected(g,xs,row,r,old)) :
    {push(t,g,j,d,_) == want : S.Value}
  forward(t,g,xs,j,d,out,inside,more)

def failed(+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +j: Nat,+d: Nat) ->
  {use_child(t,g,xs,ys,j,d,False{},S.Fault{}) == S.Fault{} : S.Value}:
  match g:
    case Structs{}: {==}
    case Tuples{}: {==}
    case Enums{}: {==}

def checked(+s: S.Schedule,+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +j: Nat,+d: Nat,+ok: Bool,inside: {Nat.is_lt(index(g,j),S.rows(xs)) == ok : Bool},
            valid: {L.valid(s,True{}) == True{} : Bool},ih: Call(s,xs),more: Walk(t,xs)) ->
  {turn(s,t,g,xs,ys,j,d,ok) ==
   X.value(xs,Bool.pick(X.Reply,ok,change(s,t,g,xs,ys,index(g,j),d),X.Failed{})) : S.Value}:
  match ok:
    case True{}: taken(s,t,g,xs,ys,j,d,inside,valid,ih,more)
    case False{}:
      %Equal.sym(S.Value,call(s,xs,ys,S.Fault{},increase(d)),S.Fault{},invalid(s,xs,ys,increase(d),valid)) :
        {use_child(t,g,xs,ys,j,d,False{},_) == S.Fault{} : S.Value}
      failed(t,g,xs,ys,j,d)

def aligned(+s: S.Schedule,+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +j: Nat,+d: Nat) ->
  {walk(S.Visit{s,t},g,xs,ys,j,d) ==
   S.choose(M.test0(tag(g),A.receiver(xs,ys),S.word(j),S.word(d),S.bit(False{})),
     turn(s,t,g,xs,ys,j,d,Nat.is_lt(index(g,j),S.rows(xs))),X.value(xs,X.Flagged{False{},ys})) : S.Value}:
  match g:
    case Structs{}: {==}
    case Tuples{}: {==}
    case Enums{}: {==}

def simulate(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,
             valid: {L.valid(s,True{}) == True{} : Bool},ih: Call(s,xs),more: Walk(t,xs)) ->
  Walk(S.Visit{s,t},xs):
  +g => +ys => +j => +d =>
    +i = index(g,j)
    +ok = Nat.is_lt(i,S.rows(xs))
    +test = M.test0(tag(g),A.receiver(xs,ys),S.word(j),S.word(d),S.bit(False{}))
    +old : X.Reply = X.Flagged{False{},ys}
    +new = Bool.pick(X.Reply,ok,change(s,t,g,xs,ys,i,d),X.Failed{})
    +v = turn(s,t,g,xs,ys,j,d,ok)
    +want = X.value(xs,reply(S.Visit{s,t},g,xs,ys,j,d))
    %Equal.sym(S.Value,walk(S.Visit{s,t},g,xs,ys,j,d),S.choose(test,v,X.value(xs,old)),aligned(s,t,g,xs,ys,j,d)) :
      {_ == want : S.Value}
    %Equal.sym(S.Value,test,S.bit(D.nonnegative(i)),gate(g,A.receiver(xs,ys),j,d)) :
      {S.choose(_,v,X.value(xs,old)) == want : S.Value}
    %Equal.sym(S.Value,v,X.value(xs,new),checked(s,t,g,xs,ys,j,d,ok,{==},valid,ih,more)) :
      {S.choose(S.bit(D.nonnegative(i)),_,X.value(xs,old)) == want : S.Value}
    pick(xs,D.nonnegative(i),new,old)
