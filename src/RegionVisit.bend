import Base
import ./Bits.bend as B
import ./LayoutSchedule.bend as L
import ./LinkedGuard.bend as J
import ./BINDINGS.bend as N
import ./RegionCache.bend as C
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D

# Only tuple loops hold i64 cursors. Structs and enums compare the
# original i32 field, then sign-extend it when indexing the node table.
type Group is Data:
  Structs{}
  Tuples{}
  Enums{}

def tag(g: Group) -> Nat:
  match g:
    case Structs{}: 0n
    case Tuples{}: 1n
    case Enums{}: 2n

def index(g: Group,j: Nat) -> Nat:
  match g:
    case Tuples{}: j
    case _: B.extend(31n,32n,j)

def follow(g: Group,j: Nat) -> Nat:
  match g:
    case Tuples{}: B.extend(31n,32n,j)
    case _: j

def receiver(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{D.record(xs,ys)}

def call(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: S.Value) -> S.Value:
  N.region_query(s,0n,receiver(xs,ys),i,S.Fault{})

def answer(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> C.Reply:
  R.run(s,S.Exact{},1n,xs,ys,D.At{i},0n)

def Call(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat ->
  {call(s,xs,ys,S.word(i)) == C.value(xs,answer(s,xs,ys,i)) : S.Value}

def walk(s: S.Schedule,g: Group,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,j: Nat,a: Nat) -> S.Value:
  N.region_query(s,tag(g),receiver(xs,ys),S.word(j),S.word(a))

def reply(s: S.Schedule,+g: Group,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,j: Nat,a: Nat) -> C.Reply:
  R.run(s,S.Exact{},tag(g),xs,ys,D.At{index(g,j)},a)

def Walk(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+g: Group -> @+ys: List<&2,List<&2,Nat>> -> @+j: Nat -> @+a: Nat ->
  {walk(s,g,xs,ys,j,a) == C.value(xs,reply(s,g,xs,ys,j,a)) : S.Value}

def Goal(query: Bool,s: S.Schedule,xs: List<&2,List<&2,Nat>>) -> Type:
  match query:
    case True{}: Call(s,xs)
    case False{}: Walk(s,xs)

def invalid(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            ok: {L.valid(s,True{}) == True{} : Bool}) ->
  {call(s,xs,ys,S.Fault{}) == S.Fault{} : S.Value}:
  match s:
    case S.NoChild{}: {==}
    case S.Query{fields}: {==}
    case S.Exhausted{}: L.absurd({call(S.Exhausted{},xs,ys,S.Fault{}) == S.Fault{} : S.Value},L.impossible(ok))
    case S.Visit{a,b}: L.absurd({call(S.Visit{a,b},xs,ys,S.Fault{}) == S.Fault{} : S.Value},L.impossible(ok))

def gate(+g: Group,r: S.Value,+j: Nat,a: Nat) ->
  {N.region_test(tag(g),r,S.word(j),S.word(a)) == S.bit(D.nonnegative(index(g,j))) : S.Value}:
  match g:
    case Structs{}:
      %J.zero(j) : {S.bit(Cmp.is_ge(Z.compare32(j,0n))) == S.bit(Cmp.is_ge(_)) : S.Value}
      {==}
    case Tuples{}: {==}
    case Enums{}:
      %J.zero(j) : {S.bit(Cmp.is_ge(Z.compare32(j,0n))) == S.bit(Cmp.is_ge(_)) : S.Value}
      {==}

def reduced(g: Group,+a: Nat,+v: S.Value) -> S.Value:
  match g:
    case Enums{}: S.choose(S.binary(S.SignedGt{},S.Exact{},v,S.word(a)),v,S.word(a))
    case _: S.calculate(S.Plus{},False{},S.Exact{},S.word(a),v)

def combine(g: Group,a: Nat,v: S.Value) -> S.Value:
  S.bind(v,+pair => S.bind(S.second(pair),+owner =>
    S.bind(S.first(pair),+w => S.apply(~S.pair,reduced(g,a,w),owner))))

def sum(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+valid: Bool,+w: Nat) ->
  {S.apply(~S.pair,S.checked(valid,w),receiver(xs,ys)) ==
   C.value(xs,R.add(S.checked(valid,w),ys)) : S.Value}:
  match valid:
    case True{}: {==}
    case False{}: {==}

def maximum(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+larger: Bool,+a: Nat,+w: Nat) ->
  {S.apply(~S.pair,S.choose(S.bit(larger),S.word(w),S.word(a)),receiver(xs,ys)) ==
   C.value(xs,C.Width{Bool.pick(Nat,larger,w,a),ys}) : S.Value}:
  match larger:
    case True{}: {==}
    case False{}: {==}

def adjusted(+g: Group,+xs: List<&2,List<&2,Nat>>,+a: Nat,+r: C.Reply) ->
  {combine(g,a,C.value(xs,r)) == C.value(xs,R.combine(S.Exact{},tag(g),a,r)) : S.Value}:
  match g r:
    case _ C.Failed{}: {==}
    case Structs{} C.Width{+w,ys}: sum(xs,ys,S.safe(S.Plus{},63n,a,w),S.sum(64n,a,w))
    case Tuples{} C.Width{+w,ys}: sum(xs,ys,S.safe(S.Plus{},63n,a,w),S.sum(64n,a,w))
    case Enums{} C.Width{+w,ys}: maximum(xs,ys,Cmp.is_gt(Z.compare(w,a)),a,w)

def step(g: Group,row: List<&2,Nat>,ok: Bool,new: S.Value,old: S.Value) -> S.Value:
  match g:
    case Structs{}:
      flags = S.within(ok,S.word(S.cell(row,1n)))
      S.choose(S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},flags,S.power(19n)),S.word(0n)),new,old)
    case _: new

def pick(+xs: List<&2,List<&2,Nat>>,+test: Bool,+yes: C.Reply,+no: C.Reply) ->
  {S.choose(S.bit(test),C.value(xs,yes),C.value(xs,no)) ==
   C.value(xs,Bool.pick(C.Reply,test,yes,no)) : S.Value}:
  match test:
    case True{}: {==}
    case False{}: {==}

def selected(+g: Group,+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+yes: C.Reply,+no: C.Reply) ->
  {step(g,row,True{},C.value(xs,yes),C.value(xs,no)) ==
   C.value(xs,Bool.pick(C.Reply,R.active(tag(g),row),yes,no)) : S.Value}:
  match g:
    case Structs{}: pick(xs,D.active(row),yes,no)
    case Tuples{}: {==}
    case Enums{}: {==}

# Reload the successor from the returned record. Only the type table
# changes, so projection of its node table still gives xs.
def next(g: Group,r: S.Value,i: Nat) -> S.Value:
  match g:
    case Tuples{}: S.widen32(S.apply(~S.column,S.member(r,4n),S.apply(~S.pair,S.word(i),S.word(6n))))
    case _: S.apply(~S.column,S.member(r,4n),S.apply(~S.pair,S.word(i),S.word(6n)))

def push(t: S.Schedule,+g: Group,i: Nat,v: S.Value) -> S.Value:
  result = S.bind(v,+step => S.bind(S.second(step),+owner => S.apply(~S.pair,step,next(g,owner,i))))
  S.bind(result,+state => S.bind(S.second(state),+j => S.bind(S.first(S.first(state)),+a =>
    S.bind(S.second(S.first(state)),+owner => N.region_query(t,tag(g),owner,j,a)))))

def onward(t: S.Schedule,g: Group,xs: List<&2,List<&2,Nat>>,row: List<&2,Nat>,r: C.Reply) -> C.Reply:
  R.onward(r,row,+ys => +j => +a => R.run(t,S.Exact{},tag(g),xs,ys,j,a))

def successor(+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {next(g,receiver(xs,ys),i) == S.word(follow(g,S.cell(S.row_at(xs,i),6n))) : S.Value}:
  match g:
    case Structs{}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) : {S.within(_,S.word(S.cell(S.row_at(xs,i),6n))) == S.word(S.cell(S.row_at(xs,i),6n)) : S.Value}
      {==}
    case Tuples{}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) : {S.widen32(S.within(_,S.word(S.cell(S.row_at(xs,i),6n)))) == S.widen32(S.word(S.cell(S.row_at(xs,i),6n))) : S.Value}
      {==}
    case Enums{}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) : {S.within(_,S.word(S.cell(S.row_at(xs,i),6n))) == S.word(S.cell(S.row_at(xs,i),6n)) : S.Value}
      {==}

def resume(+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,
           +a: Nat,ih: Walk(t,xs)) ->
  {walk(t,g,xs,ys,follow(g,S.cell(row,6n)),a) ==
   C.value(xs,onward(t,g,xs,row,C.Width{a,ys})) : S.Value}:
  match g:
    case Structs{}: ih(Structs{},ys,S.cell(row,6n),a)
    case Tuples{}: ih(Tuples{},ys,D.wide(row,6n),a)
    case Enums{}: ih(Enums{},ys,S.cell(row,6n),a)

def back(+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+r: S.Value,v: S.Value) -> S.Value:
  S.bind(S.apply(~S.pair,r,v),+state => S.bind(S.second(state),+j => S.bind(S.first(S.first(state)),+a =>
    S.bind(S.second(S.first(state)),+owner => N.region_query(t,tag(g),owner,j,a)))))

def forward(+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: C.Reply,
            inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},ih: Walk(t,xs)) ->
  {push(t,g,i,C.value(xs,r)) == C.value(xs,onward(t,g,xs,S.row_at(xs,i),r)) : S.Value}:
  match r:
    case C.Failed{}: {==}
    case C.Width{+a,+ys}:
      +row = S.row_at(xs,i)
      +j = follow(g,S.cell(row,6n))
      %Equal.sym(S.Value,next(g,receiver(xs,ys),i),S.word(j),successor(g,xs,ys,i,inside)) :
        {back(t,g,xs,C.value(xs,C.Width{a,ys}),_) == C.value(xs,onward(t,g,xs,row,C.Width{a,ys})) : S.Value}
      resume(t,g,xs,ys,row,a,ih)

def use_child(+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +i: Nat,+a: Nat,+ok: Bool,v: S.Value) -> S.Value:
  push(t,g,i,step(g,S.row_at(xs,i),ok,combine(g,a,v),C.value(xs,C.Width{a,ys})))

def turn(+s: S.Schedule,+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+a: Nat,+ok: Bool) -> S.Value:
  k = S.widen32(S.within(ok,S.word(S.cell(S.row_at(xs,i),10n))))
  use_child(t,g,xs,ys,i,a,ok,call(s,xs,ys,k))

def change(+s: S.Schedule,+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+a: Nat) -> C.Reply:
  +row = S.row_at(xs,i)
  +r = answer(s,xs,ys,D.wide(row,10n))
  onward(t,g,xs,row,Bool.pick(C.Reply,R.active(tag(g),row),R.combine(S.Exact{},tag(g),a,r),C.Width{a,ys}))

def taken(+s: S.Schedule,+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+a: Nat,inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},
          ih: Call(s,xs),more: Walk(t,xs)) ->
  {turn(s,t,g,xs,ys,i,a,True{}) == C.value(xs,change(s,t,g,xs,ys,i,a)) : S.Value}:
  +row = S.row_at(xs,i)
  +k = D.wide(row,10n)
  +r = answer(s,xs,ys,k)
  +v = C.value(xs,r)
  +want = C.value(xs,change(s,t,g,xs,ys,i,a))
  +new = R.combine(S.Exact{},tag(g),a,r)
  +old : C.Reply = C.Width{a,ys}
  +out = Bool.pick(C.Reply,R.active(tag(g),row),new,old)
  %Equal.sym(S.Value,call(s,xs,ys,S.word(k)),v,ih(ys,k)) :
    {use_child(t,g,xs,ys,i,a,True{},_) == want : S.Value}
  %Equal.sym(S.Value,combine(g,a,v),C.value(xs,new),adjusted(g,xs,a,r)) :
    {push(t,g,i,step(g,row,True{},_,C.value(xs,old))) == want : S.Value}
  %Equal.sym(S.Value,step(g,row,True{},C.value(xs,new),C.value(xs,old)),C.value(xs,out),selected(g,xs,row,new,old)) :
    {push(t,g,i,_) == want : S.Value}
  forward(t,g,xs,i,out,inside,more)

def failed(+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+a: Nat) ->
  {use_child(t,g,xs,ys,i,a,False{},S.Fault{}) == S.Fault{} : S.Value}:
  match g:
    case Structs{}: {==}
    case Tuples{}: {==}
    case Enums{}: {==}

def checked(+s: S.Schedule,+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+a: Nat,+ok: Bool,inside: {Nat.is_lt(i,S.rows(xs)) == ok : Bool},
            valid: {L.valid(s,True{}) == True{} : Bool},ih: Call(s,xs),more: Walk(t,xs)) ->
  {turn(s,t,g,xs,ys,i,a,ok) == C.value(xs,Bool.pick(C.Reply,ok,change(s,t,g,xs,ys,i,a),C.Failed{})) : S.Value}:
  match ok:
    case True{}: taken(s,t,g,xs,ys,i,a,inside,ih,more)
    case False{}:
      %Equal.sym(S.Value,call(s,xs,ys,S.Fault{}),S.Fault{},invalid(s,xs,ys,valid)) :
        {use_child(t,g,xs,ys,i,a,False{},_) == S.Fault{} : S.Value}
      failed(t,g,xs,ys,i,a)

def aligned(+s: S.Schedule,+t: S.Schedule,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +j: Nat,+a: Nat) ->
  {walk(S.Visit{s,t},g,xs,ys,j,a) ==
   S.choose(N.region_test(tag(g),receiver(xs,ys),S.word(j),S.word(a)),
     turn(s,t,g,xs,ys,index(g,j),a,Nat.is_lt(index(g,j),S.rows(xs))),C.value(xs,C.Width{a,ys})) : S.Value}:
  match g:
    case Structs{}: {==}
    case Tuples{}: {==}
    case Enums{}: {==}

def simulate(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,
             valid: {L.valid(s,True{}) == True{} : Bool},ih: Call(s,xs),more: Walk(t,xs)) ->
  Walk(S.Visit{s,t},xs):
  +g => +ys => +j => +a =>
    +i = index(g,j)
    +ok = Nat.is_lt(i,S.rows(xs))
    +test = N.region_test(tag(g),receiver(xs,ys),S.word(j),S.word(a))
    +old : C.Reply = C.Width{a,ys}
    +new = Bool.pick(C.Reply,ok,change(s,t,g,xs,ys,i,a),C.Failed{})
    +v = turn(s,t,g,xs,ys,i,a,ok)
    +want = C.value(xs,reply(S.Visit{s,t},g,xs,ys,j,a))
    %Equal.sym(S.Value,walk(S.Visit{s,t},g,xs,ys,j,a),S.choose(test,v,C.value(xs,old)),aligned(s,t,g,xs,ys,j,a)) :
      {_ == want : S.Value}
    %Equal.sym(S.Value,test,S.bit(D.nonnegative(i)),gate(g,receiver(xs,ys),j,a)) :
      {S.choose(_,v,C.value(xs,old)) == want : S.Value}
    %Equal.sym(S.Value,v,C.value(xs,new),checked(s,t,g,xs,ys,i,a,ok,{==},valid,ih,more)) :
      {S.choose(S.bit(D.nonnegative(i)),_,C.value(xs,old)) == want : S.Value}
    pick(xs,D.nonnegative(i),new,old)
