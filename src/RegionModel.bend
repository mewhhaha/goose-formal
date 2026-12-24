import Base
import ./ImageTypeRule.bend as X
import ./ImageTypeSource.bend as I
import ./LayoutSchedule.bend as L
import ./BINDINGS.bend as N
import ./RegionBranch.bend as A
import ./RegionCache.bend as C
import ./RegionCacheSource.bend as T
import ./RegionRule.bend as R
import ./RegionVisit.bend as V
import ./Semantics.bend as S
import ./SizeClass.bend as D

def image(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {N.image_model(V.receiver(xs,ys),S.word(i)) == X.result(S.Exact{},xs,ys,i) : S.Value}:
  I.raw_model(xs,ys,i,N.image_model(V.receiver(xs,ys),S.word(i)),{==})

def column(r: S.Value,table: Nat,v: S.Value,k: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,table),S.apply(~S.pair,v,S.word(k)))

def loop(s: S.Schedule,g: V.Group,r: S.Value,first: S.Value) -> S.Value:
  S.bind(first,+j => A.pass(N.region_query(s,V.tag(g),r,j,S.word(0n))))

def classify(+s: S.Schedule,+r: S.Value,+v: S.Value) -> S.Value:
  +d = column(r,5n,v,3n)
  +head = column(r,4n,d,4n)
  +k = column(r,5n,v,0n)
  +ok = S.binary(S.SignedGe{},S.Exact{},d,S.word(0n))
  A.pass(S.choose(A.eq(k,5n),S.apply(~S.pair,S.choose(A.fixed(column(r,5n,v,9n)),S.word(0n),S.word(1n)),r),
    S.choose(S.binary(S.And{},S.Exact{},A.eq(k,8n),ok),loop(s,V.Structs{},r,head),
      S.choose(A.eq(k,13n),loop(s,V.Tuples{},r,column(r,5n,v,4n)),
        S.choose(S.binary(S.And{},S.Exact{},A.eq(k,9n),ok),loop(s,V.Enums{},r,head),
          S.apply(~S.pair,S.word(0n),r))))))

def borrow(s: S.Schedule,+r: S.Value,+i: Nat) -> S.Value:
  index = S.apply(~S.index,S.member(r,5n),S.word(i))
  S.bind(S.second(S.apply(~S.pair,index,S.word(i))),+v => classify(s,r,v))

def body(s: S.Schedule,i: Nat,v: S.Value) -> S.Value:
  S.chain(v,+pair => S.bind(S.second(pair),+r =>
    S.choose(S.first(pair),S.apply(~S.pair,S.word(1n),r),borrow(s,r,i))))

def miss(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  T.save(S.Exact{},i,body(s,i,N.image_model(V.receiver(xs,ys),S.word(i))))

def aligned(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {V.call(S.Query{s},xs,ys,S.word(i)) == T.begin(S.Exact{},xs,ys,i,miss(s,xs,ys,i)) : S.Value}:
  {==}

def rejected(+s: S.Schedule,+g: V.Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) ->
  {S.Fault{} == C.value(xs,R.run(s,S.Exact{},V.tag(g),xs,ys,D.Outside{},0n)) : S.Value}:
  match s:
    case S.NoChild{}: {==}
    case S.Query{fields}: {==}
    case S.Exhausted{}: {==}
    case S.Visit{sub,tail}: {==}

def entered(+s: S.Schedule,+g: V.Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +j: Nat,ih: V.Walk(s,xs)) ->
  {loop(s,g,V.receiver(xs,ys),S.word(j)) == C.value(xs,V.reply(s,g,xs,ys,j,0n)) : S.Value}:
  +r = V.reply(s,g,xs,ys,j,0n)
  %Equal.sym(S.Value,V.walk(s,g,xs,ys,j,0n),C.value(xs,r),ih(g,ys,j,0n)) :
    {A.pass(_) == C.value(xs,r) : S.Value}
  A.passed(xs,r)

def declared(+s: S.Schedule,+g: V.Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
             +ok: Bool,+j: Nat,ih: V.Walk(s,xs)) ->
  {loop(s,g,V.receiver(xs,ys),S.within(ok,S.word(j))) ==
   C.value(xs,R.run(s,S.Exact{},V.tag(g),xs,ys,
     Bool.pick(D.Cursor,ok,D.At{V.index(g,j)},D.Outside{}),0n)) : S.Value}:
  match ok:
    case True{}: entered(s,g,xs,ys,j,ih)
    case False{}: rejected(s,g,xs,ys)

def fields(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           structs: V.Walk(s,xs),tuples: V.Walk(s,xs),enums: V.Walk(s,xs)) ->
  {classify(s,V.receiver(xs,ys),S.word(i)) == C.value(xs,A.choose(s,S.Exact{},xs,ys,i)) : S.Value}:
  +r = V.receiver(xs,ys)
  +row = S.row_at(ys,i)
  +first = S.cell(row,4n)
  +decl = S.cell(row,3n)
  +head = column(r,4n,S.word(decl),4n)
  +a = loop(s,V.Structs{},r,head)
  +b = loop(s,V.Tuples{},r,S.word(first))
  +c = loop(s,V.Enums{},r,head)
  +ok = Nat.is_lt(decl,S.rows(xs))
  +j = S.cell(S.row_at(xs,decl),4n)
  +reply = A.choose(s,S.Exact{},xs,ys,i)
  +target = C.value(xs,reply)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {A.pass(A.choice(xs,ys,i,
      loop(s,V.Structs{},r,column(r,4n,S.within(_,S.word(decl)),4n)),
      loop(s,V.Tuples{},r,S.within(_,S.word(first))),
      loop(s,V.Enums{},r,column(r,4n,S.within(_,S.word(decl)),4n)))) == target : S.Value}
  %Equal.sym(S.Value,A.choice(xs,ys,i,a,b,c),target,A.branch(s,S.Exact{},xs,ys,i,a,b,c,inside,
    declared(s,V.Structs{},xs,ys,ok,j,structs),entered(s,V.Tuples{},xs,ys,first,tuples),
    declared(s,V.Enums{},xs,ys,ok,j,enums))) :
    {A.pass(_) == target : S.Value}
  A.passed(xs,reply)

def checked(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +ok: Bool,+inside: {Nat.is_lt(i,S.rows(ys)) == ok : Bool},
            structs: V.Walk(s,xs),tuples: V.Walk(s,xs),enums: V.Walk(s,xs)) ->
  {borrow(s,V.receiver(xs,ys),i) == C.value(xs,A.choose(s,S.Exact{},xs,ys,i)) : S.Value}:
  match ok:
    case True{}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
        {S.bind(S.second(S.apply(~S.pair,S.within(_,S.Good{S.Row{S.row_at(ys,i)}}),S.word(i))),
          +v => classify(s,V.receiver(xs,ys),v)) == C.value(xs,A.choose(s,S.Exact{},xs,ys,i)) : S.Value}
      fields(s,xs,ys,i,inside,structs,tuples,enums)
    case False{}:
      +row = S.row_at(ys,i)
      +k = S.cell(row,0n)
      +no = Bool.pick(C.Reply,R.container(k,S.cell(row,3n)),
        R.run(s,S.Exact{},R.mode(k),xs,ys,R.first(xs,row),0n),C.Width{0n,ys})
      +yes : C.Reply = C.Width{R.array(S.cell(row,9n)),ys}
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),False{},inside) :
        {S.bind(S.second(S.apply(~S.pair,S.within(_,S.Good{S.Row{row}}),S.word(i))),
          +v => classify(s,V.receiver(xs,ys),v)) ==
         C.value(xs,Bool.pick(C.Reply,_,Bool.pick(C.Reply,Nat.is_eq(k,5n),yes,no),C.Failed{})) : S.Value}
      {==}

def after(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,i: Nat,v: X.Reply) -> C.Reply:
  R.after(xs,i,v,+m => +zs => +j => R.run(s,S.Exact{},m,xs,zs,j,0n))

def inspect(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+i: Nat,+v: X.Reply,
            structs: V.Walk(s,xs),tuples: V.Walk(s,xs),enums: V.Walk(s,xs)) ->
  {body(s,i,X.value(xs,v)) == C.value(xs,after(s,xs,i,v)) : S.Value}:
  match v:
    case X.Failed{}: {==}
    case X.Flagged{True{},ys}: {==}
    case X.Flagged{False{},+ys}: checked(s,xs,ys,i,Nat.is_lt(i,S.rows(ys)),{==},structs,tuples,enums)

def simulate(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,
             structs: V.Walk(s,xs),tuples: V.Walk(s,xs),enums: V.Walk(s,xs)) ->
  V.Call(S.Query{s},xs):
  +ys => +i =>
    +p : S.Policy = S.Exact{}
    +v = X.run(p,xs,ys,i)
    +r = after(s,xs,i,v)
    +want = C.value(xs,C.write(p,i,r))
    +work = miss(s,xs,ys,i)
    %Equal.sym(S.Value,V.call(S.Query{s},xs,ys,S.word(i)),T.begin(p,xs,ys,i,work),aligned(s,xs,ys,i)) :
      {_ == C.value(xs,V.answer(S.Query{s},xs,ys,i)) : S.Value}
    T.query(p,xs,ys,i,work,r,outside => inside => valid => cold =>
      %Equal.sym(S.Value,N.image_model(V.receiver(xs,ys),S.word(i)),X.value(xs,v),image(xs,ys,i)) :
        {T.save(p,i,body(s,i,_)) == want : S.Value}
      %Equal.sym(S.Value,body(s,i,X.value(xs,v)),C.value(xs,r),inspect(s,xs,i,v,structs,tuples,enums)) :
        {T.save(p,i,_) == want : S.Value}
      T.commit(p,xs,i,r,valid))

# The visit induction hypothesis applies to arbitrary returned tables.
# Each aggregate arm receives the same finite field schedule, and every
# recursive call and successor consumes a strict subtree.
def induction(+s: S.Schedule,+query: Bool,+xs: List<&2,List<&2,Nat>>,
              +valid: {L.valid(s,query) == True{} : Bool}) -> V.Goal(query,s,xs):
  match s query:
    case S.NoChild{} True{}: +ys => +i => {==}
    case S.Exhausted{} False{}: +g => +ys => +j => +a => {==}
    case S.Query{+fields} True{}:
      simulate(fields,xs,induction(fields,False{},xs,valid),induction(fields,False{},xs,valid),
        induction(fields,False{},xs,valid))
    case S.Visit{+sub,+tail} False{}:
      +a = L.valid(sub,True{})
      +b = L.valid(tail,False{})
      +child = L.head(a,b,L.both(a,b,valid))
      V.simulate(sub,tail,xs,child,induction(sub,True{},xs,child),induction(tail,False{},xs,L.tail(a,b,L.both(a,b,valid))))
    case S.NoChild{} False{}: L.absurd(V.Goal(False{},S.NoChild{},xs),L.impossible(valid))
    case S.Exhausted{} True{}: L.absurd(V.Goal(True{},S.Exhausted{},xs),L.impossible(valid))
    case S.Query{fields} False{}: L.absurd(V.Goal(False{},S.Query{fields},xs),L.impossible(valid))
    case S.Visit{sub,tail} True{}: L.absurd(V.Goal(True{},S.Visit{sub,tail},xs),L.impossible(valid))

# One query with fresh budgets, at the top or inside another query.
def query(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {V.call(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),xs,ys,S.word(i)) == R.result(S.Exact{},xs,ys,i) : S.Value}:
  +depth : Nat = 1n+S.rows(ys)
  +links : Nat = 1n+S.rows(xs)
  induction(S.schedule(depth,links),True{},xs,L.schedule(depth,links))(ys,i)
