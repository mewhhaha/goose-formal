import Base
import ./BINDINGS.bend as N
import ./ClonePlan.bend as L
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as O
import ./RegionCacheSource.bend as Y
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./StorageBranch.bend as B
import ./StorageCache.bend as K
import ./StorageFrame.bend as F
import ./StorageGraph.bend as H
import ./StorageQuery.bend as Q
import ./StorageRule.bend as R
import ./StorageVisit.bend as V

# The independently extracted model computes the same rule. It has the
# same query and visit shape as the source, so both proofs share the
# lemmas on one cache lookup, one branch and one field.
def run(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> X.Reply:
  R.run(s,S.Exact{},xs,ys,at)

def Call(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat ->
  {N.storage_model(s,Y.input(xs,ys),S.word(i)) == X.value(xs,run(s,xs,ys,D.At{i})) : S.Value}

def Walk(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor ->
  {N.storage_model(s,Y.input(xs,ys),D.index(at)) == X.value(xs,V.stopped(run(s,xs,ys,at))) : S.Value}

def back(rest: S.Schedule,v: S.Value) -> S.Value:
  S.chain(v,+step => S.choose(S.first(S.first(step)),S.first(step),
    S.bind(S.second(step),+next => S.bind(S.second(S.first(step)),+r => N.storage_model(rest,r,next)))))

def push(+j: S.Value,+i: S.Value,v: S.Value) -> S.Value:
  S.chain(v,+pair => S.bind(S.second(pair),+r =>
    S.apply(~S.pair,pair,S.choose(S.first(pair),j,S.widen32(F.column(r,4n,i,6n))))))

def body(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,ok: Bool) -> S.Value:
  +r = Y.input(xs,ys)
  back(t,S.bind(S.second(S.apply(~S.pair,S.within(ok,S.Good{S.Row{S.row_at(xs,j)}}),S.word(j))),
    +i => push(S.word(j),i,V.change(r,i,N.storage_model(s,r,S.widen32(F.column(r,4n,i,10n)))))))

def aligned(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) ->
  {N.storage_model(S.Visit{s,t},Y.input(xs,ys),S.word(j)) ==
   S.choose(S.bit(D.nonnegative(j)),body(s,t,xs,ys,j,Nat.is_lt(j,S.rows(xs))),X.value(xs,X.Flagged{False{},ys})) : S.Value}:
  {==}

def onward(+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,row: List<&2,Nat>,r: X.Reply) -> X.Reply:
  V.onward(t,S.Exact{},xs,row,r)

def forward(+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+j: Nat,+r: X.Reply,
            inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool},more: Walk(t,xs)) ->
  {back(t,push(S.word(j),S.word(j),X.value(xs,V.stopped(r)))) ==
   X.value(xs,V.stopped(onward(t,xs,S.row_at(xs,j),r))) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{False{},ys}: {==}
    case X.Flagged{True{},+ys}:
      +row = S.row_at(xs,j)
      +at : D.Cursor = D.At{D.wide(row,6n)}
      +old = X.value(xs,X.Flagged{False{},ys})
      %Equal.sym(S.Value,F.column(Y.input(xs,ys),4n,S.word(j),6n),S.word(S.cell(row,6n)),V.opened(xs,ys,j,6n,inside)) :
        {back(t,S.apply(~S.pair,old,S.widen32(_))) == X.value(xs,V.stopped(run(t,xs,ys,at))) : S.Value}
      more(ys,at)

def changed(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+take: Bool,ih: Call(s,xs)) ->
  {S.choose(S.bit(take),V.flip(N.storage_model(s,Y.input(xs,ys),S.word(D.wide(S.row_at(xs,j),10n)))),
     X.value(xs,X.Flagged{False{},ys})) == X.value(xs,V.stopped(V.updated(s,S.Exact{},xs,ys,j,take))) : S.Value}:
  match take:
    case False{}: {==}
    case True{}:
      +k = D.wide(S.row_at(xs,j),10n)
      +r = run(s,xs,ys,D.At{k})
      %Equal.sym(S.Value,N.storage_model(s,Y.input(xs,ys),S.word(k)),X.value(xs,r),ih(ys,k)) :
        {V.flip(_) == X.value(xs,V.stopped(r)) : S.Value}
      V.flipped(xs,r)

def taken(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
          +inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool},ih: Call(s,xs),more: Walk(t,xs)) ->
  {body(s,t,xs,ys,j,True{}) == X.value(xs,V.stopped(onward(t,xs,S.row_at(xs,j),
     V.updated(s,S.Exact{},xs,ys,j,D.active(S.row_at(xs,j)))))) : S.Value}:
  +r = Y.input(xs,ys)
  +v = S.word(j)
  +row = S.row_at(xs,j)
  +take = D.active(row)
  +out = V.updated(s,S.Exact{},xs,ys,j,take)
  +goal = X.value(xs,V.stopped(onward(t,xs,row,out)))
  +skip = S.apply(~S.pair,S.bit(False{}),r)
  +item = V.flip(N.storage_model(s,r,S.widen32(F.column(r,4n,v,10n))))
  %Equal.sym(S.Value,F.column(r,4n,v,1n),S.word(S.cell(row,1n)),V.opened(xs,ys,j,1n,inside)) :
    {back(t,push(v,v,S.choose(F.eq(S.binary(S.BitAnd{64n},S.Exact{},_,S.power(19n)),0n),item,skip))) == goal : S.Value}
  %Equal.sym(S.Value,F.column(r,4n,v,10n),S.word(S.cell(row,10n)),V.opened(xs,ys,j,10n,inside)) :
    {back(t,push(v,v,S.choose(S.bit(take),V.flip(N.storage_model(s,r,S.widen32(_))),skip))) == goal : S.Value}
  %Equal.sym(S.Value,S.choose(S.bit(take),V.flip(N.storage_model(s,r,S.word(D.wide(row,10n)))),skip),
    X.value(xs,V.stopped(out)),changed(s,xs,ys,j,take,ih)) : {back(t,push(v,v,_)) == goal : S.Value}
  forward(t,xs,j,out,inside,more)

def checked(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
            +live: Bool,+inside: Bool,bound: {Nat.is_lt(j,S.rows(xs)) == inside : Bool},ih: Call(s,xs),more: Walk(t,xs)) ->
  {S.choose(S.bit(live),body(s,t,xs,ys,j,inside),X.value(xs,X.Flagged{False{},ys})) ==
   X.value(xs,V.stopped(Bool.pick(X.Reply,live,Bool.pick(X.Reply,inside,
     onward(t,xs,S.row_at(xs,j),V.updated(s,S.Exact{},xs,ys,j,D.active(S.row_at(xs,j)))),X.Failed{}),X.Flagged{True{},ys}))) : S.Value}:
  match live inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: taken(s,t,xs,ys,j,bound,ih,more)

def visit(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: D.Cursor,
          ih: Call(s,xs),more: Walk(t,xs)) ->
  {N.storage_model(S.Visit{s,t},Y.input(xs,ys),D.index(at)) == X.value(xs,V.stopped(run(S.Visit{s,t},xs,ys,at))) : S.Value}:
  match at:
    case D.NoFields{}: {==}
    case D.Outside{}: {==}
    case D.At{+j}:
      %Equal.sym(S.Value,N.storage_model(S.Visit{s,t},Y.input(xs,ys),S.word(j)),
        S.choose(S.bit(D.nonnegative(j)),body(s,t,xs,ys,j,Nat.is_lt(j,S.rows(xs))),X.value(xs,X.Flagged{False{},ys})),
        aligned(s,t,xs,ys,j)) : {_ == X.value(xs,V.stopped(run(S.Visit{s,t},xs,ys,D.At{j}))) : S.Value}
      checked(s,t,xs,ys,j,D.nonnegative(j),Nat.is_lt(j,S.rows(xs)),{==},ih,more)

# The model checks the final table of the scan once more than the source.
def settle(w: S.Value) -> S.Value:
  S.chain(S.chain(w,+t => S.bind(S.second(t),+r => S.apply(~S.pair,S.choose(S.first(t),S.bit(False{}),S.bit(True{})),r))),
    +u => S.bind(S.second(u),+r => S.bind(S.first(u),+b => S.apply(~S.pair,b,r))))

def settled(+xs: List<&2,List<&2,Nat>>,+r: X.Reply) -> {settle(X.value(xs,V.stopped(r))) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},_}: {==}
    case X.Flagged{False{},_}: {==}

def begin(s: S.Schedule,+r: S.Value,first: S.Value) -> S.Value:
  S.bind(first,+j => settle(N.storage_model(s,r,j)))

def whole(sub: S.Schedule,rest: S.Schedule,+r: S.Value) -> Q.Scope():
  +hit => +at => B.arms(r,at,N.storage_model(sub,r,F.column(r,5n,at,1n)),begin(rest,r,F.start(r,at,S.boundary(True{},0n))))

def opened(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {N.storage_model(S.Query{S.Visit{sub,tail}},Y.input(xs,ys),S.word(i)) ==
   Q.inspect(False{},S.Exact{},xs,ys,i,12n,whole(sub,S.Visit{sub,tail},Y.input(xs,ys))) : S.Value}:
  {==}

def scanned(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: D.Cursor,
            bad: {run(s,xs,ys,D.Outside{}) == X.Failed{} : X.Reply},more: Walk(s,xs)) ->
  {S.bind(D.index(at),+j => settle(N.storage_model(s,Y.input(xs,ys),j))) == X.value(xs,run(s,xs,ys,at)) : S.Value}:
  match at:
    case D.Outside{}:
      %Equal.sym(X.Reply,run(s,xs,ys,D.Outside{}),X.Failed{},bad) : {S.Fault{} == X.value(xs,_) : S.Value}
      {==}
    case D.NoFields{}:
      +r = run(s,xs,ys,D.NoFields{})
      %Equal.sym(S.Value,N.storage_model(s,Y.input(xs,ys),D.index(D.NoFields{})),X.value(xs,V.stopped(r)),more(ys,D.NoFields{})) :
        {settle(_) == X.value(xs,r) : S.Value}
      settled(xs,r)
    case D.At{+j}:
      +r = run(s,xs,ys,D.At{j})
      %Equal.sym(S.Value,N.storage_model(s,Y.input(xs,ys),S.word(j)),X.value(xs,V.stopped(r)),more(ys,D.At{j})) :
        {settle(_) == X.value(xs,r) : S.Value}
      settled(xs,r)

def direct(+sub: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},ih: Call(sub,xs)) ->
  {N.storage_model(sub,Y.input(xs,ys),F.column(Y.input(xs,ys),5n,S.word(i),1n)) ==
   X.value(xs,run(sub,xs,ys,D.At{S.cell(S.row_at(ys,i),1n)})) : S.Value}:
  +r = Y.input(xs,ys)
  +key = S.cell(S.row_at(ys,i),1n)
  %Equal.sym(S.Value,F.column(r,5n,S.word(i),1n),S.word(key),B.opened(xs,ys,i,1n,inside)) :
    {N.storage_model(sub,r,_) == X.value(xs,run(sub,xs,ys,D.At{key})) : S.Value}
  ih(ys,key)

def branched(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},ih: Call(sub,xs),more: Walk(S.Visit{sub,tail},xs)) ->
  {whole(sub,S.Visit{sub,tail},Y.input(xs,ys))(S.word(0n),S.word(i)) == X.value(xs,B.chosen(sub,tail,S.Exact{},xs,ys,i)) : S.Value}:
  +r = Y.input(xs,ys)
  +s : S.Schedule = S.Visit{sub,tail}
  +at = R.first(xs,S.row_at(ys,i))
  +begun = F.start(r,S.word(i),S.boundary(True{},0n))
  B.agree(sub,tail,S.Exact{},xs,ys,i,N.storage_model(sub,r,F.column(r,5n,S.word(i),1n)),begin(s,r,begun),inside,
    yes => shut => direct(sub,xs,ys,i,inside,ih),
    no => (%Equal.sym(S.Value,begun,D.index(at),B.start(xs,ys,i,inside)) :
        {begin(s,r,_) == X.value(xs,run(s,xs,ys,at)) : S.Value}
      scanned(s,xs,ys,at,{==},more)))

def query(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,ih: Call(sub,xs),more: Walk(S.Visit{sub,tail},xs)) ->
  Call(S.Query{S.Visit{sub,tail}},xs):
  +ys => +i =>
    +r = Y.input(xs,ys)
    +s : S.Schedule = S.Query{S.Visit{sub,tail}}
    +goal = X.value(xs,run(s,xs,ys,D.At{i}))
    %Equal.sym(S.Value,N.storage_model(s,r,S.word(i)),
      Q.inspect(False{},S.Exact{},xs,ys,i,12n,whole(sub,S.Visit{sub,tail},r)),opened(sub,tail,xs,ys,i)) : {_ == goal : S.Value}
    %Equal.sym(S.Value,Y.guard(i,ys),S.bit(X.outside(i,ys)),
      Q.either(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))))) :
      {S.choose(_,S.apply(~S.pair,S.bit(True{}),r),S.bind(K.read(False{},S.Exact{},ys,i,12n),
        +hit => Q.pick(False{},S.Exact{},i,12n,r,whole(sub,S.Visit{sub,tail},r),hit))) == goal : S.Value}
    Q.routed(False{},S.Exact{},xs,ys,i,G.EmptyEnv{},whole(sub,S.Visit{sub,tail},r),
      B.chosen(sub,tail,S.Exact{},xs,ys,i),X.outside(i,ys),{==},out => {==},
      out => branched(sub,tail,xs,ys,i,H.inside(i,ys,out),ih,more))

def Goal(+s: S.Schedule,query: Bool,+xs: List<&2,List<&2,Nat>>) -> Type:
  match query:
    case True{}: Call(s,xs)
    case False{}: Walk(s,xs)

def induction(+s: S.Schedule,+shape: Bool,+xs: List<&2,List<&2,Nat>>,+valid: {L.valid(s,shape) == True{} : Bool}) -> Goal(s,shape,xs):
  match s shape:
    case S.NoChild{} True{}: +ys => +i => {==}
    case S.Exhausted{} False{}: +ys => +at => {==}
    case S.Query{S.Visit{+sub,+tail}} True{}:
      +a = L.valid(sub,True{})
      +b = L.valid(tail,False{})
      query(sub,tail,xs,induction(sub,True{},xs,O.head(a,b,O.both(a,b,valid))),induction(S.Visit{sub,tail},False{},xs,valid))
    case S.Query{S.NoChild{}} True{}: +ys => +i => {==}
    case S.Query{S.Exhausted{}} True{}: +ys => +i => {==}
    case S.Query{S.Query{t}} True{}: +ys => +i => {==}
    case S.Visit{+sub,+tail} False{}:
      +a = L.valid(sub,True{})
      +b = L.valid(tail,False{})
      +ys => +at => visit(sub,tail,xs,ys,at,induction(sub,True{},xs,O.head(a,b,O.both(a,b,valid))),
        induction(tail,False{},xs,O.tail(a,b,O.both(a,b,valid))))
    case S.NoChild{} False{}: O.absurd(Goal(S.NoChild{},False{},xs),O.impossible(valid))
    case S.Exhausted{} True{}: O.absurd(Goal(S.Exhausted{},True{},xs),O.impossible(valid))
    case S.Query{fields} False{}: O.absurd(Goal(S.Query{fields},False{},xs),O.impossible(valid))
    case S.Visit{sub,tail} True{}: O.absurd(Goal(S.Visit{sub,tail},True{},xs),O.impossible(valid))

# One query with fresh budgets, at the top or inside another query.
def query_result(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {N.storage_model(R.plan(xs,ys),Y.input(xs,ys),S.word(i)) == R.result(S.Exact{},xs,ys,i) : S.Value}:
  induction(R.plan(xs,ys),True{},xs,L.schedule(1n+S.rows(ys),S.rows(xs)))(ys,i)
