import Base
import ./BINDINGS.bend as N
import ./ClonePlan.bend as L
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as O
import ./RegionCacheSource.bend as Y
import ./RelativeBranch.bend as B
import ./RelativeCache.bend as K
import ./RelativeFrame.bend as F
import ./RelativeQuery.bend as Q
import ./RelativeRule.bend as U
import ./RelativeVisit.bend as V
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./StorageGraph.bend as H
import ./StorageRule.bend as R

# The independently extracted model computes the same rule. It has the
# same query and visit shape as the source, so both proofs share the
# lemmas on one cache lookup, one branch and one field.
def run(s: S.Schedule,own: Bool,tuple: Bool,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> X.Reply:
  U.run(s,own,S.Exact{},tuple,xs,ys,at)

def query0(s: S.Schedule,own: Bool,r: S.Value,i: S.Value) -> S.Value:
  N.relative_model(s,r,i,S.bit(own),S.Fault{})

def visit0(s: S.Schedule,own: Bool,v: S.Value,r: S.Value,j: S.Value) -> S.Value:
  N.relative_model(s,r,j,S.bit(own),v)

def Call(+s: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat ->
  {query0(s,own,Y.input(xs,ys),S.word(i)) == X.value(xs,run(s,own,False{},xs,ys,D.At{i})) : S.Value}

def Walk(+s: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> @+i: Nat -> @+tuple: Bool -> @row: V.Row(ys,i,tuple) ->
  {visit0(s,own,S.word(i),Y.input(xs,ys),D.index(at)) == X.value(xs,run(s,own,tuple,xs,ys,at)) : S.Value}

def back(rest: S.Schedule,own: Bool,w: S.Value,v: S.Value) -> S.Value:
  S.chain(v,+step => S.choose(S.first(S.first(step)),S.first(step),
    S.bind(S.second(step),+next => S.bind(S.second(S.first(step)),+r => visit0(rest,own,w,r,next)))))

def push(+j: S.Value,+i: S.Value,v: S.Value) -> S.Value:
  S.chain(v,+pair => S.bind(S.second(pair),+r =>
    S.apply(~S.pair,pair,S.choose(S.first(pair),j,S.widen32(F.column(r,4n,i,6n))))))

def body(+s: S.Schedule,+t: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,ok: Bool) -> S.Value:
  +r = Y.input(xs,ys)
  back(t,own,S.word(i),S.bind(S.second(S.apply(~S.pair,S.within(ok,S.Good{S.Row{S.row_at(xs,j)}}),S.word(j))),
    +at => push(S.word(j),at,V.change(r,S.word(i),at,query0(s,own,r,S.widen32(F.column(r,4n,at,10n)))))))

def aligned(+s: S.Schedule,+t: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat) ->
  {visit0(S.Visit{s,t},own,S.word(i),Y.input(xs,ys),S.word(j)) ==
   S.choose(S.bit(D.nonnegative(j)),body(s,t,own,xs,ys,i,j,Nat.is_lt(j,S.rows(xs))),X.value(xs,X.Flagged{False{},ys})) : S.Value}:
  {==}

def forward(+t: S.Schedule,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+r: X.Reply,
            inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool},
            ok: V.Next(False{},t,xs,i,tuple,D.At{D.wide(S.row_at(xs,j),6n)},r),more: Walk(t,own,xs)) ->
  {back(t,own,S.word(i),push(S.word(j),S.word(j),X.value(xs,r))) ==
   X.value(xs,V.onward(t,own,S.Exact{},tuple,xs,S.row_at(xs,j),r)) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},ys}: {==}
    case X.Flagged{False{},+ys}:
      (need,kept) = ok
      +row = S.row_at(xs,j)
      +at : D.Cursor = D.At{D.wide(row,6n)}
      +old = X.value(xs,X.Flagged{False{},ys})
      %Equal.sym(S.Value,F.column(Y.input(xs,ys),4n,S.word(j),6n),S.word(S.cell(row,6n)),V.opened(xs,ys,j,6n,inside)) :
        {back(t,own,S.word(i),S.apply(~S.pair,old,S.widen32(_))) == X.value(xs,run(t,own,tuple,xs,ys,at)) : S.Value}
      more(ys,at,i,tuple,kept)

def changed(+s: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+take: Bool,ih: Call(s,own,xs)) ->
  {S.choose(S.bit(take),query0(s,own,Y.input(xs,ys),S.word(D.wide(S.row_at(xs,j),10n))),
     X.value(xs,X.Flagged{False{},ys})) == X.value(xs,V.updated(s,own,S.Exact{},xs,ys,j,take)) : S.Value}:
  match take:
    case False{}: {==}
    case True{}: ih(ys,D.wide(S.row_at(xs,j),10n))

def taken(+s: S.Schedule,+t: S.Schedule,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,
          +inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool},
          +home: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},+same: {B.tupled(ys,i) == tuple : Bool},
          ih: Call(s,own,xs),more: Walk(t,own,xs)) ->
  {body(s,t,own,xs,ys,i,j,True{}) == X.value(xs,V.onward(t,own,S.Exact{},tuple,xs,S.row_at(xs,j),
     V.updated(s,own,S.Exact{},xs,ys,j,U.active(tuple,ys,S.row_at(xs,j))))) : S.Value}:
  +r = Y.input(xs,ys)
  +w = S.word(j)
  +v = S.word(i)
  +row = S.row_at(xs,j)
  +k = D.wide(row,10n)
  +take = U.active(tuple,ys,row)
  +out = V.updated(s,own,S.Exact{},xs,ys,j,take)
  +goal = X.value(xs,V.onward(t,own,S.Exact{},tuple,xs,row,out))
  +skip = S.apply(~S.pair,S.bit(False{}),r)
  +item = query0(s,own,r,S.widen32(F.column(r,4n,w,10n)))
  +kind = F.column(r,5n,v,0n)
  +of = F.kind(r,S.widen32(F.column(r,4n,w,10n)))
  +flags = S.word(S.cell(row,1n))
  +home_kind = S.word(S.cell(S.row_at(ys,i),0n))
  %Equal.sym(S.Value,F.column(r,4n,w,1n),flags,V.opened(xs,ys,j,1n,inside)) :
    {back(t,own,v,push(w,w,S.choose(V.gate(_,kind,of),item,skip))) == goal : S.Value}
  %Equal.sym(S.Value,kind,home_kind,B.opened(xs,ys,i,0n,home)) :
    {back(t,own,v,push(w,w,S.choose(V.gate(flags,_,of),item,skip))) == goal : S.Value}
  %Equal.sym(S.Value,F.column(r,4n,w,10n),S.word(S.cell(row,10n)),V.opened(xs,ys,j,10n,inside)) :
    {back(t,own,v,push(w,w,S.choose(V.gate(flags,home_kind,F.kind(r,S.widen32(_))),query0(s,own,r,S.widen32(_)),skip))) == goal : S.Value}
  +call = query0(s,own,r,S.word(k))
  %Equal.sym(S.Value,F.kind(r,S.word(k)),S.word(U.kind(ys,k)),V.kinded(xs,ys,k)) :
    {back(t,own,v,push(w,w,S.choose(V.gate(flags,home_kind,_),call,skip))) == goal : S.Value}
  %Equal.sym(S.Value,V.gate(flags,home_kind,S.word(U.kind(ys,k))),S.bit(take),V.counted(tuple,xs,ys,row,i,same)) :
    {back(t,own,v,push(w,w,S.choose(_,call,skip))) == goal : S.Value}
  %Equal.sym(S.Value,S.choose(S.bit(take),call,skip),X.value(xs,out),changed(s,own,xs,ys,j,take,ih)) :
    {back(t,own,v,push(w,w,_)) == goal : S.Value}
  forward(t,own,tuple,xs,i,j,out,inside,V.later(False{},s,t,own,S.Exact{},xs,ys,i,tuple,j,take,{==},(home,same)),more)

def checked(+s: S.Schedule,+t: S.Schedule,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,
            +live: Bool,+inside: Bool,bound: {Nat.is_lt(j,S.rows(xs)) == inside : Bool},row: V.Row(ys,i,tuple),
            ih: Call(s,own,xs),more: Walk(t,own,xs)) ->
  {S.choose(S.bit(live),body(s,t,own,xs,ys,i,j,inside),X.value(xs,X.Flagged{False{},ys})) ==
   X.value(xs,Bool.pick(X.Reply,live,Bool.pick(X.Reply,inside,V.onward(t,own,S.Exact{},tuple,xs,S.row_at(xs,j),
     V.updated(s,own,S.Exact{},xs,ys,j,U.active(tuple,ys,S.row_at(xs,j)))),X.Failed{}),X.Flagged{False{},ys})) : S.Value}:
  match live inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      (home,same) = row
      taken(s,t,own,tuple,xs,ys,i,j,bound,home,same,ih,more)

def visit(+s: S.Schedule,+t: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: D.Cursor,
          +i: Nat,+tuple: Bool,row: V.Row(ys,i,tuple),ih: Call(s,own,xs),more: Walk(t,own,xs)) ->
  {visit0(S.Visit{s,t},own,S.word(i),Y.input(xs,ys),D.index(at)) == X.value(xs,run(S.Visit{s,t},own,tuple,xs,ys,at)) : S.Value}:
  match at:
    case D.NoFields{}: {==}
    case D.Outside{}: {==}
    case D.At{+j}:
      %Equal.sym(S.Value,visit0(S.Visit{s,t},own,S.word(i),Y.input(xs,ys),S.word(j)),
        S.choose(S.bit(D.nonnegative(j)),body(s,t,own,xs,ys,i,j,Nat.is_lt(j,S.rows(xs))),X.value(xs,X.Flagged{False{},ys})),
        aligned(s,t,own,xs,ys,i,j)) : {_ == X.value(xs,run(S.Visit{s,t},own,tuple,xs,ys,D.At{j})) : S.Value}
      checked(s,t,own,tuple,xs,ys,i,j,D.nonnegative(j),Nat.is_lt(j,S.rows(xs)),{==},row,ih,more)

# The model checks the final table of the scan once more than the source.
def settle(w: S.Value) -> S.Value:
  S.chain(S.chain(w,+t => S.bind(S.second(t),+r => S.apply(~S.pair,S.choose(S.first(t),S.bit(True{}),S.bit(False{})),r))),
    +u => S.bind(S.second(u),+r => S.bind(S.first(u),+b => S.apply(~S.pair,b,r))))

def settled(+xs: List<&2,List<&2,Nat>>,+r: X.Reply) -> {settle(X.value(xs,r)) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},_}: {==}
    case X.Flagged{False{},_}: {==}

def begin(s: S.Schedule,+own: Bool,+v: S.Value,+r: S.Value,first: S.Value) -> S.Value:
  S.bind(first,+j => settle(visit0(s,own,v,r,j)))

def whole(sub: S.Schedule,rest: S.Schedule,+own: Bool,+r: S.Value) -> Q.Scope():
  +hit => +at => B.arms(own,r,at,query0(sub,own,r,F.column(r,5n,at,1n)),begin(rest,own,at,r,F.start(r,at,S.boundary(True{},0n))))

# The part of a query after the choice of its memo shift. The shift is
# an argument, so no comparison ever expands a memo mask.
def keyed(sub: S.Schedule,rest: S.Schedule,+own: Bool,+r: S.Value,+i: S.Value,+k: S.Value) -> S.Value:
  S.bind(N.relative_load(r,i,k),+hit => S.choose(F.ne(hit,0n),S.apply(~S.pair,F.eq(hit,2n),r),
    S.bind(F.borrow(r,5n,i),+at => S.chain(whole(sub,rest,own,r)(hit,at),+out => S.bind(S.second(out),+q => S.bind(S.first(out),+b =>
      S.chain(N.relative_save(q,i,k,b),+last => S.apply(~S.pair,b,last))))))))

def split(+sub: S.Schedule,+tail: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {query0(S.Query{S.Visit{sub,tail}},own,Y.input(xs,ys),S.word(i)) ==
   S.choose(Y.guard(i,ys),S.apply(~S.pair,S.bit(False{}),Y.input(xs,ys)),
     S.bind(S.choose(S.bit(own),S.word(10n),S.word(8n)),+k => keyed(sub,S.Visit{sub,tail},own,Y.input(xs,ys),S.word(i),k))) : S.Value}:
  {==}

def pick(+own: Bool,next: @+k: S.Value -> S.Value) ->
  {S.bind(S.choose(S.bit(own),S.word(10n),S.word(8n)),next) == next(S.word(U.shift(own))) : S.Value}:
  match own:
    case True{}: {==}
    case False{}: {==}

def continued(+sub: S.Schedule,+rest: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat) ->
  {keyed(sub,rest,own,Y.input(xs,ys),S.word(i),S.word(k)) ==
   S.bind(K.read(False{},S.Exact{},ys,i,k),+hit => Q.pick(False{},S.Exact{},i,k,Y.input(xs,ys),whole(sub,rest,own,Y.input(xs,ys)),hit)) : S.Value}:
  {==}

def opened(+sub: S.Schedule,+tail: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {query0(S.Query{S.Visit{sub,tail}},own,Y.input(xs,ys),S.word(i)) ==
   Q.inspect(own,False{},S.Exact{},xs,ys,i,whole(sub,S.Visit{sub,tail},own,Y.input(xs,ys))) : S.Value}:
  +r = Y.input(xs,ys)
  +v = S.word(i)
  +k = U.shift(own)
  +s : S.Schedule = S.Visit{sub,tail}
  +stop = S.apply(~S.pair,S.bit(False{}),r)
  +goal = Q.inspect(own,False{},S.Exact{},xs,ys,i,whole(sub,s,own,r))
  +all = S.bind(S.choose(S.bit(own),S.word(10n),S.word(8n)),+k => keyed(sub,s,own,r,v,k))
  %Equal.sym(S.Value,query0(S.Query{s},own,r,v),S.choose(Y.guard(i,ys),stop,all),split(sub,tail,own,xs,ys,i)) : {_ == goal : S.Value}
  %Equal.sym(S.Value,all,keyed(sub,s,own,r,v,S.word(k)),pick(own,+k => keyed(sub,s,own,r,v,k))) :
    {S.choose(Y.guard(i,ys),stop,_) == goal : S.Value}
  %Equal.sym(S.Value,keyed(sub,s,own,r,v,S.word(k)),
    S.bind(K.read(False{},S.Exact{},ys,i,k),+hit => Q.pick(False{},S.Exact{},i,k,r,whole(sub,s,own,r),hit)),continued(sub,s,own,xs,ys,i,k)) :
    {S.choose(Y.guard(i,ys),stop,_) == goal : S.Value}
  {==}

def scanned(+s: S.Schedule,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+at: D.Cursor,
            bad: {run(s,own,tuple,xs,ys,D.Outside{}) == X.Failed{} : X.Reply},row: V.Row(ys,i,tuple),more: Walk(s,own,xs)) ->
  {S.bind(D.index(at),+j => settle(visit0(s,own,S.word(i),Y.input(xs,ys),j))) == X.value(xs,run(s,own,tuple,xs,ys,at)) : S.Value}:
  match at:
    case D.Outside{}:
      %Equal.sym(X.Reply,run(s,own,tuple,xs,ys,D.Outside{}),X.Failed{},bad) : {S.Fault{} == X.value(xs,_) : S.Value}
      {==}
    case D.NoFields{}:
      +r = run(s,own,tuple,xs,ys,D.NoFields{})
      %Equal.sym(S.Value,visit0(s,own,S.word(i),Y.input(xs,ys),D.index(D.NoFields{})),X.value(xs,r),more(ys,D.NoFields{},i,tuple,row)) :
        {settle(_) == X.value(xs,r) : S.Value}
      settled(xs,r)
    case D.At{+j}:
      +r = run(s,own,tuple,xs,ys,D.At{j})
      %Equal.sym(S.Value,visit0(s,own,S.word(i),Y.input(xs,ys),S.word(j)),X.value(xs,r),more(ys,D.At{j},i,tuple,row)) :
        {settle(_) == X.value(xs,r) : S.Value}
      settled(xs,r)

def direct(+sub: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},ih: Call(sub,own,xs)) ->
  {query0(sub,own,Y.input(xs,ys),F.column(Y.input(xs,ys),5n,S.word(i),1n)) ==
   X.value(xs,run(sub,own,False{},xs,ys,D.At{S.cell(S.row_at(ys,i),1n)})) : S.Value}:
  +key = S.cell(S.row_at(ys,i),1n)
  %Equal.sym(S.Value,F.column(Y.input(xs,ys),5n,S.word(i),1n),S.word(key),B.opened(xs,ys,i,1n,inside)) :
    {query0(sub,own,Y.input(xs,ys),_) == X.value(xs,run(sub,own,False{},xs,ys,D.At{key})) : S.Value}
  ih(ys,key)

def branched(+sub: S.Schedule,+tail: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},ih: Call(sub,own,xs),more: Walk(S.Visit{sub,tail},own,xs)) ->
  {whole(sub,S.Visit{sub,tail},own,Y.input(xs,ys))(S.word(0n),S.word(i)) == X.value(xs,B.chosen(sub,tail,own,S.Exact{},xs,ys,i)) : S.Value}:
  +r = Y.input(xs,ys)
  +v = S.word(i)
  +s : S.Schedule = S.Visit{sub,tail}
  +at = R.first(xs,S.row_at(ys,i))
  +begun = F.start(r,v,S.boundary(True{},0n))
  B.agree(sub,tail,own,S.Exact{},xs,ys,i,query0(sub,own,r,F.column(r,5n,v,1n)),begin(s,own,v,r,begun),inside,
    yes => shut => direct(sub,own,xs,ys,i,inside,ih),
    no => (%Equal.sym(S.Value,begun,D.index(at),B.start(xs,ys,i,inside)) :
        {begin(s,own,v,r,_) == X.value(xs,run(s,own,B.tupled(ys,i),xs,ys,at)) : S.Value}
      scanned(s,own,B.tupled(ys,i),xs,ys,i,at,{==},(inside,{==}),more)))

def query(+sub: S.Schedule,+tail: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,ih: Call(sub,own,xs),more: Walk(S.Visit{sub,tail},own,xs)) ->
  Call(S.Query{S.Visit{sub,tail}},own,xs):
  +ys => +i =>
    +r = Y.input(xs,ys)
    +n = U.shift(own)
    +s : S.Schedule = S.Query{S.Visit{sub,tail}}
    +goal = X.value(xs,run(s,own,False{},xs,ys,D.At{i}))
    %Equal.sym(S.Value,query0(s,own,r,S.word(i)),
      Q.inspect(own,False{},S.Exact{},xs,ys,i,whole(sub,S.Visit{sub,tail},own,r)),opened(sub,tail,own,xs,ys,i)) : {_ == goal : S.Value}
    %Equal.sym(S.Value,Y.guard(i,ys),S.bit(X.outside(i,ys)),
      Q.either(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))))) :
      {S.choose(_,S.apply(~S.pair,S.bit(False{}),r),S.bind(K.read(False{},S.Exact{},ys,i,n),
        +hit => Q.pick(False{},S.Exact{},i,n,r,whole(sub,S.Visit{sub,tail},own,r),hit))) == goal : S.Value}
    Q.routed(own,False{},S.Exact{},xs,ys,i,G.EmptyEnv{},whole(sub,S.Visit{sub,tail},own,r),
      B.chosen(sub,tail,own,S.Exact{},xs,ys,i),X.outside(i,ys),{==},out => {==},
      out => branched(sub,tail,own,xs,ys,i,H.inside(i,ys,out),ih,more))

def Goal(+s: S.Schedule,query: Bool,+own: Bool,+xs: List<&2,List<&2,Nat>>) -> Type:
  match query:
    case True{}: Call(s,own,xs)
    case False{}: Walk(s,own,xs)

def induction(+s: S.Schedule,+shape: Bool,+own: Bool,+xs: List<&2,List<&2,Nat>>,+valid: {L.valid(s,shape) == True{} : Bool}) -> Goal(s,shape,own,xs):
  match s shape:
    case S.NoChild{} True{}: +ys => +i => {==}
    case S.Exhausted{} False{}: +ys => +at => +i => +tuple => row => {==}
    case S.Query{S.Visit{+sub,+tail}} True{}:
      +a = L.valid(sub,True{})
      +b = L.valid(tail,False{})
      query(sub,tail,own,xs,induction(sub,True{},own,xs,O.head(a,b,O.both(a,b,valid))),induction(S.Visit{sub,tail},False{},own,xs,valid))
    case S.Query{S.NoChild{}} True{}: +ys => +i => {==}
    case S.Query{S.Exhausted{}} True{}: +ys => +i => {==}
    case S.Query{S.Query{t}} True{}: +ys => +i => {==}
    case S.Visit{+sub,+tail} False{}:
      +a = L.valid(sub,True{})
      +b = L.valid(tail,False{})
      +ys => +at => +i => +tuple => row => visit(sub,tail,own,xs,ys,at,i,tuple,row,induction(sub,True{},own,xs,O.head(a,b,O.both(a,b,valid))),
        induction(tail,False{},own,xs,O.tail(a,b,O.both(a,b,valid))))
    case S.NoChild{} False{}: O.absurd(Goal(S.NoChild{},False{},own,xs),O.impossible(valid))
    case S.Exhausted{} True{}: O.absurd(Goal(S.Exhausted{},True{},own,xs),O.impossible(valid))
    case S.Query{fields} False{}: O.absurd(Goal(S.Query{fields},False{},own,xs),O.impossible(valid))
    case S.Visit{sub,tail} True{}: O.absurd(Goal(S.Visit{sub,tail},True{},own,xs),O.impossible(valid))

# One query with fresh budgets, at the top or inside another query.
def query_result(+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {N.relative_model(R.plan(xs,ys),Y.input(xs,ys),S.word(i),S.bit(own),S.Fault{}) == U.result(own,S.Exact{},xs,ys,i) : S.Value}:
  induction(R.plan(xs,ys),True{},own,xs,L.schedule(1n+S.rows(ys),S.rows(xs)))(ys,i)
