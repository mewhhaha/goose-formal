import Base
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeBounds.bend as K
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeGraph.bend as A
import ./SizeTotal.bend as U
import ./StorageRule.bend as R
import ./StorageStable.bend as T

def arrays() -> S.Arrays:
  S.Elements{0n,5n,9n,1n,2n,2n,1n}

def valid(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> Bool:
  S.storage(s,A.shape(),arrays(),13n,4n,0n,xs,ys,D.index(at))

def allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> Bool:
  valid(R.plan(xs,ys),xs,ys,D.At{i})

def Safe(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> Data:
  {valid(s,xs,ys,at) == True{} : Bool}

# The unchecked interpreter needs no premise. The one with call checks
# needs a rank for every key that it can still reach.
def Need(check: Bool,s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> Data:
  {Bool.pick(Bool,check,valid(s,xs,ys,at),True{}) == True{} : Bool}

def cursor(+t: Bool,+n: Nat,+other: D.Cursor) ->
  {Bool.pick(S.Value,t,S.word(n),D.index(other)) == D.index(Bool.pick(D.Cursor,t,D.At{n},other)) : S.Value}:
  match t:
    case False{}: {==}
    case True{}: {==}

def index(+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) ->
  {S.region_head(A.shape(),13n,4n,xs,row) == D.index(R.first(xs,row)) : S.Value}:
  +t = Nat.is_eq(S.cell(row,0n),13n)
  +n = S.cell(row,4n)
  +other = A.start(xs,row)
  %Equal.sym(S.Value,S.layout_head(A.shape(),xs,row),D.index(other),A.index(xs,row)) :
    {Bool.pick(S.Value,t,S.word(n),_) == D.index(Bool.pick(D.Cursor,t,D.At{n},other)) : S.Value}
  cursor(t,n,other)

# An open array ends the path. A closed one needs a rank for its element.
def element(+row: List<&2,Nat>,child: Bool) -> Bool:
  Bool.or(Bool.not(R.closed(S.cell(row,9n),S.cell(row,2n))),child)

def edge(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +row: List<&2,Nat>) -> Bool:
  Bool.pick(Bool,Nat.is_eq(S.cell(row,0n),5n),element(row,valid(sub,xs,ys,D.At{S.cell(row,1n)})),
    valid(S.Visit{sub,tail},xs,ys,R.first(xs,row)))

def query(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {valid(S.Query{S.Visit{sub,tail}},xs,ys,D.At{i}) ==
   Bool.or(X.outside(i,ys),Bool.and(K.small(i),edge(sub,tail,xs,ys,S.row_at(ys,i)))) : Bool}:
  +row = S.row_at(ys,i)
  +s : S.Schedule = S.Visit{sub,tail}
  +arr = element(row,valid(sub,xs,ys,D.At{S.cell(row,1n)}))
  +t = Nat.is_eq(S.cell(row,0n),5n)
  %index(xs,row) :
    {valid(S.Query{s},xs,ys,D.At{i}) == Bool.or(X.outside(i,ys),Bool.and(K.small(i),
      Bool.pick(Bool,t,arr,S.storage(s,A.shape(),arrays(),13n,4n,0n,xs,ys,_)))) : Bool}
  {==}

def ready(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          out: {X.outside(i,ys) == False{} : Bool},ok: Safe(S.Query{S.Visit{sub,tail}},xs,ys,D.At{i})) ->
  {Bool.and(K.small(i),edge(sub,tail,xs,ys,S.row_at(ys,i))) == True{} : Bool}:
  +e = Bool.and(K.small(i),edge(sub,tail,xs,ys,S.row_at(ys,i)))
  %out : {Bool.or(_,e) == True{} : Bool}
  %query(sub,tail,xs,ys,i) : {_ == True{} : Bool}
  ok

def narrow(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           out: {X.outside(i,ys) == False{} : Bool},ok: Safe(S.Query{S.Visit{sub,tail}},xs,ys,D.At{i})) ->
  {K.small(i) == True{} : Bool}:
  U.left(K.small(i),edge(sub,tail,xs,ys,S.row_at(ys,i)),ready(sub,tail,xs,ys,i,out,ok))

def follow(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           out: {X.outside(i,ys) == False{} : Bool},ok: Safe(S.Query{S.Visit{sub,tail}},xs,ys,D.At{i})) ->
  {edge(sub,tail,xs,ys,S.row_at(ys,i)) == True{} : Bool}:
  U.right(K.small(i),edge(sub,tail,xs,ys,S.row_at(ys,i)),ready(sub,tail,xs,ys,i,out,ok))

def late(+a: Bool) -> {True{} == Bool.or(a,True{}) : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def clear(+a: Bool,+b: Bool,out: {Bool.or(a,b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}: U.impossible({b == False{} : Bool},Equal.sym(Bool,True{},False{},out))
    case False{}: out

# The rank certifies bit 31, and the two signed tests bound the rest.
def order(+c: Cmp,out: {Cmp.is_ge(c) == False{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: U.impossible({False{} == True{} : Bool},Equal.sym(Bool,True{},False{},out))
    case GT{}: U.impossible({False{} == True{} : Bool},Equal.sym(Bool,True{},False{},out))

def bound(+a: Bool,+b: Bool,+i: Nat,+n: Nat,
          out: {Bool.or(Cmp.is_lt(Z.order(a,False{},i,0n)),Cmp.is_ge(Z.order(a,b,i,n))) == False{} : Bool}) ->
  {Nat.is_lt(i,n) == True{} : Bool}:
  match a b:
    case True{} _: U.impossible({Nat.is_lt(i,n) == True{} : Bool},Equal.sym(Bool,True{},False{},out))
    case False{} True{}: U.impossible({Nat.is_lt(i,n) == True{} : Bool},Equal.sym(Bool,True{},False{},
      Equal.trans(Bool,True{},Bool.or(Cmp.is_lt(Nat.cmp(i,0n)),True{}),False{},late(Cmp.is_lt(Nat.cmp(i,0n))),out)))
    case False{} False{}: order(Nat.cmp(i,n),clear(Cmp.is_lt(Nat.cmp(i,0n)),Cmp.is_ge(Nat.cmp(i,n)),out))

def inside(+i: Nat,+ys: List<&2,List<&2,Nat>>,out: {X.outside(i,ys) == False{} : Bool}) ->
  {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}:
  bound(Z.high(63n,i),Z.high(63n,S.rows(ys)),i,S.rows(ys),out)

def links(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
          live: {D.nonnegative(j) == True{} : Bool},ok: Safe(S.Visit{sub,tail},xs,ys,D.At{j})) ->
  {Bool.and(Nat.is_lt(j,S.rows(xs)),Bool.and(
    Bool.pick(Bool,D.active(S.row_at(xs,j)),valid(sub,xs,ys,D.At{D.wide(S.row_at(xs,j),10n)}),True{}),
    valid(tail,xs,ys,D.At{D.wide(S.row_at(xs,j),6n)}))) == True{} : Bool}:
  +r = S.row_at(xs,j)
  +key = valid(sub,xs,ys,D.At{D.wide(r,10n)})
  +next = valid(tail,xs,ys,D.At{D.wide(r,6n)})
  %live : {Bool.pick(Bool,_,Bool.and(Nat.is_lt(j,S.rows(xs)),
    Bool.and(Bool.pick(Bool,D.active(r),key,True{}),next)),True{}) == True{} : Bool}
  ok

# The rank reads only columns outside the memo cells. It therefore stays
# valid for the table that an earlier query returned.
def read(+op: T.Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
         +b: Bool,+i: Nat,+k: Nat,same: T.Done(xs,ys,zs,op,b),safe: {F.stable(F.Cell{i,k}) == True{} : Bool}) ->
  {S.cell(S.row_at(zs,i),k) == S.cell(S.row_at(ys,i),k) : Nat}:
  T.read(op,xs,ys,zs,b,F.Cell{i,k},same,safe)

def count(+op: T.Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
          +b: Bool,same: T.Done(xs,ys,zs,op,b)) -> {S.rows(zs) == S.rows(ys) : Nat}:
  T.read(op,xs,ys,zs,b,F.Count{},same,{==})

def fields(xs: List<&2,List<&2,Nat>>,+k: Nat,first: Nat,decl: Nat) -> D.Cursor:
  Bool.pick(D.Cursor,Nat.is_eq(k,13n),D.At{first},D.first(xs,k,decl))

def head(+op: T.Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
         +b: Bool,+i: Nat,+same: T.Done(xs,ys,zs,op,b)) ->
  {R.first(xs,S.row_at(zs,i)) == R.first(xs,S.row_at(ys,i)) : D.Cursor}:
  +new = S.row_at(zs,i)
  +old = S.row_at(ys,i)
  +goal = R.first(xs,old)
  %Equal.sym(Nat,S.cell(new,0n),S.cell(old,0n),read(op,xs,ys,zs,b,i,0n,same,{==})) :
    {fields(xs,_,S.cell(new,4n),S.cell(new,3n)) == goal : D.Cursor}
  %Equal.sym(Nat,S.cell(new,4n),S.cell(old,4n),read(op,xs,ys,zs,b,i,4n,same,{==})) :
    {fields(xs,S.cell(old,0n),_,S.cell(new,3n)) == goal : D.Cursor}
  %Equal.sym(Nat,S.cell(new,3n),S.cell(old,3n),read(op,xs,ys,zs,b,i,3n,same,{==})) :
    {fields(xs,S.cell(old,0n),S.cell(old,4n),_) == goal : D.Cursor}
  {==}

def joined(+k: Nat,+a: Nat,+n: Nat,child: Bool,rest: Bool) -> Bool:
  Bool.pick(Bool,Nat.is_eq(k,5n),Bool.or(Bool.not(R.closed(a,n)),child),rest)

def kept(+s: S.Schedule,+op: T.Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +zs: List<&2,List<&2,Nat>>,+b: Bool,+at: D.Cursor,+same: T.Done(xs,ys,zs,op,b)) ->
  {valid(s,xs,zs,at) == valid(s,xs,ys,at) : Bool}:
  match s at:
    case S.Query{S.Visit{+sub,+tail}} D.At{+i}:
      +t : S.Schedule = S.Visit{sub,tail}
      +new = S.row_at(zs,i)
      +old = S.row_at(ys,i)
      +goal = Bool.or(X.outside(i,ys),Bool.and(K.small(i),edge(sub,tail,xs,ys,old)))
      +c = valid(sub,xs,ys,D.At{S.cell(old,1n)})
      +r = valid(t,xs,ys,R.first(xs,old))
      Equal.trans(Bool,valid(S.Query{t},xs,zs,D.At{i}),Bool.or(X.outside(i,zs),Bool.and(K.small(i),edge(sub,tail,xs,zs,new))),
        valid(S.Query{t},xs,ys,D.At{i}),query(sub,tail,xs,zs,i),
        (%Equal.sym(Bool,valid(S.Query{t},xs,ys,D.At{i}),goal,query(sub,tail,xs,ys,i)) :
          {Bool.or(X.outside(i,zs),Bool.and(K.small(i),edge(sub,tail,xs,zs,new))) == _ : Bool}
        %Equal.sym(Nat,S.rows(zs),S.rows(ys),count(op,xs,ys,zs,b,same)) :
          {Bool.or(Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,_))),
            Bool.and(K.small(i),edge(sub,tail,xs,zs,new))) == goal : Bool}
        %Equal.sym(Bool,valid(t,xs,zs,R.first(xs,new)),valid(t,xs,ys,R.first(xs,new)),kept(t,op,xs,ys,zs,b,R.first(xs,new),same)) :
          {Bool.or(X.outside(i,ys),Bool.and(K.small(i),joined(S.cell(new,0n),S.cell(new,9n),S.cell(new,2n),
            valid(sub,xs,zs,D.At{S.cell(new,1n)}),_))) == goal : Bool}
        %Equal.sym(Bool,valid(sub,xs,zs,D.At{S.cell(new,1n)}),valid(sub,xs,ys,D.At{S.cell(new,1n)}),
          kept(sub,op,xs,ys,zs,b,D.At{S.cell(new,1n)},same)) :
          {Bool.or(X.outside(i,ys),Bool.and(K.small(i),joined(S.cell(new,0n),S.cell(new,9n),S.cell(new,2n),
            _,valid(t,xs,ys,R.first(xs,new))))) == goal : Bool}
        %Equal.sym(D.Cursor,R.first(xs,new),R.first(xs,old),head(op,xs,ys,zs,b,i,same)) :
          {Bool.or(X.outside(i,ys),Bool.and(K.small(i),joined(S.cell(new,0n),S.cell(new,9n),S.cell(new,2n),
            valid(sub,xs,ys,D.At{S.cell(new,1n)}),valid(t,xs,ys,_)))) == goal : Bool}
        %Equal.sym(Nat,S.cell(new,1n),S.cell(old,1n),read(op,xs,ys,zs,b,i,1n,same,{==})) :
          {Bool.or(X.outside(i,ys),Bool.and(K.small(i),joined(S.cell(new,0n),S.cell(new,9n),S.cell(new,2n),
            valid(sub,xs,ys,D.At{_}),r))) == goal : Bool}
        %Equal.sym(Nat,S.cell(new,0n),S.cell(old,0n),read(op,xs,ys,zs,b,i,0n,same,{==})) :
          {Bool.or(X.outside(i,ys),Bool.and(K.small(i),joined(_,S.cell(new,9n),S.cell(new,2n),c,r))) == goal : Bool}
        %Equal.sym(Nat,S.cell(new,9n),S.cell(old,9n),read(op,xs,ys,zs,b,i,9n,same,{==})) :
          {Bool.or(X.outside(i,ys),Bool.and(K.small(i),joined(S.cell(old,0n),_,S.cell(new,2n),c,r))) == goal : Bool}
        %Equal.sym(Nat,S.cell(new,2n),S.cell(old,2n),read(op,xs,ys,zs,b,i,2n,same,{==})) :
          {Bool.or(X.outside(i,ys),Bool.and(K.small(i),joined(S.cell(old,0n),S.cell(old,9n),_,c,r))) == goal : Bool}
        {==}))
    case S.Visit{+sub,+tail} D.At{+j}:
      +row = S.row_at(xs,j)
      +key : D.Cursor = D.At{D.wide(row,10n)}
      +next : D.Cursor = D.At{D.wide(row,6n)}
      +goal = valid(S.Visit{sub,tail},xs,ys,D.At{j})
      %Equal.sym(Bool,valid(sub,xs,zs,key),valid(sub,xs,ys,key),kept(sub,op,xs,ys,zs,b,key,same)) :
        {A.link(xs,j,_,valid(tail,xs,zs,next)) == goal : Bool}
      %Equal.sym(Bool,valid(tail,xs,zs,next),valid(tail,xs,ys,next),kept(tail,op,xs,ys,zs,b,next,same)) :
        {A.link(xs,j,valid(sub,xs,ys,key),_) == goal : Bool}
      {==}
    case S.Visit{_,_} D.Outside{}: {==}
    case S.Visit{_,_} D.NoFields{}: {==}
    case S.Query{S.Visit{_,_}} D.Outside{}: {==}
    case S.Query{S.Visit{_,_}} D.NoFields{}: {==}
    case S.Query{S.Query{_}} _: {==}
    case S.Query{S.NoChild{}} _: {==}
    case S.Query{S.Exhausted{}} _: {==}
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}
