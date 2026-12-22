import Base
import ./CloneDepth.bend as L
import ./CloneRule.bend as R
import ./ImageGraph.bend as H
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizeTotal.bend as U

def valid(s: S.Schedule,m: Nat,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor,d: Nat) -> Bool:
  S.clone(s,H.shape(),H.arrays(),13n,4n,3n,4n,Nat.is_eq(m,0n),xs,ys,D.index(at),d)

def allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat,d: Nat) -> Bool:
  valid(R.plan(xs,ys),1n,xs,ys,D.At{i},d)

def Safe(s: S.Schedule,m: Nat,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor,d: Nat) -> Data:
  {valid(s,m,xs,ys,at,d) == True{} : Bool}

def Need(check: Bool,s: S.Schedule,m: Nat,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor,d: Nat) -> Data:
  {Bool.pick(Bool,check,valid(s,m,xs,ys,at,d),True{}) == True{} : Bool}

def call(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.and(A.allowed(xs,ys,i),H.allowed(xs,ys,i))

def cursor(+t: Bool,+n: Nat,+other: D.Cursor) ->
  {Bool.pick(S.Value,t,S.word(n),D.index(other)) == D.index(Bool.pick(D.Cursor,t,D.At{n},other)) : S.Value}:
  match t:
    case False{}: {==}
    case True{}: {==}

def index(+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) ->
  {S.clone_head(H.shape(),13n,4n,xs,row) == D.index(R.first(xs,row)) : S.Value}:
  +t = Nat.is_eq(S.cell(row,0n),13n)
  +n = S.cell(row,4n)
  +other = A.start(xs,row)
  %Equal.sym(S.Value,S.layout_head(H.shape(),xs,row),D.index(other),A.index(xs,row)) :
    {Bool.pick(S.Value,t,S.word(n),_) == D.index(Bool.pick(D.Cursor,t,D.At{n},other)) : S.Value}
  cursor(t,n,other)

def modes(+k: Nat) ->
  {Nat.is_eq(k,8n) == Nat.is_eq(R.mode(k),0n) : Bool}:
  match k:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n+_: {==}

def edge(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +row: List<&2,Nat>,+d: Nat) -> Bool:
  +k = S.cell(row,0n)
  +next = valid(sub,1n,xs,ys,D.At{S.cell(row,1n)},L.next(d))
  +fields = valid(S.Visit{sub,tail},R.mode(k),xs,ys,R.first(xs,row),d)
  Bool.pick(Bool,Nat.is_eq(k,5n),Bool.or(R.owner(S.cell(row,9n)),next),fields)

def ready(+sub: S.Schedule,+tail: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,
          out: {X.outside(i,ys) == False{} : Bool},ok: Safe(S.Query{S.Visit{sub,tail}},m,xs,ys,D.At{i},d)) ->
  {Bool.and(call(xs,ys,i),Bool.or(L.cut(d),edge(sub,tail,xs,ys,S.row_at(ys,i),d))) == True{} : Bool}:
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +next = valid(sub,1n,xs,ys,D.At{S.cell(row,1n)},L.next(d))
  +arr = Bool.or(R.owner(S.cell(row,9n)),next)
  +t = Nat.is_eq(k,5n)
  +skip = Nat.is_eq(R.mode(k),0n)
  +start = S.clone_head(H.shape(),13n,4n,xs,row)
  +s : S.Schedule = S.Visit{sub,tail}
  %index(xs,row) :
    {Bool.and(call(xs,ys,i),Bool.or(L.cut(d),Bool.pick(Bool,t,arr,
      S.clone(s,H.shape(),H.arrays(),13n,4n,3n,4n,skip,xs,ys,_,d)))) == True{} : Bool}
  %modes(k) :
    {Bool.and(call(xs,ys,i),Bool.or(L.cut(d),Bool.pick(Bool,t,arr,
      S.clone(s,H.shape(),H.arrays(),13n,4n,3n,4n,_,xs,ys,start,d)))) == True{} : Bool}
  %out :
    {Bool.or(_,Bool.and(call(xs,ys,i),Bool.or(L.cut(d),Bool.pick(Bool,t,arr,
      S.clone(s,H.shape(),H.arrays(),13n,4n,3n,4n,Nat.is_eq(k,8n),xs,ys,start,d))))) == True{} : Bool}
  ok

def named(+sub: S.Schedule,+tail: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,
          out: {X.outside(i,ys) == False{} : Bool},ok: Safe(S.Query{S.Visit{sub,tail}},m,xs,ys,D.At{i},d)) ->
  {call(xs,ys,i) == True{} : Bool}:
  U.left(call(xs,ys,i),Bool.or(L.cut(d),edge(sub,tail,xs,ys,S.row_at(ys,i),d)),ready(sub,tail,m,xs,ys,i,d,out,ok))

def follow(+sub: S.Schedule,+tail: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,
           out: {X.outside(i,ys) == False{} : Bool},ok: Safe(S.Query{S.Visit{sub,tail}},m,xs,ys,D.At{i},d)) ->
  {Bool.or(L.cut(d),edge(sub,tail,xs,ys,S.row_at(ys,i),d)) == True{} : Bool}:
  U.right(call(xs,ys,i),Bool.or(L.cut(d),edge(sub,tail,xs,ys,S.row_at(ys,i),d)),ready(sub,tail,m,xs,ys,i,d,out,ok))

def active(+m: Nat) -> {Bool.not(Nat.is_eq(m,0n)) == Nat.is_ne(m,0n) : Bool}:
  match m:
    case 0n: {==}
    case 1n+_: {==}

def links(+sub: S.Schedule,+tail: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +j: Nat,+d: Nat,live: {D.nonnegative(j) == True{} : Bool},ok: Safe(S.Visit{sub,tail},m,xs,ys,D.At{j},d)) ->
  {Bool.and(Nat.is_lt(j,S.rows(xs)),Bool.and(
    Bool.pick(Bool,R.active(m,S.row_at(xs,j)),valid(sub,1n,xs,ys,D.At{D.wide(S.row_at(xs,j),10n)},L.next(d)),True{}),
    valid(tail,m,xs,ys,D.At{D.wide(S.row_at(xs,j),6n)},d))) == True{} : Bool}:
  +r = S.row_at(xs,j)
  +key = valid(sub,1n,xs,ys,D.At{D.wide(r,10n)},L.next(d))
  +next = valid(tail,m,xs,ys,D.At{D.wide(r,6n)},d)
  +flag = Bool.or(Bool.not(Nat.is_eq(m,0n)),D.active(r))
  +inrow = Nat.is_lt(j,S.rows(xs))
  %active(m) :
    {Bool.and(inrow,Bool.and(Bool.pick(Bool,Bool.or(_,D.active(r)),key,True{}),next)) == True{} : Bool}
  %live : {Bool.pick(Bool,_,Bool.and(inrow,Bool.and(Bool.pick(Bool,flag,key,True{}),next)),True{}) == True{} : Bool}
  ok
