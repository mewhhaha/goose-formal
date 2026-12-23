import Base
import ./CloneCases.bend as A
import ./ImageTypeRule.bend as X
import ./PrefixRule.bend as R
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeTotal.bend as T

# Read the rule one case at a time. The scan stays a parameter.
def fields(s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> R.Fields():
  +s = s
  +ys => +at => R.run(S.Visit{A.head(s),A.tail(s)},S.Exact{},xs,ys,at)

def body(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,walk: R.Fields()) -> X.Reply:
  R.commit(i,R.after(xs,i,X.classify(xs,ys,i,S.Exact{}),walk))

def opened(+n: Nat,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {R.run(S.schedule(1n+n,1n+m),S.Exact{},xs,ys,D.At{i}) ==
    R.query(S.Exact{},xs,ys,i,fields(S.schedule(1n+n,1n+m),xs)) : X.Reply}:
  {==}

def skipped(+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: X.Reply,out: {X.outside(i,ys) == True{} : Bool}) ->
  {Bool.pick(X.Reply,X.outside(i,ys),X.Flagged{False{},ys},r) == X.Flagged{False{},ys} : X.Reply}:
  %Equal.sym(Bool,X.outside(i,ys),True{},out) :
    {Bool.pick(X.Reply,_,X.Flagged{False{},ys},r) == X.Flagged{False{},ys} : X.Reply}
  {==}

def selected(+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: X.Reply,+hit: Maybe<&2,D.Class>,
             inside: {X.outside(i,ys) == False{} : Bool},valid: A.Valid(ys,i),
             cached: {R.lookup(ys,i) == hit : Maybe<&2,D.Class>}) ->
  {Bool.pick(X.Reply,X.outside(i,ys),X.Flagged{False{},ys},
    Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)),X.select(ys,R.lookup(ys,i),r),X.Failed{})) ==
    X.select(ys,hit,r) : X.Reply}:
  +key = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i))
  +actual = X.select(ys,R.lookup(ys,i),r)
  +goal = X.select(ys,hit,r)
  %Equal.sym(Bool,X.outside(i,ys),False{},inside) :
    {Bool.pick(X.Reply,_,X.Flagged{False{},ys},Bool.pick(X.Reply,key,actual,X.Failed{})) == goal : X.Reply}
  %Equal.sym(Bool,key,True{},valid) : {Bool.pick(X.Reply,_,actual,X.Failed{}) == goal : X.Reply}
  %cached : {actual == X.select(ys,_,r) : X.Reply}
  {==}

# A smaller size class ends the query before any member is read.
def small(+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: D.Reply,+c: D.Class,+zs: List<&2,List<&2,Nat>>,walk: R.Fields(),
          sized: {r == D.Sized{c,zs} : D.Reply},below: {Nat.is_eq(D.size(c),2n) == False{} : Bool}) ->
  {R.after(xs,i,r,walk) == X.Flagged{False{},zs} : X.Reply}:
  match c:
    case D.Class0{}:
      %Equal.sym(D.Reply,r,D.Sized{D.Class0{},zs},sized) : {R.after(xs,i,_,walk) == X.Flagged{False{},zs} : X.Reply}
      {==}
    case D.Class1{}:
      %Equal.sym(D.Reply,r,D.Sized{D.Class1{},zs},sized) : {R.after(xs,i,_,walk) == X.Flagged{False{},zs} : X.Reply}
      {==}
    case D.Class2{}:
      T.impossible({R.after(xs,i,r,walk) == X.Flagged{False{},zs} : X.Reply},Equal.sym(Bool,True{},False{},below))
