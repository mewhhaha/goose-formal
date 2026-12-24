import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageGraph.bend as H
import ./TailGraph.bend as E
import ./TailRoot.bend as R
import ./TailRule.bend as U
import ./TailSafety.bend as F
import ./TailTotal.bend as V
import ./Token.bend as K

def outside(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,out: {X.outside(i,ys) == True{} : Bool}) ->
  {U.run(1n+n,U.Plain{S.Exact{}},xs,ys,i) == X.Flagged{False{},ys} : X.Reply}:
  +rest = Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)),
    X.select(ys,U.lookup(ys,i),U.commit(i,U.choose(U.Plain{S.Exact{}},xs,ys,i,+zs => +k => U.run(n,U.Plain{S.Exact{}},xs,zs,k)))),X.Failed{})
  %Equal.sym(Bool,X.outside(i,ys),True{},out) : {Bool.pick(X.Reply,_,X.Flagged{False{},ys},rest) == X.Flagged{False{},ys} : X.Reply}
  {==}

def cached(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+c: D.Class,+inside: {X.outside(i,ys) == False{} : Bool},
           narrow: {D.valid_key(S.Exact{},i) == True{} : Bool},hit: {U.lookup(ys,i) == Some{c} : Maybe<&2,D.Class>}) ->
  {U.run(1n+n,U.Plain{S.Exact{}},xs,ys,i) == X.Flagged{Nat.is_eq(D.size(c),1n),ys} : X.Reply}:
  +miss = U.commit(i,U.choose(U.Plain{S.Exact{}},xs,ys,i,+zs => +k => U.run(n,U.Plain{S.Exact{}},xs,zs,k)))
  +live = Nat.is_lt(i,S.rows(ys))
  +fits = D.valid_key(S.Exact{},i)
  +old = U.lookup(ys,i)
  +goal : X.Reply = X.Flagged{Nat.is_eq(D.size(c),1n),ys}
  %Equal.sym(Bool,X.outside(i,ys),False{},inside) :
    {Bool.pick(X.Reply,_,X.Flagged{False{},ys},Bool.pick(X.Reply,Bool.and(live,fits),X.select(ys,old,miss),X.Failed{})) == goal : X.Reply}
  %Equal.sym(Bool,live,True{},H.inside(i,ys,inside)) :
    {Bool.pick(X.Reply,Bool.and(_,fits),X.select(ys,old,miss),X.Failed{}) == goal : X.Reply}
  %Equal.sym(Bool,fits,True{},narrow) : {Bool.pick(X.Reply,_,X.select(ys,old,miss),X.Failed{}) == goal : X.Reply}
  %Equal.sym(Maybe<&2,D.Class>,old,Some{c},hit) : {X.select(ys,_,miss) == goal : X.Reply}
  {==}

# The condition as the entry check evaluates it.
def entered(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {E.allowed(xs,ys,S.bits64(id)) == True{} : Bool}:
  +b = E.allowed(xs,ys,S.bits64(id))
  K.enabled(True{},b,K.yes(S.bit(b),ok))

def success(+xs: U.Rows(),+ys: U.Rows(),+r: X.Reply,good: V.Good(xs,ys,r)) -> T.Success(r):
  match r:
    case X.Failed{}: good
    case X.Flagged{_,_}: Unit{}

def total(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ok: {E.allowed(xs,ys,i) == True{} : Bool}) -> T.Success(U.run(1n+S.rows(ys),U.Plain{S.Exact{}},xs,ys,i)):
  %R.allowed(xs,ys,i,ok) : T.Success(_)
  success(xs,ys,U.run(1n+S.rows(ys),U.Checked{},xs,ys,i),F.total(xs,ys,i,ok))
