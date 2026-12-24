import Base
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./Signed.bend as Q
import ./SizeRoot.bend as O
import ./SizeTotal.bend as J
import ./StorageGraph.bend as H
import ./TailAgree.bend as T
import ./TailRule.bend as U

# The root test of root_struct_type, for the source and for the model.
def decided(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,
           live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},sign: {Cmp.is_lt(Q.compare(i,0n)) == False{} : Bool}) ->
  {S.choose(S.bit(Cmp.is_lt(Q.compare(i,0n))),S.bit(False{}),O.check(xs,ys,i,Nat.is_lt(i,S.rows(ys)))) == T.rooted(xs,S.row_at(ys,i)) : S.Value}:
  %Equal.sym(Bool,Cmp.is_lt(Q.compare(i,0n)),False{},sign) :
    {S.choose(S.bit(_),S.bit(False{}),O.check(xs,ys,i,Nat.is_lt(i,S.rows(ys)))) == T.rooted(xs,S.row_at(ys,i)) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},live) : {O.check(xs,ys,i,_) == T.rooted(xs,S.row_at(ys,i)) : S.Value}
  O.lookup(xs,ys,i,True{})

def positive(+a: Bool,+b: Bool,out: {Bool.or(a,b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: J.impossible({True{} == False{} : Bool},Equal.sym(Bool,True{},False{},out))

def rooted(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+inside: {X.outside(i,ys) == False{} : Bool}) ->
  {S.choose(S.bit(Cmp.is_lt(Q.compare(i,0n))),S.bit(False{}),O.check(xs,ys,i,Nat.is_lt(i,S.rows(ys)))) == T.rooted(xs,S.row_at(ys,i)) : S.Value}:
  decided(xs,ys,i,H.inside(i,ys,inside),positive(Cmp.is_lt(Q.compare(i,0n)),Cmp.is_ge(Q.compare(i,S.rows(ys))),inside))
