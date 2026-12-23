import Base
import ./LAWS.bend as L
import ./PairWrites.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

def bounds(+a: Bool, +b: Bool, +c: Bool,
           ok: {S.choose(S.bit(a),S.choose(S.bit(b),S.bit(c),S.bit(False{})),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {a == True{} : Bool} & ({b == True{} : Bool} & {c == True{} : Bool}):
  match a:
    case True{}: ({==},P.both(b,c,ok))
    case False{}: Empty.absurd({False{} == True{} : Bool} & ({b == True{} : Bool} & {c == True{} : Bool}),T.yes(S.bit(False{}),ok))

def L.release(xs,ys,ks,last,k,i,x,y,ok):
  +xs = xs
  +ys = ys
  +ks = ks
  +k = k
  +i = i
  +j = P.group(i)
  P.release_result(ks,k,xs,ys,i,j,x,y,
    bounds(Nat.is_lt(k,S.rows(ks)),Nat.is_lt(i,S.rows(xs)),Nat.is_lt(j,S.rows(ys)),ok),
    S.Field{2n,S.Table{ks},S.Field{3n,S.Word{i},S.EmptyRecord{}}})

def Safety.total(xs,ys,ks,last,k,i,x,y,ok):
  +xs = xs
  +ys = ys
  +ks = ks
  +k = k
  +i = i
  +x = x
  +y = y
  (P.owner(P.edited(P.Clear{},xs,i,x),
    P.kept(Nat.is_eq(P.cell(P.edited(P.Clear{},xs,i,x),i),0n),P.plain(ks,k),P.edited(P.Clear{},ys,P.group(i),y),ys),
    S.Field{2n,S.Table{ks},S.Field{3n,S.Word{i},S.EmptyRecord{}}}),
   L.release(xs,ys,ks,last,k,i,x,y,ok))

def Safety.satisfiable():
  ([[3n]],([[1n]],([[0n,0n,0n]],(0n,(0n,(0n,(1n,(1n,{==}))))))))
