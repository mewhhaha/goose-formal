import Base
import ./PROOF.bend as User
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Target.bend as Target
import ./Semantics.bend as S

def checked(+order: Cmp,+v: S.Atom) ->
  {S.choose(S.bit(Cmp.is_ge(order)), S.Fault{},
     S.choose(S.bit(Cmp.is_lt(order)),S.Good{v},S.Fault{})) ==
    S.within(Cmp.is_lt(order),S.Good{v}) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def Target.execution(xs,a,b,i,skip,r,s,d,m):
  match skip:
    case True{}: {==}
    case False{}:
      +xs = xs
      +i = i
      +a = a
      +b = b
      +v = L.state(S.cell(S.row_at(xs,i),0n),b)
      +order = Nat.cmp(i,S.rows(xs))
      +actual = S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
        S.choose(S.bit(Cmp.is_lt(order)),S.Good{v},S.Fault{}))
      +answer = L.result(xs,a,b,i,False{})
      +body = Model.run(xs,a,b,i,False{})
      Equal.trans(S.Value,actual,answer,body,checked(order,v),
        Equal.sym(S.Value,body,answer,L.remember(xs,a,b,i,False{})))
