import Base
import ./Semantics.bend as S
import ./TypeRow.bend as R
import ./ArrayDecision.bend as D

def either(x: S.Value, y: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},x,y)

def checks(a: Bool, b: Bool, c: Bool, d: Bool) -> S.Value:
  either(either(either(S.bit(a),S.bit(b)),S.bit(c)),S.bit(d))

def extra(flag: Bool, same: Bool, test: S.Value) -> S.Value:
  match flag:
    case True{}: either(test,S.bit(same))
    case False{}: test

def allowed(+flag: Bool, +a: Bool, +b: Bool, +c: Bool, +d: Bool, +x: Bool, +y: Bool, +same: Bool,
            +out: Bool, f: @+u:Bool -> @+v:Bool -> S.Value,
            lhs: R.Legal(a,c,x), rhs: R.Legal(b,d,y), ok: {f(True{},True{}) == S.bit(out) : S.Value}) ->
  {S.choose(extra(flag,same,checks(a,b,c,d)),S.bit(False{}),f(x,y)) ==
   S.bit(Bool.pick(Bool,D.reject(a,b,c,d,Bool.and(flag,same)),False{},out)) : S.Value}:
  match flag a b c d x y:
    case True{} True{} _ _ _ _ _: {==}
    case True{} False{} True{} _ _ _ _: {==}
    case True{} False{} False{} True{} _ _ _: {==}
    case True{} False{} False{} False{} True{} _ _: {==}
    case False{} True{} _ _ _ _ _: {==}
    case False{} False{} True{} _ _ _ _: {==}
    case False{} False{} False{} True{} _ _ _: {==}
    case False{} False{} False{} False{} True{} _ _: {==}
    case _ False{} False{} False{} False{} False{} _:
      match lhs:
    case _ False{} False{} False{} False{} True{} False{}:
      match rhs:
    case False{} False{} False{} False{} False{} True{} True{}: ok
    case True{} False{} False{} False{} False{} True{} True{}:
      match same:
        case True{}: {==}
        case False{}: ok

def guard(+n: Nat, +i: Nat, +j: Nat, +flag: Bool, +out: Bool,
          f: @+u:Bool -> @+v:Bool -> S.Value, ok: {f(True{},True{}) == S.bit(out) : S.Value}) ->
  {S.choose(extra(flag,Nat.is_eq(i,j),checks(R.negative(i),R.negative(j),R.past(i,n),R.past(j,n))),
            S.bit(False{}),f(Nat.is_lt(i,n),Nat.is_lt(j,n))) ==
   S.bit(D.permit(n,i,j,Bool.and(flag,Nat.is_eq(i,j)),out)) : S.Value}:
  allowed(flag,R.negative(i),R.negative(j),R.past(i,n),R.past(j,n),Nat.is_lt(i,n),Nat.is_lt(j,n),
    Nat.is_eq(i,j),out,f,R.legal(i,n),R.legal(j,n),ok)
