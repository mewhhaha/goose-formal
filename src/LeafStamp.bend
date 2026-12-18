import Base
import ./Product.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

# Each activation owns a block of 2^32 stamps. The source checks
# the intermediate product before it adds the recursion epoch.
def base(+a: Nat) -> Nat:
  S.multiply(64n,a,S.factor(a,32n))

def fits(+a: Nat) -> Bool:
  S.product_fits(a,S.factor(a,32n))

def stamp(a: Nat,epoch: Nat) -> Nat:
  S.sum(64n,base(a),epoch)

def valid(inside: Bool,+a: Nat,epoch: Nat) -> S.Value:
  S.choose(S.bit(inside),P.input(fits(a),base(a),epoch),S.bit(False{}))

def compare(inside: Bool,cell: Nat,v: S.Value) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(cell)),v)

def selected(+inside: Bool,+cell: Nat,+ok: Bool,+x: Nat,+e: Nat,
             valid: T.Active(S.choose(S.bit(inside),P.input(ok,x,e),S.bit(False{})))) ->
  {compare(inside,cell,P.term(ok,x,e)) == S.bit(Nat.is_eq(cell,S.sum(64n,x,e))) : S.Value}:
  match inside:
    case True{}:
      +v = P.term(ok,x,e)
      +s = S.sum(64n,x,e)
      %Equal.sym(S.Value,v,S.word(s),P.combine(ok,x,e,valid)) :
        {compare(True{},cell,_) == S.bit(Nat.is_eq(cell,s)) : S.Value}
      {==}
    case False{}: match valid:

def answer(+x: S.Value,+b: Bool,p: {x == S.bit(b) : S.Value}) ->
  {S.predicate(x) == Some{b} : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,x,S.bit(b),p) : {S.predicate(_) == Some{b} : Maybe<&2,Bool>}
  {==}

def loaded(+order: Cmp,+cell: Nat,+v: Nat) ->
  {Q.load(1n,order,S.bit(Nat.is_eq(cell,v))) == compare(Cmp.is_lt(order),cell,S.word(v)) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}
