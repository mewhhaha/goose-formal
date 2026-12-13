import Base
import ./Semantics.bend as S
import ./Query.bend as Q
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def test(x: Bool, y: Bool, a: List<&2,Nat>, b: List<&2,Nat>, +key: Nat, p: S.Policy) -> S.Value:
  S.binary(S.Eq{},p,S.within(x,S.word(S.cell(a,key))),S.within(y,S.word(S.cell(b,key))))

def compare(+x: Bool, +y: Bool, +a: List<&2,Nat>, +b: List<&2,Nat>, +p: S.Policy) -> S.Value:
  S.binary(S.And{},p,test(x,y,a,b,1n,p),test(x,y,a,b,0n,p))

def truth(v: S.Value) -> Type:
  match v:
    case S.Good{S.Bit{True{}}}:
      Unit
    case _:
      Empty

def impossible(e: {S.bit(False{}) == S.bit(True{}) : S.Value}) -> Empty:
  %Equal.sym(S.Value,S.bit(False{}),S.bit(True{}),e) : truth(_)
  Unit{}

def decide(+l: Bool, +r: Bool, +x: Bool, +y: Bool, +a: List<&2,Nat>, +b: List<&2,Nat>,
  valid: {Laws.allowed(l,r,x,y) == S.bit(True{}) : S.Value}) ->
  {S.predicate(S.choose(Laws.missing(l,r),S.bit(False{}),compare(x,y,a,b,S.Exact{}))) ==
    Some{Laws.same(l,r,a,b)} : Maybe<&2,Bool>}:
  match l r x y:
    case True{} _ _ _:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} False{} _:
      Empty.absurd({None{} == Some{Laws.equal(a,b)} : Maybe<&2,Bool>},impossible(valid))
    case False{} False{} True{} False{}:
      Empty.absurd({None{} == Some{Laws.equal(a,b)} : Maybe<&2,Bool>},impossible(valid))
    case False{} False{} True{} True{}:
      +h = Nat.is_eq(S.cell(a,1n),S.cell(b,1n))
      +t = Nat.is_eq(S.cell(a,0n),S.cell(b,0n))
      %Equal.sym(S.Value,S.binary(S.And{},S.Exact{},S.bit(h),S.bit(t)),
        S.bit(Bool.and(h,t)),Q.conjunction(h,t)) :
        {S.predicate(_) == Some{Bool.and(h,t)} : Maybe<&2,Bool>}
      {==}

def Laws.same_destination(xs,a,b,valid):
  +xs = xs
  +a = a
  +b = b
  +size = S.rows(xs)
  decide(Laws.absent(a),Laws.absent(b),Nat.is_lt(a,size),Nat.is_lt(b,size),
    S.row_at(xs,a),S.row_at(xs,b),valid)

def Safety.total(xs,a,b,valid):
  +xs = xs
  +a = a
  +b = b
  (Laws.answer(xs,a,b),Laws.same_destination(xs,a,b,valid))

def Safety.satisfiable():
  (Nil{} <> Nil{}, (0n, (0n, {==})))
