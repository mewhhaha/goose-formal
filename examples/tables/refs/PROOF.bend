import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

# Every negative sentinel short-circuits the first access. For any
# other index the entry condition establishes that the row exists.
def classify(+sign: Cmp, +inside: Bool, +row: List<&2,Nat>,
  valid: {Q.allowed(sign,inside) == S.bit(True{}) : S.Value}) ->
  {S.predicate(Q.source(Laws.rule(Cmp.is_ge(sign),row),inside,S.Exact{})) ==
    Some{Q.matches(Laws.rule(Cmp.is_ge(sign),row))} : Maybe<&2,Bool>}:
  match sign:
    case LT{}:
      {==}
    case EQ{}:
      Q.permitted(Laws.rule(True{},row),inside,valid)
    case GT{}:
      Q.permitted(Laws.rule(True{},row),inside,valid)

def Laws.classify(data,id,valid):
  +data = data
  +id = id
  classify(Z.compare(id,0n),Nat.is_lt(id,S.rows(data)),S.row_at(data,id),valid)

def Safety.total(data,id,valid):
  +data = data
  +id = id
  (Q.matches(Laws.rule(Cmp.is_ge(Z.compare(id,0n)),S.row_at(data,id))),
    Laws.classify(data,id,valid))

def Safety.satisfiable():
  (Nil{} <> Nil{}, (0n, {==}))
