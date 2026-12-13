import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def guarded(+active: Bool, +inside: Bool, +token: List<&2,Nat>,
  ok: {Laws.allowed(active,inside) == S.bit(True{}) : S.Value}) ->
  {S.predicate(Q.source(Laws.rule(active,token),inside,S.Exact{})) ==
    Some{Q.matches(Laws.rule(active,token))} : Maybe<&2,Bool>}:
  match active:
    case False{}:
      {==}
    case True{}:
      Q.permitted(Laws.rule(True{},token),inside,ok)

def Laws.fatal_eof(at,end,xs,ok):
  +xs = xs
  +at = at
  guarded(Cmp.is_lt(Z.compare(at,end)),Nat.is_lt(at,S.rows(xs)),S.row_at(xs,at),ok)

def Safety.total(at,end,xs,ok):
  +xs = xs
  +at = at
  +end = end
  (Laws.answer(at,end,xs),Laws.fatal_eof(at,end,xs,ok))

def Safety.satisfiable():
  (0n,(1n,(Nil{} <> Nil{},{==})))
