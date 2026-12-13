import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def valid(+negative: Bool, x: Nat) ->
  {Cmp.is_ge(Z.order(negative, False{}, x, 0n)) == Bool.not(negative) : Bool}:
  match negative x:
    case True{} _:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n+n:
      {==}

def logic(same: Bool, good: Bool, older: Bool, refs: Bool, live: Bool) ->
  {S.predicate(Laws.condition(same,good,older,refs,live,S.Exact{})) ==
    Some{Laws.accept(same,good,older,refs,live)} : Maybe<&2, Bool>}:
  match same good older refs:
    case True{} _ _ _:
      {==}
    case False{} False{} _ _:
      {==}
    case False{} True{} False{} _:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}

def Laws.global_epoch(now, refs, live, settled, prev_refs, prev_live, dep):
  +settled = settled
  +dep = dep
  +a = Nat.is_eq(dep,now)
  +b = Nat.is_eq(dep,settled)
  +c = Nat.is_eq(refs,prev_refs)
  +d = Nat.is_eq(live,prev_live)
  +n = Z.high(63n,settled)
  %valid(n,settled) :
    {S.predicate(Laws.condition(a,Cmp.is_ge(Z.order(n,False{},settled,0n)),b,c,d,S.Exact{})) ==
      Some{Laws.accept(a,_,b,c,d)} : Maybe<&2, Bool>}
  logic(a,Cmp.is_ge(Z.order(n,False{},settled,0n)),b,c,d)

def Safety.total(now, refs, live, settled, prev_refs, prev_live, dep):
  (Laws.expected(now,refs,live,settled,prev_refs,prev_live,dep),
    Laws.global_epoch(now,refs,live,settled,prev_refs,prev_live,dep))
