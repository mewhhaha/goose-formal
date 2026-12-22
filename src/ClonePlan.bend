import Base
import ./Semantics.bend as S

# Every query needs a first visit to supply its direct array child,
# including when the immutable link table has zero rows.
def valid(s: S.Schedule,q: Bool) -> Bool:
  match s q:
    case S.NoChild{} True{}: True{}
    case S.Exhausted{} False{}: True{}
    case S.Query{S.Visit{sub,tail}} True{}: valid(S.Visit{sub,tail},False{})
    case S.Visit{sub,tail} False{}: Bool.and(valid(sub,True{}),valid(tail,False{}))
    case _ _: False{}

def passes(n: Nat,+s: S.Schedule,+ok: {valid(s,True{}) == True{} : Bool}) ->
  {valid(S.passes(n,s),False{}) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++k:
      %Equal.sym(Bool,valid(s,True{}),True{},ok) :
        {Bool.and(_,valid(S.passes(k,s),False{})) == True{} : Bool}
      passes(k,s,ok)

def schedule(depth: Nat,+n: Nat) ->
  {valid(S.schedule(depth,1n+n),True{}) == True{} : Bool}:
  match depth:
    case 0n: {==}
    case 1n++k: passes(1n+n,S.schedule(k,1n+n),schedule(k,n))
