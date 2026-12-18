import Base
import ./Semantics.bend as S
import ./ScheduleOrder.bend as O

# A query uses one type level and starts a fresh scan. Its first
# visit carries both the direct element call and the field budget.
def shape(s: S.Schedule,query: Bool,d: Nat,n: Nat,+links: Nat) -> Bool:
  match s query d n:
    case S.NoChild{} True{} 0n _: True{}
    case S.Exhausted{} False{} _ 0n: True{}
    case S.Query{S.Visit{sub,rest}} True{} 1n++d _:
      Bool.and(shape(sub,True{},d,0n,links),shape(rest,False{},d,links,links))
    case S.Visit{sub,rest} False{} +d 1n+n:
      Bool.and(shape(sub,True{},d,0n,links),shape(rest,False{},d,n,links))
    case _ _ _ _: False{}

def scan(+s: S.Schedule,+d: Nat,+n: Nat,+links: Nat,+ok: {shape(s,True{},d,0n,links) == True{} : Bool}) ->
  {shape(S.passes(n,s),False{},d,n,links) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++n:
      O.both(shape(s,True{},d,0n,links),shape(S.passes(n,s),False{},d,n,links),ok,scan(s,d,n,links,ok))

def full(+d: Nat,+links: Nat) ->
  {shape(S.schedule(d,1n+links),True{},d,0n,links) == True{} : Bool}:
  match d:
    case 0n: {==}
    case 1n++d:
      +s = S.schedule(d,1n+links)
      +ok = full(d,links)
      O.both(shape(s,True{},d,0n,links),shape(S.passes(links,s),False{},d,links,links),
        ok,scan(s,d,links,links,ok))
