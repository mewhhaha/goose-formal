import Base
import ./Bounds.bend as B
import ./Semantics.bend as S

# Each branch of a schedule has a separate induction hypothesis, even
# when its child schedule is shared with the following field.
def valid(s: S.Schedule,query: Bool) -> Bool:
  match s query:
    case S.NoChild{} True{}: True{}
    case S.Exhausted{} False{}: True{}
    case S.Query{fields} True{}: valid(fields,False{})
    case S.Visit{sub,rest} False{}: Bool.and(valid(sub,True{}),valid(rest,False{}))
    case _ _: False{}

def passes(n: Nat,+child: S.Schedule,+ok: {valid(child,True{}) == True{} : Bool}) ->
  {valid(S.passes(n,child),False{}) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+n:
      +n = n
      %Equal.sym(Bool,valid(child,True{}),True{},ok) :
        {Bool.and(_,valid(S.passes(n,child),False{})) == True{} : Bool}
      passes(n,child,ok)

def schedule(depth: Nat,+links: Nat) ->
  {valid(S.schedule(depth,links),True{}) == True{} : Bool}:
  match depth:
    case 0n: {==}
    case 1n++n: passes(links,S.schedule(n,links),schedule(n,links))

def impossible(eq: {False{} == True{} : Bool}) -> Empty:
  %Equal.sym(Bool,False{},True{},eq) : B.Truth(_)
  Unit{}

def absurd(-A: Type,bad: Empty) -> A:
  match bad:

def both(a: Bool,b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) ->
  {a == True{} : Bool} & {b == True{} : Bool}:
  match a:
    case True{}: ({==},ok)
    case False{}:
      absurd({False{} == True{} : Bool} & {b == True{} : Bool},impossible(ok))

def head(+a: Bool,+b: Bool,pair: {a == True{} : Bool} & {b == True{} : Bool}) ->
  {a == True{} : Bool}:
  (x,y) = pair
  x

def tail(+a: Bool,+b: Bool,pair: {a == True{} : Bool} & {b == True{} : Bool}) ->
  {b == True{} : Bool}:
  (x,y) = pair
  y
