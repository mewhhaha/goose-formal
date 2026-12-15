import Base
import ./Flow.bend as F

# Source order labels identify effect sites. A test and its arms have
# the same join, and loop scopes shadow the two enclosing exit targets.
type Action is Data:
  Update{}
  Call{callee: Nat}
  Escape{}
  Again{}
  Finish{}

type Block is Data:
  EmptyBlock{}
  External{entry: Nat}
  Do{pc: Nat, action: Action, rest: Block}
  Branch{pc: Nat, yes: Block, no: Block, rest: Block}
  Cycle{pc: Nat, conditional: Bool, body: Block, rest: Block}

def first(block: Block, fallback: Nat) -> Nat:
  match block:
    case EmptyBlock{}: fallback
    case External{pc}: pc
    case Do{i,a,r}: i
    case Branch{i,y,n,r}: i
    case Cycle{i,c,b,r}: i

def action(op: Action, following: Nat, stop: Nat, again: Nat) -> F.Edge:
  match op:
    case Update{}: F.Jump{following}
    case Call{proc}: F.Invoke{proc,following}
    case Escape{}: F.Jump{stop}
    case Again{}: F.Jump{again}
    case Finish{}: F.Ret{}

def test(conditional: Bool, start: Nat, after: Nat) -> F.Edge:
  match conditional:
    case True{}: F.Choose{start,after}
    case False{}: F.Jump{start}

# Pass the remaining instructions as an accumulator. Each site emits
# exactly one edge even for deeply nested alternatives.
def lower(block: Block, +after: Nat, +stop: Nat, +again: Nat, suffix: List<&2,F.Edge>) -> List<&2,F.Edge>:
  match block:
    case EmptyBlock{}: suffix
    case External{pc}: suffix
    case Do{i,op,+rest}:
      action(op,first(rest,after),stop,again) <> lower(rest,after,stop,again,suffix)
    case Branch{i,+yes,+no,+rest}:
      +join = first(rest,after)
      F.Choose{first(yes,join),first(no,join)} <>
        lower(yes,join,stop,again,lower(no,join,stop,again,lower(rest,after,stop,again,suffix)))
    case Cycle{+pc,conditional,+body,+rest}:
      +end = first(rest,after)
      test(conditional,first(body,pc),end) <>
        lower(body,pc,end,pc,lower(rest,after,stop,again,suffix))

def Linked(body: Block, after: Nat, stop: Nat, again: Nat, output: List<&2,F.Edge>) -> Type:
  {lower(body,after,stop,again,[]) == output : List<&2,F.Edge>}
