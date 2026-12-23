import Base
import ./Guards.bend as G

# A run is a series of steps with arbitrary effects. A state includes the
# point in the program. ok holds where the next step does not index an
# array, or where its index is below the length.
def run(~ok: Nat -> Bool, ~step: Nat -> G.Exit, count: Nat, +skip: Bool, r: G.Exit) -> G.Exit:
  match count:
    case 0n: r
    case 1n+ +k:
      match r:
        case G.Next{+s}: run(~ok,~step,k,skip,G.then(G.guard(Bool.or(skip,ok(s)),s),t => step(t)))
        case G.Bounds{s}: G.Bounds{s}
        case G.Stopped{s}: G.Stopped{s}

# facts holds in a state where everything the checker knows at that
# point is true. Nothing is claimed about a run that has ended.
def kept(~facts: Nat -> Bool, r: G.Exit) -> Bool:
  match r:
    case G.Next{s}: facts(s)
    case G.Bounds{_}: True{}
    case G.Stopped{_}: True{}

def implies(a: Bool, b: Bool) -> Bool:
  Bool.or(Bool.not(a),b)

# In every state that the run reaches, the facts put the index below the
# length and the next step keeps the facts.
def sound(~ok: Nat -> Bool, ~step: Nat -> G.Exit, ~facts: Nat -> Bool, count: Nat, r: G.Exit) -> Bool:
  match count:
    case 0n: True{}
    case 1n+ +k:
      match r:
        case G.Next{+s}: Bool.and(implies(facts(s),Bool.and(ok(s),kept(~facts,step(s)))),sound(~ok,~step,~facts,k,step(s)))
        case G.Bounds{_}: True{}
        case G.Stopped{_}: True{}

def left(a: Bool, +b: Bool, both: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: both

def right(a: Bool, +b: Bool, both: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a b:
    case True{} _: both
    case False{} True{}: {==}
    case False{} False{}: both

def use(a: Bool, +b: Bool, here: {a == True{} : Bool}, rule: {implies(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a b:
    case True{} _: rule
    case False{} True{}: {==}
    case False{} False{}: here

def Same(~ok: Nat -> Bool, ~step: Nat -> G.Exit, +count: Nat, +r: G.Exit) -> Type:
  {run(~ok,~step,count,False{},r) == run(~ok,~step,count,True{},r) : G.Exit}

# If the facts hold at the start and the rules above are sound, removing
# the checks changes no run of any length.
def flow(~ok: Nat -> Bool, ~step: Nat -> G.Exit, ~facts: Nat -> Bool, +count: Nat, +r: G.Exit,
         start: {kept(~facts,r) == True{} : Bool}, +rules: {sound(~ok,~step,~facts,count,r) == True{} : Bool}) ->
  Same(~ok,~step,count,r):
  match count r:
    case 0n _: {==}
    case 1n+_ G.Bounds{_}: {==}
    case 1n+_ G.Stopped{_}: {==}
    case 1n+k G.Next{s}:
      +next = kept(~facts,step(s))
      +rest = sound(~ok,~step,~facts,k,step(s))
      +both = use(facts(s),Bool.and(ok(s),next),start,left(implies(facts(s),Bool.and(ok(s),next)),rest,rules))
      %Equal.sym(Bool,ok(s),True{},left(ok(s),next,both)) :
        {run(~ok,~step,k,False{},G.then(G.guard(_,s),t => step(t))) == run(~ok,~step,k,True{},step(s)) : G.Exit}
      flow(~ok,~step,~facts,k,step(s),right(ok(s),next,both),
           right(implies(facts(s),Bool.and(ok(s),next)),rest,rules))

# How the facts change. An index at or above zero is a natural number,
# and True on the left means that the test is known to hold.
def Holds(known: Bool, goal: Bool) -> Type:
  match known:
    case True{}: {goal == True{} : Bool}
    case False{}: Unit

def Chain(+x: Nat, +y: Nat, +z: Nat) -> Type:
  Holds(Bool.and(Nat.is_lt(x,y),Nat.is_le(y,z)),Nat.is_lt(x,z))

def nothing(b: Bool, +goal: Bool) -> Holds(Bool.and(b,False{}),goal):
  match b:
    case True{}: Unit{}
    case False{}: Unit{}

def first(b: Bool) -> Holds(b,True{}):
  match b:
    case True{}: {==}
    case False{}: Unit{}

def chain(+x: Nat, +y: Nat, +z: Nat) -> Chain(x,y,z):
  match x y z:
    case 0n 0n _: Unit{}
    case 1n+_ 0n _: Unit{}
    case 0n 1n+_ 0n: Unit{}
    case 1n+a 1n+b 0n: nothing(Nat.is_lt(a,b),False{})
    case 0n 1n+b 1n+c: first(Nat.is_le(b,c))
    case 1n+a 1n+b 1n+c: chain(a,b,c)

def Under(+x: Nat, +y: Nat, +z: Nat) -> Type:
  Holds(Bool.and(Nat.is_le(x,y),Nat.is_lt(y,z)),Nat.is_lt(x,z))

def under(+x: Nat, +y: Nat, +z: Nat) -> Under(x,y,z):
  match x y z:
    case 0n 0n 0n: Unit{}
    case 0n 0n 1n+_: {==}
    case 0n 1n+_ 0n: Unit{}
    case 0n 1n+b 1n+c: first(Nat.is_lt(b,c))
    case 1n+_ 0n _: Unit{}
    case 1n+a 1n+b 0n: nothing(Nat.is_le(a,b),False{})
    case 1n+a 1n+b 1n+c: under(a,b,c)

# x < n and x + 1 <= n say the same, which covers a step either way.
def Step(+x: Nat, +n: Nat) -> Type:
  {Nat.is_lt(x,n) == Nat.is_le(1n+x,n) : Bool}

def step(+x: Nat, +n: Nat) -> Step(x,n):
  match x n:
    case 0n 0n: {==}
    case 0n 1n+k: G.zero(k)
    case 1n+_ 0n: {==}
    case 1n+a 1n+b: step(a,b)

def Grow(+x: Nat, +n: Nat, +more: Nat) -> Type:
  Holds(Nat.is_lt(x,n),Nat.is_lt(x,Nat.add(n,more)))

def grow(+x: Nat, +n: Nat, +more: Nat) -> Grow(x,n,more):
  match x n:
    case 0n 0n: Unit{}
    case 0n 1n+_: {==}
    case 1n+_ 0n: Unit{}
    case 1n+a 1n+b: grow(a,b,more)
