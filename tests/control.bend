import Base
import ./Flow.bend as F
import ./Programs.bend as P
import ./Signed.bend as Z

# A continuation restores its saved locals and appends the callee's
# result by summing the two abstract counters. Missing locals are zero.
def head(xs: List<&2,Nat>) -> Nat:
  match xs:
    case Nil{}: 0n
    case h <> t: h

def merge(old: List<&2,Nat>, xs: List<&2,Nat>) -> List<&2,Nat>:
  [Nat.add(head(old),head(xs))]

# parse_expr_list takes the no-progress arm. Link parse_link and
# parse_error to two abstract effects with distinguishable results.
def parser(proc: Nat, pc: Nat) -> Maybe<&2,F.Edge>:
  match proc:
    case 0n: F.link(F.lookup(P.parser(),pc),[1n,2n])
    case 1n+n: Some{F.Ret{}}

def parse_effect(proc: Nat, pc: Nat, xs: List<&2,Nat>) -> F.Change:
  match proc pc:
    case 0n 5n: F.Update{False{},[]}
    case 0n 7n: F.Update{False{},[]}
    case 0n _: F.Update{True{},xs}
    case 1n _: F.Update{False{},[1n]}
    case 2n+n _: F.Update{False{},[10n]}

def parse_next(s: F.State) -> F.State:
  F.step(~parser,~parse_effect,~merge,s)

def parser_exit() ->
  {F.run(~parse_next,12n,F.Live{0n,0n,[0n],F.Top{}}) == F.Finished{[11n]} : F.State}:
  {==}

# check_logical_apply takes continue on the first kill and calls
# check_set_narrowed on the second. The third iterator test exits.
def checker(proc: Nat, pc: Nat) -> Maybe<&2,F.Edge>:
  match proc:
    case 0n: F.link(F.lookup(P.checker(),pc),[1n])
    case 1n+n: Some{F.Ret{}}

def check_effect(proc: Nat, pc: Nat, xs: List<&2,Nat>) -> F.Change:
  match proc pc:
    case 0n 1n:
      +xs = xs
      F.Update{Nat.is_lt(head(xs),2n),[1n+head(xs)]}
    case 0n 2n:
      +xs = xs
      F.Update{Nat.is_eq(head(xs),1n),xs}
    case 0n 6n: F.Update{False{},[]}
    case 0n _: F.Update{True{},xs}
    case 1n+n _: F.Update{False{},[10n]}

def check_next(s: F.State) -> F.State:
  F.step(~checker,~check_effect,~merge,s)

def checker_exit() ->
  {F.run(~check_next,12n,F.Live{0n,0n,[0n],F.Top{}}) == F.Finished{[13n]} : F.State}:
  {==}

# cg_signature_slot encounters two collisions followed by a match.
# The two locals count remaining collisions and the current slot.
def emitter(proc: Nat, pc: Nat) -> Maybe<&2,F.Edge>:
  F.lookup(P.emitter(),pc)

def pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+i: i

def probe(pc: Nat, xs: List<&2,Nat>) -> F.Change:
  match pc xs:
    case 4n +left <> rest: F.Update{Nat.is_eq(left,0n),left <> rest}
    case 6n n <> slot <> rest: F.Update{False{},[pred(n),1n+slot]}
    case _ values: F.Update{True{},values}

def emit_effect(proc: Nat, pc: Nat, xs: List<&2,Nat>) -> F.Change:
  probe(pc,xs)

def emit_next(s: F.State) -> F.State:
  F.step(~emitter,~emit_effect,~merge,s)

def emitter_exit() ->
  {F.run(~emit_next,15n,F.Live{0n,0n,[2n,3n],F.Top{}}) == F.Finished{[0n,5n]} : F.State}:
  {==}

# Two functions call one another with a decreasing argument. The
# return edge restores the caller's saved value before combining.
def mutual(proc: Nat, pc: Nat) -> Maybe<&2,F.Edge>:
  match proc:
    case 0n: F.link(F.lookup([F.Choose{1n,2n},F.Invoke{0n,2n},F.Ret{}],pc),[1n])
    case 1n+n: F.link(F.lookup([F.Choose{1n,2n},F.Invoke{0n,2n},F.Ret{}],pc),[0n])

def recur_effect(proc: Nat, pc: Nat, xs: List<&2,Nat>) -> F.Change:
  match pc xs:
    case 0n +values: F.Update{Nat.is_lt(0n,head(values)),values}
    case 1n n <> rest: F.Update{False{},[pred(n)]}
    case _ values: F.Update{False{},values}

def recur_next(s: F.State) -> F.State:
  F.step(~mutual,~recur_effect,~merge,s)

def restored() ->
  {F.run(~recur_next,11n,F.Live{0n,0n,[3n],F.Top{}}) == F.Finished{[6n]} : F.State}:
  {==}

# A family of graphs unrolling n updates before the final return.
# Apply both the invariant rule and the ranking rule for arbitrary n.
def chain(proc: Nat, pc: Nat) -> Maybe<&2,F.Edge>:
  match pc:
    case 0n: Some{F.Ret{}}
    case 1n+i: Some{F.Jump{i}}

def identity(proc: Nat, pc: Nat, xs: List<&2,Nat>) -> F.Change:
  F.Update{False{},xs}

def chain_next(s: F.State) -> F.State:
  F.step(~chain,~identity,~merge,s)

def Good(s: F.State) -> Type:
  match s:
    case F.Live{p,i,xs,F.Top{}}: Unit
    case F.Finished{xs}: Unit
    case _: Empty

def rank(s: F.State) -> Nat:
  match s:
    case F.Live{p,i,xs,stack}: 1n+i
    case _: 0n

def less(i: Nat) -> Z.Below(i,1n+i):
  match i:
    case 0n: Unit{}
    case 1n+j: less(j)

def down(+s: F.State, ok: Good(s)) ->
  Good(chain_next(s)) & F.Smaller(rank(chain_next(s)),rank(s)):
  match s:
    case F.Finished{xs}: (Unit{},{==})
    case F.Invalid{}: match ok:
    case F.Live{p,0n,xs,F.Top{}}: (Unit{},Unit{})
    case F.Live{p,1n+i,xs,F.Top{}}: (Unit{},less(i))
    case F.Live{p,0n,xs,F.Saved{a,b,c,d}}: match ok:
    case F.Live{p,1n+i,xs,F.Saved{a,b,c,d}}: match ok:

def safe(+s: F.State, ok: Good(s)) -> Good(chain_next(s)):
  Pair.fst(Good(chain_next(s)),F.Smaller(rank(chain_next(s)),rank(s)),down(s,ok))

def IsZero(n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+i: Empty

def stopped(+s: F.State, ok: Good(s), zero: {rank(s) == 0n : Nat}) -> F.Complete(s):
  match s:
    case F.Invalid{}: match ok:
    case F.Finished{xs}: Unit{}
    case F.Live{p,i,xs,stack}:
      %Equal.sym(Nat,1n+i,0n,zero) : IsZero(_)
      Unit{}

def preserved(+n: Nat, +fuel: Nat) -> Good(F.run(~chain_next,fuel,F.Live{0n,n,[],F.Top{}})):
  F.partial(~chain_next,~Good,~safe,fuel,F.Live{0n,n,[],F.Top{}},Unit{})

def finishes(+n: Nat) -> F.Complete(F.run(~chain_next,1n+n,F.Live{0n,n,[],F.Top{}})):
  F.total(~chain_next,~Good,~rank,~down,stopped,1n+n,F.Live{0n,n,[],F.Top{}},(Unit{},less(n)))

# One body round consumes four sites. The successful probe takes five,
# including the break and return. This counts abstract positions from
# the seed without making a claim about masking or hash computation.
def budget(n: Nat) -> Nat:
  match n:
    case 0n: 5n
    case 1n+i: 4n+budget(i)

def advanced(n: Nat, slot: Nat) -> Nat:
  match n:
    case 0n: slot
    case 1n+i: advanced(i,1n+slot)

def round_trip(+n: Nat, +slot: Nat) ->
  {F.run(~emit_next,budget(n),F.Live{0n,2n,[n,slot],F.Top{}}) ==
   F.Finished{[0n,advanced(n,slot)]} : F.State}:
  match n:
    case 0n: {==}
    case 1n+i: round_trip(i,1n+slot)

law collisions:
  for +n: Nat
  for +slot: Nat
  {F.run(~emit_next,2n+budget(n),F.Live{0n,0n,[n,slot],F.Top{}}) ==
   F.Finished{[0n,advanced(n,slot)]} : F.State}

def collisions(n,slot):
  round_trip(n,slot)
