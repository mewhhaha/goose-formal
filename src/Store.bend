import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Memory.bend as M

# A separate flat memory semantics. A byte store replaces exactly one
# existing byte, preserving the length, or fails past the last byte.
def keep(head: Nat, result: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, List<&2, Nat>>:
  match result:
    case None{}:
      None{}
    case Some{xs}:
      Some{head <> xs}

def put(address: Nat, b: Nat, bytes: List<&2, Nat>) -> Maybe<&2, List<&2, Nat>>:
  match address bytes:
    case _ Nil{}:
      None{}
    case 0n h <> tail:
      Some{b <> tail}
    case 1n+i h <> tail:
      keep(h, put(i, b, tail))

def frontier(xs: List<&2, Nat>, old: Nat, rest: List<&2, Nat>, b: Nat) ->
  {put(S.count(xs), b, M.append(xs, old <> rest)) ==
   Some{M.append(S.append(xs, b), rest)} : Maybe<&2, List<&2, Nat>>}:
  match xs:
    case Nil{}:
      {==}
    case h <> t:
      %frontier(t, old, rest, b) :
        {keep(h, put(S.count(t), b, M.append(t, old <> rest))) == keep(h, _) : Maybe<&2, List<&2, Nat>>}
      {==}

def offset(start: List<&2, Nat>, i: Nat, b: Nat, before: List<&2, Nat>, after: List<&2, Nat>,
           ok: {put(i, b, before) == Some{after} : Maybe<&2, List<&2, Nat>>}) ->
  {put(Nat.add(S.count(start), i), b, M.append(start, before)) ==
   Some{M.append(start, after)} : Maybe<&2, List<&2, Nat>>}:
  match start:
    case Nil{}:
      ok
    case h <> t:
      %offset(t, i, b, before, after, ok) :
        {keep(h, put(Nat.add(S.count(t), i), b, M.append(t, before))) == keep(h, _) :
         Maybe<&2, List<&2, Nat>>}
      {==}

# Observe just the payload store, before the two independent metadata
# stores update the length and allocator cursor.
def memory(f: W.Flow, +before: List<&2, Nat>, +rest: List<&2, Nat>) -> Maybe<&2, List<&2, Nat>>:
  match f:
    case W.Run{ls, W.EmptyStack{}, W.Writing{W.Saved{}, prefix, xs, n, cursor, spare}}:
      Some{M.append(before, M.append(prefix, M.append(xs, rest)))}
    case W.Fork{test, yes, no}:
      Bool.pick(Maybe<&2, List<&2, Nat>>, test, memory(yes, before, rest), memory(no, before, rest))
    case _:
      None{}

def run(prefix: List<&2, Nat>, +xs: List<&2, Nat>, b: Nat, +spare: Nat) -> W.Flow:
  +i = S.count(xs)
  stack : W.Stack = W.Push{W.Small{b}, W.Push{W.Frontier{i, spare}, W.EmptyStack{}}}
  state : W.State = W.Writing{W.Saved{}, prefix, xs, i, i, spare}
  W.step(W.StoreByte{}, stack, W.BaseLocals{}, state, 0n)

def same(+i: Nat) -> {Nat.is_eq(i, i) == True{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      same(j)

def fresh(+i: Nat, +spare: Nat, fits: {Nat.is_lt(i, spare) == True{} : Bool}) ->
  {True{} == Bool.and(Nat.is_eq(i, i), Nat.is_lt(i, spare)) : Bool}:
  %Equal.sym(Bool, Nat.is_eq(i, i), True{}, same(i)) : {True{} == Bool.and(_, Nat.is_lt(i, spare)) : Bool}
  Equal.sym(Bool, Nat.is_lt(i, spare), True{}, fits)

law absolute_store:
  for +before: List<&2, Nat>
  for +prefix: List<&2, Nat>
  for +xs: List<&2, Nat>
  for +old: Nat
  for +rest: List<&2, Nat>
  for +b: Nat
  for +spare: Nat
  for fits: {Nat.is_lt(S.count(xs), spare) == True{} : Bool}
  {put(Nat.add(S.count(before), Nat.add(S.count(prefix), S.count(xs))), b,
       M.append(before, M.append(prefix, M.append(xs, old <> rest)))) ==
   memory(run(prefix, xs, b, spare), before, rest) : Maybe<&2, List<&2, Nat>>}

def absolute_store(before, prefix, xs, old, rest, b, spare, fits):
  +data = M.append(xs, old <> rest)
  +end = M.append(S.append(xs, b), rest)
  +pos = Nat.add(S.count(prefix), S.count(xs))
  %fresh(S.count(xs), spare, fits) :
    {put(Nat.add(S.count(before), pos), b, M.append(before, M.append(prefix, data))) ==
     Bool.pick(Maybe<&2, List<&2, Nat>>, _, Some{M.append(before, M.append(prefix, end))}, None{}) :
     Maybe<&2, List<&2, Nat>>}
  offset(before, pos, b, M.append(prefix, data), M.append(prefix, end),
    offset(prefix, S.count(xs), b, data, end, frontier(xs, old, rest, b)))
