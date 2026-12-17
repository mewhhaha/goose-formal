import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Bounds.bend as B
import ./Slices.bend as V
import ./Scan.bend as N
import ./Packing.bend as P

# A resolved loop still contains the original operations. Only local
# reads fixed throughout the loop have become immediate values.
type Layout is Data:
  Cached{}
  Checked{}

def tail() -> W.Line:
  W.Do{W.Get{0n}, W.Do{W.Wrap64{}, W.Do{W.Add32{}, W.Do{W.Load8{},
    W.Do{W.False32{}, W.Do{W.Eq32{}, W.Do{W.BrIf{1n},
      W.Do{W.Get{0n}, W.Do{W.Const64{1n}, W.Do{W.Add64{},
        W.Do{W.Set{0n}, W.Do{W.Br{0n}, W.Finish{}}}}}}}}}}}}}

def ops(layout: Layout, base: Nat, data: List<&2, Nat>, at: Nat, width: Nat) -> W.Line:
  match layout:
    case Cached{}:
      W.Do{W.Get{0n}, W.Immediate{W.Length{width},
        W.Do{W.GeS64{}, W.Do{W.BrIf{1n}, W.Immediate{W.Address{base, at, data}, tail()}}}}}
    case Checked{}:
      +v : W.Slot = W.Region{base, at, width, data}
      W.Do{W.Get{0n}, W.Immediate{v, W.Do{W.Count64{}, W.Do{W.Shr64{},
        W.Do{W.GeS64{}, W.Do{W.BrIf{1n},
          W.Do{W.Get{0n}, W.Immediate{v, W.Do{W.Count64{}, W.Do{W.Shr64{},
            W.Do{W.Ge64{}, W.Check{W.Immediate{v, W.Do{W.Wrap64{}, tail()}}}}}}}}}}}}}}

def loaded(+data: List<&2, Nat>, +pos: Nat, +i: Nat, increment_ok: Bool) -> W.Turn:
  Bool.pick(W.Turn, Nat.is_lt(pos, S.count(data)),
    Bool.pick(W.Turn, Nat.is_eq(W.byte(data, pos), 0n), W.Stop{i},
      Bool.pick(W.Turn, increment_ok, W.More{1n+i}, W.Bad{})), W.Bad{})

def decision(+data: List<&2, Nat>, at: Nat, +width: Nat, +i: Nat) -> W.Turn:
  Bool.pick(W.Turn, Nat.is_ge(i, width), W.Stop{i},
    loaded(data, Nat.add(at, i), i, Nat.is_lt(i, width)))

def redundant(ge: Bool, stop: W.Turn, next: W.Turn) ->
  {Bool.pick(W.Turn, ge, stop, Bool.pick(W.Turn, ge, W.Bad{}, next)) ==
    Bool.pick(W.Turn, ge, stop, next) : W.Turn}:
  match ge:
    case True{}:
      {==}
    case False{}:
      {==}

# Reduce one iteration in the instruction interpreter. The unoptimized
# build checks the same limit a second time before its byte load.
def iteration(layout: Layout, base: Nat, data: List<&2, Nat>, at: Nat, +width: Nat, +i: Nat) ->
  {W.turn(ops(layout, base, data, at, width), width, i) == decision(data, at, width, i) : W.Turn}:
  match layout:
    case Cached{}:
      {==}
    case Checked{}:
      redundant(Nat.is_ge(i, width), W.Stop{i}, loaded(data, Nat.add(at, i), i, Nat.is_lt(i, width)))

def at_end(i: Nat) -> {Nat.is_ge(i, Nat.add(i, 0n)) == True{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      at_end(j)

def before_end(i: Nat, n: Nat) -> {Nat.is_ge(i, Nat.add(i, 1n+n)) == False{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      before_end(j, n)

def exit(+layout: Layout, +base: Nat, +data: List<&2, Nat>, +at: Nat, +i: Nat) ->
  {W.turn(ops(layout, base, data, at, Nat.add(i, 0n)), Nat.add(i, 0n), i) == W.Stop{i} : W.Turn}:
  +width = Nat.add(i, 0n)
  +line = ops(layout, base, data, at, width)
  %Equal.sym(W.Turn, W.turn(line, width, i), decision(data, at, width, i),
    iteration(layout, base, data, at, width, i)) : {_ == W.Stop{i} : W.Turn}
  %Equal.sym(Bool, Nat.is_ge(i, width), True{}, at_end(i)) :
    {Bool.pick(W.Turn, _, W.Stop{i}, loaded(data, Nat.add(at, i), i, Nat.is_lt(i, width))) == W.Stop{i} : W.Turn}
  {==}

def active(+layout: Layout, +base: Nat, +data: List<&2, Nat>, +at: Nat, +i: Nat, +n: Nat) ->
  {W.turn(ops(layout, base, data, at, Nat.add(i, 1n+n)), Nat.add(i, 1n+n), i) ==
    loaded(data, Nat.add(at, i), i, True{}) : W.Turn}:
  +width = Nat.add(i, 1n+n)
  +line = ops(layout, base, data, at, width)
  +goal = loaded(data, Nat.add(at, i), i, True{})
  %Equal.sym(W.Turn, W.turn(line, width, i), decision(data, at, width, i),
    iteration(layout, base, data, at, width, i)) : {_ == goal : W.Turn}
  %Equal.sym(Bool, Nat.is_ge(i, width), False{}, before_end(i, n)) :
    {Bool.pick(W.Turn, _, W.Stop{i}, loaded(data, Nat.add(at, i), i, Nat.is_lt(i, width))) == goal : W.Turn}
  %Equal.sym(Bool, Nat.is_lt(i, width), True{}, N.interior(i, n)) :
    {loaded(data, Nat.add(at, i), i, _) == goal : W.Turn}
  {==}

def progress(+turn: W.Turn, n: Nat, line: W.Line, width: Nat) -> S.Value:
  W.resume_turn(turn, W.roll(n, line, width, W.forward(turn)))

# A byte is visited only when position lies inside the complete field.
# The step either exits with i or feeds the actual updated local back
# to the loop. The induction hypothesis is only needed on that back edge.
def visit(data: List<&2, Nat>, position: Nat, +i: Nat, n: Nat, line: W.Line, width: Nat,
          valid: B.Truth(V.fits(S.count(data), position, 1n+n)),
          ih: B.Truth(V.fits(S.count(data), 1n+position, n)) ->
            {W.roll(n, line, width, 1n+i) == S.word(Nat.add(1n+i, N.length(data, 1n+position, n))) : S.Value}) ->
  {progress(loaded(data, position, i, True{}), n, line, width) ==
    S.word(Nat.add(i, N.length(data, position, 1n+n))) : S.Value}:
  match data position:
    case Nil{} 0n:
      match valid:
    case Nil{} 1n+p:
      match valid:
    case Con{0n, t} 0n:
      %B.right_zero(i) : {S.word(_) == S.word(Nat.add(i, 0n)) : S.Value}
      {==}
    case Con{1n+h, t} 0n:
      +n = n
      +t = t
      %Equal.sym(Nat, Nat.add(i, 1n+N.prefix(n, t)), 1n+Nat.add(i, N.prefix(n, t)), B.right_succ(i, N.prefix(n, t))) :
        {W.roll(n, line, width, 1n+i) == S.word(_) : S.Value}
      ih(valid)
    case h <> t 1n+p:
      visit(t, p, i, n, line, width, valid, ih)

def walk(n: Nat, +layout: Layout, +base: Nat, +data: List<&2, Nat>, +at: Nat, +i: Nat,
         valid: B.Truth(V.fits(S.count(data), Nat.add(at, i), n))) ->
  {W.roll(n, ops(layout, base, data, at, Nat.add(i, n)), Nat.add(i, n), i) ==
    S.word(Nat.add(i, N.length(data, Nat.add(at, i), n))) : S.Value}:
  match n:
    case 0n:
      +width = Nat.add(i, 0n)
      +line = ops(layout, base, data, at, width)
      %Equal.sym(W.Turn, W.turn(line, width, i), W.Stop{i}, exit(layout, base, data, at, i)) :
        {W.resume_turn(_, S.Fault{}) == S.word(Nat.add(i, 0n)) : S.Value}
      %B.right_zero(i) : {S.word(_) == S.word(Nat.add(i, 0n)) : S.Value}
      {==}
    case 1n+w:
      +w = w
      +width = Nat.add(i, 1n+w)
      +pos = Nat.add(at, i)
      +goal = S.word(Nat.add(i, N.length(data, pos, 1n+w)))
      +line = ops(layout, base, data, at, width)
      %Equal.sym(W.Turn, W.turn(line, width, i), loaded(data, pos, i, True{}),
        active(layout, base, data, at, i, w)) :
        {progress(_, w, line, width) == goal : S.Value}
      %Equal.sym(Nat, width, Nat.add(1n+i, w), B.right_succ(i, w)) :
        {progress(loaded(data, pos, i, True{}), w, ops(layout, base, data, at, _), _) == goal : S.Value}
      +next = Nat.add(1n+i, w)
      +body = ops(layout, base, data, at, next)
      visit(data, pos, i, w, body, next, valid,
        %B.right_succ(at, i) :
          (B.Truth(V.fits(S.count(data), _, w)) ->
            {W.roll(w, body, next, 1n+i) == S.word(Nat.add(1n+i, N.length(data, _, w))) : S.Value})
        yes => walk(w, layout, base, data, at, 1n+i, yes))

def count(layout: Layout, base: Nat, data: List<&2, Nat>, at: Nat, +width: Nat) -> S.Value:
  W.roll(width, ops(layout, base, data, at, width), width, 0n)

law counted:
  for layout: Layout
  for base: Nat
  for +data: List<&2, Nat>
  for +at: Nat
  for +width: Nat
  for valid: B.Truth(V.fits(S.count(data), at, width))
  {count(layout, base, data, at, width) == S.word(N.length(data, at, width)) : S.Value}

def counted(layout, base, data, at, width, valid):
  %B.right_zero(at) : {count(layout, base, data, at, width) == S.word(N.length(data, _, width)) : S.Value}
  walk(width, layout, base, data, at, 0n,
    %Equal.sym(Nat, Nat.add(at, 0n), at, B.right_zero(at)) : B.Truth(V.fits(S.count(data), _, width))
    valid)

# Pick a proof for the emitted layout. This is only a hint. In either
# case conversion must match ops to the actual resolved instructions.
def checked(code: W.Code) -> Bool:
  match code:
    case W.End{}:
      False{}
    case W.Step{instr, rest}:
      checked(rest)
    case W.Loop{W.Step{W.Get{a}, W.Step{W.Get{b}, W.Step{W.Count64{}, tail}}}, rest}:
      True{}
    case W.Loop{body, rest}:
      False{}
    case W.Block{body, rest}:
      Bool.or(checked(body), checked(rest))
    case W.IfVoid{body, rest}:
      Bool.or(checked(body), checked(rest))
    case W.IfElse{yes, no, rest}:
      Bool.or(checked(yes), Bool.or(checked(no), checked(rest)))
    case W.If32{yes, no, rest}:
      Bool.or(checked(yes), Bool.or(checked(no), checked(rest)))
    case W.If64{yes, no, rest}:
      Bool.or(checked(yes), Bool.or(checked(no), checked(rest)))
    case W.Call{target, arity, body, rest}:
      Bool.or(checked(body), checked(rest))

def layout(code: W.Code) -> Layout:
  Bool.pick(Layout, checked(code), Checked{}, Cached{})

def trans(a: Nat, b: Nat, c: Nat, ab: {True{} == Nat.is_le(a, b) : Bool},
          bc: {True{} == Nat.is_le(b, c) : Bool}) -> {True{} == Nat.is_le(a, c) : Bool}:
  match a b c:
    case 0n _ 0n:
      {==}
    case 0n _ 1n+y:
      {==}
    case 1n+x 0n c:
      Empty.absurd({True{} == Nat.is_le(1n+x, c) : Bool}, %ab : B.Truth(_) Unit{})
    case 1n+x 1n+y 0n:
      bc
    case 1n+x 1n+y 1n+z:
      trans(x, y, z, ab, bc)

def subset(len: Nat, at: Nat, n: Nat, width: Nat,
           small: {True{} == Nat.is_le(n, width) : Bool},
           valid: {True{} == V.fits(len, at, width) : Bool}) ->
  {True{} == V.fits(len, at, n) : Bool}:
  match len at:
    case l 0n:
      trans(n, width, l, small, valid)
    case 0n 1n+x:
      valid
    case 1n+l 1n+x:
      subset(l, x, n, width, small, valid)

def wrap(len: Nat, at: Nat, width: Nat, +result: S.Value, hit: Nat -> S.Value) -> S.Value:
  +n = W.tally(result)
  S.choose(S.bit(W.completed(result)),
    S.choose(S.bit(W.greater(n, width)), S.Fault{},
      S.choose(S.bit(V.fits(len, at, n)), hit(n), S.Fault{})), S.Fault{})

def include(+data: List<&2, Nat>, +at: Nat, +width: Nat, hit: Nat -> S.Value,
            valid: {True{} == V.fits(S.count(data), at, width) : Bool}) ->
  {wrap(S.count(data), at, width, S.word(N.length(data, at, width)), hit) ==
    hit(N.length(data, at, width)) : S.Value}:
  +n = N.length(data, at, width)
  +fit = V.fits(S.count(data), at, n)
  %Equal.sym(Bool, W.greater(n, width), Bool.not(Nat.is_le(n, width)), P.greater(n, width)) :
    {S.choose(S.bit(_), S.Fault{}, S.choose(S.bit(fit), hit(n), S.Fault{})) == hit(n) : S.Value}
  %Equal.sym(Bool, Nat.is_le(n, width), True{}, N.bounded(width, N.skip(at, data))) :
    {S.choose(S.bit(Bool.not(_)), S.Fault{}, S.choose(S.bit(fit), hit(n), S.Fault{})) == hit(n) : S.Value}
  %subset(S.count(data), at, n, width,
    Equal.sym(Bool, Nat.is_le(n, width), True{}, N.bounded(width, N.skip(at, data))), valid) :
    {S.choose(S.bit(_), hit(n), S.Fault{}) == hit(n) : S.Value}
  {==}

# After the outer guard is proved, expose the loop count to the caller.
# The same lemma covers a pure return and a subsequent position update.
def selected(+layout: Layout, +base: Nat, +data: List<&2, Nat>, +at: Nat, +width: Nat,
             hit: Nat -> S.Value, miss: S.Value, ok: Bool,
             enough: {ok == V.fits(S.count(data), at, width) : Bool},
             fits: {ok == V.fits(S.count(data), at, width) : Bool}) ->
  {S.choose(S.bit(ok), wrap(S.count(data), at, width, count(layout, base, data, at, width), hit), miss) ==
    S.choose(S.bit(ok), hit(N.length(data, at, width)), miss) : S.Value}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +n = N.length(data, at, width)
      %Equal.sym(S.Value, count(layout, base, data, at, width), S.word(n),
        counted(layout, base, data, at, width, %enough : B.Truth(_) Unit{})) :
        {wrap(S.count(data), at, width, _, hit) == hit(n) : S.Value}
      include(data, at, width, hit, fits)

# A back edge without progress never returns a value at any budget.
law stuck:
  for fuel: Nat
  for limit: Nat
  for i: Nat
  {W.roll(fuel, W.Do{W.Br{0n}, W.Finish{}}, limit, i) == S.Fault{} : S.Value}

def stuck(fuel, limit, i):
  match fuel:
    case 0n:
      {==}
    case 1n+n:
      stuck(n, limit, i)
