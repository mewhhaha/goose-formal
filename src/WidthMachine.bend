import Base
import ./Refine.bend as R
import ./Bits.bend as B
import ./LebMachine.bend as H
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedMachine.bend as K
import ./Wasm.bend as W
import ./Width.bend as X

# All three loops use locals 2 and 3 for the count and the shifted
# value. Local 4 saves the incoming stack pointer for the epilogue.
def advance_code(shift: W.Instr) -> W.Code:
  W.Step{W.Get{2n},W.Step{W.Const64{1n},W.Step{W.Add64{},W.Step{W.Set{2n},
  W.Step{W.Get{3n},W.Step{W.Const64{7n},W.Step{shift,W.Step{W.Set{3n},
  W.Step{W.Br{0n},W.End{}}}}}}}}}}

def ops(k: X.Mode) -> W.Code:
  match k:
    case X.Unsigned{}:
      W.Step{W.Get{3n},W.Step{W.Const64{0n},W.Step{W.Eq64{},
        W.Step{W.BrIf{1n},advance_code(W.Shr64{})}}}}
    case X.Signed{s}:
      W.Block{
        W.Step{W.Get{3n},W.Step{W.Boundary64{True{},6n},W.Step{W.LtS64{},W.Step{W.BrIf{0n},
        W.Step{W.Get{3n},W.Step{W.Const64{64n},W.Step{W.LtS64{},W.Step{W.BrIf{2n},W.End{}}}}}}}}},
        advance_code(W.ShrS64{})}
    case X.Local{}:
      W.Step{W.Get{3n},W.Step{W.Const64{0n},W.Step{W.LeS64{},
        W.Step{W.BrIf{1n},advance_code(W.ShrS64{})}}}}

def inputs(x: Nat) -> W.Locals:
  W.SetAt{0n,W.Wide{x},W.BaseLocals{}}

def start(x: Nat, i: Nat, v: Nat) -> W.Locals:
  W.SetAt{3n,W.Wide{v},W.SetAt{2n,W.Long{i},W.SetAt{4n,W.Saved{},inputs(x)}}}

# The local-width loop uses the same positive signed guard as a
# frame search. Its register view includes the saved stack pointer.
def seed(k: X.Mode, +ls: W.Locals, x: Nat, i: Nat, v: Nat) -> W.Locals:
  match k:
    case X.Local{}:
      W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
        W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Wide{v},
        W.SetAt{2n,W.Long{i},W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,W.Wide{x},ls}}}}}}}}}
    case _:
      W.SetAt{3n,W.Wide{v},W.SetAt{2n,W.Long{i},W.SetAt{0n,W.Wide{x},ls}}}

def preserved(k: X.Mode, +ls: W.Locals, x: Nat, i: Nat, v: Nat) ->
  {W.get(seed(k,ls,x,i,v),4n) == W.get(ls,4n) : W.Slot}:
  match k:
    case X.Local{}: {==}
    case X.Unsigned{}: {==}
    case X.Signed{s}: {==}

def tail() -> W.Code:
  W.Step{W.WriteSP{},W.Step{W.Get{1n},W.End{}}}

def finish(flow: W.Flow, +m: Nat, +limit: Nat) -> S.Value:
  copy : W.Code = W.Step{W.Get{2n},W.Step{W.Set{1n},W.Step{W.Br{0n},W.End{}}}}
  skip = W.limited(copy,W.leave(flow),m,limit)
  W.observe(W.limited(W.Step{W.Get{4n},tail()},W.leave(skip),m,limit))

def section(k: X.Mode, x: Nat, i: Nat, v: Nat, +m: Nat, +limit: Nat, fuel: Nat) -> S.Value:
  first : W.Flow = W.Jump{0n,start(x,i,v),W.Plain{W.Saved{}}}
  finish(W.limited(W.End{},W.rounds(fuel,ops(k),first,m),m,limit),m,limit)

def attempt(n: Nat, +k: X.Mode, ls: W.Locals, x: Nat, i: Nat, v: Nat, +m: Nat) -> S.Value:
  match n:
    case 0n:
      S.Fault{}
    case 1n+j:
      +j = j
      first = W.scheduled(j,ops(k),seed(k,ls,x,i,v),W.Plain{W.Saved{}},m)
      finish(W.rounds(j,ops(k),first,m),m,10n)

def returned(saved: W.Slot, ls: W.Locals, i: Nat, m: Nat) -> S.Value:
  flow = W.push(saved,W.SetAt{1n,W.Long{i},ls},W.EmptyStack{},W.Plain{W.Saved{}})
  W.observe(W.exec(tail(),flow,m))

def next(ls: W.Locals, i: Nat, v: Nat) -> W.Locals:
  W.SetAt{3n,W.Wide{v},W.SetAt{2n,W.Long{1n+i},ls}}

def cases(k: X.Mode, +v: Nat, exit: S.Value, +again: S.Value) -> S.Value:
  match k:
    case X.Unsigned{}:
      S.choose(S.bit(Nat.is_eq(v,0n)),exit,again)
    case X.Signed{s}:
      S.choose(S.bit(Bool.not(S.lower_bound(6n,v))),again,
        S.choose(S.bit(Cmp.is_lt(Z.compare(v,64n))),exit,again))
    case X.Local{}:
      S.choose(S.bit(Cmp.is_le(Z.compare(v,0n))),exit,again)

def safe(i: Nat) -> Bool:
  Bool.not(Z.high(63n,1n+i))

def transition(n: Nat, +k: X.Mode, +ls: W.Locals, +x: Nat, +i: Nat, +v: Nat, +m: Nat) -> S.Value:
  +initial = seed(k,ls,x,i,v)
  +w = X.shifted(k,v)
  again = attempt(n,k,next(initial,i,w),x,1n+i,w,m)
  cases(k,v,returned(W.get(ls,4n),initial,i,m),S.choose(S.bit(safe(i)),again,S.Fault{}))

def step(n: Nat, k: X.Mode, +ls: W.Locals, +x: Nat, +i: Nat, +v: Nat, +m: Nat) ->
  {attempt(1n+n,k,ls,x,i,v,m) == transition(n,k,ls,x,i,v,m) : S.Value}:
  match n k:
    case 0n X.Unsigned{}:
      {==}
    case 0n X.Signed{s}:
      {==}
    case 0n X.Local{}:
      {==}
    case 1n+j X.Unsigned{}:
      {==}
    case 1n+j X.Signed{s}:
      {==}
    case 1n+j X.Local{}:
      {==}

def entered(+n: Nat, k: X.Mode, +x: Nat, +i: Nat, +v: Nat, +m: Nat) ->
  {section(k,x,i,v,m,10n,2n+n) == attempt(2n+n,k,start(x,i,v),x,i,v,m) : S.Value}:
  match k:
    case X.Unsigned{}:
      {==}
    case X.Signed{s}:
      {==}
    case X.Local{}:
      {==}

def swapped(+b: Bool, +a: S.Value, +c: S.Value) ->
  {S.choose(S.bit(b),a,c) == S.choose(S.bit(Bool.not(b)),c,a) : S.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def signed(+b: Bool, +c: Cmp, +exit: S.Value, +again: S.Value) ->
  {S.choose(S.bit(b),again,S.choose(S.bit(Cmp.is_lt(c)),exit,again)) ==
   S.choose(S.bit(Bool.or(b,Cmp.is_ge(c))),again,exit) : S.Value}:
  match b c:
    case True{} _:
      {==}
    case False{} LT{}:
      {==}
    case False{} EQ{}:
      {==}
    case False{} GT{}:
      {==}

def local(+c: Cmp, +exit: S.Value, +again: S.Value) ->
  {S.choose(S.bit(Cmp.is_le(c)),exit,again) == S.choose(S.bit(Cmp.is_gt(c)),again,exit) : S.Value}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def equivalent(k: X.Mode, +v: Nat, +exit: S.Value, +again: S.Value) ->
  {cases(k,v,exit,again) == S.choose(S.bit(X.more(k,v)),again,exit) : S.Value}:
  match k:
    case X.Unsigned{}:
      %X.invert(v) : {cases(X.Unsigned{},v,exit,again) == S.choose(S.bit(_),again,exit) : S.Value}
      swapped(Nat.is_eq(v,0n),exit,again)
    case X.Signed{s}:
      signed(Bool.not(S.lower_bound(6n,v)),Z.compare(v,64n),exit,again)
    case X.Local{}:
      local(Z.compare(v,0n),exit,again)

def Room(n: Nat, +i: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+j:
      {safe(i) == True{} : Bool} & Room(j,1n+i)

def capacity_two() -> Room(10n,2n):
  ({==},({==},({==},({==},({==},({==},({==},({==},({==},({==},Unit{}))))))))))

def capacity_three() -> Room(10n,3n):
  ({==},({==},({==},({==},({==},({==},({==},({==},({==},({==},Unit{}))))))))))

def advance(+k: X.Mode, +v: Nat, +i: Nat, ls: W.Locals, +a: W.Slot, m: Nat,
            +again: S.Value, +want: S.Value,
            pair: {a == W.Saved{} : W.Slot} & {a == W.Saved{} : W.Slot},
            pass: {safe(i) == True{} : Bool}, ih: {a == W.Saved{} : W.Slot} -> {again == want : S.Value}) ->
  {cases(k,v,returned(a,ls,i,m),S.choose(S.bit(safe(i)),again,S.Fault{})) ==
   S.choose(S.bit(X.more(k,v)),want,S.word(i)) : S.Value}:
  (saved,held) = pair
  equal = ih(held)
  +goal = S.choose(S.bit(X.more(k,v)),want,S.word(i))
  %Equal.sym(W.Slot,a,W.Saved{},saved) :
    {cases(k,v,returned(_,ls,i,m),S.choose(S.bit(safe(i)),again,S.Fault{})) == goal : S.Value}
  %Equal.sym(Bool,safe(i),True{},pass) :
    {cases(k,v,S.word(i),S.choose(S.bit(_),again,S.Fault{})) == goal : S.Value}
  %Equal.sym(S.Value,again,want,equal) : {cases(k,v,S.word(i),_) == goal : S.Value}
  equivalent(k,v,S.word(i),want)

law traversal:
  for +n: Nat
  for +k: X.Mode
  for +ls: W.Locals
  for +x: Nat
  for +i: Nat
  for +v: Nat
  for +m: Nat
  for room: Room(n,i)
  for saved: {W.get(ls,4n) == W.Saved{} : W.Slot}
  {attempt(n,k,ls,x,i,v,m) == X.run(n,k,i,v) : S.Value}

def traversal(n,k,ls,x,i,v,m,room,saved):
  match n:
    case 0n:
      {==}
    case 1n+j:
      (pass,rest) = room
      +j = j
      +w = X.shifted(k,v)
      +initial = seed(k,ls,x,i,v)
      +updated = next(initial,i,w)
      +answer = attempt(j,k,updated,x,1n+i,w,m)
      +want = X.run(j,k,1n+i,w)
      +a = attempt(1n+j,k,ls,x,i,v,m)
      +b = transition(j,k,ls,x,i,v,m)
      +goal = X.run(1n+j,k,i,v)
      %Equal.sym(S.Value,a,b,step(j,k,ls,x,i,v,m)) : {_ == goal : S.Value}
      %Equal.sym(S.Value,goal,S.choose(S.bit(X.more(k,v)),want,S.word(i)),X.step(j,k,i,v)) :
        {b == _ : S.Value}
      advance(k,v,i,initial,W.get(ls,4n),m,answer,want,
        R.duplicate(W.Slot,W.get(ls,4n),W.Saved{},saved),pass,
        q => traversal(j,k,updated,x,1n+i,w,m,rest,
          Equal.trans(W.Slot,W.get(initial,4n),W.get(ls,4n),W.Saved{},preserved(k,ls,x,i,v),q)))

def complete(+n: Nat, +k: X.Mode, +x: Nat, +i: Nat, +v: Nat, +m: Nat, room: Room(2n+n,i)) ->
  {section(k,x,i,v,m,10n,2n+n) == X.run(2n+n,k,i,v) : S.Value}:
  +ls = start(x,i,v)
  Equal.trans(S.Value,section(k,x,i,v,m,10n,2n+n),attempt(2n+n,k,ls,x,i,v,m),X.run(2n+n,k,i,v),
    entered(n,k,x,i,v,m),traversal(2n+n,k,ls,x,i,v,m,room,{==}))

def count(k: X.Mode) -> Nat:
  match k:
    case X.Signed{s}:
      3n
    case _:
      2n

def capacity(k: X.Mode) -> Room(10n,count(k)):
  match k:
    case X.Unsigned{}:
      capacity_two()
    case X.Signed{s}:
      capacity_three()
    case X.Local{}:
      capacity_two()

def rest(k: X.Mode, v: Nat) -> Nat:
  match k:
    case X.Unsigned{}:
      B.high(14n,v)
    case X.Signed{s}:
      S.signed_shift(v,14n)
    case X.Local{}:
      S.signed_shift(v,7n)

def fast(k: X.Mode, +x: Nat, slow: S.Value) -> S.Value:
  match k:
    case X.Unsigned{}:
      H.select(x,S.word(1n),S.word(2n),slow)
    case X.Signed{s}:
      K.paths(x,S.word(1n),S.word(2n),slow)
    case X.Local{}:
      S.choose(S.bit(Cmp.is_ge(Z.compare(x,128n))),
        S.choose(S.bit(Bool.not(Z.fits(14n,x))),slow,S.word(3n)),S.word(2n))

def entry(+k: X.Mode, +x: Nat, m: Nat, +fuel: Nat) -> S.Value:
  fast(k,x,section(k,x,count(k),rest(k,x),m,fuel,fuel))

def width(k: X.Mode, x: Nat) -> S.Value:
  match k:
    case X.Unsigned{}:
      X.unsigned(x)
    case X.Signed{s}:
      X.signed(s,x)
    case X.Local{}:
      X.local(x)

def index(+c: Cmp, +b: Bool, +slow: S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(c)),S.choose(S.bit(Bool.not(b)),slow,S.word(3n)),S.word(2n)) ==
   S.choose(S.bit(Cmp.is_lt(c)),S.word(2n),S.choose(S.bit(b),S.word(3n),slow)) : S.Value}:
  match c b:
    case LT{} _:
      {==}
    case EQ{} True{}:
      {==}
    case EQ{} False{}:
      {==}
    case GT{} True{}:
      {==}
    case GT{} False{}:
      {==}

def pick(k: X.Mode, +x: Nat) ->
  {fast(k,x,X.run(10n,k,count(k),rest(k,x))) == width(k,x) : S.Value}:
  match k:
    case X.Unsigned{}:
      H.invert(x,S.word(1n),S.word(2n),X.run(10n,X.Unsigned{},2n,B.high(14n,x)))
    case X.Signed{s}:
      K.ordered(x,S.word(1n),S.word(2n),X.run(10n,X.Signed{s},3n,S.signed_shift(x,14n)))
    case X.Local{}:
      index(Z.compare(x,128n),Z.fits(14n,x),X.run(10n,X.Local{},2n,S.signed_shift(x,7n)))

def paths(+k: X.Mode, +x: Nat, +m: Nat) ->
  {entry(k,x,m,10n) == width(k,x) : S.Value}:
  +i = count(k)
  +v = rest(k,x)
  %Equal.sym(S.Value,section(k,x,i,v,m,10n,10n),X.run(10n,k,i,v),complete(8n,k,x,i,v,m,capacity(k))) :
    {fast(k,x,_) == width(k,x) : S.Value}
  pick(k,x)

# The per-function proof reduces the original code at an arbitrary
# fuel limit, so only the shared traversal has to reason about back edges.
def result(+code: W.Code, +k: X.Mode, +x: Nat, +m: Nat, +answer: S.Value,
           emitted: {W.run_with(code,inputs(x),m,10n) == entry(k,x,m,10n) : S.Value},
           exact: {width(k,x) == answer : S.Value}) ->
  {W.run(code,inputs(x),m) == answer : S.Value}:
  Equal.trans(S.Value,W.run(code,inputs(x),m),entry(k,x,m,10n),answer,emitted,
    Equal.trans(S.Value,entry(k,x,m,10n),width(k,x),answer,paths(k,x,m),exact))
