import Base
import ./Semantics.bend as S

# A small, structured fragment of the direct Wasm32 backend.
type Instr is Data:
  Get{index: Nat}
  Set{index: Nat}
  Tee{index: Nat}
  ReadSP{}
  WriteSP{}
  Br{depth: Nat}
  BrIf{depth: Nat}
  False32{}
  True32{}
  Small32{value: Nat}
  Mask32{}
  Count64{}
  And32{}
  Eqz32{}
  Shr64{}
  Sub64{}
  Eq32{}
  Ne32{}
  Lt32{}
  Gt32{}
  Le32{}
  Ge32{}
  Eq64{}
  Ne64{}
  Lt64{}
  Gt64{}
  Le64{}
  Ge64{}

type Code is Data:
  End{}
  Step{instr: Instr, next: Code}
  Block{body: Code, next: Code}
  If32{yes: Code, no: Code, next: Code}

# Tagged subsets of the machine integers. Flag holds a canonical i32
# boolean. Packed holds a direct Wasm32 slice, pointer low, length high.
# Saved is the incoming value of global 1, never used in arithmetic.
type Slot is Data:
  Flag{bit: Bool}
  Small{byte: Nat}
  Long{word: Nat}
  Packed{address: Nat, length: Nat}
  Saved{}
  Mask{}
  Count{}
  Unknown{}

type Locals is Data:
  BaseLocals{}
  SetAt{index: Nat, value: Slot, prev: Locals}

type Stack is Data:
  EmptyStack{}
  Push{top: Slot, rest: Stack}

# Fork records both continuations until the return is observed. Its
# condition chooses one, so a trap on a skipped path has no effect.
type Flow is Data:
  Run{locals: Locals, stack: Stack, sp: Slot}
  Jump{depth: Nat, locals: Locals, sp: Slot}
  Fork{condition: Bool, yes: Flow, no: Flow}
  Trap{}

def get(locals: Locals, +index: Nat) -> Slot:
  match locals:
    case BaseLocals{}:
      Unknown{}
    case SetAt{i, v, prev}:
      Bool.pick(Slot, Nat.is_eq(index, i), v, get(prev, index))

def compare32(instr: Instr, a: Nat, b: Nat) -> Slot:
  match instr:
    case Eq32{}:
      Flag{Nat.is_eq(a, b)}
    case Ne32{}:
      Flag{Nat.is_ne(a, b)}
    case Lt32{}:
      Flag{Nat.is_lt(a, b)}
    case Gt32{}:
      Flag{Nat.is_gt(a, b)}
    case Le32{}:
      Flag{Nat.is_le(a, b)}
    case Ge32{}:
      Flag{Nat.is_ge(a, b)}
    case _:
      Unknown{}

def compare(instr: Instr, +a: Nat, +b: Nat, modulus: Nat) -> Slot:
  match instr:
    case Eq64{}:
      Flag{Nat.is_eq(a, b)}
    case Ne64{}:
      Flag{Nat.is_ne(a, b)}
    case Lt64{}:
      Flag{Nat.is_lt(a, b)}
    case Gt64{}:
      Flag{Nat.is_gt(a, b)}
    case Le64{}:
      Flag{Nat.is_le(a, b)}
    case Ge64{}:
      Flag{Nat.is_ge(a, b)}
    case Sub64{}:
      Long{S.difference(Nat.is_le(b, a), modulus, a, b)}
    case _:
      Unknown{}

# Only valid applications of these instructions are used. An unmodeled
# slot cannot stand for an answer or for the incoming stack pointer.
def step(i: Instr, stack: Stack, +ls: Locals, +sp: Slot, m: Nat) -> Flow:
  match i stack:
    case Get{n} s:
      Run{ls, Push{get(ls, n), s}, sp}
    case Set{n} Push{x, s}:
      Run{SetAt{n, x, ls}, s, sp}
    case Tee{n} Push{+x, s}:
      Run{SetAt{n, x, ls}, Push{x, s}, sp}
    case ReadSP{} s:
      Run{ls, Push{sp, s}, sp}
    case WriteSP{} Push{x, s}:
      Run{ls, s, x}
    case Br{d} EmptyStack{}:
      Jump{d, ls, sp}
    case BrIf{d} Push{Flag{b}, EmptyStack{}}:
      Fork{b, Jump{d, ls, sp}, Run{ls, EmptyStack{}, sp}}
    case Br{d} _:
      Trap{}
    case BrIf{d} _:
      Trap{}
    case False32{} s:
      Run{ls, Push{Flag{False{}}, s}, sp}
    case True32{} s:
      Run{ls, Push{Flag{True{}}, s}, sp}
    case Small32{n} s:
      Run{ls, Push{Small{n}, s}, sp}
    case Mask32{} s:
      Run{ls, Push{Mask{}, s}, sp}
    case Count64{} s:
      Run{ls, Push{Count{}, s}, sp}
    case And32{} Push{Mask{}, Push{Flag{b}, s}}:
      Run{ls, Push{Flag{b}, s}, sp}
    case And32{} Push{Mask{}, Push{Small{x}, s}}:
      Run{ls, Push{Small{x}, s}, sp}
    case Eqz32{} Push{Flag{b}, s}:
      Run{ls, Push{Flag{Bool.not(b)}, s}, sp}
    case Shr64{} Push{Count{}, Push{Packed{addr, len}, s}}:
      Run{ls, Push{Long{len}, s}, sp}
    case op Push{Small{b}, Push{Small{a}, s}}:
      Run{ls, Push{compare32(op, a, b), s}, sp}
    case op Push{Long{b}, Push{Long{a}, s}}:
      Run{ls, Push{compare(op, a, b, m), s}, sp}
    case _ _:
      Trap{}

def leave(f: Flow) -> Flow:
  match f:
    case Jump{0n, ls, sp}:
      Run{ls, EmptyStack{}, sp}
    case Jump{1n+d, ls, sp}:
      Jump{d, ls, sp}
    case Fork{b, y, n}:
      Fork{b, leave(y), leave(n)}
    case other:
      other

def exec(+code: Code, f: Flow, +m: Nat) -> Flow:
  match code f:
    case End{} x:
      x
    case c Fork{b, l, r}:
      Fork{b, exec(c, l, m), exec(c, r, m)}
    case _ Jump{d, ls, sp}:
      Jump{d, ls, sp}
    case Step{i, tail} Run{ls, s, sp}:
      exec(tail, step(i, s, ls, sp, m), m)
    case Block{body, tail} Run{ls, EmptyStack{}, sp}:
      exec(tail, leave(exec(body, Run{ls, EmptyStack{}, sp}, m)), m)
    case If32{yes, no, tail} Run{ls, Push{Flag{b}, s}, sp}:
      +state : Flow = Run{ls, s, sp}
      paths : Flow = Fork{b, exec(yes, state, m), exec(no, state, m)}
      exec(tail, leave(paths), m)
    case _ _:
      Trap{}

# A valid observation requires one result and the original global.
def observe(f: Flow) -> S.Value:
  match f:
    case Run{ls, Push{Flag{b}, EmptyStack{}}, Saved{}}:
      S.Bit{b}
    case Fork{b, y, n}:
      S.choose(S.Bit{b}, observe(y), observe(n))
    case _:
      S.Fault{}

def run(code: Code, locals: Locals, m: Nat) -> S.Value:
  observe(exec(code, Run{locals, EmptyStack{}, Saved{}}, m))
