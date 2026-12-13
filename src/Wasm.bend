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
  Const64{value: Nat}
  Wrap64{}
  Add32{}
  Load8{}
  Extend8{}
  Abort{index: Nat}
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
  IfVoid{yes: Code, next: Code}
  Call{index: Nat, arity: Nat, body: Code, next: Code}

# Tagged subsets of the machine integers. Flag holds a canonical i32
# boolean. Packed holds a direct Wasm32 slice, pointer low, length high.
# Saved is the incoming value of global 1, never used in arithmetic.
type Slot is Data:
  Flag{bit: Bool}
  Small{byte: Nat}
  Signed8{bits: Nat}
  Long{word: Nat}
  Packed{address: Nat, length: Nat, data: List<&2, Nat>}
  Pointer{address: Nat, data: List<&2, Nat>}
  Offset{value: Nat}
  Address{base: Nat, offset: Nat, data: List<&2, Nat>}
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
      Long{S.difference(modulus, a, b)}
    case _:
      Unknown{}

# Relative byte addressing for a slice in linear memory. An invalid
# offset traps before any value from this total lookup is observable.
def byte(data: List<&2, Nat>, i: Nat) -> Nat:
  match data i:
    case Nil{} _:
      0n
    case h <> t 0n:
      h
    case h <> t 1n+j:
      byte(t, j)

# Fail on an unsupported use even when the value would later be discarded.
def push(value: Slot, ls: Locals, stack: Stack, sp: Slot) -> Flow:
  match value:
    case Unknown{}:
      Trap{}
    case x:
      Run{ls, Push{x, stack}, sp}

def step(i: Instr, stack: Stack, +ls: Locals, +sp: Slot, m: Nat) -> Flow:
  match i stack:
    case Get{n} s:
      push(get(ls, n), ls, s, sp)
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
    case Shr64{} Push{Count{}, Push{Packed{addr, len, data}, s}}:
      Run{ls, Push{Long{len}, s}, sp}
    case Const64{n} s:
      Run{ls, Push{Long{n}, s}, sp}
    case Wrap64{} Push{Packed{ptr, size, data}, s}:
      Run{ls, Push{Pointer{ptr, data}, s}, sp}
    case Wrap64{} Push{Long{n}, s}:
      Run{ls, Push{Offset{n}, s}, sp}
    case Add32{} Push{Offset{i}, Push{Pointer{ptr, data}, s}}:
      Run{ls, Push{Address{ptr, i, data}, s}, sp}
    case Load8{} Push{Address{ptr, +i, +data}, s}:
      Fork{Nat.is_lt(i, S.count(data)), Run{ls, Push{Small{byte(data, i)}, s}, sp}, Trap{}}
    case Extend8{} Push{Small{x}, s}:
      Run{ls, Push{Signed8{x}, s}, sp}
    case Extend8{} Push{Flag{False{}}, s}:
      Run{ls, Push{Signed8{0n}, s}, sp}
    case Extend8{} Push{Flag{True{}}, s}:
      Run{ls, Push{Signed8{1n}, s}, sp}
    case Abort{target} _:
      Trap{}
    case op Push{Small{b}, Push{Small{a}, s}}:
      push(compare32(op, a, b), ls, s, sp)
    case op Push{Long{b}, Push{Long{a}, s}}:
      push(compare(op, a, b, m), ls, s, sp)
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

# The supported calls have just the arguments on the stack. The last
# argument is on top and fills the highest numbered parameter.
def enter(+arity: Nat, stack: Stack, ls: Locals, sp: Slot) -> Flow:
  match arity stack:
    case 0n EmptyStack{}:
      Run{ls, EmptyStack{}, sp}
    case 1n+n Push{x, rest}:
      enter(n, rest, SetAt{n, x, ls}, sp)
    case _ _:
      Trap{}

def resume(result: Flow, +caller: Locals) -> Flow:
  match result:
    case Run{frame, stack, sp}:
      Run{caller, stack, sp}
    case Fork{b, yes, no}:
      Fork{b, resume(yes, caller), resume(no, caller)}
    case _:
      Trap{}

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
    case Call{index, arity, body, tail} Run{+ls, stack, sp}:
      called = exec(body, enter(arity, stack, BaseLocals{}, sp), m)
      exec(tail, resume(called, ls), m)
    case IfVoid{yes, tail} Run{ls, Push{Flag{b}, EmptyStack{}}, sp}:
      +state : Flow = Run{ls, EmptyStack{}, sp}
      exec(tail, leave(Fork{b, exec(yes, state, m), state}), m)
    case If32{yes, no, tail} Run{ls, Push{Flag{b}, s}, sp}:
      +state : Flow = Run{ls, s, sp}
      paths : Flow = Fork{b, exec(yes, state, m), exec(no, state, m)}
      exec(tail, leave(paths), m)
    case _ _:
      Trap{}

# Decode an ABI result only when the original global has been restored.
def observe(f: Flow) -> S.Value:
  match f:
    case Run{ls, Push{Small{x}, EmptyStack{}}, Saved{}}:
      S.word(x)
    case Run{ls, Push{Flag{b}, EmptyStack{}}, Saved{}}:
      S.bit(b)
    case Run{ls, Push{Flag{b}, Push{Signed8{x}, EmptyStack{}}}, Saved{}}:
      S.Good{S.Pair{S.Int{8n, x}, S.Bit{b}}}
    case Run{ls, Push{Flag{b}, Push{Small{x}, EmptyStack{}}}, Saved{}}:
      S.Good{S.Pair{S.Word{x}, S.Bit{b}}}
    case Run{ls, Push{Flag{b}, Push{Flag{False{}}, EmptyStack{}}}, Saved{}}:
      S.Good{S.Pair{S.Word{0n}, S.Bit{b}}}
    case Run{ls, Push{Flag{b}, Push{Flag{True{}}, EmptyStack{}}}, Saved{}}:
      S.Good{S.Pair{S.Word{1n}, S.Bit{b}}}
    case Fork{b, y, n}:
      S.choose(S.bit(b), observe(y), observe(n))
    case _:
      S.Fault{}

def run(code: Code, locals: Locals, m: Nat) -> S.Value:
  observe(exec(code, Run{locals, EmptyStack{}, Saved{}}, m))
