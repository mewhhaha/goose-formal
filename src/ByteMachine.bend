import Base
import ./Bits.bend as B
import ./FlatMemory.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Write.bend as T

# A small Wasm machine over real memory. It runs the same instruction
# terms as src/Wasm.bend, whose encoding is compared with the module. An
# operand is an i32 or i64 number and memory is a list of bytes, so
# pointers, records and tables are not distinguished from other numbers.
# An instruction without a rule here is Stuck, which is not a trap of Wasm.
type Val is Data:
  I32{bits: Nat}
  I64{bits: Nat}

type Env is Data:
  Base{}
  Bind{index: Nat, value: Val, prev: Env}

type Stack is Data:
  Empty{}
  Push{top: Val, rest: Stack}

# Pointer is global 1, which ReadSP and WriteSP access. Global 11, the list of moved
# arrays, is zero, as the receipts of the model already require.
type Flow is Data:
  Run{env: Env, stack: Stack, memory: List<&2,Nat>, pointer: Nat}
  Jump{depth: Nat, env: Env, memory: List<&2,Nat>, pointer: Nat}
  Trap{}
  Stuck{}

def bit(b: Bool) -> Nat:
  match b:
    case True{}: 1n
    case False{}: 0n

def truth(b: Bool) -> Val:
  I32{bit(b)}

def get(env: Env, +i: Nat) -> Maybe<&2,Val>:
  match env:
    case Base{}: None{}
    case Bind{k,v,prev}: Bool.pick(Maybe<&2,Val>,Nat.is_eq(i,k),Some{v},get(prev,i))

def pushed(v: Maybe<&2,Val>, env: Env, s: Stack, memory: List<&2,Nat>, sp: Nat) -> Flow:
  match v:
    case None{}: Stuck{}
    case Some{x}: Run{env,Push{x,s},memory,sp}

def loaded(v: F.Access, long: Bool, env: Env, s: Stack, memory: List<&2,Nat>, sp: Nat) -> Flow:
  match v long:
    case F.Loaded{x} True{}: Run{env,Push{I64{x},s},memory,sp}
    case F.Loaded{x} False{}: Run{env,Push{I32{x},s},memory,sp}
    case F.Stored{_} _: Stuck{}
    case F.Trapped{} _: Trap{}

# The effective address is the exact sum of the operand and the offset.
def load(long: Bool, w: T.Width, at: Nat, env: Env, s: Stack, +memory: List<&2,Nat>, sp: Nat) -> Flow:
  loaded(F.load(w,at,memory),long,env,s,memory,sp)

def binary64(i: W.Instr, +a: Nat, +b: Nat) -> Maybe<&2,Val>:
  match i:
    case W.Eq64{}: Some{truth(Nat.is_eq(a,b))}
    case W.Ne64{}: Some{truth(Nat.is_ne(a,b))}
    case W.LtS64{}: Some{truth(Cmp.is_lt(Z.compare(a,b)))}
    case W.GtS64{}: Some{truth(Cmp.is_gt(Z.compare(a,b)))}
    case W.LeS64{}: Some{truth(Cmp.is_le(Z.compare(a,b)))}
    case W.GeS64{}: Some{truth(Cmp.is_ge(Z.compare(a,b)))}
    case W.Lt64{}: Some{truth(Nat.is_lt(a,b))}
    case W.Le64{}: Some{truth(Nat.is_le(a,b))}
    case W.Ge64{}: Some{truth(Nat.is_ge(a,b))}
    case W.And64{}: Some{I64{B.masked(64n,a,b)}}
    case W.Or64{}: Some{I64{B.word_or(64n,a,b)}}
    case W.Xor64{}: Some{I64{B.exclusive(64n,a,b)}}
    case W.Sub64{}: Some{I64{S.difference(64n,a,b)}}
    case W.Mul64{}: Some{I64{S.multiply(64n,a,b)}}
    # Shift counts are taken modulo the width.
    case W.Shr64{}: Some{I64{B.high(B.low(6n,b),a)}}
    case _: None{}

def binary32(i: W.Instr, +a: Nat, +b: Nat) -> Maybe<&2,Val>:
  match i:
    case W.Eq32{}: Some{truth(Nat.is_eq(a,b))}
    case W.Ne32{}: Some{truth(Nat.is_ne(a,b))}
    case W.LtS32{}: Some{truth(Cmp.is_lt(Z.compare32(a,b)))}
    case W.GtS32{}: Some{truth(Cmp.is_gt(Z.compare32(a,b)))}
    case W.LeS32{}: Some{truth(Cmp.is_le(Z.compare32(a,b)))}
    case W.GeS32{}: Some{truth(Cmp.is_ge(Z.compare32(a,b)))}
    case W.Lt32{}: Some{truth(Nat.is_lt(a,b))}
    case W.Gt32{}: Some{truth(Nat.is_gt(a,b))}
    case W.Le32{}: Some{truth(Nat.is_le(a,b))}
    case W.Ge32{}: Some{truth(Nat.is_ge(a,b))}
    case W.Add32{}: Some{I32{S.sum(32n,a,b)}}
    case W.And32{}: Some{I32{B.masked(32n,a,b)}}
    case W.Mul32{}: Some{I32{S.multiply(32n,a,b)}}
    case W.Shl32{}: Some{I32{S.multiply(32n,a,Z.weight(B.low(5n,b)))}}
    case _: None{}

# The second operand is on top.
def binary(i: W.Instr, s: Stack, env: Env, memory: List<&2,Nat>, sp: Nat) -> Flow:
  match s:
    case Push{I64{b},Push{I64{a},s}}: pushed(binary64(i,a,b),env,s,memory,sp)
    case Push{I32{b},Push{I32{a},s}}: pushed(binary32(i,a,b),env,s,memory,sp)
    case _: Stuck{}

def step(i: W.Instr, s: Stack, +env: Env, +memory: List<&2,Nat>, +sp: Nat) -> Flow:
  match i s:
    case W.Get{n} s: pushed(get(env,n),env,s,memory,sp)
    case W.Set{n} Push{v,s}: Run{Bind{n,v,env},s,memory,sp}
    case W.Tee{n} Push{+v,s}: Run{Bind{n,v,env},Push{v,s},memory,sp}
    case W.Drop{} Push{_,s}: Run{env,s,memory,sp}
    case W.ReadSP{} s: Run{env,Push{I32{sp},s},memory,sp}
    case W.WriteSP{} Push{I32{x},s}: Run{env,s,memory,x}
    case W.ReadAliases{} s: Run{env,Push{I32{0n},s},memory,sp}
    # Only the empty list, as in the model.
    case W.RestoreAliases{} Push{I32{0n},s}: Run{env,s,memory,sp}
    case W.False32{} s: Run{env,Push{I32{0n},s},memory,sp}
    case W.True32{} s: Run{env,Push{I32{1n},s},memory,sp}
    case W.Small32{n} s: Run{env,Push{I32{n},s},memory,sp}
    case W.Large32{n} s: Run{env,Push{I32{W.number(n)},s},memory,sp}
    case W.Const64{n} s: Run{env,Push{I64{n},s},memory,sp}
    # The constant 32.
    case W.Count64{} s: Run{env,Push{I64{32n},s},memory,sp}
    case W.Eqz32{} Push{I32{x},s}: Run{env,Push{truth(Nat.is_eq(x,0n)),s},memory,sp}
    case W.Eqz64{} Push{I64{x},s}: Run{env,Push{truth(Nat.is_eq(x,0n)),s},memory,sp}
    case W.Wrap64{} Push{I64{x},s}: Run{env,Push{I32{B.low(32n,x)},s},memory,sp}
    case W.ExtendS32{} Push{I32{x},s}: Run{env,Push{I64{B.extend(31n,32n,x)},s},memory,sp}
    case W.Load64{} Push{I32{a},s}: load(True{},T.Eight{},a,env,s,memory,sp)
    case W.Load8{} Push{I32{a},s}: load(False{},T.One{},a,env,s,memory,sp)
    case W.Load32{o} Push{I32{a},s}: load(False{},T.Four{},Nat.add(a,o),env,s,memory,sp)
    case W.LoadField{True{},o} Push{I32{a},s}: load(True{},T.Eight{},Nat.add(a,W.number(o)),env,s,memory,sp)
    case W.LoadField{False{},o} Push{I32{a},s}: load(False{},T.One{},Nat.add(a,W.number(o)),env,s,memory,sp)
    # A branch that carries values is not described.
    case W.Br{d} Empty{}: Jump{d,env,memory,sp}
    case W.BrIf{d} Push{I32{x},Empty{}}: Bool.pick(Flow,Nat.is_eq(x,0n),Run{env,Empty{},memory,sp},Jump{d,env,memory,sp})
    case op s: binary(op,s,env,memory,sp)

def append(top: Stack, rest: Stack) -> Stack:
  match top:
    case Empty{}: rest
    case Push{v,more}: Push{v,append(more,rest)}

# The end of a block, where a branch to it continues. The results lie on
# top of the operands from before the block.
def leave(f: Flow, saved: Stack) -> Flow:
  match f:
    case Run{env,s,memory,sp}: Run{env,append(s,saved),memory,sp}
    case Jump{0n,env,memory,sp}: Run{env,saved,memory,sp}
    case Jump{1n+d,env,memory,sp}: Jump{d,env,memory,sp}
    case other: other

# The end of an arm that sees the operands from before the block. A
# validated arm never uses them.
def joined(f: Flow, saved: Stack) -> Flow:
  match f:
    case Jump{0n,env,memory,sp}: Run{env,saved,memory,sp}
    case Jump{1n+d,env,memory,sp}: Jump{d,env,memory,sp}
    case other: other

def enter(n: Nat, s: Stack, env: Env, memory: List<&2,Nat>, sp: Nat) -> Flow:
  match n s:
    case 0n _: Run{env,Empty{},memory,sp}
    case 1n+ +k Push{v,rest}: enter(k,rest,Bind{k,v,env},memory,sp)
    case 1n+_ Empty{}: Stuck{}

def dropped(n: Nat, s: Stack) -> Stack:
  match n s:
    case 0n s: s
    case 1n+k Push{_,rest}: dropped(k,rest)
    case 1n+_ Empty{}: Empty{}

# A branch to the outermost label of a function returns from it.
def back(f: Flow, env: Env, saved: Stack) -> Flow:
  match f:
    case Run{_,s,memory,sp}: Run{env,append(s,saved),memory,sp}
    case Jump{0n,_,memory,sp}: Run{env,saved,memory,sp}
    case Jump{1n+_,_,_,_}: Stuck{}
    case other: other

# A branch to a loop starts its body again. Anything else ends the loop.
def repeated(f: Flow, saved: Stack) -> Flow:
  match f:
    case Jump{0n,env,memory,sp}: Run{env,saved,memory,sp}
    case _: Stuck{}

def ended(f: Flow, again: Flow, rest: Flow) -> Flow:
  match f:
    case Jump{0n,_,_,_}: again
    case _: rest

def branch(x: Nat, yes: Flow, no: Flow) -> Flow:
  Bool.pick(Flow,Nat.is_eq(x,0n),no,yes)

# Fuel bounds how often a loop starts. Without fuel the result is Stuck.
def run(fuel: Nat, code: W.Code, f: Flow) -> Flow:
  match fuel code f:
    case _ W.End{} f: f
    case _ _ Jump{d,env,memory,sp}: Jump{d,env,memory,sp}
    case _ _ Trap{}: Trap{}
    case _ _ Stuck{}: Stuck{}
    case fuel W.Step{i,next} Run{env,s,memory,sp}: run(fuel,next,step(i,s,env,memory,sp))
    case +fuel W.Block{body,next} Run{env,s,memory,sp}:
      run(fuel,next,leave(run(fuel,body,Run{env,Empty{},memory,sp}),s))
    case 0n W.Loop{_,_} Run{_,_,_,_}: Stuck{}
    case 1n+ +k W.Loop{+body,+next} Run{env,+s,memory,sp}:
      +first = run(1n+k,body,Run{env,Empty{},memory,sp})
      run(1n+k,next,ended(first,run(k,W.Loop{body,W.End{}},repeated(first,s)),leave(first,s)))
    case +fuel W.IfVoid{yes,next} Run{+env,Push{I32{x},+s},+memory,+sp}:
      run(fuel,next,leave(branch(x,run(fuel,yes,Run{env,Empty{},memory,sp}),Run{env,Empty{},memory,sp}),s))
    case +fuel W.IfElse{yes,no,next} Run{+env,Push{I32{x},+s},+memory,+sp}:
      run(fuel,next,leave(branch(x,run(fuel,yes,Run{env,Empty{},memory,sp}),run(fuel,no,Run{env,Empty{},memory,sp})),s))
    case +fuel W.If32{yes,no,next} Run{+env,Push{I32{x},+s},+memory,+sp}:
      run(fuel,next,joined(branch(x,run(fuel,yes,Run{env,s,memory,sp}),run(fuel,no,Run{env,s,memory,sp})),s))
    case +fuel W.If64{yes,no,next} Run{+env,Push{I32{x},+s},+memory,+sp}:
      run(fuel,next,joined(branch(x,run(fuel,yes,Run{env,s,memory,sp}),run(fuel,no,Run{env,s,memory,sp})),s))
    case +fuel W.Call{_,+n,body,next} Run{+env,+s,memory,sp}:
      run(fuel,next,back(run(fuel,body,enter(n,s,Base{},memory,sp)),env,dropped(n,s)))
    case _ _ Run{_,_,_,_}: Stuck{}

# What a caller sees of a run: the results, the memory and the pointer.
type Outcome is Data:
  Returned{stack: Stack, memory: List<&2,Nat>, pointer: Nat}
  Failed{}
  Unknown{}

def outcome(f: Flow) -> Outcome:
  match f:
    case Run{_,s,memory,sp}: Returned{s,memory,sp}
    case Jump{0n,_,memory,sp}: Returned{Empty{},memory,sp}
    case Jump{1n+_,_,_,_}: Unknown{}
    case Trap{}: Failed{}
    case Stuck{}: Unknown{}
