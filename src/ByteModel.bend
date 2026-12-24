import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./ByteMachine.bend as C
import ./FlatMemory.bend as F
import ./RecordMemory.bend as M
import ./Residue.bend as Q
import ./RootMachine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Write.bend as T

# A third machine between the model in Wasm.bend and the one on bytes in
# ByteMachine.bend. Its operands say which numbers and which places in a
# record they stand for, so each one has an image in both machines. Every
# run here has the same result in the model, and the same result on bytes
# if the records are in memory. Where only the model has a rule, Other
# keeps the model's own state and nothing is claimed about bytes.
type V is Data:
  Bit{bit: Bool}
  Byte{number: Nat}
  Word{number: Nat}
  Big{number: Nat}
  Long{number: Nat}
  Place{base: Nat, offset: Nat, record: M.Record}
  Pointer{}

type Env is Data:
  Base{}
  Bind{index: Nat, value: V, prev: Env}

type Stack is Data:
  Empty{}
  Push{top: V, rest: Stack}

type Flow is Data:
  Run{env: Env, stack: Stack}
  Jump{depth: Nat, env: Env}
  Fork{condition: Bool, yes: Flow, no: Flow}
  Trap{}
  Other{flow: W.Flow}

# The images in the model.
def slot(v: V) -> W.Slot:
  match v:
    case Bit{b}: W.Flag{b}
    case Byte{n}: W.Small{n}
    case Word{n}: W.Full32{n}
    case Big{n}: W.Large{n}
    case Long{n}: W.Long{n}
    case Place{a,o,r}: W.Record{a,o,M.readonly(r)}
    case Pointer{}: W.Saved{}

def locals(env: Env) -> W.Locals:
  match env:
    case Base{}: W.BaseLocals{}
    case Bind{i,v,prev}: W.SetAt{i,slot(v),locals(prev)}

def operands(s: Stack) -> W.Stack:
  match s:
    case Empty{}: W.EmptyStack{}
    case Push{v,rest}: W.Push{slot(v),operands(rest)}

def state() -> W.State:
  W.Plain{W.Saved{}}

def flow(f: Flow) -> W.Flow:
  match f:
    case Run{env,s}: W.Run{locals(env),operands(s),state()}
    case Jump{d,env}: W.Jump{d,locals(env),state()}
    case Fork{b,l,r}: W.Fork{b,flow(l),flow(r)}
    case Trap{}: W.Trap{}
    case Other{f}: f

# The images on bytes, for a stack pointer sp.
def number(v: V, sp: Nat) -> C.Val:
  match v:
    case Bit{b}: C.I32{C.bit(b)}
    case Byte{n}: C.I32{n}
    case Word{n}: C.I32{n}
    case Big{n}: C.I32{n}
    case Long{n}: C.I64{n}
    case Place{a,o,_}: C.I32{Nat.add(a,o)}
    case Pointer{}: C.I32{sp}

def frame(env: Env, +sp: Nat) -> C.Env:
  match env:
    case Base{}: C.Base{}
    case Bind{i,v,prev}: C.Bind{i,number(v,sp),frame(prev,sp)}

def values(s: Stack, +sp: Nat) -> C.Stack:
  match s:
    case Empty{}: C.Empty{}
    case Push{v,rest}: C.Push{number(v,sp),values(rest,sp)}

# Every record that an operand points into is in memory.
def Sound(v: V, +memory: List<&2,Nat>) -> Data:
  match v:
    case Bit{_}: Unit
    case Byte{_}: Unit
    case Word{_}: Unit
    case Big{_}: Unit
    case Long{_}: Unit
    case Place{+a,_,r}: M.Placed(r,a,memory)
    case Pointer{}: Unit

def Framed(env: Env, +memory: List<&2,Nat>) -> Data:
  match env:
    case Base{}: Unit
    case Bind{_,v,prev}: +Sigma<Sound(v,memory), _ => Framed(prev,memory)>

def Stacked(s: Stack, +memory: List<&2,Nat>) -> Data:
  match s:
    case Empty{}: Unit
    case Push{v,rest}: +Sigma<Sound(v,memory), _ => Stacked(rest,memory)>

# The byte machine is in the image of this state.
def Same(f: Flow, +c: C.Flow, +memory: List<&2,Nat>, +sp: Nat) -> Type:
  match f:
    case Run{+env,+s}:
      {c == C.Run{frame(env,sp),values(s,sp),memory,sp} : C.Flow} & +Sigma<Framed(env,memory), _ => Stacked(s,memory)>
    case Jump{d,+env}: {c == C.Jump{d,frame(env,sp),memory,sp} : C.Flow} & Framed(env,memory)
    case Fork{b,l,r}: Bool.pick(Type,b,Same(l,c,memory,sp),Same(r,c,memory,sp))
    case Trap{}: Unit
    case Other{_}: Unit

# Limits of the model's loops, which no rule here uses.
type Knobs is Data:
  Knobs{m: Nat, limit: Nat, inner: Nat, budget: Nat}

def advance(i: W.Instr, s: W.Stack, ls: W.Locals, k: Knobs) -> W.Flow:
  match k:
    case Knobs{m,_,_,budget}: W.advance_step(i,s,ls,state(),m,budget)

def go(code: W.Code, f: W.Flow, k: Knobs) -> W.Flow:
  match k:
    case Knobs{m,limit,inner,budget}:
      W.machine(~W.bounded,code,f,m,limit,inner,budget)

# The instructions with a rule on bytes. Relation covers the i64
# instructions that the model computes from two plain numbers.
type Relation is Data:
  Eq{}
  Ne{}
  LtS{}
  GtS{}
  LeS{}
  GeS{}
  Lt{}
  Le{}
  Ge{}
  And{}
  Or{}
  Xor{}
  Sub{}

type Constant is Data:
  No{}
  Yes{}
  Small{value: Nat}
  Large{value: W.Immediate}
  Wide{value: Nat}

type Op is Data:
  Get{index: Nat}
  Set{index: Nat}
  Tee{index: Nat}
  Drop{}
  ReadSP{}
  WriteSP{}
  Literal{value: Constant}
  Zero32{}
  Zero64{}
  Add32{}
  Load{wide: Bool, offset: W.Immediate}
  Here{wide: Bool}
  Br{depth: Nat}
  BrIf{depth: Nat}
  Pair{relation: Relation}

def relation(r: Relation) -> W.Instr:
  match r:
    case Eq{}: W.Eq64{}
    case Ne{}: W.Ne64{}
    case LtS{}: W.LtS64{}
    case GtS{}: W.GtS64{}
    case LeS{}: W.LeS64{}
    case GeS{}: W.GeS64{}
    case Lt{}: W.Lt64{}
    case Le{}: W.Le64{}
    case Ge{}: W.Ge64{}
    case And{}: W.And64{}
    case Or{}: W.Or64{}
    case Xor{}: W.Xor64{}
    case Sub{}: W.Sub64{}

def constant(c: Constant) -> W.Instr:
  match c:
    case No{}: W.False32{}
    case Yes{}: W.True32{}
    case Small{n}: W.Small32{n}
    case Large{n}: W.Large32{n}
    case Wide{n}: W.Const64{n}

def literal(c: Constant) -> V:
  match c:
    case No{}: Bit{False{}}
    case Yes{}: Bit{True{}}
    case Small{n}: Byte{n}
    case Large{n}: Big{W.number(n)}
    case Wide{n}: Long{n}

def instruction(op: Op) -> W.Instr:
  match op:
    case Get{n}: W.Get{n}
    case Set{n}: W.Set{n}
    case Tee{n}: W.Tee{n}
    case Drop{}: W.Drop{}
    case ReadSP{}: W.ReadSP{}
    case WriteSP{}: W.WriteSP{}
    case Literal{c}: constant(c)
    case Zero32{}: W.Eqz32{}
    case Zero64{}: W.Eqz64{}
    case Add32{}: W.Add32{}
    case Load{wide,o}: W.LoadField{wide,o}
    case Here{wide}: M.read(wide)
    case Br{d}: W.Br{d}
    case BrIf{d}: W.BrIf{d}
    case Pair{r}: relation(r)

def look(env: Env, +i: Nat) -> Maybe<&2,V>:
  match env:
    case Base{}: None{}
    case Bind{k,v,prev}: Bool.pick(Maybe<&2,V>,Nat.is_eq(i,k),Some{v},look(prev,i))

def pushed(v: Maybe<&2,V>, env: Env, s: Stack) -> Flow:
  match v:
    case None{}: Trap{}
    case Some{x}: Run{env,Push{x,s}}

def related(r: Relation, +a: Nat, +b: Nat) -> V:
  match r:
    case Eq{}: Bit{Nat.is_eq(a,b)}
    case Ne{}: Bit{Nat.is_ne(a,b)}
    case LtS{}: Bit{Cmp.is_lt(Z.compare(a,b))}
    case GtS{}: Bit{Cmp.is_gt(Z.compare(a,b))}
    case LeS{}: Bit{Cmp.is_le(Z.compare(a,b))}
    case GeS{}: Bit{Cmp.is_ge(Z.compare(a,b))}
    case Lt{}: Bit{Nat.is_lt(a,b)}
    case Le{}: Bit{Nat.is_le(a,b)}
    case Ge{}: Bit{Nat.is_ge(a,b)}
    case And{}: Long{B.masked(64n,a,b)}
    case Or{}: Long{B.word_or(64n,a,b)}
    case Xor{}: Long{B.exclusive(64n,a,b)}
    case Sub{}: Long{S.difference(64n,a,b)}

# A pointer moves only to the first byte of a field, so the address is
# inside memory and doesn't wrap.
def moved(field: Maybe<&2,M.Value>, +a: Nat, +n: Nat, +r: M.Record, +env: Env, +s: Stack) -> Flow:
  match field:
    case Some{_}: Run{env,Push{Place{a,n,r},s}}
    case None{}: Other{W.Run{locals(env),W.Push{W.Record{a,n,M.readonly(r)},operands(s)},state()}}

def fetched(field: Maybe<&2,M.Value>, wide: Bool, +env: Env, +s: Stack) -> Flow:
  match field wide:
    case Some{M.Number{M.Long{x}}} True{}: Run{env,Push{Long{x},s}}
    case Some{M.Number{M.Small{x}}} False{}: Run{env,Push{Byte{x},s}}
    case Some{M.Number{M.Flag{b}}} False{}: Run{env,Push{Bit{b},s}}
    case +out +wide: Other{M.taken(out,wide,locals(env),operands(s),state())}

def model(op: Op, s: Stack, env: Env, k: Knobs) -> W.Flow:
  advance(instruction(op),operands(s),locals(env),k)

def step(op: Op, s: Stack, +env: Env, +k: Knobs) -> Flow:
  match op s:
    case Get{n} s: pushed(look(env,n),env,s)
    case Set{n} Push{v,s}: Run{Bind{n,v,env},s}
    case Tee{n} Push{+v,s}: Run{Bind{n,v,env},Push{v,s}}
    case Drop{} Push{_,s}: Run{env,s}
    case ReadSP{} s: Run{env,Push{Pointer{},s}}
    case WriteSP{} Push{Pointer{},s}: Run{env,s}
    case Literal{c} s: Run{env,Push{literal(c),s}}
    case Zero32{} Push{Bit{b},s}: Run{env,Push{Bit{Bool.not(b)},s}}
    case Zero32{} Push{Word{n},s}: Run{env,Push{Bit{Nat.is_eq(n,0n)},s}}
    case Zero64{} Push{Long{n},s}: Run{env,Push{Bit{Nat.is_eq(n,0n)},s}}
    case Add32{} Push{Bit{True{}},Push{Place{+a,0n,+r},s}}: moved(M.get(r,1n),a,1n,r,env,s)
    case Add32{} Push{Byte{+n},Push{Place{+a,0n,+r},s}}: moved(M.get(r,n),a,n,r,env,s)
    case Add32{} Push{Big{+n},Push{Place{+a,0n,+r},s}}: moved(M.get(r,n),a,n,r,env,s)
    case Load{wide,o} Push{Place{_,at,r},s}: fetched(M.get(r,Nat.add(at,W.number(o))),wide,env,s)
    case Here{wide} Push{Place{_,at,r},s}: fetched(M.get(r,at),wide,env,s)
    case Br{d} Empty{}: Jump{d,env}
    case BrIf{+d} Push{Bit{b},Empty{}}: Fork{b,Jump{d,env},Run{env,Empty{}}}
    case Pair{r} Push{Long{b},Push{Long{a},s}}: Run{env,Push{related(r,a,b),s}}
    case op s: Other{model(op,s,env,k)}

# Each step is a step of the model.
def slots(v: Maybe<&2,V>) -> W.Slot:
  match v:
    case None{}: W.Unknown{}
    case Some{x}: slot(x)

def found(b: Bool, +v: V, +more: Maybe<&2,V>) ->
  {Bool.pick(W.Slot,b,slot(v),slots(more)) == slots(Bool.pick(Maybe<&2,V>,b,Some{v},more)) : W.Slot}:
  match b:
    case True{}: {==}
    case False{}: {==}

def looked(env: Env, +i: Nat) -> {W.get(locals(env),i) == slots(look(env,i)) : W.Slot}:
  match env:
    case Base{}: {==}
    case Bind{+k,+v,+prev}:
      %Equal.sym(W.Slot,W.get(locals(prev),i),slots(look(prev,i)),looked(prev,i)) :
        {Bool.pick(W.Slot,Nat.is_eq(i,k),slot(v),_) == slots(Bool.pick(Maybe<&2,V>,Nat.is_eq(i,k),Some{v},look(prev,i))) : W.Slot}
      found(Nat.is_eq(i,k),v,look(prev,i))

def pushes(v: Maybe<&2,V>, +env: Env, +s: Stack) ->
  {flow(pushed(v,env,s)) == W.push(slots(v),locals(env),operands(s),state()) : W.Flow}:
  match v:
    case None{}: {==}
    case Some{Bit{+b}}: {==}
    case Some{Byte{+n}}: {==}
    case Some{Word{+n}}: {==}
    case Some{Big{+n}}: {==}
    case Some{Long{+n}}: {==}
    case Some{Place{+a,+o,+r}}: {==}
    case Some{Pointer{}}: {==}

def moves(field: Maybe<&2,M.Value>, +a: Nat, +n: Nat, +r: M.Record, +env: Env, +s: Stack) ->
  {flow(moved(field,a,n,r,env,s)) == W.Run{locals(env),W.Push{W.Record{a,n,M.readonly(r)},operands(s)},state()} : W.Flow}:
  match field:
    case None{}: {==}
    case Some{_}: {==}


def fetches(field: Maybe<&2,M.Value>, wide: Bool, +env: Env, +s: Stack) ->
  {flow(fetched(field,wide,env,s)) == M.taken(field,wide,locals(env),operands(s),state()) : W.Flow}:
  match field wide:
    case None{} True{}: {==}
    case Some{M.Number{M.Long{_}}} True{}: {==}
    case Some{M.Number{M.Ones{_}}} True{}: {==}
    case Some{M.Number{M.Small{_}}} True{}: {==}
    case Some{M.Number{M.Flag{_}}} True{}: {==}
    case Some{M.Other{_}} True{}: {==}
    case Some{M.Part{_}} True{}: {==}
    case None{} False{}: {==}
    case Some{M.Number{M.Long{_}}} False{}: {==}
    case Some{M.Number{M.Ones{_}}} False{}: {==}
    case Some{M.Number{M.Small{_}}} False{}: {==}
    case Some{M.Number{M.Flag{_}}} False{}: {==}
    case Some{M.Other{_}} False{}: {==}
    case Some{M.Part{_}} False{}: {==}

def Models(op: Op, s: Stack, +env: Env, +k: Knobs) -> Type:
  {flow(step(op,s,env,k)) == model(op,s,env,k) : W.Flow}

def models_constant(c: Constant, s: Stack, +env: Env, k: Knobs) -> Models(Literal{c},s,env,k):
  match c s k:
    case No{} Empty{} Knobs{_,_,_,_}: {==}
    case No{} Push{Bit{_},Empty{}} Knobs{_,_,_,_}: {==}
    case No{} Push{Bit{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case No{} Push{Byte{_},Empty{}} Knobs{_,_,_,_}: {==}
    case No{} Push{Byte{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case No{} Push{Word{_},Empty{}} Knobs{_,_,_,_}: {==}
    case No{} Push{Word{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case No{} Push{Big{_},Empty{}} Knobs{_,_,_,_}: {==}
    case No{} Push{Big{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case No{} Push{Long{_},Empty{}} Knobs{_,_,_,_}: {==}
    case No{} Push{Long{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case No{} Push{Place{_,_,_},_} Knobs{_,_,_,_}: {==}
    case No{} Push{Pointer{},_} Knobs{_,_,_,_}: {==}
    case Yes{} Empty{} Knobs{_,_,_,_}: {==}
    case Yes{} Push{Bit{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Yes{} Push{Bit{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Yes{} Push{Byte{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Yes{} Push{Byte{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Yes{} Push{Word{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Yes{} Push{Word{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Yes{} Push{Big{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Yes{} Push{Big{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Yes{} Push{Long{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Yes{} Push{Long{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Yes{} Push{Place{_,_,_},_} Knobs{_,_,_,_}: {==}
    case Yes{} Push{Pointer{},_} Knobs{_,_,_,_}: {==}
    case Small{_} Empty{} Knobs{_,_,_,_}: {==}
    case Small{_} Push{Bit{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Small{_} Push{Bit{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Small{_} Push{Byte{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Small{_} Push{Byte{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Small{_} Push{Word{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Small{_} Push{Word{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Small{_} Push{Big{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Small{_} Push{Big{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Small{_} Push{Long{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Small{_} Push{Long{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Small{_} Push{Place{_,_,_},_} Knobs{_,_,_,_}: {==}
    case Small{_} Push{Pointer{},_} Knobs{_,_,_,_}: {==}
    case Large{_} Empty{} Knobs{_,_,_,_}: {==}
    case Large{_} Push{Bit{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Large{_} Push{Bit{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Large{_} Push{Byte{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Large{_} Push{Byte{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Large{_} Push{Word{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Large{_} Push{Word{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Large{_} Push{Big{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Large{_} Push{Big{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Large{_} Push{Long{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Large{_} Push{Long{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Large{_} Push{Place{_,_,_},_} Knobs{_,_,_,_}: {==}
    case Large{_} Push{Pointer{},_} Knobs{_,_,_,_}: {==}
    case Wide{_} Empty{} Knobs{_,_,_,_}: {==}
    case Wide{_} Push{Bit{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Wide{_} Push{Bit{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Wide{_} Push{Byte{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Wide{_} Push{Byte{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Wide{_} Push{Word{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Wide{_} Push{Word{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Wide{_} Push{Big{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Wide{_} Push{Big{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Wide{_} Push{Long{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Wide{_} Push{Long{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Wide{_} Push{Place{_,_,_},_} Knobs{_,_,_,_}: {==}
    case Wide{_} Push{Pointer{},_} Knobs{_,_,_,_}: {==}

def models_set(s: Stack, +n: Nat, +env: Env, k: Knobs) -> Models(Set{n},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_}: {==}

def models_tee(s: Stack, +n: Nat, +env: Env, k: Knobs) -> Models(Tee{n},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_}: {==}

def models_drop(s: Stack, +env: Env, k: Knobs) -> Models(Drop{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_}: {==}

def models_write(s: Stack, +env: Env, k: Knobs) -> Models(WriteSP{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_}: {==}

def models_zero32(s: Stack, +env: Env, k: Knobs) -> Models(Zero32{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_}: {==}

def models_zero64(s: Stack, +env: Env, k: Knobs) -> Models(Zero64{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_}: {==}

def models_branch(s: Stack, +d: Nat, +env: Env, k: Knobs) -> Models(Br{d},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_}: {==}

def models_choice(s: Stack, +d: Nat, +env: Env, k: Knobs) -> Models(BrIf{d},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_}: {==}

def models_add(s: Stack, +env: Env, k: Knobs) -> Models(Add32{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_}: {==}
    case Push{Bit{True{}},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Byte{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Word{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Big{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Long{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Place{+a,0n,+r},+s}} Knobs{_,_,_,_}: moves(M.get(r,1n),a,1n,r,env,s)
    case Push{Bit{True{}},Push{Place{_,1n+_,_},_}} Knobs{_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Pointer{},_}} Knobs{_,_,_,_}: {==}
    case Push{Bit{False{}},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Byte{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Word{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Big{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Long{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Pointer{},_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{+n},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Byte{+n},Push{Bit{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{+n},Push{Byte{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{+n},Push{Word{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{+n},Push{Big{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{+n},Push{Long{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{+n},Push{Place{+a,0n,+r},+s}} Knobs{_,_,_,_}: moves(M.get(r,n),a,n,r,env,s)
    case Push{Byte{+n},Push{Place{_,1n+_,_},_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{+n},Push{Pointer{},_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{Byte{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{Word{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{Big{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{Long{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{Pointer{},_}} Knobs{_,_,_,_}: {==}
    case Push{Big{+n},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Big{+n},Push{Bit{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Big{+n},Push{Byte{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Big{+n},Push{Word{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Big{+n},Push{Big{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Big{+n},Push{Long{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Big{+n},Push{Place{+a,0n,+r},+s}} Knobs{_,_,_,_}: moves(M.get(r,n),a,n,r,env,s)
    case Push{Big{+n},Push{Place{_,1n+_,_},_}} Knobs{_,_,_,_}: {==}
    case Push{Big{+n},Push{Pointer{},_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{Byte{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{Word{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{Big{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{Long{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{Pointer{},_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Word{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Big{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Long{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},Push{Byte{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},Push{Word{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},Push{Big{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},Push{Long{_},_}} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},Push{Place{_,_,_},_}} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},Push{Pointer{},_}} Knobs{_,_,_,_}: {==}

def models_load(s: Stack, +wide: Bool, +o: W.Immediate, +env: Env, k: Knobs) -> Models(Load{wide,o},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},_} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},_} Knobs{_,_,_,_}: {==}
    case Push{Word{_},_} Knobs{_,_,_,_}: {==}
    case Push{Big{_},_} Knobs{_,_,_,_}: {==}
    case Push{Long{_},_} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_}: {==}
    case Push{Place{+a,+at,+r},+s} Knobs{_,_,_,_}:
      Equal.trans(W.Flow,flow(fetched(M.get(r,Nat.add(at,W.number(o))),wide,env,s)),
        M.taken(M.get(r,Nat.add(at,W.number(o))),wide,locals(env),operands(s),state()),
        W.load_field(W.field(M.readonly(r),Nat.add(at,W.number(o))),wide,locals(env),operands(s),state()),
        fetches(M.get(r,Nat.add(at,W.number(o))),wide,env,s),
        Equal.sym(W.Flow,W.load_field(W.field(M.readonly(r),Nat.add(at,W.number(o))),wide,locals(env),operands(s),state()),
          M.taken(M.get(r,Nat.add(at,W.number(o))),wide,locals(env),operands(s),state()),
          M.immutable(r,Nat.add(at,W.number(o)),wide,locals(env),operands(s),state())))

def models_here(s: Stack, wide: Bool, +env: Env, k: Knobs) -> Models(Here{wide},s,env,k):
  match s wide k:
    case Empty{} True{} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},_} True{} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},_} True{} Knobs{_,_,_,_}: {==}
    case Push{Word{_},_} True{} Knobs{_,_,_,_}: {==}
    case Push{Big{_},_} True{} Knobs{_,_,_,_}: {==}
    case Push{Long{_},_} True{} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},_} True{} Knobs{_,_,_,_}: {==}
    case Empty{} False{} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},_} False{} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},_} False{} Knobs{_,_,_,_}: {==}
    case Push{Word{_},_} False{} Knobs{_,_,_,_}: {==}
    case Push{Big{_},_} False{} Knobs{_,_,_,_}: {==}
    case Push{Long{_},_} False{} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},_} False{} Knobs{_,_,_,_}: {==}
    case Push{Place{+a,+at,+r},+s} True{} Knobs{_,_,_,_}:
      Equal.trans(W.Flow,flow(fetched(M.get(r,at),True{},env,s)),M.taken(M.get(r,at),True{},locals(env),operands(s),state()),
        W.load_field(W.field(M.readonly(r),at),True{},locals(env),operands(s),state()),fetches(M.get(r,at),True{},env,s),
        Equal.sym(W.Flow,W.load_field(W.field(M.readonly(r),at),True{},locals(env),operands(s),state()),
          M.taken(M.get(r,at),True{},locals(env),operands(s),state()),
          M.immutable(r,at,True{},locals(env),operands(s),state())))
    case Push{Place{+a,+at,+r},+s} False{} Knobs{_,_,_,_}:
      Equal.trans(W.Flow,flow(fetched(M.get(r,at),False{},env,s)),M.taken(M.get(r,at),False{},locals(env),operands(s),state()),
        W.load_field(W.field(M.readonly(r),at),False{},locals(env),operands(s),state()),fetches(M.get(r,at),False{},env,s),
        Equal.sym(W.Flow,W.load_field(W.field(M.readonly(r),at),False{},locals(env),operands(s),state()),
          M.taken(M.get(r,at),False{},locals(env),operands(s),state()),
          M.immutable(r,at,False{},locals(env),operands(s),state())))

def models_numbers(r: Relation, +a: Nat, +b: Nat, +s: Stack, +env: Env, k: Knobs) ->
  Models(Pair{r},Push{Long{b},Push{Long{a},s}},env,k):
  match r k:
    case Eq{} Knobs{_,_,_,_}: {==}
    case Ne{} Knobs{_,_,_,_}: {==}
    case LtS{} Knobs{_,_,_,_}: {==}
    case GtS{} Knobs{_,_,_,_}: {==}
    case LeS{} Knobs{_,_,_,_}: {==}
    case GeS{} Knobs{_,_,_,_}: {==}
    case Lt{} Knobs{_,_,_,_}: {==}
    case Le{} Knobs{_,_,_,_}: {==}
    case Ge{} Knobs{_,_,_,_}: {==}
    case And{} Knobs{_,_,_,_}: {==}
    case Or{} Knobs{_,_,_,_}: {==}
    case Xor{} Knobs{_,_,_,_}: {==}
    case Sub{} Knobs{_,_,_,_}: {==}

def models_pair(s: Stack, +r: Relation, +env: Env, +k: Knobs) -> Models(Pair{r},s,env,k):
  match s:
    case Empty{}: {==}
    case Push{Bit{_},_}: {==}
    case Push{Byte{_},_}: {==}
    case Push{Word{_},_}: {==}
    case Push{Big{_},_}: {==}
    case Push{Place{_,_,_},_}: {==}
    case Push{Pointer{},_}: {==}
    case Push{Long{_},Empty{}}: {==}
    case Push{Long{_},Push{Bit{_},_}}: {==}
    case Push{Long{_},Push{Byte{_},_}}: {==}
    case Push{Long{_},Push{Word{_},_}}: {==}
    case Push{Long{_},Push{Big{_},_}}: {==}
    case Push{Long{_},Push{Place{_,_,_},_}}: {==}
    case Push{Long{_},Push{Pointer{},_}}: {==}
    case Push{Long{+b},Push{Long{+a},+s}}: models_numbers(r,a,b,s,env,k)

def models_got(+n: Nat, s: Stack, +env: Env, k: Knobs) ->
  {model(Get{n},s,env,k) == W.push(W.get(locals(env),n),locals(env),operands(s),state()) : W.Flow}:
  match s k:
    case Empty{} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_}: {==}

def models_get(+n: Nat, +s: Stack, +env: Env, +k: Knobs) -> Models(Get{n},s,env,k):
  %Equal.sym(W.Flow,model(Get{n},s,env,k),W.push(W.get(locals(env),n),locals(env),operands(s),state()),models_got(n,s,env,k)) :
    {flow(pushed(look(env,n),env,s)) == _ : W.Flow}
  %Equal.sym(W.Slot,W.get(locals(env),n),slots(look(env,n)),looked(env,n)) :
    {flow(pushed(look(env,n),env,s)) == W.push(_,locals(env),operands(s),state()) : W.Flow}
  pushes(look(env,n),env,s)

def models_read(s: Stack, +env: Env, k: Knobs) -> Models(ReadSP{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_}: {==}

def models(op: Op, +s: Stack, +env: Env, +k: Knobs) -> Models(op,s,env,k):
  match op:
    case Get{+n}: models_get(n,s,env,k)
    case Set{+n}: models_set(s,n,env,k)
    case Tee{+n}: models_tee(s,n,env,k)
    case Drop{}: models_drop(s,env,k)
    case ReadSP{}: models_read(s,env,k)
    case WriteSP{}: models_write(s,env,k)
    case Literal{c}: models_constant(c,s,env,k)
    case Zero32{}: models_zero32(s,env,k)
    case Zero64{}: models_zero64(s,env,k)
    case Add32{}: models_add(s,env,k)
    case Load{+wide,+o}: models_load(s,wide,o,env,k)
    case Here{wide}: models_here(s,wide,env,k)
    case Br{+d}: models_branch(s,d,env,k)
    case BrIf{+d}: models_choice(s,d,env,k)
    case Pair{+r}: models_pair(s,r,env,k)

# Programs of these instructions. Resolve is the call that follows moved
# arrays, which returns its first argument at once if none has moved.
type Code is Data:
  End{}
  Do{op: Op, next: Code}
  Block{body: Code, next: Code}
  If32{yes: Code, no: Code, next: Code}
  If64{yes: Code, no: Code, next: Code}
  IfElse{yes: Code, no: Code, next: Code}
  IfVoid{yes: Code, next: Code}
  Call{index: W.Immediate, arity: Nat, body: Code, next: Code}
  Resolve{index: W.Immediate, next: Code}

def code(p: Code) -> W.Code:
  match p:
    case End{}: W.End{}
    case Do{op,p}: W.Step{instruction(op),code(p)}
    case Block{b,p}: W.Block{code(b),code(p)}
    case If32{y,n,p}: W.If32{code(y),code(n),code(p)}
    case If64{y,n,p}: W.If64{code(y),code(n),code(p)}
    case IfElse{y,n,p}: W.IfElse{code(y),code(n),code(p)}
    case IfVoid{y,p}: W.IfVoid{code(y),code(p)}
    case Call{i,n,b,p}: W.Call{i,n,code(b),code(p)}
    case Resolve{i,p}: W.Call{i,2n,R.resolver(),code(p)}

def leave(f: Flow) -> Flow:
  match f:
    case Run{env,s}: Run{env,s}
    case Jump{0n,env}: Run{env,Empty{}}
    case Jump{1n+d,env}: Jump{d,env}
    case Fork{b,l,r}: Fork{b,leave(l),leave(r)}
    case Trap{}: Trap{}
    case Other{f}: Other{W.leave(f)}

def append(s: Stack, saved: Stack) -> Stack:
  match s:
    case Empty{}: saved
    case Push{v,rest}: Push{v,append(rest,saved)}

def restore(f: Flow, +saved: Stack) -> Flow:
  match f:
    case Run{env,s}: Run{env,append(s,saved)}
    case Jump{d,env}: Jump{d,env}
    case Fork{b,l,r}: Fork{b,restore(l,saved),restore(r,saved)}
    case Trap{}: Trap{}
    case Other{f}: Other{W.restore(operands(saved),f)}

# The model drops the operands below an arm that ends in a branch. They
# would still be there on bytes, so nothing is claimed about that case.
def joined(f: Flow, +saved: Stack) -> Flow:
  match f saved:
    case Run{env,s} _: Run{env,s}
    case Jump{0n,env} Empty{}: Run{env,Empty{}}
    case Jump{0n,env} Push{_,_}: Other{W.Run{locals(env),W.EmptyStack{},state()}}
    case Jump{1n+d,env} _: Jump{d,env}
    case Fork{b,l,r} +saved: Fork{b,joined(l,saved),joined(r,saved)}
    case Trap{} _: Trap{}
    case Other{f} _: Other{W.leave(f)}

def enter(n: Nat, s: Stack, env: Env) -> Flow:
  match n s:
    case 0n _: Run{env,Empty{}}
    case 1n+ +k Push{v,rest}: enter(k,rest,Bind{k,v,env})
    case 1n+_ Empty{}: Trap{}

def pending(n: Nat, s: Stack) -> Stack:
  match n s:
    case 0n s: s
    case 1n+k Push{_,rest}: pending(k,rest)
    case 1n+_ Empty{}: Empty{}

def resume(f: Flow, +env: Env) -> Flow:
  match f:
    case Run{_,s}: Run{env,s}
    case Jump{_,_}: Trap{}
    case Fork{b,l,r}: Fork{b,resume(l,env),resume(r,env)}
    case Trap{}: Trap{}
    case Other{f}: Other{W.resume(f,locals(env))}

type Size is Data:
  Tiny{bit: Bool}
  Less{number: Nat}
  More{number: Nat}

def sized(n: Size) -> V:
  match n:
    case Tiny{b}: Bit{b}
    case Less{n}: Byte{n}
    case More{n}: Big{n}

def run(p: Code, f: Flow, +k: Knobs) -> Flow:
  match p f:
    case End{} f: f
    case +p Fork{b,l,r}: Fork{b,run(p,l,k),run(p,r,k)}
    case _ Jump{d,env}: Jump{d,env}
    case _ Trap{}: Trap{}
    case p Other{f}: Other{go(code(p),f,k)}
    case Do{op,p} Run{env,s}: run(p,step(op,s,env,k),k)
    case Block{b,p} Run{env,s}: run(p,restore(leave(run(b,Run{env,Empty{}},k)),s),k)
    case If32{y,n,p} Run{+env,Push{Bit{b},+s}}: run(p,joined(Fork{b,run(y,Run{env,s},k),run(n,Run{env,s},k)},s),k)
    case If64{y,n,p} Run{+env,Push{Bit{b},+s}}: run(p,joined(Fork{b,run(y,Run{env,s},k),run(n,Run{env,s},k)},s),k)
    case IfElse{y,n,p} Run{+env,Push{Bit{b},s}}:
      run(p,restore(leave(Fork{b,run(y,Run{env,Empty{}},k),run(n,Run{env,Empty{}},k)}),s),k)
    case IfVoid{y,p} Run{+env,Push{Bit{b},s}}:
      run(p,restore(leave(Fork{b,run(y,Run{env,Empty{}},k),Run{env,Empty{}}}),s),k)
    case Call{_,+n,b,p} Run{+env,+s}: run(p,restore(resume(run(b,enter(n,s,Base{}),k),env),pending(n,s)),k)
    case Resolve{_,p} Run{env,Push{Bit{_},Push{Place{a,o,r},s}}}: run(p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},k)
    case Resolve{_,p} Run{env,Push{Byte{_},Push{Place{a,o,r},s}}}: run(p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},k)
    case Resolve{_,p} Run{env,Push{Big{_},Push{Place{a,o,r},s}}}: run(p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},k)
    case p Run{env,s}: Other{go(code(p),W.Run{locals(env),operands(s),state()},k)}

# The model's control flow has the same images.
def leaves(f: Flow) -> {flow(leave(f)) == W.leave(flow(f)) : W.Flow}:
  match f:
    case Run{_,_}: {==}
    case Jump{0n,_}: {==}
    case Jump{1n+_,_}: {==}
    case Trap{}: {==}
    case Other{_}: {==}
    case Fork{+b,+l,+r}:
      %leaves(l) : {W.Fork{b,flow(leave(l)),flow(leave(r))} == W.Fork{b,_,W.leave(flow(r))} : W.Flow}
      %leaves(r) : {W.Fork{b,flow(leave(l)),flow(leave(r))} == W.Fork{b,flow(leave(l)),_} : W.Flow}
      {==}

def appends(s: Stack, +saved: Stack) -> {operands(append(s,saved)) == W.append(operands(s),operands(saved)) : W.Stack}:
  match s:
    case Empty{}: {==}
    case Push{+v,+rest}:
      %appends(rest,saved) : {W.Push{slot(v),operands(append(rest,saved))} == W.Push{slot(v),_} : W.Stack}
      {==}

def bare(s: Stack) -> {append(s,Empty{}) == s : Stack}:
  match s:
    case Empty{}: {==}
    case Push{+v,+rest}:
      %bare(rest) : {Push{v,append(rest,Empty{})} == Push{v,_} : Stack}
      {==}

def forked(+b: Bool, +l: W.Flow, +r: W.Flow, +x: W.Flow, +y: W.Flow, left: {l == x : W.Flow}, right: {r == y : W.Flow}) ->
  {W.Fork{b,l,r} == W.Fork{b,x,y} : W.Flow}:
  %left : {W.Fork{b,l,r} == W.Fork{b,_,y} : W.Flow}
  %right : {W.Fork{b,l,r} == W.Fork{b,l,_} : W.Flow}
  {==}

def restores_none(f: Flow) -> {flow(restore(f,Empty{})) == flow(f) : W.Flow}:
  match f:
    case Run{+env,+s}:
      %Equal.sym(Stack,append(s,Empty{}),s,bare(s)) : {W.Run{locals(env),operands(_),state()} == W.Run{locals(env),operands(s),state()} : W.Flow}
      {==}
    case Jump{_,_}: {==}
    case Trap{}: {==}
    case Other{_}: {==}
    case Fork{+b,+l,+r}:
      forked(b,flow(restore(l,Empty{})),flow(restore(r,Empty{})),flow(l),flow(r),restores_none(l),restores_none(r))

def restores_some(f: Flow, +v: V, +rest: Stack) ->
  {flow(restore(f,Push{v,rest})) == W.restore_paths(operands(Push{v,rest}),flow(f)) : W.Flow}:
  match f:
    case Run{+env,+s}:
      %appends(s,Push{v,rest}) : {W.Run{locals(env),operands(append(s,Push{v,rest})),state()} == W.Run{locals(env),_,state()} : W.Flow}
      {==}
    case Jump{_,_}: {==}
    case Trap{}: {==}
    case Other{_}: {==}
    case Fork{+b,+l,+r}:
      forked(b,flow(restore(l,Push{v,rest})),flow(restore(r,Push{v,rest})),W.restore_paths(operands(Push{v,rest}),flow(l)),
        W.restore_paths(operands(Push{v,rest}),flow(r)),restores_some(l,v,rest),restores_some(r,v,rest))

def restores(+f: Flow, saved: Stack) -> {flow(restore(f,saved)) == W.restore(operands(saved),flow(f)) : W.Flow}:
  match saved:
    case Empty{}: restores_none(f)
    case Push{+v,+rest}: restores_some(f,v,rest)

def joins(f: Flow, saved: Stack) -> {flow(joined(f,saved)) == W.leave(flow(f)) : W.Flow}:
  match f saved:
    case Run{_,_} _: {==}
    case Jump{0n,_} Empty{}: {==}
    case Jump{0n,_} Push{_,_}: {==}
    case Jump{1n+_,_} _: {==}
    case Trap{} _: {==}
    case Other{_} _: {==}
    case Fork{+b,+l,+r} +saved:
      forked(b,flow(joined(l,saved)),flow(joined(r,saved)),W.leave(flow(l)),W.leave(flow(r)),joins(l,saved),joins(r,saved))

def enters(n: Nat, s: Stack, +env: Env) -> {flow(enter(n,s,env)) == W.enter(n,operands(s),locals(env),state()) : W.Flow}:
  match n s:
    case 0n _: {==}
    case 1n+ +k Push{+v,rest}: enters(k,rest,Bind{k,v,env})
    case 1n+_ Empty{}: {==}

def pends(n: Nat, s: Stack) -> {operands(pending(n,s)) == W.pending(n,operands(s)) : W.Stack}:
  match n s:
    case 0n _: {==}
    case 1n+k Push{_,rest}: pends(k,rest)
    case 1n+_ Empty{}: {==}

def returns(s: Stack) -> {W.returned(operands(s)) == operands(s) : W.Stack}:
  match s:
    case Empty{}: {==}
    case Push{Bit{_},_}: {==}
    case Push{Byte{_},_}: {==}
    case Push{Word{_},_}: {==}
    case Push{Big{_},_}: {==}
    case Push{Long{_},_}: {==}
    case Push{Place{_,_,_},_}: {==}
    case Push{Pointer{},_}: {==}

def resumes(f: Flow, +env: Env) -> {flow(resume(f,env)) == W.resume(flow(f),locals(env)) : W.Flow}:
  match f:
    case Run{_,+s}:
      %Equal.sym(W.Stack,W.returned(operands(s)),operands(s),returns(s)) :
        {W.Run{locals(env),operands(s),state()} == W.Run{locals(env),_,state()} : W.Flow}
      {==}
    case Jump{_,_}: {==}
    case Trap{}: {==}
    case Other{_}: {==}
    case Fork{+b,+l,+r}:
      forked(b,flow(resume(l,env)),flow(resume(r,env)),W.resume(flow(l),locals(env)),W.resume(flow(r),locals(env)),
        resumes(l,env),resumes(r,env))

def shares(env: Env) -> {W.shared(locals(env)) == W.BaseLocals{} : W.Locals}:
  match env:
    case Base{}: {==}
    case Bind{_,_,prev}: shares(prev)

# No operand here is an output buffer, so every call is an ordinary one.
def invokes(+body: W.Code, n: Nat, s: Stack, +base: W.Locals) ->
  {W.invoke(body,n,operands(s),state(),base) == W.Ordinary{W.enter(n,operands(s),base,state())} : W.Invocation}:
  match n s:
    case 0n _: {==}
    case 1n _: {==}
    case 3n+_ _: {==}
    case 2n Empty{}: {==}
    case 2n Push{Bit{_},_}: {==}
    case 2n Push{Byte{_},_}: {==}
    case 2n Push{Word{_},_}: {==}
    case 2n Push{Big{_},_}: {==}
    case 2n Push{Place{_,_,_},_}: {==}
    case 2n Push{Pointer{},_}: {==}
    case 2n Push{Long{_},Empty{}}: {==}
    case 2n Push{Long{_},Push{Bit{_},_}}: {==}
    case 2n Push{Long{_},Push{Byte{_},_}}: {==}
    case 2n Push{Long{_},Push{Word{_},_}}: {==}
    case 2n Push{Long{_},Push{Big{_},_}}: {==}
    case 2n Push{Long{_},Push{Long{_},_}}: {==}
    case 2n Push{Long{_},Push{Place{_,_,_},_}}: {==}
    case 2n Push{Long{_},Push{Pointer{},_}}: {==}

# One step of the model's control flow, for any body.
def goes_step(+i: W.Instr, +c: W.Code, +ls: W.Locals, +s: W.Stack, k: Knobs) ->
  {go(W.Step{i,c},W.Run{ls,s,state()},k) == go(c,advance(i,s,ls,k),k) : W.Flow}:
  match k:
    case Knobs{_,_,_,_}: {==}

def goes_end(f: W.Flow, k: Knobs) -> {go(W.End{},f,k) == f : W.Flow}:
  match f k:
    case W.Run{_,_,_} Knobs{_,_,_,_}: {==}
    case W.Jump{_,_,_} Knobs{_,_,_,_}: {==}
    case W.Fork{_,_,_} Knobs{_,_,_,_}: {==}
    case W.Trap{} Knobs{_,_,_,_}: {==}
    case W.Exited{_,_} Knobs{_,_,_,_}: {==}

def goes_fork(c: W.Code, +b: Bool, +l: W.Flow, +r: W.Flow, k: Knobs) ->
  {go(c,W.Fork{b,l,r},k) == W.Fork{b,go(c,l,k),go(c,r,k)} : W.Flow}:
  match c k:
    case W.End{} +k:
      %Equal.sym(W.Flow,go(W.End{},l,k),l,goes_end(l,k)) : {go(W.End{},W.Fork{b,l,r},k) == W.Fork{b,_,go(W.End{},r,k)} : W.Flow}
      %Equal.sym(W.Flow,go(W.End{},r,k),r,goes_end(r,k)) : {go(W.End{},W.Fork{b,l,r},k) == W.Fork{b,l,_} : W.Flow}
      goes_end(W.Fork{b,l,r},k)
    case W.Step{_,_} Knobs{_,_,_,_}: {==}
    case W.Block{_,_} Knobs{_,_,_,_}: {==}
    case W.Loop{_,_} Knobs{_,_,_,_}: {==}
    case W.If32{_,_,_} Knobs{_,_,_,_}: {==}
    case W.If64{_,_,_} Knobs{_,_,_,_}: {==}
    case W.IfVoid{_,_} Knobs{_,_,_,_}: {==}
    case W.IfElse{_,_,_} Knobs{_,_,_,_}: {==}
    case W.Call{_,_,_,_} Knobs{_,_,_,_}: {==}

def goes_jump(c: W.Code, +d: Nat, +ls: W.Locals, k: Knobs) -> {go(c,W.Jump{d,ls,state()},k) == W.Jump{d,ls,state()} : W.Flow}:
  match c k:
    case W.End{} Knobs{_,_,_,_}: {==}
    case W.Step{_,_} Knobs{_,_,_,_}: {==}
    case W.Block{_,_} Knobs{_,_,_,_}: {==}
    case W.Loop{_,_} Knobs{_,_,_,_}: {==}
    case W.If32{_,_,_} Knobs{_,_,_,_}: {==}
    case W.If64{_,_,_} Knobs{_,_,_,_}: {==}
    case W.IfVoid{_,_} Knobs{_,_,_,_}: {==}
    case W.IfElse{_,_,_} Knobs{_,_,_,_}: {==}
    case W.Call{_,_,_,_} Knobs{_,_,_,_}: {==}

def goes_trap(c: W.Code, k: Knobs) -> {go(c,W.Trap{},k) == W.Trap{} : W.Flow}:
  match c k:
    case W.End{} Knobs{_,_,_,_}: {==}
    case W.Step{_,_} Knobs{_,_,_,_}: {==}
    case W.Block{_,_} Knobs{_,_,_,_}: {==}
    case W.Loop{_,_} Knobs{_,_,_,_}: {==}
    case W.If32{_,_,_} Knobs{_,_,_,_}: {==}
    case W.If64{_,_,_} Knobs{_,_,_,_}: {==}
    case W.IfVoid{_,_} Knobs{_,_,_,_}: {==}
    case W.IfElse{_,_,_} Knobs{_,_,_,_}: {==}
    case W.Call{_,_,_,_} Knobs{_,_,_,_}: {==}

def goes_block(+b: W.Code, +c: W.Code, +ls: W.Locals, +s: W.Stack, k: Knobs) ->
  {go(W.Block{b,c},W.Run{ls,s,state()},k) == go(c,W.restore(s,W.leave(go(b,W.Run{ls,W.EmptyStack{},state()},k))),k) : W.Flow}:
  match k:
    case Knobs{_,_,_,_}: {==}

def goes_if32(+y: W.Code, +n: W.Code, +c: W.Code, +b: Bool, +ls: W.Locals, +s: W.Stack, k: Knobs) ->
  {go(W.If32{y,n,c},W.Run{ls,W.Push{W.Flag{b},s},state()},k) ==
   go(c,W.leave(W.Fork{b,go(y,W.Run{ls,s,state()},k),go(n,W.Run{ls,s,state()},k)}),k) : W.Flow}:
  match k:
    case Knobs{_,_,_,_}: {==}

def goes_if64(+y: W.Code, +n: W.Code, +c: W.Code, +b: Bool, +ls: W.Locals, +s: W.Stack, k: Knobs) ->
  {go(W.If64{y,n,c},W.Run{ls,W.Push{W.Flag{b},s},state()},k) ==
   go(c,W.leave(W.Fork{b,go(y,W.Run{ls,s,state()},k),go(n,W.Run{ls,s,state()},k)}),k) : W.Flow}:
  match k:
    case Knobs{_,_,_,_}: {==}

def goes_else(+y: W.Code, +n: W.Code, +c: W.Code, +b: Bool, +ls: W.Locals, +s: W.Stack, k: Knobs) ->
  {go(W.IfElse{y,n,c},W.Run{ls,W.Push{W.Flag{b},s},state()},k) ==
   go(c,W.restore(s,W.leave(W.Fork{b,go(y,W.Run{ls,W.EmptyStack{},state()},k),go(n,W.Run{ls,W.EmptyStack{},state()},k)})),k) : W.Flow}:
  match k:
    case Knobs{_,_,_,_}: {==}

def goes_if(+y: W.Code, +c: W.Code, +b: Bool, +ls: W.Locals, +s: W.Stack, k: Knobs) ->
  {go(W.IfVoid{y,c},W.Run{ls,W.Push{W.Flag{b},s},state()},k) ==
   go(c,W.restore(s,W.leave(W.Fork{b,go(y,W.Run{ls,W.EmptyStack{},state()},k),W.Run{ls,W.EmptyStack{},state()}})),k) : W.Flow}:
  match k:
    case Knobs{_,_,_,_}: {==}

# A call whose context is an ordinary one.
def goes_called(+n: Nat, +b: W.Code, +c: W.Code, +ls: W.Locals, +s: W.Stack, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat,
                +context: W.Invocation) -> W.Flow:
  called = W.machine(~W.bounded,b,W.call_entry(context,inner),m,W.call_limit(context,limit,inner),inner,W.unallocated(context,budget))
  W.machine(~W.bounded,c,W.restore(W.pending(n,s),W.return_to(context,called,ls)),m,limit,inner,budget)

def goes_call(+i: W.Immediate, +n: Nat, +b: W.Code, +c: W.Code, +env: Env, +s: Stack, k: Knobs) ->
  {go(W.Call{i,n,b,c},W.Run{locals(env),operands(s),state()},k) ==
   go(c,W.restore(W.pending(n,operands(s)),W.resume(go(b,W.enter(n,operands(s),W.BaseLocals{},state()),k),locals(env))),k) : W.Flow}:
  match k:
    case Knobs{+m,+limit,+inner,+budget}:
      %invokes(b,n,s,W.BaseLocals{}) :
        {goes_called(n,b,c,locals(env),operands(s),m,limit,inner,budget,W.invoke(b,n,operands(s),state(),W.shared(locals(env)))) ==
         goes_called(n,b,c,locals(env),operands(s),m,limit,inner,budget,_) : W.Flow}
      %Equal.sym(W.Locals,W.shared(locals(env)),W.BaseLocals{},shares(env)) :
        {goes_called(n,b,c,locals(env),operands(s),m,limit,inner,budget,W.invoke(b,n,operands(s),state(),_)) ==
         goes_called(n,b,c,locals(env),operands(s),m,limit,inner,budget,W.invoke(b,n,operands(s),state(),W.BaseLocals{})) : W.Flow}
      {==}

# The call that looks for a moved array returns the pointer it was given.
# Its test of the empty list leaves a branch that is never taken.
def goes_kept(+i: W.Immediate, +c: W.Code, +env: Env, n: Size, +a: Nat, +o: Nat, +r: M.Record, s: Stack, k: Knobs) ->
  {go(W.Call{i,2n,R.resolver(),c},W.Run{locals(env),operands(Push{sized(n),Push{Place{a,o,r},s}}),state()},k) ==
   go(c,W.Fork{True{},W.Run{locals(env),operands(Push{Place{a,o,r},s}),state()},W.Trap{}},k) : W.Flow}:
  match n s k:
    case Tiny{_} Empty{} Knobs{_,_,_,_}: {==}
    case Tiny{_} Push{_,_} Knobs{_,_,_,_}: {==}
    case Less{_} Empty{} Knobs{_,_,_,_}: {==}
    case Less{_} Push{_,_} Knobs{_,_,_,_}: {==}
    case More{_} Empty{} Knobs{_,_,_,_}: {==}
    case More{_} Push{_,_} Knobs{_,_,_,_}: {==}


# Every run has the same result in the model.
def cong(~f: W.Flow -> W.Flow, +a: W.Flow, +b: W.Flow, same: {a == b : W.Flow}) -> {f(a) == f(b) : W.Flow}:
  %same : {f(a) == f(_) : W.Flow}
  {==}

def within(+saved: Stack, +f: Flow, +x: W.Flow, same: {flow(f) == x : W.Flow}) ->
  {flow(restore(leave(f),saved)) == W.restore(operands(saved),W.leave(x)) : W.Flow}:
  %same : {flow(restore(leave(f),saved)) == W.restore(operands(saved),W.leave(_)) : W.Flow}
  %leaves(f) : {flow(restore(leave(f),saved)) == W.restore(operands(saved),_) : W.Flow}
  restores(leave(f),saved)

def beside(+saved: Stack, +f: Flow, +x: W.Flow, same: {flow(f) == x : W.Flow}) ->
  {flow(joined(f,saved)) == W.leave(x) : W.Flow}:
  %same : {flow(joined(f,saved)) == W.leave(_) : W.Flow}
  joins(f,saved)

def called(+n: Nat, +env: Env, +s: Stack, +f: Flow, +x: W.Flow, same: {flow(f) == x : W.Flow}) ->
  {flow(restore(resume(f,env),pending(n,s))) == W.restore(W.pending(n,operands(s)),W.resume(x,locals(env))) : W.Flow}:
  %same : {flow(restore(resume(f,env),pending(n,s))) == W.restore(W.pending(n,operands(s)),W.resume(_,locals(env))) : W.Flow}
  %resumes(f,env) : {flow(restore(resume(f,env),pending(n,s))) == W.restore(W.pending(n,operands(s)),_) : W.Flow}
  %pends(n,s) : {flow(restore(resume(f,env),pending(n,s))) == W.restore(_,flow(resume(f,env))) : W.Flow}
  restores(resume(f,env),pending(n,s))

# The rest of the program p after one node, whose result on both sides is
# known to agree.
def onward(+p: Code, +f: Flow, +x: W.Flow, +whole: W.Flow, +k: Knobs, rest: {flow(run(p,f,k)) == go(code(p),flow(f),k) : W.Flow},
           same: {flow(f) == x : W.Flow}, first: {whole == go(code(p),x,k) : W.Flow}) -> {flow(run(p,f,k)) == whole : W.Flow}:
  %Equal.sym(W.Flow,whole,go(code(p),x,k),first) : {flow(run(p,f,k)) == _ : W.Flow}
  %same : {flow(run(p,f,k)) == go(code(p),_,k) : W.Flow}
  rest

def entered(+b: Code, +n: Nat, +s: Stack, +k: Knobs, same: {flow(run(b,enter(n,s,Base{}),k)) == go(code(b),flow(enter(n,s,Base{})),k) : W.Flow}) ->
  {flow(run(b,enter(n,s,Base{}),k)) == go(code(b),W.enter(n,operands(s),W.BaseLocals{},state()),k) : W.Flow}:
  %enters(n,s,Base{}) : {flow(run(b,enter(n,s,Base{}),k)) == go(code(b),_,k) : W.Flow}
  same

def follows(p: Code, f: Flow, +k: Knobs) -> {flow(run(p,f,k)) == go(code(p),flow(f),k) : W.Flow}:
  match p f:
    case End{} Run{+env,+s}: Equal.sym(W.Flow,go(W.End{},flow(Run{env,s}),k),flow(Run{env,s}),goes_end(flow(Run{env,s}),k))
    case End{} Jump{+d,+env}: Equal.sym(W.Flow,go(W.End{},flow(Jump{d,env}),k),flow(Jump{d,env}),goes_end(flow(Jump{d,env}),k))
    case End{} Fork{+q,+l,+r}: Equal.sym(W.Flow,go(W.End{},flow(Fork{q,l,r}),k),flow(Fork{q,l,r}),goes_end(flow(Fork{q,l,r}),k))
    case End{} Trap{}: Equal.sym(W.Flow,go(W.End{},flow(Trap{}),k),flow(Trap{}),goes_end(flow(Trap{}),k))
    case End{} Other{+f}: Equal.sym(W.Flow,go(W.End{},flow(Other{f}),k),flow(Other{f}),goes_end(flow(Other{f}),k))
    case Do{+op,+p} Run{+env,+s}:
      onward(p,step(op,s,env,k),
        model(op,s,env,k),
        go(code(Do{op,p}),W.Run{locals(env),operands(s),state()},k),k,follows(p,step(op,s,env,k),k),
        models(op,s,env,k),
        goes_step(instruction(op),code(p),locals(env),operands(s),k))
    case Block{+b,+p} Run{+env,+s}:
      onward(p,restore(leave(run(b,Run{env,Empty{}},k)),s),
        W.restore(operands(s),W.leave(go(code(b),W.Run{locals(env),W.EmptyStack{},state()},k))),
        go(code(Block{b,p}),W.Run{locals(env),operands(s),state()},k),k,follows(p,restore(leave(run(b,Run{env,Empty{}},k)),s),k),
        within(s,run(b,Run{env,Empty{}},k),go(code(b),W.Run{locals(env),W.EmptyStack{},state()},k),follows(b,Run{env,Empty{}},k)),
        goes_block(code(b),code(p),locals(env),operands(s),k))
    case If32{+y,+n,+p} Run{+env,Push{Bit{+q},+s}}:
      onward(p,joined(Fork{q,run(y,Run{env,s},k),run(n,Run{env,s},k)},s),
        W.leave(W.Fork{q,go(code(y),W.Run{locals(env),operands(s),state()},k),go(code(n),W.Run{locals(env),operands(s),state()},k)}),
        go(code(If32{y,n,p}),W.Run{locals(env),operands(Push{Bit{q},s}),state()},k),k,follows(p,joined(Fork{q,run(y,Run{env,s},k),run(n,Run{env,s},k)},s),k),
        beside(s,Fork{q,run(y,Run{env,s},k),run(n,Run{env,s},k)},W.Fork{q,go(code(y),W.Run{locals(env),operands(s),state()},k),go(code(n),W.Run{locals(env),operands(s),state()},k)},forked(q,flow(run(y,Run{env,s},k)),flow(run(n,Run{env,s},k)),go(code(y),W.Run{locals(env),operands(s),state()},k),go(code(n),W.Run{locals(env),operands(s),state()},k),follows(y,Run{env,s},k),follows(n,Run{env,s},k))),
        goes_if32(code(y),code(n),code(p),q,locals(env),operands(s),k))
    case If32{+y,+n,+p} Run{_,Empty{}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Byte{_},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Word{_},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Big{_},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Long{_},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Place{_,_,_},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Pointer{},_}}: {==}
    case If64{+y,+n,+p} Run{+env,Push{Bit{+q},+s}}:
      onward(p,joined(Fork{q,run(y,Run{env,s},k),run(n,Run{env,s},k)},s),
        W.leave(W.Fork{q,go(code(y),W.Run{locals(env),operands(s),state()},k),go(code(n),W.Run{locals(env),operands(s),state()},k)}),
        go(code(If64{y,n,p}),W.Run{locals(env),operands(Push{Bit{q},s}),state()},k),k,follows(p,joined(Fork{q,run(y,Run{env,s},k),run(n,Run{env,s},k)},s),k),
        beside(s,Fork{q,run(y,Run{env,s},k),run(n,Run{env,s},k)},W.Fork{q,go(code(y),W.Run{locals(env),operands(s),state()},k),go(code(n),W.Run{locals(env),operands(s),state()},k)},forked(q,flow(run(y,Run{env,s},k)),flow(run(n,Run{env,s},k)),go(code(y),W.Run{locals(env),operands(s),state()},k),go(code(n),W.Run{locals(env),operands(s),state()},k),follows(y,Run{env,s},k),follows(n,Run{env,s},k))),
        goes_if64(code(y),code(n),code(p),q,locals(env),operands(s),k))
    case If64{+y,+n,+p} Run{_,Empty{}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Byte{_},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Word{_},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Big{_},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Long{_},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Place{_,_,_},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Pointer{},_}}: {==}
    case IfElse{+y,+n,+p} Run{+env,Push{Bit{+q},+s}}:
      onward(p,restore(leave(Fork{q,run(y,Run{env,Empty{}},k),run(n,Run{env,Empty{}},k)}),s),
        W.restore(operands(s),W.leave(W.Fork{q,go(code(y),W.Run{locals(env),W.EmptyStack{},state()},k),go(code(n),W.Run{locals(env),W.EmptyStack{},state()},k)})),
        go(code(IfElse{y,n,p}),W.Run{locals(env),operands(Push{Bit{q},s}),state()},k),k,follows(p,restore(leave(Fork{q,run(y,Run{env,Empty{}},k),run(n,Run{env,Empty{}},k)}),s),k),
        within(s,Fork{q,run(y,Run{env,Empty{}},k),run(n,Run{env,Empty{}},k)},W.Fork{q,go(code(y),W.Run{locals(env),W.EmptyStack{},state()},k),go(code(n),W.Run{locals(env),W.EmptyStack{},state()},k)},forked(q,flow(run(y,Run{env,Empty{}},k)),flow(run(n,Run{env,Empty{}},k)),go(code(y),W.Run{locals(env),W.EmptyStack{},state()},k),go(code(n),W.Run{locals(env),W.EmptyStack{},state()},k),follows(y,Run{env,Empty{}},k),follows(n,Run{env,Empty{}},k))),
        goes_else(code(y),code(n),code(p),q,locals(env),operands(s),k))
    case IfElse{+y,+n,+p} Run{_,Empty{}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Byte{_},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Word{_},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Big{_},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Long{_},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Place{_,_,_},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Pointer{},_}}: {==}
    case IfVoid{+y,+p} Run{+env,Push{Bit{+q},+s}}:
      onward(p,restore(leave(Fork{q,run(y,Run{env,Empty{}},k),Run{env,Empty{}}}),s),
        W.restore(operands(s),W.leave(W.Fork{q,go(code(y),W.Run{locals(env),W.EmptyStack{},state()},k),W.Run{locals(env),W.EmptyStack{},state()}})),
        go(code(IfVoid{y,p}),W.Run{locals(env),operands(Push{Bit{q},s}),state()},k),k,follows(p,restore(leave(Fork{q,run(y,Run{env,Empty{}},k),Run{env,Empty{}}}),s),k),
        within(s,Fork{q,run(y,Run{env,Empty{}},k),Run{env,Empty{}}},W.Fork{q,go(code(y),W.Run{locals(env),W.EmptyStack{},state()},k),W.Run{locals(env),W.EmptyStack{},state()}},forked(q,flow(run(y,Run{env,Empty{}},k)),W.Run{locals(env),W.EmptyStack{},state()},go(code(y),W.Run{locals(env),W.EmptyStack{},state()},k),W.Run{locals(env),W.EmptyStack{},state()},follows(y,Run{env,Empty{}},k),{==})),
        goes_if(code(y),code(p),q,locals(env),operands(s),k))
    case IfVoid{+y,+p} Run{_,Empty{}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Byte{_},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Word{_},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Big{_},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Long{_},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Place{_,_,_},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Pointer{},_}}: {==}
    case Call{+i,+n,+b,+p} Run{+env,+s}:
      onward(p,restore(resume(run(b,enter(n,s,Base{}),k),env),pending(n,s)),
        W.restore(W.pending(n,operands(s)),W.resume(go(code(b),W.enter(n,operands(s),W.BaseLocals{},state()),k),locals(env))),
        go(code(Call{i,n,b,p}),W.Run{locals(env),operands(s),state()},k),k,follows(p,restore(resume(run(b,enter(n,s,Base{}),k),env),pending(n,s)),k),
        called(n,env,s,run(b,enter(n,s,Base{}),k),go(code(b),W.enter(n,operands(s),W.BaseLocals{},state()),k),entered(b,n,s,k,follows(b,enter(n,s,Base{}),k))),
        goes_call(i,n,code(b),code(p),env,s,k))
    case Resolve{+i,+p} Run{+env,Push{Bit{+q},Push{Place{+a,+o,+r},+s}}}:
      onward(p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},
        flow(Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}}),
        go(code(Resolve{i,p}),W.Run{locals(env),operands(Push{Bit{q},Push{Place{a,o,r},s}}),state()},k),k,follows(p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},k),
        {==},
        goes_kept(i,code(p),env,Tiny{q},a,o,r,s,k))
    case Resolve{+i,+p} Run{_,Push{Bit{_},Empty{}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Bit{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Byte{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Word{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Big{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Long{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Pointer{},_}}}: {==}
    case Resolve{+i,+p} Run{+env,Push{Byte{+q},Push{Place{+a,+o,+r},+s}}}:
      onward(p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},
        flow(Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}}),
        go(code(Resolve{i,p}),W.Run{locals(env),operands(Push{Byte{q},Push{Place{a,o,r},s}}),state()},k),k,follows(p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},k),
        {==},
        goes_kept(i,code(p),env,Less{q},a,o,r,s,k))
    case Resolve{+i,+p} Run{_,Push{Byte{_},Empty{}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Bit{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Byte{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Word{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Big{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Long{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Pointer{},_}}}: {==}
    case Resolve{+i,+p} Run{+env,Push{Big{+q},Push{Place{+a,+o,+r},+s}}}:
      onward(p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},
        flow(Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}}),
        go(code(Resolve{i,p}),W.Run{locals(env),operands(Push{Big{q},Push{Place{a,o,r},s}}),state()},k),k,follows(p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},k),
        {==},
        goes_kept(i,code(p),env,More{q},a,o,r,s,k))
    case Resolve{+i,+p} Run{_,Push{Big{_},Empty{}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Bit{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Byte{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Word{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Big{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Long{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Pointer{},_}}}: {==}
    case Resolve{+i,+p} Run{_,Empty{}}: {==}
    case Resolve{+i,+p} Run{_,Push{Word{_},_}}: {==}
    case Resolve{+i,+p} Run{_,Push{Long{_},_}}: {==}
    case Resolve{+i,+p} Run{_,Push{Place{_,_,_},_}}: {==}
    case Resolve{+i,+p} Run{_,Push{Pointer{},_}}: {==}
    case Do{+op,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run(Do{op,p},l,k)),flow(run(Do{op,p},r,k))},
        W.Fork{q,go(code(Do{op,p}),flow(l),k),go(code(Do{op,p}),flow(r),k)},go(code(Do{op,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run(Do{op,p},l,k)),flow(run(Do{op,p},r,k)),go(code(Do{op,p}),flow(l),k),go(code(Do{op,p}),flow(r),k),
          follows(Do{op,p},l,k),follows(Do{op,p},r,k)),
        Equal.sym(W.Flow,go(code(Do{op,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(Do{op,p}),flow(l),k),go(code(Do{op,p}),flow(r),k)},
          goes_fork(code(Do{op,p}),q,flow(l),flow(r),k)))
    case Do{+op,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(Do{op,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(Do{op,p}),d,locals(env),k))
    case Do{+op,+p} Trap{}: Equal.sym(W.Flow,go(code(Do{op,p}),W.Trap{},k),W.Trap{},goes_trap(code(Do{op,p}),k))
    case Do{+op,+p} Other{_}: {==}
    case Block{+b,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run(Block{b,p},l,k)),flow(run(Block{b,p},r,k))},
        W.Fork{q,go(code(Block{b,p}),flow(l),k),go(code(Block{b,p}),flow(r),k)},go(code(Block{b,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run(Block{b,p},l,k)),flow(run(Block{b,p},r,k)),go(code(Block{b,p}),flow(l),k),go(code(Block{b,p}),flow(r),k),
          follows(Block{b,p},l,k),follows(Block{b,p},r,k)),
        Equal.sym(W.Flow,go(code(Block{b,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(Block{b,p}),flow(l),k),go(code(Block{b,p}),flow(r),k)},
          goes_fork(code(Block{b,p}),q,flow(l),flow(r),k)))
    case Block{+b,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(Block{b,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(Block{b,p}),d,locals(env),k))
    case Block{+b,+p} Trap{}: Equal.sym(W.Flow,go(code(Block{b,p}),W.Trap{},k),W.Trap{},goes_trap(code(Block{b,p}),k))
    case Block{+b,+p} Other{_}: {==}
    case If32{+y,+n,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run(If32{y,n,p},l,k)),flow(run(If32{y,n,p},r,k))},
        W.Fork{q,go(code(If32{y,n,p}),flow(l),k),go(code(If32{y,n,p}),flow(r),k)},go(code(If32{y,n,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run(If32{y,n,p},l,k)),flow(run(If32{y,n,p},r,k)),go(code(If32{y,n,p}),flow(l),k),go(code(If32{y,n,p}),flow(r),k),
          follows(If32{y,n,p},l,k),follows(If32{y,n,p},r,k)),
        Equal.sym(W.Flow,go(code(If32{y,n,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(If32{y,n,p}),flow(l),k),go(code(If32{y,n,p}),flow(r),k)},
          goes_fork(code(If32{y,n,p}),q,flow(l),flow(r),k)))
    case If32{+y,+n,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(If32{y,n,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(If32{y,n,p}),d,locals(env),k))
    case If32{+y,+n,+p} Trap{}: Equal.sym(W.Flow,go(code(If32{y,n,p}),W.Trap{},k),W.Trap{},goes_trap(code(If32{y,n,p}),k))
    case If32{+y,+n,+p} Other{_}: {==}
    case If64{+y,+n,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run(If64{y,n,p},l,k)),flow(run(If64{y,n,p},r,k))},
        W.Fork{q,go(code(If64{y,n,p}),flow(l),k),go(code(If64{y,n,p}),flow(r),k)},go(code(If64{y,n,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run(If64{y,n,p},l,k)),flow(run(If64{y,n,p},r,k)),go(code(If64{y,n,p}),flow(l),k),go(code(If64{y,n,p}),flow(r),k),
          follows(If64{y,n,p},l,k),follows(If64{y,n,p},r,k)),
        Equal.sym(W.Flow,go(code(If64{y,n,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(If64{y,n,p}),flow(l),k),go(code(If64{y,n,p}),flow(r),k)},
          goes_fork(code(If64{y,n,p}),q,flow(l),flow(r),k)))
    case If64{+y,+n,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(If64{y,n,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(If64{y,n,p}),d,locals(env),k))
    case If64{+y,+n,+p} Trap{}: Equal.sym(W.Flow,go(code(If64{y,n,p}),W.Trap{},k),W.Trap{},goes_trap(code(If64{y,n,p}),k))
    case If64{+y,+n,+p} Other{_}: {==}
    case IfElse{+y,+n,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run(IfElse{y,n,p},l,k)),flow(run(IfElse{y,n,p},r,k))},
        W.Fork{q,go(code(IfElse{y,n,p}),flow(l),k),go(code(IfElse{y,n,p}),flow(r),k)},go(code(IfElse{y,n,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run(IfElse{y,n,p},l,k)),flow(run(IfElse{y,n,p},r,k)),go(code(IfElse{y,n,p}),flow(l),k),go(code(IfElse{y,n,p}),flow(r),k),
          follows(IfElse{y,n,p},l,k),follows(IfElse{y,n,p},r,k)),
        Equal.sym(W.Flow,go(code(IfElse{y,n,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(IfElse{y,n,p}),flow(l),k),go(code(IfElse{y,n,p}),flow(r),k)},
          goes_fork(code(IfElse{y,n,p}),q,flow(l),flow(r),k)))
    case IfElse{+y,+n,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(IfElse{y,n,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(IfElse{y,n,p}),d,locals(env),k))
    case IfElse{+y,+n,+p} Trap{}: Equal.sym(W.Flow,go(code(IfElse{y,n,p}),W.Trap{},k),W.Trap{},goes_trap(code(IfElse{y,n,p}),k))
    case IfElse{+y,+n,+p} Other{_}: {==}
    case IfVoid{+y,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run(IfVoid{y,p},l,k)),flow(run(IfVoid{y,p},r,k))},
        W.Fork{q,go(code(IfVoid{y,p}),flow(l),k),go(code(IfVoid{y,p}),flow(r),k)},go(code(IfVoid{y,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run(IfVoid{y,p},l,k)),flow(run(IfVoid{y,p},r,k)),go(code(IfVoid{y,p}),flow(l),k),go(code(IfVoid{y,p}),flow(r),k),
          follows(IfVoid{y,p},l,k),follows(IfVoid{y,p},r,k)),
        Equal.sym(W.Flow,go(code(IfVoid{y,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(IfVoid{y,p}),flow(l),k),go(code(IfVoid{y,p}),flow(r),k)},
          goes_fork(code(IfVoid{y,p}),q,flow(l),flow(r),k)))
    case IfVoid{+y,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(IfVoid{y,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(IfVoid{y,p}),d,locals(env),k))
    case IfVoid{+y,+p} Trap{}: Equal.sym(W.Flow,go(code(IfVoid{y,p}),W.Trap{},k),W.Trap{},goes_trap(code(IfVoid{y,p}),k))
    case IfVoid{+y,+p} Other{_}: {==}
    case Call{+i,+n,+b,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run(Call{i,n,b,p},l,k)),flow(run(Call{i,n,b,p},r,k))},
        W.Fork{q,go(code(Call{i,n,b,p}),flow(l),k),go(code(Call{i,n,b,p}),flow(r),k)},go(code(Call{i,n,b,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run(Call{i,n,b,p},l,k)),flow(run(Call{i,n,b,p},r,k)),go(code(Call{i,n,b,p}),flow(l),k),go(code(Call{i,n,b,p}),flow(r),k),
          follows(Call{i,n,b,p},l,k),follows(Call{i,n,b,p},r,k)),
        Equal.sym(W.Flow,go(code(Call{i,n,b,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(Call{i,n,b,p}),flow(l),k),go(code(Call{i,n,b,p}),flow(r),k)},
          goes_fork(code(Call{i,n,b,p}),q,flow(l),flow(r),k)))
    case Call{+i,+n,+b,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(Call{i,n,b,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(Call{i,n,b,p}),d,locals(env),k))
    case Call{+i,+n,+b,+p} Trap{}: Equal.sym(W.Flow,go(code(Call{i,n,b,p}),W.Trap{},k),W.Trap{},goes_trap(code(Call{i,n,b,p}),k))
    case Call{+i,+n,+b,+p} Other{_}: {==}
    case Resolve{+i,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run(Resolve{i,p},l,k)),flow(run(Resolve{i,p},r,k))},
        W.Fork{q,go(code(Resolve{i,p}),flow(l),k),go(code(Resolve{i,p}),flow(r),k)},go(code(Resolve{i,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run(Resolve{i,p},l,k)),flow(run(Resolve{i,p},r,k)),go(code(Resolve{i,p}),flow(l),k),go(code(Resolve{i,p}),flow(r),k),
          follows(Resolve{i,p},l,k),follows(Resolve{i,p},r,k)),
        Equal.sym(W.Flow,go(code(Resolve{i,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(Resolve{i,p}),flow(l),k),go(code(Resolve{i,p}),flow(r),k)},
          goes_fork(code(Resolve{i,p}),q,flow(l),flow(r),k)))
    case Resolve{+i,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(Resolve{i,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(Resolve{i,p}),d,locals(env),k))
    case Resolve{+i,+p} Trap{}: Equal.sym(W.Flow,go(code(Resolve{i,p}),W.Trap{},k),W.Trap{},goes_trap(code(Resolve{i,p}),k))
    case Resolve{+i,+p} Other{_}: {==}

# The same steps on bytes. An address inside a 32-bit memory does not wrap.
def Room(+w: Nat, +memory: List<&2,Nat>) -> Data:
  {Nat.is_le(S.count(memory),Z.weight(w)) == True{} : Bool}

def next_up(n: Nat) -> Z.Below(n,1n+n):
  match n:
    case 0n: Unit{}
    case 1n+k: next_up(k)

def Steps(+op: Op, +s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat) -> Type:
  Same(step(op,s,env,k),C.step(instruction(op),values(s,sp),frame(env,sp),memory,sp),memory,sp)

def predecessor(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+k: k

def positive(v: M.Value) -> {M.size(v) == 1n+predecessor(M.size(v)) : Nat}:
  match v:
    case M.Number{M.Long{_}}: {==}
    case M.Number{M.Ones{_}}: {==}
    case M.Number{M.Small{_}}: {==}
    case M.Number{M.Flag{_}}: {==}
    case M.Part{M.Word{_}}: {==}
    case M.Part{M.Signed{_}}: {==}
    case M.Part{M.Unsigned{_}}: {==}
    case M.Part{M.Header{_,_}}: {==}
    case M.Other{M.Packed{_}}: {==}
    case M.Other{M.Inline{_}}: {==}

def truth(b: Bool, ok: {b == True{} : Bool}) -> A.Truth(b):
  match b:
    case True{}: Unit{}
    case False{}: F.no(ok)

def low_address(+w: Nat, +at: Nat, +n: Nat, +size: Nat, some: {n == 1n+predecessor(n) : Nat},
                fit: {Nat.is_le(Nat.add(at,n),size) == True{} : Bool}, room: Z.Below(size,1n+Z.weight(w))) -> Z.Below(at,Z.weight(w)):
  A.first_addend(at,predecessor(n),Z.weight(w),
    %A.right_succ(at,predecessor(n)) : Z.Below(_,1n+Z.weight(w))
    %some : Z.Below(Nat.add(at,_),1n+Z.weight(w))
    A.le_below(Nat.add(at,n),size,1n+Z.weight(w),truth(Nat.is_le(Nat.add(at,n),size),fit),room))

def address(+w: Nat, +v: M.Value, +at: Nat, +memory: List<&2,Nat>, here: M.Holds(v,at,memory),
            +room: Room(w,memory)) -> Z.Below(at,Z.weight(w)):
  low_address(w,at,M.size(v),S.count(memory),positive(v),M.room(v,at,memory,here),
    A.le_below(S.count(memory),Z.weight(w),1n+Z.weight(w),truth(Nat.is_le(S.count(memory),Z.weight(w)),room),next_up(Z.weight(w))))

def plain_sum(+w: Nat, a: Nat, b: Nat) -> {S.sum(w,a,b) == Nat.mod(Nat.add(a,b),Z.weight(w)) : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+ +i 0n:
      %Equal.sym(Nat,Nat.add(i,0n),i,A.right_zero(i)) : {Nat.mod(1n+i,Z.weight(w)) == Nat.mod(1n+_,Z.weight(w)) : Nat}
      {==}
    case 1n+_ 1n+_: {==}

def exact_sum(+w: Nat, +a: Nat, +b: Nat, low: Z.Below(Nat.add(a,b),Z.weight(w))) -> {S.sum(w,a,b) == Nat.add(a,b) : Nat}:
  Equal.trans(Nat,S.sum(w,a,b),Nat.mod(Nat.add(a,b),Z.weight(w)),Nat.add(a,b),plain_sum(w,a,b),Q.exact(Z.mask(w),Nat.add(a,b),low))

def in_range(+w: Nat, +v: M.Value, +a: Nat, +n: Nat, +memory: List<&2,Nat>, here: M.Holds(v,Nat.add(a,n),memory),
             +room: Room(w,memory)) -> {S.sum(w,a,n) == Nat.add(a,n) : Nat}:
  exact_sum(w,a,n,address(w,v,Nat.add(a,n),memory,here,room))

def displaced(+w: Nat, field: Maybe<&2,M.Value>, +a: Nat, +n: Nat, +r: M.Record, +env: Env, +s: Stack, +memory: List<&2,Nat>, +sp: Nat,
           +room: Room(w,memory), here: M.Found(field,Nat.add(a,n),memory),
           record: M.Placed(r,a,memory), +framed: Framed(env,memory), +stacked: Stacked(s,memory)) ->
  Same(moved(field,a,n,r,env,s),C.Run{frame(env,sp),C.Push{C.I32{S.sum(w,Nat.add(a,0n),n)},values(s,sp)},memory,sp},memory,sp):
  match field:
    case None{}: Unit{}
    case Some{+v}:
      %Equal.sym(Nat,Nat.add(a,0n),a,A.right_zero(a)) :
        Same(moved(Some{v},a,n,r,env,s),C.Run{frame(env,sp),C.Push{C.I32{S.sum(w,_,n)},values(s,sp)},memory,sp},memory,sp)
      %Equal.sym(Nat,S.sum(w,a,n),Nat.add(a,n),in_range(w,v,a,n,memory,here,room)) :
        Same(moved(Some{v},a,n,r,env,s),C.Run{frame(env,sp),C.Push{C.I32{_},values(s,sp)},memory,sp},memory,sp)
      ({==},(framed,(record,stacked)))

def load_at(wide: Bool, at: Nat, env: C.Env, s: C.Stack, +memory: List<&2,Nat>, sp: Nat) -> C.Flow:
  match wide:
    case True{}: C.load(True{},T.Eight{},at,env,s,memory,sp)
    case False{}: C.load(False{},T.One{},at,env,s,memory,sp)

def read_back(field: Maybe<&2,M.Value>, wide: Bool, +at: Nat, +env: Env, +s: Stack, +memory: List<&2,Nat>, +sp: Nat,
              here: M.Found(field,at,memory), +framed: Framed(env,memory), +stacked: Stacked(s,memory)) ->
  Same(fetched(field,wide,env,s),load_at(wide,at,frame(env,sp),values(s,sp),memory,sp),memory,sp):
  match field wide:
    case None{} True{}: Unit{}
    case Some{M.Number{M.Long{+x}}} True{}:
      (_,reads) = here
      %Equal.sym(F.Access,F.load(T.Eight{},at,memory),F.Loaded{x},reads) :
        Same(fetched(Some{M.Number{M.Long{x}}},True{},env,s),C.loaded(_,True{},frame(env,sp),values(s,sp),memory,sp),memory,sp)
      ({==},(framed,(Unit{},stacked)))
    case Some{M.Number{M.Ones{_}}} True{}: Unit{}
    case Some{M.Number{M.Small{_}}} True{}: Unit{}
    case Some{M.Number{M.Flag{_}}} True{}: Unit{}
    case Some{M.Other{_}} True{}: Unit{}
    case Some{M.Part{_}} True{}: Unit{}
    case None{} False{}: Unit{}
    case Some{M.Number{M.Long{_}}} False{}: Unit{}
    case Some{M.Number{M.Ones{_}}} False{}: Unit{}
    case Some{M.Number{M.Small{+x}}} False{}:
      (_,reads) = here
      %Equal.sym(F.Access,F.load(T.One{},at,memory),F.Loaded{x},reads) :
        Same(fetched(Some{M.Number{M.Small{x}}},False{},env,s),C.loaded(_,False{},frame(env,sp),values(s,sp),memory,sp),memory,sp)
      ({==},(framed,(Unit{},stacked)))
    case Some{M.Number{M.Flag{True{}}}} False{}:
      (_,reads) = here
      %Equal.sym(F.Access,F.load(T.One{},at,memory),F.Loaded{1n},reads) :
        Same(fetched(Some{M.Number{M.Flag{True{}}}},False{},env,s),C.loaded(_,False{},frame(env,sp),values(s,sp),memory,sp),memory,sp)
      ({==},(framed,(Unit{},stacked)))
    case Some{M.Number{M.Flag{False{}}}} False{}:
      (_,reads) = here
      %Equal.sym(F.Access,F.load(T.One{},at,memory),F.Loaded{0n},reads) :
        Same(fetched(Some{M.Number{M.Flag{False{}}}},False{},env,s),C.loaded(_,False{},frame(env,sp),values(s,sp),memory,sp),memory,sp)
      ({==},(framed,(Unit{},stacked)))
    case Some{M.Other{_}} False{}: Unit{}
    case Some{M.Part{_}} False{}: Unit{}

def stored(+w: Nat, +a: Nat, +n: Nat, +r: M.Record, +env: Env, +s: Stack, +memory: List<&2,Nat>, +sp: Nat,
           +room: Room(w,memory), +record: M.Placed(r,a,memory),
           +framed: Framed(env,memory), +stacked: Stacked(s,memory)) ->
  Same(moved(M.get(r,n),a,n,r,env,s),C.Run{frame(env,sp),C.Push{C.I32{S.sum(w,Nat.add(a,0n),n)},values(s,sp)},memory,sp},memory,sp):
  displaced(w,M.get(r,n),a,n,r,env,s,memory,sp,room,M.find(r,n,a,memory,record),record,framed,stacked)

def value(v: Maybe<&2,V>, sp: Nat) -> Maybe<&2,C.Val>:
  match v:
    case None{}: None{}
    case Some{x}: Some{number(x,sp)}

def picked(b: Bool, +v: V, +more: Maybe<&2,V>, +sp: Nat) ->
  {Bool.pick(Maybe<&2,C.Val>,b,Some{number(v,sp)},value(more,sp)) == value(Bool.pick(Maybe<&2,V>,b,Some{v},more),sp) : Maybe<&2,C.Val>}:
  match b:
    case True{}: {==}
    case False{}: {==}

def got(env: Env, +i: Nat, +sp: Nat) -> {C.get(frame(env,sp),i) == value(look(env,i),sp) : Maybe<&2,C.Val>}:
  match env:
    case Base{}: {==}
    case Bind{+j,+v,+prev}:
      %Equal.sym(Maybe<&2,C.Val>,C.get(frame(prev,sp),i),value(look(prev,i),sp),got(prev,i,sp)) :
        {Bool.pick(Maybe<&2,C.Val>,Nat.is_eq(i,j),Some{number(v,sp)},_) == value(Bool.pick(Maybe<&2,V>,Nat.is_eq(i,j),Some{v},look(prev,i)),sp) : Maybe<&2,C.Val>}
      picked(Nat.is_eq(i,j),v,look(prev,i),sp)

def Kept(v: Maybe<&2,V>, +memory: List<&2,Nat>) -> Type:
  match v:
    case None{}: Unit
    case Some{x}: Sound(x,memory)

def chosen(b: Bool, +v: V, +more: Maybe<&2,V>, +memory: List<&2,Nat>, here: Sound(v,memory), there: Kept(more,memory)) ->
  Kept(Bool.pick(Maybe<&2,V>,b,Some{v},more),memory):
  match b:
    case True{}: here
    case False{}: there

def kept(env: Env, +i: Nat, +memory: List<&2,Nat>, +framed: Framed(env,memory)) -> Kept(look(env,i),memory):
  match env:
    case Base{}: Unit{}
    case Bind{+j,+v,+prev}:
      (here,there) = framed
      chosen(Nat.is_eq(i,j),v,look(prev,i),memory,here,kept(prev,i,memory,there))

def put(v: Maybe<&2,V>, +env: Env, +s: Stack, +memory: List<&2,Nat>, +sp: Nat, here: Kept(v,memory),
        +framed: Framed(env,memory), +stacked: Stacked(s,memory)) ->
  Same(pushed(v,env,s),C.pushed(value(v,sp),frame(env,sp),values(s,sp),memory,sp),memory,sp):
  match v:
    case None{}: Unit{}
    case Some{+x}: ({==},(framed,(here,stacked)))

def steps_set(s: Stack, +n: Nat, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Set{n},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{+b},+s}:
      (top,rest) = stacked
      ({==},((top,framed),rest))
    case Push{Byte{+n},+s}:
      (top,rest) = stacked
      ({==},((top,framed),rest))
    case Push{Word{+n},+s}:
      (top,rest) = stacked
      ({==},((top,framed),rest))
    case Push{Big{+n},+s}:
      (top,rest) = stacked
      ({==},((top,framed),rest))
    case Push{Long{+n},+s}:
      (top,rest) = stacked
      ({==},((top,framed),rest))
    case Push{Place{+a,+o,+r},+s}:
      (top,rest) = stacked
      ({==},((top,framed),rest))
    case Push{Pointer{},+s}:
      (top,rest) = stacked
      ({==},((top,framed),rest))

def steps_tee(s: Stack, +n: Nat, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +framed: Framed(env,memory),
              +stacked: Stacked(s,memory)) -> Steps(Tee{n},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{+v,+s}:
      (+top,rest) = stacked
      ({==},((top,framed),(top,rest)))

def steps_drop(s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Drop{},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{+b},+s}:
      (top,rest) = stacked
      ({==},(framed,rest))
    case Push{Byte{+n},+s}:
      (top,rest) = stacked
      ({==},(framed,rest))
    case Push{Word{+n},+s}:
      (top,rest) = stacked
      ({==},(framed,rest))
    case Push{Big{+n},+s}:
      (top,rest) = stacked
      ({==},(framed,rest))
    case Push{Long{+n},+s}:
      (top,rest) = stacked
      ({==},(framed,rest))
    case Push{Place{+a,+o,+r},+s}:
      (top,rest) = stacked
      ({==},(framed,rest))
    case Push{Pointer{},+s}:
      (top,rest) = stacked
      ({==},(framed,rest))

def steps_write(s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(WriteSP{},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{_},_}: Unit{}
    case Push{Byte{_},_}: Unit{}
    case Push{Word{_},_}: Unit{}
    case Push{Big{_},_}: Unit{}
    case Push{Long{_},_}: Unit{}
    case Push{Place{_,_,_},_}: Unit{}
    case Push{Pointer{},+s}:
      (top,rest) = stacked
      ({==},(framed,rest))

def flipped(b: Bool) -> {Nat.is_eq(C.bit(b),0n) == Bool.not(b) : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def steps_zero32(s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Zero32{},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{+b},+s}:
      (top,rest) = stacked
      %Equal.sym(Bool,Nat.is_eq(C.bit(b),0n),Bool.not(b),flipped(b)) :
        Same(Run{env,Push{Bit{Bool.not(b)},s}},C.Run{frame(env,sp),C.Push{C.truth(_),values(s,sp)},memory,sp},memory,sp)
      ({==},(framed,(Unit{},rest)))
    case Push{Byte{_},_}: Unit{}
    case Push{Word{+n},+s}:
      (top,rest) = stacked
      ({==},(framed,(Unit{},rest)))
    case Push{Big{_},_}: Unit{}
    case Push{Long{_},_}: Unit{}
    case Push{Place{_,_,_},_}: Unit{}
    case Push{Pointer{},_}: Unit{}

def steps_zero64(s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Zero64{},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{_},_}: Unit{}
    case Push{Byte{_},_}: Unit{}
    case Push{Word{_},_}: Unit{}
    case Push{Big{_},_}: Unit{}
    case Push{Long{+n},+s}:
      (top,rest) = stacked
      ({==},(framed,(Unit{},rest)))
    case Push{Place{_,_,_},_}: Unit{}
    case Push{Pointer{},_}: Unit{}

def steps_branch(s: Stack, +d: Nat, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Br{d},s,env,k,memory,sp):
  match s:
    case Empty{}: ({==},framed)
    case Push{Bit{_},_}: Unit{}
    case Push{Byte{_},_}: Unit{}
    case Push{Word{_},_}: Unit{}
    case Push{Big{_},_}: Unit{}
    case Push{Long{_},_}: Unit{}
    case Push{Place{_,_,_},_}: Unit{}
    case Push{Pointer{},_}: Unit{}

def steps_choice(s: Stack, +d: Nat, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(BrIf{d},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{True{}},Empty{}}: ({==},framed)
    case Push{Bit{False{}},Empty{}}: ({==},(framed,Unit{}))
    case Push{Bit{True{}},Push{_,_}}: Unit{}
    case Push{Bit{False{}},Push{_,_}}: Unit{}
    case Push{Byte{_},_}: Unit{}
    case Push{Word{_},_}: Unit{}
    case Push{Big{_},_}: Unit{}
    case Push{Long{_},_}: Unit{}
    case Push{Place{_,_,_},_}: Unit{}
    case Push{Pointer{},_}: Unit{}

def steps_add(s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Add32{},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{True{}},Empty{}}: Unit{}
    case Push{Bit{True{}},Push{Bit{_},_}}: Unit{}
    case Push{Bit{True{}},Push{Byte{_},_}}: Unit{}
    case Push{Bit{True{}},Push{Word{_},_}}: Unit{}
    case Push{Bit{True{}},Push{Big{_},_}}: Unit{}
    case Push{Bit{True{}},Push{Long{_},_}}: Unit{}
    case Push{Bit{True{}},Push{Place{+a,0n,+r},+s}}:
      (_,(record,rest)) = stacked
      stored(32n,a,1n,r,env,s,memory,sp,room,record,framed,rest)
    case Push{Bit{True{}},Push{Place{_,1n+_,_},_}}: Unit{}
    case Push{Bit{True{}},Push{Pointer{},_}}: Unit{}
    case Push{Bit{False{}},_}: Unit{}
    case Push{Byte{+n},Empty{}}: Unit{}
    case Push{Byte{+n},Push{Bit{_},_}}: Unit{}
    case Push{Byte{+n},Push{Byte{_},_}}: Unit{}
    case Push{Byte{+n},Push{Word{_},_}}: Unit{}
    case Push{Byte{+n},Push{Big{_},_}}: Unit{}
    case Push{Byte{+n},Push{Long{_},_}}: Unit{}
    case Push{Byte{+n},Push{Place{+a,0n,+r},+s}}:
      (_,(record,rest)) = stacked
      stored(32n,a,n,r,env,s,memory,sp,room,record,framed,rest)
    case Push{Byte{+n},Push{Place{_,1n+_,_},_}}: Unit{}
    case Push{Byte{+n},Push{Pointer{},_}}: Unit{}
    case Push{Word{_},_}: Unit{}
    case Push{Big{+n},Empty{}}: Unit{}
    case Push{Big{+n},Push{Bit{_},_}}: Unit{}
    case Push{Big{+n},Push{Byte{_},_}}: Unit{}
    case Push{Big{+n},Push{Word{_},_}}: Unit{}
    case Push{Big{+n},Push{Big{_},_}}: Unit{}
    case Push{Big{+n},Push{Long{_},_}}: Unit{}
    case Push{Big{+n},Push{Place{+a,0n,+r},+s}}:
      (_,(record,rest)) = stacked
      stored(32n,a,n,r,env,s,memory,sp,room,record,framed,rest)
    case Push{Big{+n},Push{Place{_,1n+_,_},_}}: Unit{}
    case Push{Big{+n},Push{Pointer{},_}}: Unit{}
    case Push{Long{_},_}: Unit{}
    case Push{Place{_,_,_},_}: Unit{}
    case Push{Pointer{},_}: Unit{}

def load_step(wide: Bool, +o: W.Immediate, +at: Nat, +env: C.Env, +s: C.Stack, +memory: List<&2,Nat>, +sp: Nat) ->
  {C.step(W.LoadField{wide,o},C.Push{C.I32{at},s},env,memory,sp) == load_at(wide,Nat.add(at,W.number(o)),env,s,memory,sp) : C.Flow}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def here_step(wide: Bool, +at: Nat, +env: C.Env, +s: C.Stack, +memory: List<&2,Nat>, +sp: Nat) ->
  {C.step(M.read(wide),C.Push{C.I32{at},s},env,memory,sp) == load_at(wide,at,env,s,memory,sp) : C.Flow}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def steps_load(s: Stack, +wide: Bool, +o: W.Immediate, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Load{wide,o},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{_},_}: Unit{}
    case Push{Byte{_},_}: Unit{}
    case Push{Word{_},_}: Unit{}
    case Push{Big{_},_}: Unit{}
    case Push{Long{_},_}: Unit{}
    case Push{Place{+a,+at,+r},+s}:
      (top,rest) = stacked
      %Equal.sym(C.Flow,C.step(W.LoadField{wide,o},C.Push{C.I32{Nat.add(a,at)},values(s,sp)},frame(env,sp),memory,sp),
        load_at(wide,Nat.add(Nat.add(a,at),W.number(o)),frame(env,sp),values(s,sp),memory,sp),
        load_step(wide,o,Nat.add(a,at),frame(env,sp),values(s,sp),memory,sp)) :
        Same(fetched(M.get(r,Nat.add(at,W.number(o))),wide,env,s),_,memory,sp)
      %Equal.sym(Nat,Nat.add(Nat.add(a,at),W.number(o)),Nat.add(a,Nat.add(at,W.number(o))),B.associate(a,at,W.number(o))) :
        Same(fetched(M.get(r,Nat.add(at,W.number(o))),wide,env,s),load_at(wide,_,frame(env,sp),values(s,sp),memory,sp),memory,sp)
      read_back(M.get(r,Nat.add(at,W.number(o))),wide,Nat.add(a,Nat.add(at,W.number(o))),env,s,memory,sp,
        M.find(r,Nat.add(at,W.number(o)),a,memory,top),framed,rest)
    case Push{Pointer{},_}: Unit{}

def steps_here(s: Stack, +wide: Bool, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Here{wide},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{_},_}: Unit{}
    case Push{Byte{_},_}: Unit{}
    case Push{Word{_},_}: Unit{}
    case Push{Big{_},_}: Unit{}
    case Push{Long{_},_}: Unit{}
    case Push{Place{+a,+o,+r},+s}:
      (top,rest) = stacked
      %Equal.sym(C.Flow,C.step(M.read(wide),C.Push{C.I32{Nat.add(a,o)},values(s,sp)},frame(env,sp),memory,sp),
        load_at(wide,Nat.add(a,o),frame(env,sp),values(s,sp),memory,sp),here_step(wide,Nat.add(a,o),frame(env,sp),values(s,sp),memory,sp)) :
        Same(fetched(M.get(r,o),wide,env,s),_,memory,sp)
      read_back(M.get(r,o),wide,Nat.add(a,o),env,s,memory,sp,M.find(r,o,a,memory,top),framed,rest)
    case Push{Pointer{},_}: Unit{}

def numbers(r: Relation, +a: Nat, +b: Nat, +s: Stack, +env: Env, +memory: List<&2,Nat>, +sp: Nat,
            +framed: Framed(env,memory), +stacked: Stacked(s,memory)) ->
  Same(Run{env,Push{related(r,a,b),s}},C.pushed(C.binary64(relation(r),a,b),frame(env,sp),values(s,sp),memory,sp),memory,sp):
  match r:
    case Eq{}: ({==},(framed,(Unit{},stacked)))
    case Ne{}: ({==},(framed,(Unit{},stacked)))
    case LtS{}: ({==},(framed,(Unit{},stacked)))
    case GtS{}: ({==},(framed,(Unit{},stacked)))
    case LeS{}: ({==},(framed,(Unit{},stacked)))
    case GeS{}: ({==},(framed,(Unit{},stacked)))
    case Lt{}: ({==},(framed,(Unit{},stacked)))
    case Le{}: ({==},(framed,(Unit{},stacked)))
    case Ge{}: ({==},(framed,(Unit{},stacked)))
    case And{}: ({==},(framed,(Unit{},stacked)))
    case Or{}: ({==},(framed,(Unit{},stacked)))
    case Xor{}: ({==},(framed,(Unit{},stacked)))
    case Sub{}: ({==},(framed,(Unit{},stacked)))

def pairs(r: Relation, +a: Nat, +b: Nat, +env: C.Env, +s: C.Stack, +memory: List<&2,Nat>, +sp: Nat) ->
  {C.step(relation(r),C.Push{C.I64{b},C.Push{C.I64{a},s}},env,memory,sp) == C.pushed(C.binary64(relation(r),a,b),env,s,memory,sp) : C.Flow}:
  match r:
    case Eq{}: {==}
    case Ne{}: {==}
    case LtS{}: {==}
    case GtS{}: {==}
    case LeS{}: {==}
    case GeS{}: {==}
    case Lt{}: {==}
    case Le{}: {==}
    case Ge{}: {==}
    case And{}: {==}
    case Or{}: {==}
    case Xor{}: {==}
    case Sub{}: {==}

def steps_pair(s: Stack, +r: Relation, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Pair{r},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{_},_}: Unit{}
    case Push{Byte{_},_}: Unit{}
    case Push{Word{_},_}: Unit{}
    case Push{Big{_},_}: Unit{}
    case Push{Long{_},Empty{}}: Unit{}
    case Push{Long{_},Push{Bit{_},_}}: Unit{}
    case Push{Long{_},Push{Byte{_},_}}: Unit{}
    case Push{Long{_},Push{Word{_},_}}: Unit{}
    case Push{Long{_},Push{Big{_},_}}: Unit{}
    case Push{Long{_},Push{Place{_,_,_},_}}: Unit{}
    case Push{Long{_},Push{Pointer{},_}}: Unit{}
    case Push{Long{+b},Push{Long{+a},+s}}:
      (_,(_,rest)) = stacked
      %Equal.sym(C.Flow,C.step(relation(r),C.Push{C.I64{b},C.Push{C.I64{a},values(s,sp)}},frame(env,sp),memory,sp),
        C.pushed(C.binary64(relation(r),a,b),frame(env,sp),values(s,sp),memory,sp),pairs(r,a,b,frame(env,sp),values(s,sp),memory,sp)) :
        Same(Run{env,Push{related(r,a,b),s}},_,memory,sp)
      numbers(r,a,b,s,env,memory,sp,framed,rest)
    case Push{Place{_,_,_},_}: Unit{}
    case Push{Pointer{},_}: Unit{}

def steps_constant(c: Constant, +s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat,
                   +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Literal{c},s,env,k,memory,sp):
  match c:
    case No{}: ({==},(framed,(Unit{},stacked)))
    case Yes{}: ({==},(framed,(Unit{},stacked)))
    case Small{_}: ({==},(framed,(Unit{},stacked)))
    case Large{_}: ({==},(framed,(Unit{},stacked)))
    case Wide{_}: ({==},(framed,(Unit{},stacked)))

def steps(op: Op, +s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
          +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(op,s,env,k,memory,sp):
  match op:
    case Get{+n}:
      %Equal.sym(Maybe<&2,C.Val>,C.get(frame(env,sp),n),value(look(env,n),sp),got(env,n,sp)) :
        Same(pushed(look(env,n),env,s),C.pushed(_,frame(env,sp),values(s,sp),memory,sp),memory,sp)
      put(look(env,n),env,s,memory,sp,kept(env,n,memory,framed),framed,stacked)
    case Set{+n}: steps_set(s,n,env,k,memory,sp,room,framed,stacked)
    case Tee{+n}: steps_tee(s,n,env,k,memory,sp,framed,stacked)
    case Drop{}: steps_drop(s,env,k,memory,sp,room,framed,stacked)
    case ReadSP{}: ({==},(framed,(Unit{},stacked)))
    case WriteSP{}: steps_write(s,env,k,memory,sp,room,framed,stacked)
    case Literal{c}: steps_constant(c,s,env,k,memory,sp,framed,stacked)
    case Zero32{}: steps_zero32(s,env,k,memory,sp,room,framed,stacked)
    case Zero64{}: steps_zero64(s,env,k,memory,sp,room,framed,stacked)
    case Add32{}: steps_add(s,env,k,memory,sp,room,framed,stacked)
    case Load{+wide,+o}: steps_load(s,wide,o,env,k,memory,sp,room,framed,stacked)
    case Here{+wide}: steps_here(s,wide,env,k,memory,sp,room,framed,stacked)
    case Br{+d}: steps_branch(s,d,env,k,memory,sp,room,framed,stacked)
    case BrIf{+d}: steps_choice(s,d,env,k,memory,sp,room,framed,stacked)
    case Pair{+r}: steps_pair(s,r,env,k,memory,sp,room,framed,stacked)

# The ends of blocks, arms and calls on bytes.
def appended(t: Stack, +s: Stack, +sp: Nat) -> {C.append(values(t,sp),values(s,sp)) == values(append(t,s),sp) : C.Stack}:
  match t:
    case Empty{}: {==}
    case Push{+v,+rest}:
      %appended(rest,s,sp) : {C.Push{number(v,sp),C.append(values(rest,sp),values(s,sp))} == C.Push{number(v,sp),_} : C.Stack}
      {==}

def all_stacked(t: Stack, +s: Stack, +memory: List<&2,Nat>, top: Stacked(t,memory), rest: Stacked(s,memory)) ->
  Stacked(append(t,s),memory):
  match t:
    case Empty{}: rest
    case Push{+v,+more}:
      (here,there) = top
      (here,all_stacked(more,s,memory,there,rest))

# A fork takes the same arm on both sides.
def either(b: Bool, +l: Flow, +r: Flow, +x: Flow, +y: Flow, +c: C.Flow, +d: C.Flow, +memory: List<&2,Nat>, +sp: Nat,
           same: Same(Fork{b,l,r},c,memory,sp), left: Same(l,c,memory,sp) -> Same(x,d,memory,sp),
           right: Same(r,c,memory,sp) -> Same(y,d,memory,sp)) -> Same(Fork{b,x,y},d,memory,sp):
  match b:
    case True{}: left(same)
    case False{}: right(same)

def put_back(+env: Env, +t: Stack, +s: Stack, +memory: List<&2,Nat>, +sp: Nat, framed: Framed(env,memory),
             top: Stacked(t,memory), rest: Stacked(s,memory)) ->
  Same(Run{env,append(t,s)},C.Run{frame(env,sp),C.append(values(t,sp),values(s,sp)),memory,sp},memory,sp):
  %Equal.sym(C.Stack,C.append(values(t,sp),values(s,sp)),values(append(t,s),sp),appended(t,s,sp)) :
    Same(Run{env,append(t,s)},C.Run{frame(env,sp),_,memory,sp},memory,sp)
  ({==},(framed,all_stacked(t,s,memory,top,rest)))

def closes(f: Flow, +c: C.Flow, +s: Stack, +memory: List<&2,Nat>, +sp: Nat, same: Same(f,c,memory,sp),
           +stacked: Stacked(s,memory)) -> Same(restore(leave(f),s),C.leave(c,values(s,sp)),memory,sp):
  match f:
    case Run{+env,+t}:
      (here,rest) = same
      (framed,top) = rest
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(t,sp),memory,sp},here) :
        Same(restore(leave(Run{env,t}),s),C.leave(_,values(s,sp)),memory,sp)
      put_back(env,t,s,memory,sp,framed,top,stacked)
    case Jump{0n,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{0n,frame(env,sp),memory,sp},here) :
        Same(restore(leave(Jump{0n,env}),s),C.leave(_,values(s,sp)),memory,sp)
      ({==},(framed,stacked))
    case Jump{1n+ +d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{1n+d,frame(env,sp),memory,sp},here) :
        Same(restore(leave(Jump{1n+d,env}),s),C.leave(_,values(s,sp)),memory,sp)
      ({==},framed)
    case Fork{b,+l,+r}:
      either(b,l,r,restore(leave(l),s),restore(leave(r),s),c,C.leave(c,values(s,sp)),memory,sp,same,
        x => closes(l,c,s,memory,sp,x,stacked),x => closes(r,c,s,memory,sp,x,stacked))
    case Trap{}: Unit{}
    case Other{_}: Unit{}

def rejoins(f: Flow, +s: Stack, +c: C.Flow, +memory: List<&2,Nat>, +sp: Nat, same: Same(f,c,memory,sp)) ->
  Same(joined(f,s),C.joined(c,values(s,sp)),memory,sp):
  match f s:
    case Run{+env,+t} s:
      (+here,rest) = same
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(t,sp),memory,sp},here) :
        Same(Run{env,t},C.joined(_,values(s,sp)),memory,sp)
      ({==},rest)
    case Jump{0n,+env} Empty{}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{0n,frame(env,sp),memory,sp},here) : Same(Run{env,Empty{}},C.joined(_,C.Empty{}),memory,sp)
      ({==},(framed,Unit{}))
    case Jump{0n,_} Push{_,_}: Unit{}
    case Jump{1n+ +d,+env} +s:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{1n+d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.joined(_,values(s,sp)),memory,sp)
      ({==},framed)
    case Fork{b,+l,+r} +s:
      either(b,l,r,joined(l,s),joined(r,s),c,C.joined(c,values(s,sp)),memory,sp,same,
        x => rejoins(l,s,c,memory,sp,x),x => rejoins(r,s,c,memory,sp,x))
    case Trap{} _: Unit{}
    case Other{_} _: Unit{}

def goes_back(f: Flow, +c: C.Flow, +env: Env, +s: Stack, +memory: List<&2,Nat>, +sp: Nat, same: Same(f,c,memory,sp),
              +framed: Framed(env,memory), +stacked: Stacked(s,memory)) ->
  Same(restore(resume(f,env),s),C.back(c,frame(env,sp),values(s,sp)),memory,sp):
  match f:
    case Run{+inner,+t}:
      (here,rest) = same
      (_,top) = rest
      %Equal.sym(C.Flow,c,C.Run{frame(inner,sp),values(t,sp),memory,sp},here) :
        Same(restore(resume(Run{inner,t},env),s),C.back(_,frame(env,sp),values(s,sp)),memory,sp)
      put_back(env,t,s,memory,sp,framed,top,stacked)
    case Jump{_,_}: Unit{}
    case Fork{b,+l,+r}:
      either(b,l,r,restore(resume(l,env),s),restore(resume(r,env),s),c,C.back(c,frame(env,sp),values(s,sp)),memory,sp,same,
        x => goes_back(l,c,env,s,memory,sp,x,framed,stacked),x => goes_back(r,c,env,s,memory,sp,x,framed,stacked))
    case Trap{}: Unit{}
    case Other{_}: Unit{}

def branches(q: Bool, +l: Flow, +r: Flow, +y: C.Flow, +n: C.Flow, +memory: List<&2,Nat>, +sp: Nat,
             left: Same(l,y,memory,sp), right: Same(r,n,memory,sp)) -> Same(Fork{q,l,r},C.branch(C.bit(q),y,n),memory,sp):
  match q:
    case True{}: left
    case False{}: right

def enters_bytes(n: Nat, s: Stack, +env: Env, +memory: List<&2,Nat>, +sp: Nat, framed: Framed(env,memory),
                 stacked: Stacked(s,memory)) -> Same(enter(n,s,env),C.enter(n,values(s,sp),frame(env,sp),memory,sp),memory,sp):
  match n s:
    case 0n _: ({==},(framed,Unit{}))
    case 1n+ +k Push{+v,+rest}:
      (here,there) = stacked
      enters_bytes(k,rest,Bind{k,v,env},memory,sp,(here,framed),there)
    case 1n+_ Empty{}: Unit{}

def drops(n: Nat, s: Stack, +sp: Nat) -> {C.dropped(n,values(s,sp)) == values(pending(n,s),sp) : C.Stack}:
  match n s:
    case 0n _: {==}
    case 1n+k Push{_,rest}: drops(k,rest,sp)
    case 1n+_ Empty{}: {==}

def left_stacked(n: Nat, s: Stack, +memory: List<&2,Nat>, stacked: Stacked(s,memory)) -> Stacked(pending(n,s),memory):
  match n s:
    case 0n _: stacked
    case 1n+k Push{_,+rest}:
      (_,there) = stacked
      left_stacked(k,rest,memory,there)
    case 1n+_ Empty{}: Unit{}

def finishes(f: Flow, +c: C.Flow, +z: Nat, +memory: List<&2,Nat>, +sp: Nat, same: Same(f,c,memory,sp)) ->
  Same(f,C.run(W.End{},1n+z,c),memory,sp):
  match f:
    case Run{+env,+s}:
      (here,rest) = same
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(s,sp),memory,sp},here) : Same(Run{env,s},C.run(W.End{},1n+z,_),memory,sp)
      ({==},rest)
    case Jump{+d,+env}:
      (here,rest) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(W.End{},1n+z,_),memory,sp)
      ({==},rest)
    case Fork{b,+l,+r}:
      either(b,l,r,l,r,c,C.run(W.End{},1n+z,c),memory,sp,same,x => finishes(l,c,z,memory,sp,x),x => finishes(r,c,z,memory,sp,x))
    case Trap{}: Unit{}
    case Other{_}: Unit{}

# Every run has the same result on bytes, with any fuel but none.
def carries(p: Code, f: Flow, +c: C.Flow, +k: Knobs, +z: Nat, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
            same: Same(f,c,memory,sp)) -> Same(run(p,f,k),C.run(code(p),1n+z,c),memory,sp):
  match p f:
    case End{} Run{+env,+s}: finishes(Run{env,s},c,z,memory,sp,same)
    case End{} Jump{+d,+env}: finishes(Jump{d,env},c,z,memory,sp,same)
    case End{} Fork{+q,+l,+r}: finishes(Fork{q,l,r},c,z,memory,sp,same)
    case Do{+op,+p} Run{+env,+s}:
      (here,rest) = same
      (+framed,tops) = rest
      +stacked : Stacked(s,memory) = tops
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(s,sp),memory,sp},here) :
        Same(run(Do{op,p},Run{env,s},k),C.run(code(Do{op,p}),1n+z,_),memory,sp)
      carries(p,step(op,s,env,k),
        C.step(instruction(op),values(s,sp),frame(env,sp),memory,sp),k,z,memory,sp,room,
        steps(op,s,env,k,memory,sp,room,framed,stacked))
    case Block{+b,+p} Run{+env,+s}:
      (here,rest) = same
      (+framed,tops) = rest
      +stacked : Stacked(s,memory) = tops
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(s,sp),memory,sp},here) :
        Same(run(Block{b,p},Run{env,s},k),C.run(code(Block{b,p}),1n+z,_),memory,sp)
      carries(p,restore(leave(run(b,Run{env,Empty{}},k)),s),
        C.leave(C.run(code(b),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp}),values(s,sp)),k,z,memory,sp,room,
        closes(run(b,Run{env,Empty{}},k),C.run(code(b),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp}),s,memory,sp,carries(b,Run{env,Empty{}},C.Run{frame(env,sp),C.Empty{},memory,sp},k,z,memory,sp,room,({==},(framed,Unit{}))),stacked))
    case If32{+y,+n,+p} Run{+env,Push{Bit{+q},+s}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(s,memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Bit{q},s},sp),memory,sp},here) :
        Same(run(If32{y,n,p},Run{env,Push{Bit{q},s}},k),C.run(code(If32{y,n,p}),1n+z,_),memory,sp)
      carries(p,joined(Fork{q,run(y,Run{env,s},k),run(n,Run{env,s},k)},s),
        C.joined(C.branch(C.bit(q),C.run(code(y),1n+z,C.Run{frame(env,sp),values(s,sp),memory,sp}),C.run(code(n),1n+z,C.Run{frame(env,sp),values(s,sp),memory,sp})),values(s,sp)),k,z,memory,sp,room,
        rejoins(Fork{q,run(y,Run{env,s},k),run(n,Run{env,s},k)},s,C.branch(C.bit(q),C.run(code(y),1n+z,C.Run{frame(env,sp),values(s,sp),memory,sp}),C.run(code(n),1n+z,C.Run{frame(env,sp),values(s,sp),memory,sp})),memory,sp,
          branches(q,run(y,Run{env,s},k),run(n,Run{env,s},k),C.run(code(y),1n+z,C.Run{frame(env,sp),values(s,sp),memory,sp}),C.run(code(n),1n+z,C.Run{frame(env,sp),values(s,sp),memory,sp}),memory,sp,
            carries(y,Run{env,s},C.Run{frame(env,sp),values(s,sp),memory,sp},k,z,memory,sp,room,({==},(framed,below))),carries(n,Run{env,s},C.Run{frame(env,sp),values(s,sp),memory,sp},k,z,memory,sp,room,({==},(framed,below))))))
    case If32{+y,+n,+p} Run{_,Empty{}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Byte{_},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Word{_},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Big{_},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Long{_},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Place{_,_,_},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Pointer{},_}}: Unit{}
    case If64{+y,+n,+p} Run{+env,Push{Bit{+q},+s}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(s,memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Bit{q},s},sp),memory,sp},here) :
        Same(run(If64{y,n,p},Run{env,Push{Bit{q},s}},k),C.run(code(If64{y,n,p}),1n+z,_),memory,sp)
      carries(p,joined(Fork{q,run(y,Run{env,s},k),run(n,Run{env,s},k)},s),
        C.joined(C.branch(C.bit(q),C.run(code(y),1n+z,C.Run{frame(env,sp),values(s,sp),memory,sp}),C.run(code(n),1n+z,C.Run{frame(env,sp),values(s,sp),memory,sp})),values(s,sp)),k,z,memory,sp,room,
        rejoins(Fork{q,run(y,Run{env,s},k),run(n,Run{env,s},k)},s,C.branch(C.bit(q),C.run(code(y),1n+z,C.Run{frame(env,sp),values(s,sp),memory,sp}),C.run(code(n),1n+z,C.Run{frame(env,sp),values(s,sp),memory,sp})),memory,sp,
          branches(q,run(y,Run{env,s},k),run(n,Run{env,s},k),C.run(code(y),1n+z,C.Run{frame(env,sp),values(s,sp),memory,sp}),C.run(code(n),1n+z,C.Run{frame(env,sp),values(s,sp),memory,sp}),memory,sp,
            carries(y,Run{env,s},C.Run{frame(env,sp),values(s,sp),memory,sp},k,z,memory,sp,room,({==},(framed,below))),carries(n,Run{env,s},C.Run{frame(env,sp),values(s,sp),memory,sp},k,z,memory,sp,room,({==},(framed,below))))))
    case If64{+y,+n,+p} Run{_,Empty{}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Byte{_},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Word{_},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Big{_},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Long{_},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Place{_,_,_},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Pointer{},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{+env,Push{Bit{+q},+s}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(s,memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Bit{q},s},sp),memory,sp},here) :
        Same(run(IfElse{y,n,p},Run{env,Push{Bit{q},s}},k),C.run(code(IfElse{y,n,p}),1n+z,_),memory,sp)
      carries(p,restore(leave(Fork{q,run(y,Run{env,Empty{}},k),run(n,Run{env,Empty{}},k)}),s),
        C.leave(C.branch(C.bit(q),C.run(code(y),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp}),C.run(code(n),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp})),values(s,sp)),k,z,memory,sp,room,
        closes(Fork{q,run(y,Run{env,Empty{}},k),run(n,Run{env,Empty{}},k)},C.branch(C.bit(q),C.run(code(y),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp}),C.run(code(n),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp})),s,memory,sp,
          branches(q,run(y,Run{env,Empty{}},k),run(n,Run{env,Empty{}},k),C.run(code(y),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp}),C.run(code(n),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp}),memory,sp,
            carries(y,Run{env,Empty{}},C.Run{frame(env,sp),C.Empty{},memory,sp},k,z,memory,sp,room,({==},(framed,Unit{}))),carries(n,Run{env,Empty{}},C.Run{frame(env,sp),C.Empty{},memory,sp},k,z,memory,sp,room,({==},(framed,Unit{})))),below))
    case IfElse{+y,+n,+p} Run{_,Empty{}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Byte{_},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Word{_},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Big{_},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Long{_},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Place{_,_,_},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Pointer{},_}}: Unit{}
    case IfVoid{+y,+p} Run{+env,Push{Bit{+q},+s}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(s,memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Bit{q},s},sp),memory,sp},here) :
        Same(run(IfVoid{y,p},Run{env,Push{Bit{q},s}},k),C.run(code(IfVoid{y,p}),1n+z,_),memory,sp)
      carries(p,restore(leave(Fork{q,run(y,Run{env,Empty{}},k),Run{env,Empty{}}}),s),
        C.leave(C.branch(C.bit(q),C.run(code(y),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp}),C.Run{frame(env,sp),C.Empty{},memory,sp}),values(s,sp)),k,z,memory,sp,room,
        closes(Fork{q,run(y,Run{env,Empty{}},k),Run{env,Empty{}}},C.branch(C.bit(q),C.run(code(y),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp}),C.Run{frame(env,sp),C.Empty{},memory,sp}),s,memory,sp,
          branches(q,run(y,Run{env,Empty{}},k),Run{env,Empty{}},C.run(code(y),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp}),C.Run{frame(env,sp),C.Empty{},memory,sp},memory,sp,
            carries(y,Run{env,Empty{}},C.Run{frame(env,sp),C.Empty{},memory,sp},k,z,memory,sp,room,({==},(framed,Unit{}))),({==},(framed,Unit{}))),below))
    case IfVoid{+y,+p} Run{_,Empty{}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Byte{_},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Word{_},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Big{_},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Long{_},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Place{_,_,_},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Pointer{},_}}: Unit{}
    case Call{+i,+n,+b,+p} Run{+env,+s}:
      (here,rest) = same
      (+framed,tops) = rest
      +stacked : Stacked(s,memory) = tops
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(s,sp),memory,sp},here) :
        Same(run(Call{i,n,b,p},Run{env,s},k),C.run(code(Call{i,n,b,p}),1n+z,_),memory,sp)
      %Equal.sym(C.Stack,C.dropped(n,values(s,sp)),values(pending(n,s),sp),drops(n,s,sp)) :
        Same(run(p,restore(resume(run(b,enter(n,s,Base{}),k),env),pending(n,s)),k),
          C.run(code(p),1n+z,C.back(C.run(code(b),1n+z,C.enter(n,values(s,sp),C.Base{},memory,sp)),frame(env,sp),_)),memory,sp)
      carries(p,restore(resume(run(b,enter(n,s,Base{}),k),env),pending(n,s)),
        C.back(C.run(code(b),1n+z,C.enter(n,values(s,sp),C.Base{},memory,sp)),frame(env,sp),values(pending(n,s),sp)),k,z,memory,sp,room,
        goes_back(run(b,enter(n,s,Base{}),k),C.run(code(b),1n+z,C.enter(n,values(s,sp),C.Base{},memory,sp)),env,pending(n,s),memory,sp,
          carries(b,enter(n,s,Base{}),C.enter(n,values(s,sp),C.Base{},memory,sp),k,z,memory,sp,room,enters_bytes(n,s,Base{},memory,sp,Unit{},stacked)),framed,left_stacked(n,s,memory,stacked)))
    case Resolve{+i,+p} Run{+env,Push{Bit{+q},Push{Place{+a,+o,+r},+s}}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(Push{Place{a,o,r},s},memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Bit{q},Push{Place{a,o,r},s}},sp),memory,sp},here) :
        Same(run(Resolve{i,p},Run{env,Push{Bit{q},Push{Place{a,o,r},s}}},k),C.run(code(Resolve{i,p}),1n+z,_),memory,sp)
      carries(p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},
        C.Run{frame(env,sp),values(Push{Place{a,o,r},s},sp),memory,sp},k,z,memory,sp,room,
        ({==},(framed,below)))
    case Resolve{+i,+p} Run{_,Push{Bit{_},Empty{}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Bit{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Byte{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Word{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Big{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Long{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Pointer{},_}}}: Unit{}
    case Resolve{+i,+p} Run{+env,Push{Byte{+q},Push{Place{+a,+o,+r},+s}}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(Push{Place{a,o,r},s},memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Byte{q},Push{Place{a,o,r},s}},sp),memory,sp},here) :
        Same(run(Resolve{i,p},Run{env,Push{Byte{q},Push{Place{a,o,r},s}}},k),C.run(code(Resolve{i,p}),1n+z,_),memory,sp)
      carries(p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},
        C.Run{frame(env,sp),values(Push{Place{a,o,r},s},sp),memory,sp},k,z,memory,sp,room,
        ({==},(framed,below)))
    case Resolve{+i,+p} Run{_,Push{Byte{_},Empty{}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Bit{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Byte{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Word{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Big{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Long{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Pointer{},_}}}: Unit{}
    case Resolve{+i,+p} Run{+env,Push{Big{+q},Push{Place{+a,+o,+r},+s}}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(Push{Place{a,o,r},s},memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Big{q},Push{Place{a,o,r},s}},sp),memory,sp},here) :
        Same(run(Resolve{i,p},Run{env,Push{Big{q},Push{Place{a,o,r},s}}},k),C.run(code(Resolve{i,p}),1n+z,_),memory,sp)
      carries(p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},
        C.Run{frame(env,sp),values(Push{Place{a,o,r},s},sp),memory,sp},k,z,memory,sp,room,
        ({==},(framed,below)))
    case Resolve{+i,+p} Run{_,Push{Big{_},Empty{}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Bit{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Byte{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Word{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Big{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Long{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Pointer{},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Empty{}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Word{_},_}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Long{_},_}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Place{_,_,_},_}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Pointer{},_}}: Unit{}
    case End{} Trap{}: Unit{}
    case End{} Other{_}: Unit{}
    case Do{+op,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(code(Do{op,p}),1n+z,_),memory,sp)
      ({==},framed)
    case Do{+op,+p} Fork{+q,+l,+r}:
      either(q,l,r,run(Do{op,p},l,k),run(Do{op,p},r,k),c,C.run(code(Do{op,p}),1n+z,c),memory,sp,same,
        x => carries(Do{op,p},l,c,k,z,memory,sp,room,x),x => carries(Do{op,p},r,c,k,z,memory,sp,room,x))
    case Do{+op,+p} Trap{}: Unit{}
    case Do{+op,+p} Other{_}: Unit{}
    case Block{+b,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(code(Block{b,p}),1n+z,_),memory,sp)
      ({==},framed)
    case Block{+b,+p} Fork{+q,+l,+r}:
      either(q,l,r,run(Block{b,p},l,k),run(Block{b,p},r,k),c,C.run(code(Block{b,p}),1n+z,c),memory,sp,same,
        x => carries(Block{b,p},l,c,k,z,memory,sp,room,x),x => carries(Block{b,p},r,c,k,z,memory,sp,room,x))
    case Block{+b,+p} Trap{}: Unit{}
    case Block{+b,+p} Other{_}: Unit{}
    case If32{+y,+n,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(code(If32{y,n,p}),1n+z,_),memory,sp)
      ({==},framed)
    case If32{+y,+n,+p} Fork{+q,+l,+r}:
      either(q,l,r,run(If32{y,n,p},l,k),run(If32{y,n,p},r,k),c,C.run(code(If32{y,n,p}),1n+z,c),memory,sp,same,
        x => carries(If32{y,n,p},l,c,k,z,memory,sp,room,x),x => carries(If32{y,n,p},r,c,k,z,memory,sp,room,x))
    case If32{+y,+n,+p} Trap{}: Unit{}
    case If32{+y,+n,+p} Other{_}: Unit{}
    case If64{+y,+n,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(code(If64{y,n,p}),1n+z,_),memory,sp)
      ({==},framed)
    case If64{+y,+n,+p} Fork{+q,+l,+r}:
      either(q,l,r,run(If64{y,n,p},l,k),run(If64{y,n,p},r,k),c,C.run(code(If64{y,n,p}),1n+z,c),memory,sp,same,
        x => carries(If64{y,n,p},l,c,k,z,memory,sp,room,x),x => carries(If64{y,n,p},r,c,k,z,memory,sp,room,x))
    case If64{+y,+n,+p} Trap{}: Unit{}
    case If64{+y,+n,+p} Other{_}: Unit{}
    case IfElse{+y,+n,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(code(IfElse{y,n,p}),1n+z,_),memory,sp)
      ({==},framed)
    case IfElse{+y,+n,+p} Fork{+q,+l,+r}:
      either(q,l,r,run(IfElse{y,n,p},l,k),run(IfElse{y,n,p},r,k),c,C.run(code(IfElse{y,n,p}),1n+z,c),memory,sp,same,
        x => carries(IfElse{y,n,p},l,c,k,z,memory,sp,room,x),x => carries(IfElse{y,n,p},r,c,k,z,memory,sp,room,x))
    case IfElse{+y,+n,+p} Trap{}: Unit{}
    case IfElse{+y,+n,+p} Other{_}: Unit{}
    case IfVoid{+y,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(code(IfVoid{y,p}),1n+z,_),memory,sp)
      ({==},framed)
    case IfVoid{+y,+p} Fork{+q,+l,+r}:
      either(q,l,r,run(IfVoid{y,p},l,k),run(IfVoid{y,p},r,k),c,C.run(code(IfVoid{y,p}),1n+z,c),memory,sp,same,
        x => carries(IfVoid{y,p},l,c,k,z,memory,sp,room,x),x => carries(IfVoid{y,p},r,c,k,z,memory,sp,room,x))
    case IfVoid{+y,+p} Trap{}: Unit{}
    case IfVoid{+y,+p} Other{_}: Unit{}
    case Call{+i,+n,+b,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(code(Call{i,n,b,p}),1n+z,_),memory,sp)
      ({==},framed)
    case Call{+i,+n,+b,+p} Fork{+q,+l,+r}:
      either(q,l,r,run(Call{i,n,b,p},l,k),run(Call{i,n,b,p},r,k),c,C.run(code(Call{i,n,b,p}),1n+z,c),memory,sp,same,
        x => carries(Call{i,n,b,p},l,c,k,z,memory,sp,room,x),x => carries(Call{i,n,b,p},r,c,k,z,memory,sp,room,x))
    case Call{+i,+n,+b,+p} Trap{}: Unit{}
    case Call{+i,+n,+b,+p} Other{_}: Unit{}
    case Resolve{+i,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(code(Resolve{i,p}),1n+z,_),memory,sp)
      ({==},framed)
    case Resolve{+i,+p} Fork{+q,+l,+r}:
      either(q,l,r,run(Resolve{i,p},l,k),run(Resolve{i,p},r,k),c,C.run(code(Resolve{i,p}),1n+z,c),memory,sp,same,
        x => carries(Resolve{i,p},l,c,k,z,memory,sp,room,x),x => carries(Resolve{i,p},r,c,k,z,memory,sp,room,x))
    case Resolve{+i,+p} Trap{}: Unit{}
    case Resolve{+i,+p} Other{_}: Unit{}

# A result of the source language as the only operand on the stack. Wide
# says that the function returns an i64.
def image(x: S.Atom, wide: Bool) -> Maybe<&2,C.Val>:
  match x wide:
    case S.Word{n} True{}: Some{C.I64{n}}
    case S.Word{n} False{}: Some{C.I32{n}}
    case S.Bit{b} False{}: Some{C.I32{C.bit(b)}}
    case _ _: None{}

def Returns(v: Maybe<&2,C.Val>, +out: C.Outcome, +memory: List<&2,Nat>, +sp: Nat) -> Type:
  match v:
    case None{}: Empty
    case Some{x}: {out == C.Returned{C.Push{x,C.Empty{}},memory,sp} : C.Outcome}

# The byte machine returns this value and leaves memory and the stack
# pointer as they were. A fault of the model or source claims nothing.
def Answer(v: S.Value, +wide: Bool, +out: C.Outcome, +memory: List<&2,Nat>, +sp: Nat) -> Type:
  match v:
    case S.Fault{}: Unit
    case S.Good{x}: Returns(image(x,wide),out,memory,sp)

# No path ends in a state that only the model describes, and every result
# has the declared width.
def whole(v: V, wide: Bool) -> Bool:
  match v wide:
    case Long{_} wide: wide
    case Bit{_} wide: Bool.not(wide)
    case Byte{_} wide: Bool.not(wide)
    case Word{_} wide: Bool.not(wide)
    case Big{_} _: False{}
    case Place{_,_,_} _: False{}
    case Pointer{} _: False{}

def covered(f: Flow, +wide: Bool) -> Bool:
  match f:
    case Run{_,Push{v,Empty{}}}: whole(v,wide)
    case Run{_,_}: False{}
    case Jump{_,_}: False{}
    case Fork{b,l,r}: Bool.and(covered(l,wide),covered(r,wide))
    case Trap{}: True{}
    case Other{_}: False{}

def first_of(a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: ok

def second_of(a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: ok
    case False{}: Empty.absurd({b == True{} : Bool},F.no(ok))

def outcomes(b: Bool, +l: S.Value, +r: S.Value, +wide: Bool, +out: C.Outcome, +memory: List<&2,Nat>, +sp: Nat,
             left: {b == True{} : Bool} -> Answer(l,wide,out,memory,sp), right: {b == False{} : Bool} -> Answer(r,wide,out,memory,sp)) ->
  Answer(S.choose(S.bit(b),l,r),wide,out,memory,sp):
  match b:
    case True{}: left({==})
    case False{}: right({==})

def picks(b: Bool, +l: Flow, +r: Flow, +c: C.Flow, +wide: Bool, +memory: List<&2,Nat>, +sp: Nat, same: Same(Fork{b,l,r},c,memory,sp),
          left: Same(l,c,memory,sp) -> Answer(W.observe(flow(l)),wide,C.outcome(c),memory,sp),
          right: Same(r,c,memory,sp) -> Answer(W.observe(flow(r)),wide,C.outcome(c),memory,sp)) ->
  Answer(W.observe(flow(Fork{b,l,r})),wide,C.outcome(c),memory,sp):
  match b:
    case True{}: left(same)
    case False{}: right(same)

def returned(v: V, wide: Bool, +env: Env, +c: C.Flow, +memory: List<&2,Nat>, +sp: Nat,
             same: Same(Run{env,Push{v,Empty{}}},c,memory,sp), ok: {whole(v,wide) == True{} : Bool}) ->
  Answer(W.observe(flow(Run{env,Push{v,Empty{}}})),wide,C.outcome(c),memory,sp):
  match v wide:
    case Bit{+b} True{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Bit{b},Empty{}}})),True{},C.outcome(c),memory,sp),F.no(ok))
    case Bit{+b} False{}:
      (here,_) = same
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),C.Push{number(Bit{b},sp),C.Empty{}},memory,sp},here) :
        Answer(W.observe(flow(Run{env,Push{Bit{b},Empty{}}})),False{},C.outcome(_),memory,sp)
      {==}
    case Byte{+n} True{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Byte{n},Empty{}}})),True{},C.outcome(c),memory,sp),F.no(ok))
    case Byte{+n} False{}:
      (here,_) = same
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),C.Push{number(Byte{n},sp),C.Empty{}},memory,sp},here) :
        Answer(W.observe(flow(Run{env,Push{Byte{n},Empty{}}})),False{},C.outcome(_),memory,sp)
      {==}
    case Word{+n} True{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Word{n},Empty{}}})),True{},C.outcome(c),memory,sp),F.no(ok))
    case Word{+n} False{}:
      (here,_) = same
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),C.Push{number(Word{n},sp),C.Empty{}},memory,sp},here) :
        Answer(W.observe(flow(Run{env,Push{Word{n},Empty{}}})),False{},C.outcome(_),memory,sp)
      {==}
    case Big{+n} True{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Big{n},Empty{}}})),True{},C.outcome(c),memory,sp),F.no(ok))
    case Big{+n} False{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Big{n},Empty{}}})),False{},C.outcome(c),memory,sp),F.no(ok))
    case Long{+n} True{}:
      (here,_) = same
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),C.Push{number(Long{n},sp),C.Empty{}},memory,sp},here) :
        Answer(W.observe(flow(Run{env,Push{Long{n},Empty{}}})),True{},C.outcome(_),memory,sp)
      {==}
    case Long{+n} False{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Long{n},Empty{}}})),False{},C.outcome(c),memory,sp),F.no(ok))
    case Place{+a,+o,+r} True{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Place{a,o,r},Empty{}}})),True{},C.outcome(c),memory,sp),F.no(ok))
    case Place{+a,+o,+r} False{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Place{a,o,r},Empty{}}})),False{},C.outcome(c),memory,sp),F.no(ok))
    case Pointer{} True{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Pointer{},Empty{}}})),True{},C.outcome(c),memory,sp),F.no(ok))
    case Pointer{} False{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Pointer{},Empty{}}})),False{},C.outcome(c),memory,sp),F.no(ok))

def concludes(f: Flow, +wide: Bool, +c: C.Flow, +memory: List<&2,Nat>, +sp: Nat, same: Same(f,c,memory,sp),
              +ok: {covered(f,wide) == True{} : Bool}) -> Answer(W.observe(flow(f)),wide,C.outcome(c),memory,sp):
  match f:
    case Run{+env,Push{+v,Empty{}}}: returned(v,wide,env,c,memory,sp,same,ok)
    case Run{+env,Empty{}}: Empty.absurd(Answer(W.observe(flow(Run{env,Empty{}})),wide,C.outcome(c),memory,sp),F.no(ok))
    case Run{+env,Push{+v,Push{+u,+s}}}:
      Empty.absurd(Answer(W.observe(flow(Run{env,Push{v,Push{u,s}}})),wide,C.outcome(c),memory,sp),F.no(ok))
    case Jump{_,_}: Unit{}
    case Fork{b,+l,+r}:
      picks(b,l,r,c,wide,memory,sp,same,
        x => concludes(l,wide,c,memory,sp,x,first_of(covered(l,wide),covered(r,wide),ok)),
        x => concludes(r,wide,c,memory,sp,x,second_of(covered(l,wide),covered(r,wide),ok)))
    case Trap{}: Unit{}
    case Other{+f}: Empty.absurd(Answer(W.observe(f),wide,C.outcome(c),memory,sp),F.no(ok))

# The knobs of the model's ordinary runner.
def ordinary(p: Code, +m: Nat) -> Knobs:
  Knobs{m,10n,10n,W.allowance(code(p))}

# The model starts without a writable record or buffer.
def Plain(+env: Env) -> Type:
  {W.prepare(locals(env),W.initial(W.get(locals(env),0n))) == state() : W.State}

def agrees(+p: Code, +wide: Bool, +env: Env, +k: Knobs, +z: Nat, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
           framed: Framed(env,memory), +ok: {covered(run(p,Run{env,Empty{}},k),wide) == True{} : Bool}) ->
  Answer(W.observe(go(code(p),flow(Run{env,Empty{}}),k)),wide,
    C.outcome(C.run(code(p),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp})),memory,sp):
  %follows(p,Run{env,Empty{}},k) :
    Answer(W.observe(_),wide,C.outcome(C.run(code(p),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp})),memory,sp)
  concludes(run(p,Run{env,Empty{}},k),wide,C.run(code(p),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp}),memory,sp,
    carries(p,Run{env,Empty{}},C.Run{frame(env,sp),C.Empty{},memory,sp},k,z,memory,sp,room,({==},(framed,Unit{}))),ok)

# What a receipt states about the model holds on bytes.
def refined(+p: Code, +wide: Bool, +env: Env, +m: Nat, +v: S.Value, +z: Nat, +memory: List<&2,Nat>, +sp: Nat,
            +room: Room(32n,memory), framed: Framed(env,memory), plain: Plain(env),
            +ok: {covered(run(p,Run{env,Empty{}},ordinary(p,m)),wide) == True{} : Bool},
            ran: {W.run(code(p),locals(env),m) == v : S.Value}) ->
  Answer(v,wide,C.outcome(C.run(code(p),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp})),memory,sp):
  %ran : Answer(_,wide,C.outcome(C.run(code(p),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp})),memory,sp)
  %Equal.sym(W.State,W.prepare(locals(env),W.initial(W.get(locals(env),0n))),state(),plain) :
    Answer(W.observe(W.limited_in(code(p),W.Run{locals(env),W.EmptyStack{},_},m,10n,W.allowance(code(p)))),wide,
      C.outcome(C.run(code(p),1n+z,C.Run{frame(env,sp),C.Empty{},memory,sp})),memory,sp)
  agrees(p,wide,env,ordinary(p,m),z,memory,sp,room,framed,ok)
