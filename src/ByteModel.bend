import Base
import ./Backedge.bend as P
import ./Bits.bend as B
import ./Bounds.bend as A
import ./ByteMachine.bend as C
import ./FlatMemory.bend as F
import ./RecordMemory.bend as M
import ./Residue.bend as Q
import ./RootMachine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TableBytes.bend as K
import ./TableMemory.bend as L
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
  # The number 32, by which the length of a slice is shifted down.
  Upper{}
  # The address of an array's header, the slice that it holds, and the
  # address of the first row.
  Head{address: Nat, base: Nat, stride: Nat, columns: M.Columns, rows: List<&2,List<&2,Nat>>}
  Table{base: Nat, stride: Nat, columns: M.Columns, rows: List<&2,List<&2,Nat>>}
  Floor{base: Nat, stride: Nat, columns: M.Columns, rows: List<&2,List<&2,Nat>>}
  # The low half of an i64, and that half times a constant.
  Low{number: Nat}
  Scale{number: Nat, factor: Nat}
  # An offset into a row, whose address is known.
  Cell{base: Nat, offset: Nat, stride: Nat, columns: M.Columns, values: List<&2,Nat>}

type Env is Data:
  Base{}
  Bind{index: Nat, value: V, prev: Env}
  # A new round of a loop. The model lists the first locals again.
  Again{width: Nat, prev: Env}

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
    case Upper{}: W.Long{32n}
    case Head{h,p,st,cs,xs}: W.Header{h,W.Rows{p,st,M.schema(cs),xs}}
    case Table{p,st,cs,xs}: W.Rows{p,st,M.schema(cs),xs}
    case Floor{p,st,cs,xs}: W.RowBase{p,st,M.schema(cs),xs}
    case Low{n}: W.Offset{n}
    case Scale{i,n}: W.Scaled{i,n}
    case Cell{a,o,st,cs,ys}: W.Record{a,o,W.RowData{st,W.project(M.schema(cs),ys)}}

def locals(env: Env) -> W.Locals:
  match env:
    case Base{}: W.BaseLocals{}
    case Bind{i,v,prev}: W.SetAt{i,slot(v),locals(prev)}
    case Again{n,prev}: W.prefix(n,locals(prev))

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
    case Upper{}: C.I64{32n}
    case Head{h,_,_,_,_}: C.I32{h}
    case Table{p,_,_,xs}: C.I64{B.join(32n,p,S.rows(xs))}
    case Floor{p,_,_,_}: C.I32{p}
    case Low{n}: C.I32{B.low(32n,n)}
    case Scale{i,n}: C.I32{S.multiply(32n,B.low(32n,i),n)}
    case Cell{a,o,_,_,_}: C.I32{Nat.add(a,o)}

def frame(env: Env, +sp: Nat) -> C.Env:
  match env:
    case Base{}: C.Base{}
    case Bind{i,v,prev}: C.Bind{i,number(v,sp),frame(prev,sp)}
    case Again{_,prev}: frame(prev,sp)

def values(s: Stack, +sp: Nat) -> C.Stack:
  match s:
    case Empty{}: C.Empty{}
    case Push{v,rest}: C.Push{number(v,sp),values(rest,sp)}

# The rows of a table are in memory, and its address is a 32-bit word.
def Rows(+p: Nat, +st: Nat, +cs: M.Columns, +xs: List<&2,List<&2,Nat>>, +memory: List<&2,Nat>) -> Data:
  +Sigma<{F.low(T.Four{},p) == p : Nat}, _ => L.Rows(xs,cs,st,p,memory)>

# An array's header at h holds the address and the length of its rows.
def Headed(+h: Nat, +p: Nat, +st: Nat, +cs: M.Columns, +xs: List<&2,List<&2,Nat>>, +memory: List<&2,Nat>) -> Data:
  +Sigma<M.Holds(M.Other{M.Inline{M.Rows{p,st,M.schema(cs),xs}}},h,memory), _ => Rows(p,st,cs,xs,memory)>

# What the pointers in a record lead to.
def Leads(v: M.Value, +memory: List<&2,Nat>) -> Data:
  match v:
    case M.Number{_}: Unit
    case M.Other{_}: Unit
    case M.Part{M.Word{_}}: Unit
    case M.Part{M.Signed{_}}: Unit
    case M.Part{M.Unsigned{_}}: Unit
    case M.Part{M.Header{_,_}}: Unit
    case M.Part{M.Array{+h,+p,+st,+cs,+xs}}: Headed(h,p,st,cs,xs,memory)

def Behind(r: M.Record, +memory: List<&2,Nat>) -> Data:
  match r:
    case M.End{}: Unit
    case M.Field{_,_,v,rest}: +Sigma<Leads(v,memory), _ => Behind(rest,memory)>

def Reached(v: Maybe<&2,M.Value>, +memory: List<&2,Nat>) -> Data:
  match v:
    case None{}: Unit
    case Some{x}: Leads(x,memory)

# Every record and table that an operand points into is in memory.
def Sound(v: V, +memory: List<&2,Nat>) -> Data:
  match v:
    case Bit{_}: Unit
    case Byte{_}: Unit
    case Word{_}: Unit
    case Big{_}: Unit
    case Long{_}: Unit
    case Place{+a,_,+r}: +Sigma<M.Placed(r,a,memory), _ => Behind(r,memory)>
    case Pointer{}: Unit
    case Upper{}: Unit
    case Head{+h,+p,+st,+cs,+xs}: Headed(h,p,st,cs,xs,memory)
    case Table{+p,+st,+cs,+xs}: Rows(p,st,cs,xs,memory)
    case Floor{+p,+st,+cs,+xs}: Rows(p,st,cs,xs,memory)
    case Low{_}: Unit
    case Scale{_,_}: Unit
    case Cell{+a,_,_,cs,+ys}: M.Placed(L.row(cs,ys),a,memory)

def Framed(env: Env, +memory: List<&2,Nat>) -> Data:
  match env:
    case Base{}: Unit
    case Bind{_,v,prev}: +Sigma<Sound(v,memory), _ => Framed(prev,memory)>
    case Again{_,prev}: Framed(prev,memory)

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

# Limits of the model's loops. Deep means inside a round, where the model
# has rules only for the call that follows moved arrays.
type Knobs is Data:
  Knobs{m: Nat, limit: Nat, inner: Nat, budget: Nat, deep: Bool}

def advance(i: W.Instr, s: W.Stack, ls: W.Locals, k: Knobs) -> W.Flow:
  match k:
    case Knobs{m,_,_,budget,_}: W.advance_step(i,s,ls,state(),m,budget)

def engine(deep: Bool, code: W.Code, f: W.Flow, m: Nat, limit: Nat, inner: Nat, budget: Nat) -> W.Flow:
  match deep:
    case False{}: W.machine(~W.bounded,code,f,m,limit,inner,budget)
    case True{}: W.machine(~W.nested,code,f,m,limit,inner,budget)

def go(code: W.Code, f: W.Flow, k: Knobs) -> W.Flow:
  match k:
    case Knobs{m,limit,inner,budget,deep}: engine(deep,code,f,m,limit,inner,budget)

# What the model does with a loop, given its body.
def handling(+b: W.Code, +ls: W.Locals, k: Knobs) -> W.Flow:
  match k:
    case Knobs{+m,+limit,+inner,+budget,False{}}:
      W.bounded(b,ls,state(),engine(False{},b,W.Run{ls,W.EmptyStack{},state()},m,limit,inner,budget),m,limit)
    case Knobs{+m,+limit,+inner,+budget,True{}}:
      W.nested(b,ls,state(),engine(True{},b,W.Run{ls,W.EmptyStack{},state()},m,limit,inner,budget),m,limit)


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

# The comparisons of two i32 operands.
type Order is Data:
  Eq32{}
  Ne32{}
  LtS32{}
  GtS32{}
  LeS32{}
  GeS32{}
  Lt32{}
  Gt32{}
  Le32{}
  Ge32{}

type Constant is Data:
  No{}
  Yes{}
  Small{value: Nat}
  Large{value: W.Immediate}
  Wide{value: Nat}
  Count{}
  Aliases{}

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
  # i32.wrap_i64, i64.extend_i32_s, i64.shr_u, i32.shl and i32.mul.
  Wrap{}
  Widen{}
  Shift64{}
  Shift32{}
  Times32{}
  Compare{order: Order}
  # i32.load without an offset, and of the last word of a header.
  Word32{}
  Tag{}
  # The list of moved arrays is put back, which must be the empty one.
  Restore{}
  Abort{target: W.Immediate}
  # A call that the model does not enter.
  Dead{target: W.Immediate}

def order(o: Order) -> W.Instr:
  match o:
    case Eq32{}: W.Eq32{}
    case Ne32{}: W.Ne32{}
    case LtS32{}: W.LtS32{}
    case GtS32{}: W.GtS32{}
    case LeS32{}: W.LeS32{}
    case GeS32{}: W.GeS32{}
    case Lt32{}: W.Lt32{}
    case Gt32{}: W.Gt32{}
    case Le32{}: W.Le32{}
    case Ge32{}: W.Ge32{}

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
    case Count{}: W.Count64{}
    case Aliases{}: W.ReadAliases{}

def literal(c: Constant) -> V:
  match c:
    case No{}: Bit{False{}}
    case Yes{}: Bit{True{}}
    case Small{n}: Byte{n}
    case Large{n}: Big{W.number(n)}
    case Wide{n}: Long{n}
    case Count{}: Upper{}
    case Aliases{}: Bit{False{}}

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
    case Wrap{}: W.Wrap64{}
    case Widen{}: W.ExtendS32{}
    case Shift64{}: W.Shr64{}
    case Shift32{}: W.Shl32{}
    case Times32{}: W.Mul32{}
    case Compare{o}: order(o)
    case Word32{}: W.Load32{0n}
    case Tag{}: W.Load32{20n}
    case Restore{}: W.RestoreAliases{}
    case Abort{t}: W.Abort{t}
    case Dead{t}: W.DeadCall{t}

def look(env: Env, +i: Nat) -> Maybe<&2,V>:
  match env:
    case Base{}: None{}
    case Bind{k,v,prev}: Bool.pick(Maybe<&2,V>,Nat.is_eq(i,k),Some{v},look(prev,i))
    case Again{_,prev}: look(prev,i)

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

def ordered(o: Order, +a: Nat, +b: Nat) -> Bool:
  match o:
    case Eq32{}: Nat.is_eq(a,b)
    case Ne32{}: Nat.is_ne(a,b)
    case LtS32{}: Cmp.is_lt(Z.compare32(a,b))
    case GtS32{}: Cmp.is_gt(Z.compare32(a,b))
    case LeS32{}: Cmp.is_le(Z.compare32(a,b))
    case GeS32{}: Cmp.is_ge(Z.compare32(a,b))
    case Lt32{}: Nat.is_lt(a,b)
    case Gt32{}: Nat.is_gt(a,b)
    case Le32{}: Nat.is_le(a,b)
    case Ge32{}: Nat.is_ge(a,b)

# A pointer moves only to the first byte of a field, so the address is
# inside memory and doesn't wrap.
def moved(field: Maybe<&2,M.Value>, +a: Nat, +n: Nat, +r: M.Record, +env: Env, +s: Stack) -> Flow:
  match field:
    case Some{_}: Run{env,Push{Place{a,n,r},s}}
    case None{}: Other{W.Run{locals(env),W.Push{W.Record{a,n,M.readonly(r)},operands(s)},state()}}

def row(+i: Nat, +n: Nat, +p: Nat, +st: Nat, +cs: M.Columns, +xs: List<&2,List<&2,Nat>>, +env: Env, +s: Stack) -> Flow:
  Fork{Nat.is_eq(st,n),
    Fork{Nat.is_lt(i,S.rows(xs)),Run{env,Push{Cell{Nat.add(p,Nat.mul(i,st)),0n,st,cs,S.row_at(xs,i)},s}},Trap{}},Trap{}}

def moved_cell(field: Maybe<&2,M.Value>, +a: Nat, +n: Nat, +st: Nat, +cs: M.Columns, +ys: List<&2,Nat>, +env: Env, +s: Stack) -> Flow:
  match field:
    case Some{_}: Run{env,Push{Cell{a,n,st,cs,ys},s}}
    case None{}: Other{W.Run{locals(env),W.Push{W.Record{a,n,W.RowData{st,W.project(M.schema(cs),ys)}},operands(s)},state()}}

# The slice at the start of an array's header.
def listing(wide: Bool, +h: Nat, +p: Nat, +st: Nat, +cs: M.Columns, +xs: List<&2,List<&2,Nat>>, +env: Env, +s: Stack, +k: Knobs) -> Flow:
  match wide:
    case True{}: Run{env,Push{Table{p,st,cs,xs},s}}
    case False{}:
      Other{advance(M.read(False{}),W.Push{W.Header{h,W.Rows{p,st,M.schema(cs),xs}},operands(s)},locals(env),k)}

# A pointer in a record leads to the header of an array.
def followed(field: Maybe<&2,M.Value>, +env: Env, +s: Stack) -> Flow:
  match field:
    case Some{M.Part{M.Word{x}}}: Run{env,Push{Word{x},s}}
    case Some{M.Part{M.Array{h,p,st,cs,xs}}}: Run{env,Push{Head{h,p,st,cs,xs},s}}
    case +out: Other{M.got(out,M.Load32{},locals(env),operands(s),state())}

def shifted(b: Bool, +n: Nat, +i: Nat, +env: Env, +s: Stack) -> Flow:
  match b:
    case True{}: Run{env,Push{Scale{i,Z.weight(n)},s}}
    case False{}: Trap{}

# The address of a row. Columns are needed to know that the row is in
# memory, so that its address does not wrap.
def indexed(i: Nat, n: Nat, p: Nat, st: Nat, cs: M.Columns, xs: List<&2,List<&2,Nat>>, +env: Env, +s: Stack, +k: Knobs) -> Flow:
  match cs:
    case M.Last{}: Other{advance(W.Add32{},W.Push{W.Scaled{i,n},W.Push{W.RowBase{p,st,W.Unknown{},xs},operands(s)}},locals(env),k)}
    case M.Column{at,key,w,rest}: row(i,n,p,st,M.Column{at,key,w,rest},xs,env,s)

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
    case Add32{} Push{Bit{True{}},Push{Cell{+a,0n,+st,+cs,+ys},s}}: moved_cell(M.get(L.row(cs,ys),1n),a,1n,st,cs,ys,env,s)
    case Add32{} Push{Byte{+n},Push{Cell{+a,0n,+st,+cs,+ys},s}}: moved_cell(M.get(L.row(cs,ys),n),a,n,st,cs,ys,env,s)
    case Add32{} Push{Big{+n},Push{Cell{+a,0n,+st,+cs,+ys},s}}: moved_cell(M.get(L.row(cs,ys),n),a,n,st,cs,ys,env,s)
    case Add32{} Push{Scale{i,n},Push{Floor{p,st,cs,xs},s}}: indexed(i,n,p,st,cs,xs,env,s,k)
    case Load{wide,o} Push{Cell{_,at,_,cs,ys},s}: fetched(M.get(L.row(cs,ys),Nat.add(at,W.number(o))),wide,env,s)
    case Here{wide} Push{Cell{_,at,_,cs,ys},s}: fetched(M.get(L.row(cs,ys),at),wide,env,s)
    case Here{wide} Push{Head{h,p,st,cs,xs},s}: listing(wide,h,p,st,cs,xs,env,s,k)
    case Word32{} Push{Place{_,at,r},s}: followed(M.get(r,at),env,s)
    case Word32{} Push{Cell{_,at,_,cs,ys},s}: followed(M.get(L.row(cs,ys),at),env,s)
    case Tag{} Push{Head{_,_,_,_,_},s}: Run{env,Push{Bit{False{}},s}}
    case Wrap{} Push{Long{n},s}: Run{env,Push{Low{n},s}}
    case Wrap{} Push{Table{p,st,cs,xs},s}: Run{env,Push{Floor{p,st,cs,xs},s}}
    case Widen{} Push{Word{n},s}: Run{env,Push{Long{B.extend(31n,32n,n)},s}}
    case Shift64{} Push{Upper{},Push{Table{_,_,_,xs},s}}: Run{env,Push{Long{S.rows(xs)},s}}
    case Shift64{} Push{Upper{},Push{Long{n},s}}: Run{env,Push{Long{B.high(32n,n)},s}}
    case Shift64{} Push{Long{k},Push{Long{n},s}}: Run{env,Push{Long{B.high(B.low(6n,k),n)},s}}
    case Shift32{} Push{Bit{True{}},Push{Low{i},s}}: Run{env,Push{Scale{i,2n},s}}
    case Shift32{} Push{Byte{+n},Push{Low{i},s}}: shifted(Nat.is_lt(n,32n),n,i,env,s)
    case Times32{} Push{Bit{True{}},Push{Low{i},s}}: Run{env,Push{Low{i},s}}
    case Times32{} Push{Byte{n},Push{Low{i},s}}: Run{env,Push{Scale{i,n},s}}
    case Times32{} Push{Big{n},Push{Low{i},s}}: Run{env,Push{Scale{i,n},s}}
    case Compare{o} Push{Byte{b},Push{Byte{a},s}}: Run{env,Push{Bit{ordered(o,a,b)},s}}
    case Compare{o} Push{Bit{b},Push{Byte{a},s}}: Run{env,Push{Bit{ordered(o,a,C.bit(b))},s}}
    case Compare{o} Push{Byte{b},Push{Bit{a},s}}: Run{env,Push{Bit{ordered(o,C.bit(a),b)},s}}
    case Compare{o} Push{Bit{b},Push{Word{a},s}}: Run{env,Push{Bit{ordered(o,a,C.bit(b))},s}}
    case Compare{o} Push{Word{b},Push{Bit{a},s}}: Run{env,Push{Bit{ordered(o,C.bit(a),b)},s}}
    case Compare{o} Push{Byte{b},Push{Word{a},s}}: Run{env,Push{Bit{ordered(o,a,b)},s}}
    case Compare{o} Push{Word{b},Push{Byte{a},s}}: Run{env,Push{Bit{ordered(o,a,b)},s}}
    case Compare{o} Push{Big{b},Push{Word{a},s}}: Run{env,Push{Bit{ordered(o,a,b)},s}}
    case Compare{o} Push{Word{b},Push{Big{a},s}}: Run{env,Push{Bit{ordered(o,a,b)},s}}
    case Compare{o} Push{Word{b},Push{Word{a},s}}: Run{env,Push{Bit{ordered(o,a,b)},s}}
    case Restore{} Push{Bit{False{}},s}: Run{env,s}
    case Abort{_} _: Trap{}
    case Dead{_} _: Trap{}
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
    case Again{+n,+prev}:
      Equal.trans(W.Slot,W.get(W.prefix(n,locals(prev)),i),W.get(locals(prev),i),slots(look(prev,i)),
        P.prefix_preserves(n,locals(prev),i),looked(prev,i))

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
    case Some{Upper{}}: {==}
    case Some{Head{+h,+p,+st,+cs,+xs}}: {==}
    case Some{Table{+p,+st,+cs,+xs}}: {==}
    case Some{Floor{+p,+st,+cs,+xs}}: {==}
    case Some{Low{+n}}: {==}
    case Some{Scale{+i,+n}}: {==}
    case Some{Cell{+a,+o,+st,+cs,+ys}}: {==}

def moves(field: Maybe<&2,M.Value>, +a: Nat, +n: Nat, +r: M.Record, +env: Env, +s: Stack) ->
  {flow(moved(field,a,n,r,env,s)) == W.Run{locals(env),W.Push{W.Record{a,n,M.readonly(r)},operands(s)},state()} : W.Flow}:
  match field:
    case None{}: {==}
    case Some{_}: {==}

def moves_cell(field: Maybe<&2,M.Value>, +a: Nat, +n: Nat, +st: Nat, +cs: M.Columns, +ys: List<&2,Nat>, +env: Env, +s: Stack) ->
  {flow(moved_cell(field,a,n,st,cs,ys,env,s)) ==
   W.Run{locals(env),W.Push{W.Record{a,n,W.RowData{st,W.project(M.schema(cs),ys)}},operands(s)},state()} : W.Flow}:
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
    case No{} Empty{} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case No{} Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Yes{} Empty{} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Yes{} Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Small{_} Empty{} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Small{_} Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Large{_} Empty{} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Large{_} Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Empty{} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Wide{_} Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Count{} Empty{} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Count{} Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Empty{} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Aliases{} Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_set(s: Stack, +n: Nat, +env: Env, k: Knobs) -> Models(Set{n},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_tee(s: Stack, +n: Nat, +env: Env, k: Knobs) -> Models(Tee{n},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_drop(s: Stack, +env: Env, k: Knobs) -> Models(Drop{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_write(s: Stack, +env: Env, k: Knobs) -> Models(WriteSP{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_zero32(s: Stack, +env: Env, k: Knobs) -> Models(Zero32{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_zero64(s: Stack, +env: Env, k: Knobs) -> Models(Zero64{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_branch(s: Stack, +d: Nat, +env: Env, k: Knobs) -> Models(Br{d},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_choice(s: Stack, +d: Nat, +env: Env, k: Knobs) -> Models(BrIf{d},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_add(s: Stack, +env: Env, k: Knobs) -> Models(Add32{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Place{+a,0n,+r},+s}} Knobs{_,_,_,_,_}: moves(M.get(r,1n),a,1n,r,env,s)
    case Push{Bit{True{}},Push{Place{_,1n+_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Cell{+a,0n,+st,+cs,+ys},+s}} Knobs{_,_,_,_,_}: moves_cell(M.get(L.row(cs,ys),1n),a,1n,st,cs,ys,env,s)
    case Push{Bit{True{}},Push{Cell{_,1n+_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{+n},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{+n},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{+n},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{+n},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{+n},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{+n},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{+n},Push{Place{+a,0n,+r},+s}} Knobs{_,_,_,_,_}: moves(M.get(r,n),a,n,r,env,s)
    case Push{Byte{+n},Push{Place{_,1n+_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{+n},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{+n},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{+n},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{+n},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{+n},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{+n},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{+n},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{+n},Push{Cell{+a,0n,+st,+cs,+ys},+s}} Knobs{_,_,_,_,_}: moves_cell(M.get(L.row(cs,ys),n),a,n,st,cs,ys,env,s)
    case Push{Byte{+n},Push{Cell{_,1n+_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{+n},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{+n},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{+n},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{+n},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{+n},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{+n},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{+n},Push{Place{+a,0n,+r},+s}} Knobs{_,_,_,_,_}: moves(M.get(r,n),a,n,r,env,s)
    case Push{Big{+n},Push{Place{_,1n+_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{+n},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{+n},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{+n},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{+n},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{+n},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{+n},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{+n},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{+n},Push{Cell{+a,0n,+st,+cs,+ys},+s}} Knobs{_,_,_,_,_}: moves_cell(M.get(L.row(cs,ys),n),a,n,st,cs,ys,env,s)
    case Push{Big{+n},Push{Cell{_,1n+_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Floor{_,_,M.Last{},_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Floor{_,_,M.Column{_,_,_,_},_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}

def models_load(s: Stack, +wide: Bool, +o: W.Immediate, +env: Env, k: Knobs) -> Models(Load{wide,o},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{+a,+at,+st,+cs,+ys},+s} Knobs{_,_,_,_,_}:
      Equal.trans(W.Flow,flow(fetched(M.get(L.row(cs,ys),Nat.add(at,W.number(o))),wide,env,s)),
        M.taken(M.get(L.row(cs,ys),Nat.add(at,W.number(o))),wide,locals(env),operands(s),state()),
        W.load_field(W.field(W.project(M.schema(cs),ys),Nat.add(at,W.number(o))),wide,locals(env),operands(s),state()),
        fetches(M.get(L.row(cs,ys),Nat.add(at,W.number(o))),wide,env,s),
        Equal.sym(W.Flow,W.load_field(W.field(W.project(M.schema(cs),ys),Nat.add(at,W.number(o))),wide,locals(env),operands(s),state()),
          M.taken(M.get(L.row(cs,ys),Nat.add(at,W.number(o))),wide,locals(env),operands(s),state()),
          L.loaded(cs,ys,Nat.add(at,W.number(o)),wide,locals(env),operands(s),state())))
    case Push{Place{+a,+at,+r},+s} Knobs{_,_,_,_,_}:
      Equal.trans(W.Flow,flow(fetched(M.get(r,Nat.add(at,W.number(o))),wide,env,s)),
        M.taken(M.get(r,Nat.add(at,W.number(o))),wide,locals(env),operands(s),state()),
        W.load_field(W.field(M.readonly(r),Nat.add(at,W.number(o))),wide,locals(env),operands(s),state()),
        fetches(M.get(r,Nat.add(at,W.number(o))),wide,env,s),
        Equal.sym(W.Flow,W.load_field(W.field(M.readonly(r),Nat.add(at,W.number(o))),wide,locals(env),operands(s),state()),
          M.taken(M.get(r,Nat.add(at,W.number(o))),wide,locals(env),operands(s),state()),
          M.immutable(r,Nat.add(at,W.number(o)),wide,locals(env),operands(s),state())))

def models_here(s: Stack, wide: Bool, +env: Env, k: Knobs) -> Models(Here{wide},s,env,k):
  match s wide k:
    case Empty{} True{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},_} True{} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},_} True{} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},_} True{} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},_} True{} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},_} True{} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} True{} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},_} True{} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} True{} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} True{} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},_} True{} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},_} True{} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,M.Last{},_},_} True{} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,M.Column{_,_,_,_},_},_} True{} Knobs{_,_,_,_,_}: {==}
    case Empty{} False{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},_} False{} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},_} False{} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},_} False{} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},_} False{} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},_} False{} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} False{} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},_} False{} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} False{} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} False{} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},_} False{} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},_} False{} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,M.Last{},_},_} False{} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,M.Column{_,_,_,_},_},_} False{} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{+a,+at,+st,+cs,+ys},+s} True{} Knobs{_,_,_,_,_}:
      Equal.trans(W.Flow,flow(fetched(M.get(L.row(cs,ys),at),True{},env,s)),M.taken(M.get(L.row(cs,ys),at),True{},locals(env),operands(s),state()),
        W.load_field(W.field(W.project(M.schema(cs),ys),at),True{},locals(env),operands(s),state()),fetches(M.get(L.row(cs,ys),at),True{},env,s),
        Equal.sym(W.Flow,W.load_field(W.field(W.project(M.schema(cs),ys),at),True{},locals(env),operands(s),state()),
          M.taken(M.get(L.row(cs,ys),at),True{},locals(env),operands(s),state()),
          L.loaded(cs,ys,at,True{},locals(env),operands(s),state())))
    case Push{Cell{+a,+at,+st,+cs,+ys},+s} False{} Knobs{_,_,_,_,_}:
      Equal.trans(W.Flow,flow(fetched(M.get(L.row(cs,ys),at),False{},env,s)),M.taken(M.get(L.row(cs,ys),at),False{},locals(env),operands(s),state()),
        W.load_field(W.field(W.project(M.schema(cs),ys),at),False{},locals(env),operands(s),state()),fetches(M.get(L.row(cs,ys),at),False{},env,s),
        Equal.sym(W.Flow,W.load_field(W.field(W.project(M.schema(cs),ys),at),False{},locals(env),operands(s),state()),
          M.taken(M.get(L.row(cs,ys),at),False{},locals(env),operands(s),state()),
          L.loaded(cs,ys,at,False{},locals(env),operands(s),state())))
    case Push{Place{+a,+at,+r},+s} True{} Knobs{_,_,_,_,_}:
      Equal.trans(W.Flow,flow(fetched(M.get(r,at),True{},env,s)),M.taken(M.get(r,at),True{},locals(env),operands(s),state()),
        W.load_field(W.field(M.readonly(r),at),True{},locals(env),operands(s),state()),fetches(M.get(r,at),True{},env,s),
        Equal.sym(W.Flow,W.load_field(W.field(M.readonly(r),at),True{},locals(env),operands(s),state()),
          M.taken(M.get(r,at),True{},locals(env),operands(s),state()),
          M.immutable(r,at,True{},locals(env),operands(s),state())))
    case Push{Place{+a,+at,+r},+s} False{} Knobs{_,_,_,_,_}:
      Equal.trans(W.Flow,flow(fetched(M.get(r,at),False{},env,s)),M.taken(M.get(r,at),False{},locals(env),operands(s),state()),
        W.load_field(W.field(M.readonly(r),at),False{},locals(env),operands(s),state()),fetches(M.get(r,at),False{},env,s),
        Equal.sym(W.Flow,W.load_field(W.field(M.readonly(r),at),False{},locals(env),operands(s),state()),
          M.taken(M.get(r,at),False{},locals(env),operands(s),state()),
          M.immutable(r,at,False{},locals(env),operands(s),state())))

def follows_pointer(field: Maybe<&2,M.Value>, +env: Env, +s: Stack) ->
  {flow(followed(field,env,s)) == M.got(field,M.Load32{},locals(env),operands(s),state()) : W.Flow}:
  match field:
    case None{}: {==}
    case Some{M.Number{M.Long{_}}}: {==}
    case Some{M.Number{M.Ones{_}}}: {==}
    case Some{M.Number{M.Small{_}}}: {==}
    case Some{M.Number{M.Flag{_}}}: {==}
    case Some{M.Other{_}}: {==}
    case Some{M.Part{M.Word{_}}}: {==}
    case Some{M.Part{M.Signed{_}}}: {==}
    case Some{M.Part{M.Unsigned{_}}}: {==}
    case Some{M.Part{M.Header{_,_}}}: {==}
    case Some{M.Part{M.Array{_,_,_,_,_}}}: {==}

def models_word(s: Stack, +env: Env, k: Knobs) -> Models(Word32{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{+a,+at,+r},+s} Knobs{_,_,_,_,_}:
      Equal.trans(W.Flow,flow(followed(M.get(r,at),env,s)),M.got(M.get(r,at),M.Load32{},locals(env),operands(s),state()),
        W.push(W.loaded32(W.field(M.readonly(r),at)),locals(env),operands(s),state()),follows_pointer(M.get(r,at),env,s),
        Equal.sym(W.Flow,W.push(W.loaded32(W.field(M.readonly(r),at)),locals(env),operands(s),state()),
          M.got(M.get(r,at),M.Load32{},locals(env),operands(s),state()),M.immutable_part(r,at,M.Load32{},locals(env),operands(s),state())))
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{+a,+at,+st,+cs,+ys},+s} Knobs{_,_,_,_,_}:
      Equal.trans(W.Flow,flow(followed(M.get(L.row(cs,ys),at),env,s)),M.got(M.get(L.row(cs,ys),at),M.Load32{},locals(env),operands(s),state()),
        W.push(W.loaded32(W.field(W.project(M.schema(cs),ys),at)),locals(env),operands(s),state()),follows_pointer(M.get(L.row(cs,ys),at),env,s),
        Equal.sym(W.Flow,W.push(W.loaded32(W.field(W.project(M.schema(cs),ys),at)),locals(env),operands(s),state()),
          M.got(M.get(L.row(cs,ys),at),M.Load32{},locals(env),operands(s),state()),L.loaded_part(cs,ys,at,M.Load32{},locals(env),operands(s),state())))

def models_tag(s: Stack, +env: Env, k: Knobs) -> Models(Tag{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_wrap(s: Stack, +env: Env, k: Knobs) -> Models(Wrap{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_widen(s: Stack, +env: Env, k: Knobs) -> Models(Widen{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_restore(s: Stack, +env: Env, k: Knobs) -> Models(Restore{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_abort(s: Stack, +t: W.Immediate, +env: Env, k: Knobs) -> Models(Abort{t},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_dead(s: Stack, +t: W.Immediate, +env: Env, k: Knobs) -> Models(Dead{t},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}

def models_shift64(s: Stack, +env: Env, k: Knobs) -> Models(Shift64{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Table{_,_,M.Last{},_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Table{_,_,M.Column{_,_,_,_},_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def shifts(b: Bool, +n: Nat, +i: Nat, +env: Env, +s: Stack) ->
  {flow(shifted(b,n,i,env,s)) ==
   W.push(Bool.pick(W.Slot,b,W.Scaled{i,Z.weight(n)},W.Unknown{}),locals(env),operands(s),state()) : W.Flow}:
  match b:
    case True{}: {==}
    case False{}: {==}

def models_shift32(s: Stack, +env: Env, k: Knobs) -> Models(Shift32{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{+n},Push{Low{+i},+s}} Knobs{_,_,_,_,_}: shifts(Nat.is_lt(n,32n),n,i,env,s)
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_times32(s: Stack, +env: Env, k: Knobs) -> Models(Times32{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_eq32(s: Stack, +env: Env, k: Knobs) -> Models(Compare{Eq32{}},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}

def models_ne32(s: Stack, +env: Env, k: Knobs) -> Models(Compare{Ne32{}},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}

def models_lts32(s: Stack, +env: Env, k: Knobs) -> Models(Compare{LtS32{}},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}

def models_gts32(s: Stack, +env: Env, k: Knobs) -> Models(Compare{GtS32{}},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}

def models_les32(s: Stack, +env: Env, k: Knobs) -> Models(Compare{LeS32{}},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}

def models_ges32(s: Stack, +env: Env, k: Knobs) -> Models(Compare{GeS32{}},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}

def models_lt32(s: Stack, +env: Env, k: Knobs) -> Models(Compare{Lt32{}},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}

def models_gt32(s: Stack, +env: Env, k: Knobs) -> Models(Compare{Gt32{}},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}

def models_le32(s: Stack, +env: Env, k: Knobs) -> Models(Compare{Le32{}},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}

def models_ge32(s: Stack, +env: Env, k: Knobs) -> Models(Compare{Ge32{}},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{True{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{False{}},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{True{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Bit{False{}},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Byte{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Word{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Big{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Long{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Place{_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Pointer{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Upper{},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Head{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Table{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Floor{_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Low{_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Scale{_,_},_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},Push{Cell{_,_,_,_,_},_}} Knobs{_,_,_,_,_}: {==}

def models_compare(o: Order, +s: Stack, +env: Env, +k: Knobs) -> Models(Compare{o},s,env,k):
  match o:
    case Eq32{}: models_eq32(s,env,k)
    case Ne32{}: models_ne32(s,env,k)
    case LtS32{}: models_lts32(s,env,k)
    case GtS32{}: models_gts32(s,env,k)
    case LeS32{}: models_les32(s,env,k)
    case GeS32{}: models_ges32(s,env,k)
    case Lt32{}: models_lt32(s,env,k)
    case Gt32{}: models_gt32(s,env,k)
    case Le32{}: models_le32(s,env,k)
    case Ge32{}: models_ge32(s,env,k)

def models_numbers(r: Relation, +a: Nat, +b: Nat, +s: Stack, +env: Env, k: Knobs) ->
  Models(Pair{r},Push{Long{b},Push{Long{a},s}},env,k):
  match r k:
    case Eq{} Knobs{_,_,_,_,_}: {==}
    case Ne{} Knobs{_,_,_,_,_}: {==}
    case LtS{} Knobs{_,_,_,_,_}: {==}
    case GtS{} Knobs{_,_,_,_,_}: {==}
    case LeS{} Knobs{_,_,_,_,_}: {==}
    case GeS{} Knobs{_,_,_,_,_}: {==}
    case Lt{} Knobs{_,_,_,_,_}: {==}
    case Le{} Knobs{_,_,_,_,_}: {==}
    case Ge{} Knobs{_,_,_,_,_}: {==}
    case And{} Knobs{_,_,_,_,_}: {==}
    case Or{} Knobs{_,_,_,_,_}: {==}
    case Xor{} Knobs{_,_,_,_,_}: {==}
    case Sub{} Knobs{_,_,_,_,_}: {==}

def models_pair(s: Stack, +r: Relation, +env: Env, +k: Knobs) -> Models(Pair{r},s,env,k):
  match s:
    case Empty{}: {==}
    case Push{Bit{_},_}: {==}
    case Push{Byte{_},_}: {==}
    case Push{Word{_},_}: {==}
    case Push{Big{_},_}: {==}
    case Push{Place{_,_,_},_}: {==}
    case Push{Pointer{},_}: {==}
    case Push{Upper{},_}: {==}
    case Push{Head{_,_,_,_,_},_}: {==}
    case Push{Table{_,_,_,_},_}: {==}
    case Push{Floor{_,_,_,_},_}: {==}
    case Push{Low{_},_}: {==}
    case Push{Scale{_,_},_}: {==}
    case Push{Cell{_,_,_,_,_},_}: {==}
    case Push{Long{_},Empty{}}: {==}
    case Push{Long{_},Push{Bit{_},_}}: {==}
    case Push{Long{_},Push{Byte{_},_}}: {==}
    case Push{Long{_},Push{Word{_},_}}: {==}
    case Push{Long{_},Push{Big{_},_}}: {==}
    case Push{Long{_},Push{Place{_,_,_},_}}: {==}
    case Push{Long{_},Push{Pointer{},_}}: {==}
    case Push{Long{_},Push{Upper{},_}}: {==}
    case Push{Long{_},Push{Head{_,_,_,_,_},_}}: {==}
    case Push{Long{_},Push{Table{_,_,_,_},_}}: {==}
    case Push{Long{_},Push{Floor{_,_,_,_},_}}: {==}
    case Push{Long{_},Push{Low{_},_}}: {==}
    case Push{Long{_},Push{Scale{_,_},_}}: {==}
    case Push{Long{_},Push{Cell{_,_,_,_,_},_}}: {==}
    case Push{Long{+b},Push{Long{+a},+s}}: models_numbers(r,a,b,s,env,k)

def models_got(+n: Nat, s: Stack, +env: Env, k: Knobs) ->
  {model(Get{n},s,env,k) == W.push(W.get(locals(env),n),locals(env),operands(s),state()) : W.Flow}:
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

def models_get(+n: Nat, +s: Stack, +env: Env, +k: Knobs) -> Models(Get{n},s,env,k):
  %Equal.sym(W.Flow,model(Get{n},s,env,k),W.push(W.get(locals(env),n),locals(env),operands(s),state()),models_got(n,s,env,k)) :
    {flow(pushed(look(env,n),env,s)) == _ : W.Flow}
  %Equal.sym(W.Slot,W.get(locals(env),n),slots(look(env,n)),looked(env,n)) :
    {flow(pushed(look(env,n),env,s)) == W.push(_,locals(env),operands(s),state()) : W.Flow}
  pushes(look(env,n),env,s)

def models_read(s: Stack, +env: Env, k: Knobs) -> Models(ReadSP{},s,env,k):
  match s k:
    case Empty{} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Bit{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Byte{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Word{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Big{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Long{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Place{_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Pointer{},_} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Upper{},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Head{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Table{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Floor{_,_,_,_},_} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Low{_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Empty{}} Knobs{_,_,_,_,_}: {==}
    case Push{Scale{_,_},Push{_,_}} Knobs{_,_,_,_,_}: {==}
    case Push{Cell{_,_,_,_,_},_} Knobs{_,_,_,_,_}: {==}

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
    case Wrap{}: models_wrap(s,env,k)
    case Widen{}: models_widen(s,env,k)
    case Shift64{}: models_shift64(s,env,k)
    case Shift32{}: models_shift32(s,env,k)
    case Times32{}: models_times32(s,env,k)
    case Compare{o}: models_compare(o,s,env,k)
    case Word32{}: models_word(s,env,k)
    case Tag{}: models_tag(s,env,k)
    case Restore{}: models_restore(s,env,k)
    case Abort{+t}: models_abort(s,t,env,k)
    case Dead{+t}: models_dead(s,t,env,k)

# Programs of these instructions. Resolve is the call that follows moved
# arrays, which returns its first argument at once if none has moved.
type Code is Data:
  End{}
  Do{op: Op, next: Code}
  Block{body: Code, next: Code}
  # Width is the number of locals that the model lists again before each
  # round. Bound is a local that has to be a plain i64 for its rule.
  Loop{width: Nat, bound: Maybe<&2,Nat>, body: Code, next: Code}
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
    case Loop{_,_,b,p}: W.Loop{code(b),code(p)}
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

# Turn runs the rounds of a loop that starts with an empty stack.
def run_by(~turn: @+n:Nat -> @+bound:Maybe<&2,Nat> -> @+b:Code -> @+env:Env -> @+k:Knobs -> Flow, p: Code, f: Flow, +k: Knobs) -> Flow:
  match p f:
    case End{} f: f
    case +p Fork{b,l,r}: Fork{b,run_by(~turn,p,l,k),run_by(~turn,p,r,k)}
    case _ Jump{d,env}: Jump{d,env}
    case _ Trap{}: Trap{}
    case p Other{f}: Other{go(code(p),f,k)}
    case Do{op,p} Run{env,s}: run_by(~turn,p,step(op,s,env,k),k)
    case Block{b,p} Run{env,s}: run_by(~turn,p,restore(leave(run_by(~turn,b,Run{env,Empty{}},k)),s),k)
    case Loop{+n,+bound,+b,p} Run{+env,Empty{}}: run_by(~turn,p,turn(n,bound,b,env,k),k)
    case If32{y,n,p} Run{+env,Push{Bit{b},+s}}: run_by(~turn,p,joined(Fork{b,run_by(~turn,y,Run{env,s},k),run_by(~turn,n,Run{env,s},k)},s),k)
    case If64{y,n,p} Run{+env,Push{Bit{b},+s}}: run_by(~turn,p,joined(Fork{b,run_by(~turn,y,Run{env,s},k),run_by(~turn,n,Run{env,s},k)},s),k)
    case IfElse{y,n,p} Run{+env,Push{Bit{b},s}}:
      run_by(~turn,p,restore(leave(Fork{b,run_by(~turn,y,Run{env,Empty{}},k),run_by(~turn,n,Run{env,Empty{}},k)}),s),k)
    case IfVoid{y,p} Run{+env,Push{Bit{b},s}}:
      run_by(~turn,p,restore(leave(Fork{b,run_by(~turn,y,Run{env,Empty{}},k),Run{env,Empty{}}}),s),k)
    case Call{_,+n,b,p} Run{+env,+s}: run_by(~turn,p,restore(resume(run_by(~turn,b,enter(n,s,Base{}),k),env),pending(n,s)),k)
    case Resolve{_,p} Run{env,Push{Bit{_},Push{Place{a,o,r},s}}}: run_by(~turn,p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},k)
    case Resolve{_,p} Run{env,Push{Byte{_},Push{Place{a,o,r},s}}}: run_by(~turn,p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},k)
    case Resolve{_,p} Run{env,Push{Big{_},Push{Place{a,o,r},s}}}: run_by(~turn,p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},k)
    case Resolve{_,p} Run{env,Push{Bit{_},Push{Head{h,b,st,cs,xs},s}}}: run_by(~turn,p,Fork{True{},Run{env,Push{Head{h,b,st,cs,xs},s}},Trap{}},k)
    case Resolve{_,p} Run{env,Push{Bit{_},Push{Cell{a,o,st,cs,ys},s}}}: run_by(~turn,p,Fork{True{},Run{env,Push{Cell{a,o,st,cs,ys},s}},Trap{}},k)
    case Resolve{_,p} Run{env,Push{Byte{_},Push{Head{h,b,st,cs,xs},s}}}: run_by(~turn,p,Fork{True{},Run{env,Push{Head{h,b,st,cs,xs},s}},Trap{}},k)
    case Resolve{_,p} Run{env,Push{Byte{_},Push{Cell{a,o,st,cs,ys},s}}}: run_by(~turn,p,Fork{True{},Run{env,Push{Cell{a,o,st,cs,ys},s}},Trap{}},k)
    case Resolve{_,p} Run{env,Push{Big{_},Push{Head{h,b,st,cs,xs},s}}}: run_by(~turn,p,Fork{True{},Run{env,Push{Head{h,b,st,cs,xs},s}},Trap{}},k)
    case Resolve{_,p} Run{env,Push{Big{_},Push{Cell{a,o,st,cs,ys},s}}}: run_by(~turn,p,Fork{True{},Run{env,Push{Cell{a,o,st,cs,ys},s}},Trap{}},k)
    case p Run{env,s}: Other{go(code(p),W.Run{locals(env),operands(s),state()},k)}

# Inside a round there is no loop that these programs describe.
def never(+n: Nat, +bound: Maybe<&2,Nat>, +b: Code, +env: Env, +k: Knobs) -> Flow:
  Other{handling(code(b),locals(env),k)}

def round_knobs(m: Nat) -> Knobs:
  Knobs{m,0n,0n,0n,True{}}

# The rounds after a run f of the body. As in the model, only so many
# may start.
def turns(fuel: Nat, f: Flow, +n: Nat, +b: Code, +m: Nat) -> Flow:
  match fuel f:
    case +fuel Fork{c,l,r}: Fork{c,turns(fuel,l,n,b,m),turns(fuel,r,n,b,m)}
    case 0n Jump{0n,_}: Trap{}
    case 1n+q Jump{0n,env}: turns(q,run_by(~never,b,Run{Again{n,env},Empty{}},round_knobs(m)),n,b,m)
    case _ Jump{1n+d,env}: Jump{d,env}
    case _ Run{env,s}: Run{env,s}
    case _ Trap{}: Trap{}
    case fuel Other{f}: Other{W.rounds(fuel,code(b),f,m)}

def counted(v: Maybe<&2,V>, +n: Nat, +b: Code, +env: Env, +m: Nat, +limit: Nat, +k: Knobs) -> Flow:
  match v:
    case Some{Long{_}}: turns(limit,Jump{0n,env},n,b,m)
    case _: Other{handling(code(b),locals(env),k)}

def starts(bound: Maybe<&2,Nat>, +n: Nat, +b: Code, +env: Env, +m: Nat, +limit: Nat, +k: Knobs) -> Flow:
  match bound:
    case None{}: turns(limit,Jump{0n,env},n,b,m)
    case Some{j}: counted(look(env,j),n,b,env,m,limit,k)

def looped(+n: Nat, +bound: Maybe<&2,Nat>, +b: Code, +env: Env, +k: Knobs) -> Flow:
  match k:
    case Knobs{+m,+limit,+inner,+budget,False{}}: starts(bound,n,b,env,m,limit,Knobs{m,limit,inner,budget,False{}})
    case Knobs{+m,+limit,+inner,+budget,True{}}: Other{handling(code(b),locals(env),Knobs{m,limit,inner,budget,True{}})}

def run(p: Code, f: Flow, +k: Knobs) -> Flow:
  run_by(~looped,p,f,k)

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
    case Push{Upper{},_}: {==}
    case Push{Head{_,_,_,_,_},_}: {==}
    case Push{Table{_,_,_,_},_}: {==}
    case Push{Floor{_,_,_,_},_}: {==}
    case Push{Low{_},_}: {==}
    case Push{Scale{_,_},_}: {==}
    case Push{Cell{_,_,_,_,_},_}: {==}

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

def shares_prefix(n: Nat, +ls: W.Locals) -> {W.shared(W.prefix(n,ls)) == W.shared(ls) : W.Locals}:
  match n:
    case 0n: {==}
    case 1n+ +j: shares_prefix(j,ls)

def shares(env: Env) -> {W.shared(locals(env)) == W.BaseLocals{} : W.Locals}:
  match env:
    case Base{}: {==}
    case Bind{_,_,prev}: shares(prev)
    case Again{+n,+prev}:
      Equal.trans(W.Locals,W.shared(W.prefix(n,locals(prev))),W.shared(locals(prev)),W.BaseLocals{},
        shares_prefix(n,locals(prev)),shares(prev))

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
    case 2n Push{Head{_,_,_,_,_},_}: {==}
    case 2n Push{Table{_,_,_,_},_}: {==}
    case 2n Push{Floor{_,_,_,_},_}: {==}
    case 2n Push{Low{_},_}: {==}
    case 2n Push{Scale{_,_},_}: {==}
    case 2n Push{Cell{_,_,_,_,_},_}: {==}
    case 2n Push{Long{_},Empty{}}: {==}
    case 2n Push{Long{_},Push{Bit{_},_}}: {==}
    case 2n Push{Long{_},Push{Byte{_},_}}: {==}
    case 2n Push{Long{_},Push{Word{_},_}}: {==}
    case 2n Push{Long{_},Push{Big{_},_}}: {==}
    case 2n Push{Long{_},Push{Long{_},_}}: {==}
    case 2n Push{Long{_},Push{Place{_,_,_},_}}: {==}
    case 2n Push{Long{_},Push{Pointer{},_}}: {==}
    case 2n Push{Long{_},Push{Upper{},_}}: {==}
    case 2n Push{Long{_},Push{Head{_,_,_,_,_},_}}: {==}
    case 2n Push{Long{_},Push{Table{_,_,_,_},_}}: {==}
    case 2n Push{Long{_},Push{Floor{_,_,_,_},_}}: {==}
    case 2n Push{Long{_},Push{Low{_},_}}: {==}
    case 2n Push{Long{_},Push{Scale{_,_},_}}: {==}
    case 2n Push{Long{_},Push{Cell{_,_,_,_,_},_}}: {==}
    case 2n Push{Upper{},Empty{}}: {==}
    case 2n Push{Upper{},Push{Bit{_},_}}: {==}
    case 2n Push{Upper{},Push{Byte{_},_}}: {==}
    case 2n Push{Upper{},Push{Word{_},_}}: {==}
    case 2n Push{Upper{},Push{Big{_},_}}: {==}
    case 2n Push{Upper{},Push{Long{_},_}}: {==}
    case 2n Push{Upper{},Push{Place{_,_,_},_}}: {==}
    case 2n Push{Upper{},Push{Pointer{},_}}: {==}
    case 2n Push{Upper{},Push{Upper{},_}}: {==}
    case 2n Push{Upper{},Push{Head{_,_,_,_,_},_}}: {==}
    case 2n Push{Upper{},Push{Table{_,_,_,_},_}}: {==}
    case 2n Push{Upper{},Push{Floor{_,_,_,_},_}}: {==}
    case 2n Push{Upper{},Push{Low{_},_}}: {==}
    case 2n Push{Upper{},Push{Scale{_,_},_}}: {==}
    case 2n Push{Upper{},Push{Cell{_,_,_,_,_},_}}: {==}

# One step of the model's control flow, for any body.
def goes_step(+i: W.Instr, +c: W.Code, +ls: W.Locals, +s: W.Stack, k: Knobs) ->
  {go(W.Step{i,c},W.Run{ls,s,state()},k) == go(c,advance(i,s,ls,k),k) : W.Flow}:
  match k:
    case Knobs{_,_,_,_,False{}}: {==}
    case Knobs{_,_,_,_,True{}}: {==}

def goes_end(f: W.Flow, k: Knobs) -> {go(W.End{},f,k) == f : W.Flow}:
  match f k:
    case W.Run{_,_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.Run{_,_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.Jump{_,_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.Jump{_,_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.Fork{_,_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.Fork{_,_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.Trap{} Knobs{_,_,_,_,False{}}: {==}
    case W.Trap{} Knobs{_,_,_,_,True{}}: {==}
    case W.Exited{_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.Exited{_,_} Knobs{_,_,_,_,True{}}: {==}

def goes_fork(c: W.Code, +b: Bool, +l: W.Flow, +r: W.Flow, k: Knobs) ->
  {go(c,W.Fork{b,l,r},k) == W.Fork{b,go(c,l,k),go(c,r,k)} : W.Flow}:
  match c k:
    case W.End{} +k:
      %Equal.sym(W.Flow,go(W.End{},l,k),l,goes_end(l,k)) : {go(W.End{},W.Fork{b,l,r},k) == W.Fork{b,_,go(W.End{},r,k)} : W.Flow}
      %Equal.sym(W.Flow,go(W.End{},r,k),r,goes_end(r,k)) : {go(W.End{},W.Fork{b,l,r},k) == W.Fork{b,l,_} : W.Flow}
      goes_end(W.Fork{b,l,r},k)
    case W.Step{_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.Block{_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.Loop{_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.If32{_,_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.If64{_,_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.IfVoid{_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.IfElse{_,_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.Call{_,_,_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.Step{_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.Block{_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.Loop{_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.If32{_,_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.If64{_,_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.IfVoid{_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.IfElse{_,_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.Call{_,_,_,_} Knobs{_,_,_,_,True{}}: {==}

def goes_jump(c: W.Code, +d: Nat, +ls: W.Locals, k: Knobs) -> {go(c,W.Jump{d,ls,state()},k) == W.Jump{d,ls,state()} : W.Flow}:
  match c k:
    case W.End{} Knobs{_,_,_,_,False{}}: {==}
    case W.Step{_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.Block{_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.Loop{_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.If32{_,_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.If64{_,_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.IfVoid{_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.IfElse{_,_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.Call{_,_,_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.End{} Knobs{_,_,_,_,True{}}: {==}
    case W.Step{_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.Block{_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.Loop{_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.If32{_,_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.If64{_,_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.IfVoid{_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.IfElse{_,_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.Call{_,_,_,_} Knobs{_,_,_,_,True{}}: {==}

def goes_trap(c: W.Code, k: Knobs) -> {go(c,W.Trap{},k) == W.Trap{} : W.Flow}:
  match c k:
    case W.End{} Knobs{_,_,_,_,False{}}: {==}
    case W.Step{_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.Block{_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.Loop{_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.If32{_,_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.If64{_,_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.IfVoid{_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.IfElse{_,_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.Call{_,_,_,_} Knobs{_,_,_,_,False{}}: {==}
    case W.End{} Knobs{_,_,_,_,True{}}: {==}
    case W.Step{_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.Block{_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.Loop{_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.If32{_,_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.If64{_,_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.IfVoid{_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.IfElse{_,_,_} Knobs{_,_,_,_,True{}}: {==}
    case W.Call{_,_,_,_} Knobs{_,_,_,_,True{}}: {==}

def goes_block(+b: W.Code, +c: W.Code, +ls: W.Locals, +s: W.Stack, k: Knobs) ->
  {go(W.Block{b,c},W.Run{ls,s,state()},k) == go(c,W.restore(s,W.leave(go(b,W.Run{ls,W.EmptyStack{},state()},k))),k) : W.Flow}:
  match k:
    case Knobs{_,_,_,_,False{}}: {==}
    case Knobs{_,_,_,_,True{}}: {==}

def goes_if32(+y: W.Code, +n: W.Code, +c: W.Code, +b: Bool, +ls: W.Locals, +s: W.Stack, k: Knobs) ->
  {go(W.If32{y,n,c},W.Run{ls,W.Push{W.Flag{b},s},state()},k) ==
   go(c,W.leave(W.Fork{b,go(y,W.Run{ls,s,state()},k),go(n,W.Run{ls,s,state()},k)}),k) : W.Flow}:
  match k:
    case Knobs{_,_,_,_,False{}}: {==}
    case Knobs{_,_,_,_,True{}}: {==}

def goes_if64(+y: W.Code, +n: W.Code, +c: W.Code, +b: Bool, +ls: W.Locals, +s: W.Stack, k: Knobs) ->
  {go(W.If64{y,n,c},W.Run{ls,W.Push{W.Flag{b},s},state()},k) ==
   go(c,W.leave(W.Fork{b,go(y,W.Run{ls,s,state()},k),go(n,W.Run{ls,s,state()},k)}),k) : W.Flow}:
  match k:
    case Knobs{_,_,_,_,False{}}: {==}
    case Knobs{_,_,_,_,True{}}: {==}

def goes_else(+y: W.Code, +n: W.Code, +c: W.Code, +b: Bool, +ls: W.Locals, +s: W.Stack, k: Knobs) ->
  {go(W.IfElse{y,n,c},W.Run{ls,W.Push{W.Flag{b},s},state()},k) ==
   go(c,W.restore(s,W.leave(W.Fork{b,go(y,W.Run{ls,W.EmptyStack{},state()},k),go(n,W.Run{ls,W.EmptyStack{},state()},k)})),k) : W.Flow}:
  match k:
    case Knobs{_,_,_,_,False{}}: {==}
    case Knobs{_,_,_,_,True{}}: {==}

def goes_if(+y: W.Code, +c: W.Code, +b: Bool, +ls: W.Locals, +s: W.Stack, k: Knobs) ->
  {go(W.IfVoid{y,c},W.Run{ls,W.Push{W.Flag{b},s},state()},k) ==
   go(c,W.restore(s,W.leave(W.Fork{b,go(y,W.Run{ls,W.EmptyStack{},state()},k),W.Run{ls,W.EmptyStack{},state()}})),k) : W.Flow}:
  match k:
    case Knobs{_,_,_,_,False{}}: {==}
    case Knobs{_,_,_,_,True{}}: {==}

# A call whose context is an ordinary one.
def goes_called(+n: Nat, +b: W.Code, +c: W.Code, +ls: W.Locals, +s: W.Stack, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat,
                +context: W.Invocation, +deep: Bool) -> W.Flow:
  called = engine(deep,b,W.call_entry(context,inner),m,W.call_limit(context,limit,inner),inner,W.unallocated(context,budget))
  engine(deep,c,W.restore(W.pending(n,s),W.return_to(context,called,ls)),m,limit,inner,budget)

def goes_call(+i: W.Immediate, +n: Nat, +b: W.Code, +c: W.Code, +env: Env, +s: Stack, k: Knobs) ->
  {go(W.Call{i,n,b,c},W.Run{locals(env),operands(s),state()},k) ==
   go(c,W.restore(W.pending(n,operands(s)),W.resume(go(b,W.enter(n,operands(s),W.BaseLocals{},state()),k),locals(env))),k) : W.Flow}:
  match k:
    case Knobs{+m,+limit,+inner,+budget,False{}}:
      %invokes(b,n,s,W.BaseLocals{}) :
        {goes_called(n,b,c,locals(env),operands(s),m,limit,inner,budget,W.invoke(b,n,operands(s),state(),W.shared(locals(env))),False{}) ==
         goes_called(n,b,c,locals(env),operands(s),m,limit,inner,budget,_,False{}) : W.Flow}
      %Equal.sym(W.Locals,W.shared(locals(env)),W.BaseLocals{},shares(env)) :
        {goes_called(n,b,c,locals(env),operands(s),m,limit,inner,budget,W.invoke(b,n,operands(s),state(),_),False{}) ==
         goes_called(n,b,c,locals(env),operands(s),m,limit,inner,budget,W.invoke(b,n,operands(s),state(),W.BaseLocals{}),False{}) : W.Flow}
      {==}
    case Knobs{+m,+limit,+inner,+budget,True{}}:
      %invokes(b,n,s,W.BaseLocals{}) :
        {goes_called(n,b,c,locals(env),operands(s),m,limit,inner,budget,W.invoke(b,n,operands(s),state(),W.shared(locals(env))),True{}) ==
         goes_called(n,b,c,locals(env),operands(s),m,limit,inner,budget,_,True{}) : W.Flow}
      %Equal.sym(W.Locals,W.shared(locals(env)),W.BaseLocals{},shares(env)) :
        {goes_called(n,b,c,locals(env),operands(s),m,limit,inner,budget,W.invoke(b,n,operands(s),state(),_),True{}) ==
         goes_called(n,b,c,locals(env),operands(s),m,limit,inner,budget,W.invoke(b,n,operands(s),state(),W.BaseLocals{}),True{}) : W.Flow}
      {==}

def goes_loop(+b: W.Code, +c: W.Code, +ls: W.Locals, k: Knobs) ->
  {go(W.Loop{b,c},W.Run{ls,W.EmptyStack{},state()},k) == go(c,handling(b,ls,k),k) : W.Flow}:
  match k:
    case Knobs{_,_,_,_,False{}}: {==}
    case Knobs{_,_,_,_,True{}}: {==}

# The call that looks for a moved array returns the pointer it was given.
# Its test of the empty list leaves a branch that is never taken.
def goes_kept_place(+i: W.Immediate, +c: W.Code, +env: Env, n: Size, +a: Nat, +o: Nat, +r: M.Record, s: Stack, k: Knobs) ->
  {go(W.Call{i,2n,R.resolver(),c},W.Run{locals(env),operands(Push{sized(n),Push{Place{a,o,r},s}}),state()},k) ==
   go(c,W.Fork{True{},W.Run{locals(env),operands(Push{Place{a,o,r},s}),state()},W.Trap{}},k) : W.Flow}:
  match n s k:
    case Tiny{_} Empty{} Knobs{_,_,_,_,False{}}: {==}
    case Tiny{_} Push{_,_} Knobs{_,_,_,_,False{}}: {==}
    case Less{_} Empty{} Knobs{_,_,_,_,False{}}: {==}
    case Less{_} Push{_,_} Knobs{_,_,_,_,False{}}: {==}
    case More{_} Empty{} Knobs{_,_,_,_,False{}}: {==}
    case More{_} Push{_,_} Knobs{_,_,_,_,False{}}: {==}
    case Tiny{_} Empty{} Knobs{_,_,_,_,True{}}: {==}
    case Tiny{_} Push{_,_} Knobs{_,_,_,_,True{}}: {==}
    case Less{_} Empty{} Knobs{_,_,_,_,True{}}: {==}
    case Less{_} Push{_,_} Knobs{_,_,_,_,True{}}: {==}
    case More{_} Empty{} Knobs{_,_,_,_,True{}}: {==}
    case More{_} Push{_,_} Knobs{_,_,_,_,True{}}: {==}

def goes_kept_head(+i: W.Immediate, +c: W.Code, +env: Env, n: Size, +h: Nat, +b: Nat, +st: Nat, +cs: M.Columns, +xs: List<&2,List<&2,Nat>>, s: Stack, k: Knobs) ->
  {go(W.Call{i,2n,R.resolver(),c},W.Run{locals(env),operands(Push{sized(n),Push{Head{h,b,st,cs,xs},s}}),state()},k) ==
   go(c,W.Fork{True{},W.Run{locals(env),operands(Push{Head{h,b,st,cs,xs},s}),state()},W.Trap{}},k) : W.Flow}:
  match n s k:
    case Tiny{_} Empty{} Knobs{_,_,_,_,False{}}: {==}
    case Tiny{_} Push{_,_} Knobs{_,_,_,_,False{}}: {==}
    case Less{_} Empty{} Knobs{_,_,_,_,False{}}: {==}
    case Less{_} Push{_,_} Knobs{_,_,_,_,False{}}: {==}
    case More{_} Empty{} Knobs{_,_,_,_,False{}}: {==}
    case More{_} Push{_,_} Knobs{_,_,_,_,False{}}: {==}
    case Tiny{_} Empty{} Knobs{_,_,_,_,True{}}: {==}
    case Tiny{_} Push{_,_} Knobs{_,_,_,_,True{}}: {==}
    case Less{_} Empty{} Knobs{_,_,_,_,True{}}: {==}
    case Less{_} Push{_,_} Knobs{_,_,_,_,True{}}: {==}
    case More{_} Empty{} Knobs{_,_,_,_,True{}}: {==}
    case More{_} Push{_,_} Knobs{_,_,_,_,True{}}: {==}

def goes_kept_cell(+i: W.Immediate, +c: W.Code, +env: Env, n: Size, +a: Nat, +o: Nat, +st: Nat, +cs: M.Columns, +ys: List<&2,Nat>, s: Stack, k: Knobs) ->
  {go(W.Call{i,2n,R.resolver(),c},W.Run{locals(env),operands(Push{sized(n),Push{Cell{a,o,st,cs,ys},s}}),state()},k) ==
   go(c,W.Fork{True{},W.Run{locals(env),operands(Push{Cell{a,o,st,cs,ys},s}),state()},W.Trap{}},k) : W.Flow}:
  match n s k:
    case Tiny{_} Empty{} Knobs{_,_,_,_,False{}}: {==}
    case Tiny{_} Push{_,_} Knobs{_,_,_,_,False{}}: {==}
    case Less{_} Empty{} Knobs{_,_,_,_,False{}}: {==}
    case Less{_} Push{_,_} Knobs{_,_,_,_,False{}}: {==}
    case More{_} Empty{} Knobs{_,_,_,_,False{}}: {==}
    case More{_} Push{_,_} Knobs{_,_,_,_,False{}}: {==}
    case Tiny{_} Empty{} Knobs{_,_,_,_,True{}}: {==}
    case Tiny{_} Push{_,_} Knobs{_,_,_,_,True{}}: {==}
    case Less{_} Empty{} Knobs{_,_,_,_,True{}}: {==}
    case Less{_} Push{_,_} Knobs{_,_,_,_,True{}}: {==}
    case More{_} Empty{} Knobs{_,_,_,_,True{}}: {==}
    case More{_} Push{_,_} Knobs{_,_,_,_,True{}}: {==}



# What a loop's body does at the start of a round and in the model's
# choice of a rule, for all locals. The kernel computes both for the body
# of a receipt.
def Shaped(+b: W.Code, +n: Nat, bound: Maybe<&2,Nat>) -> Data:
  match bound:
    case None{}:
      +Sigma<{(ls => W.resume_locals(b,ls)) == (ls => W.prefix(n,ls)) : @+ls:W.Locals -> W.Locals}, _ =>
        {(ls => first => m => limit => W.bounded(b,ls,state(),first,m,limit)) ==
         (ls => first => m => limit => W.rounds(limit,b,W.Jump{0n,ls,state()},m)) :
         @+ls:W.Locals -> @+first:W.Flow -> @+m:Nat -> @+limit:Nat -> W.Flow}>
    case Some{+j}:
      +Sigma<{(ls => W.resume_locals(b,ls)) == (ls => W.prefix(n,ls)) : @+ls:W.Locals -> W.Locals}, _ =>
        {(ls => first => m => limit => W.bounded(b,ls,state(),first,m,limit)) ==
         (ls => first => m => limit => W.signed_rounds(W.get(ls,j),b,ls,state(),first,m,limit)) :
         @+ls:W.Locals -> @+first:W.Flow -> @+m:Nat -> @+limit:Nat -> W.Flow}>

def Loops(p: Code) -> Data:
  match p:
    case End{}: Unit
    case Do{_,p}: Loops(p)
    case Block{b,p}: +Sigma<Loops(b), _ => Loops(p)>
    case Loop{+n,+bound,+b,p}: +Sigma<Shaped(code(b),n,bound), _ => +Sigma<Loops(b), _ => Loops(p)>>
    case If32{y,n,p}: +Sigma<Loops(y), _ => +Sigma<Loops(n), _ => Loops(p)>>
    case If64{y,n,p}: +Sigma<Loops(y), _ => +Sigma<Loops(n), _ => Loops(p)>>
    case IfElse{y,n,p}: +Sigma<Loops(y), _ => +Sigma<Loops(n), _ => Loops(p)>>
    case IfVoid{y,p}: +Sigma<Loops(y), _ => Loops(p)>
    case Call{_,_,b,p}: +Sigma<Loops(b), _ => Loops(p)>
    case Resolve{_,p}: Loops(p)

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
def onward(~turn: @+n:Nat -> @+bound:Maybe<&2,Nat> -> @+b:Code -> @+env:Env -> @+k:Knobs -> Flow,
           +p: Code, +f: Flow, +x: W.Flow, +whole: W.Flow, +k: Knobs, rest: {flow(run_by(~turn,p,f,k)) == go(code(p),flow(f),k) : W.Flow},
           same: {flow(f) == x : W.Flow}, first: {whole == go(code(p),x,k) : W.Flow}) -> {flow(run_by(~turn,p,f,k)) == whole : W.Flow}:
  %Equal.sym(W.Flow,whole,go(code(p),x,k),first) : {flow(run_by(~turn,p,f,k)) == _ : W.Flow}
  %same : {flow(run_by(~turn,p,f,k)) == go(code(p),_,k) : W.Flow}
  rest

def entered(~turn: @+n:Nat -> @+bound:Maybe<&2,Nat> -> @+b:Code -> @+env:Env -> @+k:Knobs -> Flow,
            +b: Code, +n: Nat, +s: Stack, +k: Knobs, same: {flow(run_by(~turn,b,enter(n,s,Base{}),k)) == go(code(b),flow(enter(n,s,Base{})),k) : W.Flow}) ->
  {flow(run_by(~turn,b,enter(n,s,Base{}),k)) == go(code(b),W.enter(n,operands(s),W.BaseLocals{},state()),k) : W.Flow}:
  %enters(n,s,Base{}) : {flow(run_by(~turn,b,enter(n,s,Base{}),k)) == go(code(b),_,k) : W.Flow}
  same

def follows_by(~turn: @+n:Nat -> @+bound:Maybe<&2,Nat> -> @+b:Code -> @+env:Env -> @+k:Knobs -> Flow,
    ~ok: @+n:Nat -> @+bound:Maybe<&2,Nat> -> @+b:Code -> @+env:Env -> @+k:Knobs -> @+shaped:Shaped(code(b),n,bound) -> @+deep:Loops(b) ->
        {flow(turn(n,bound,b,env,k)) == handling(code(b),locals(env),k) : W.Flow}, p: Code, f: Flow, +k: Knobs, +shaped: Loops(p)) ->
  {flow(run_by(~turn,p,f,k)) == go(code(p),flow(f),k) : W.Flow}:
  match p f:
    case End{} Run{+env,+s}: Equal.sym(W.Flow,go(W.End{},flow(Run{env,s}),k),flow(Run{env,s}),goes_end(flow(Run{env,s}),k))
    case End{} Jump{+d,+env}: Equal.sym(W.Flow,go(W.End{},flow(Jump{d,env}),k),flow(Jump{d,env}),goes_end(flow(Jump{d,env}),k))
    case End{} Fork{+q,+l,+r}: Equal.sym(W.Flow,go(W.End{},flow(Fork{q,l,r}),k),flow(Fork{q,l,r}),goes_end(flow(Fork{q,l,r}),k))
    case End{} Trap{}: Equal.sym(W.Flow,go(W.End{},flow(Trap{}),k),flow(Trap{}),goes_end(flow(Trap{}),k))
    case End{} Other{+f}: Equal.sym(W.Flow,go(W.End{},flow(Other{f}),k),flow(Other{f}),goes_end(flow(Other{f}),k))
    case Do{+op,+p} Run{+env,+s}:
      +in_p : Loops(p) = shaped
      onward(~turn,p,step(op,s,env,k),
        model(op,s,env,k),
        go(code(Do{op,p}),W.Run{locals(env),operands(s),state()},k),k,follows_by(~turn,~ok,p,step(op,s,env,k),k,in_p),
        models(op,s,env,k),
        goes_step(instruction(op),code(p),locals(env),operands(s),k))
    case Block{+b,+p} Run{+env,+s}:
      (+in_b,+in_p) = shaped
      onward(~turn,p,restore(leave(run_by(~turn,b,Run{env,Empty{}},k)),s),
        W.restore(operands(s),W.leave(go(code(b),W.Run{locals(env),W.EmptyStack{},state()},k))),
        go(code(Block{b,p}),W.Run{locals(env),operands(s),state()},k),k,follows_by(~turn,~ok,p,restore(leave(run_by(~turn,b,Run{env,Empty{}},k)),s),k,in_p),
        within(s,run_by(~turn,b,Run{env,Empty{}},k),go(code(b),W.Run{locals(env),W.EmptyStack{},state()},k),follows_by(~turn,~ok,b,Run{env,Empty{}},k,in_b)),
        goes_block(code(b),code(p),locals(env),operands(s),k))
    case If32{+y,+n,+p} Run{+env,Push{Bit{+q},+s}}:
      (+in_y,+more) = shaped
      (+in_n,+in_p) = more
      onward(~turn,p,joined(Fork{q,run_by(~turn,y,Run{env,s},k),run_by(~turn,n,Run{env,s},k)},s),
        W.leave(W.Fork{q,go(code(y),W.Run{locals(env),operands(s),state()},k),go(code(n),W.Run{locals(env),operands(s),state()},k)}),
        go(code(If32{y,n,p}),W.Run{locals(env),operands(Push{Bit{q},s}),state()},k),k,follows_by(~turn,~ok,p,joined(Fork{q,run_by(~turn,y,Run{env,s},k),run_by(~turn,n,Run{env,s},k)},s),k,in_p),
        beside(s,Fork{q,run_by(~turn,y,Run{env,s},k),run_by(~turn,n,Run{env,s},k)},W.Fork{q,go(code(y),W.Run{locals(env),operands(s),state()},k),go(code(n),W.Run{locals(env),operands(s),state()},k)},forked(q,flow(run_by(~turn,y,Run{env,s},k)),flow(run_by(~turn,n,Run{env,s},k)),go(code(y),W.Run{locals(env),operands(s),state()},k),go(code(n),W.Run{locals(env),operands(s),state()},k),follows_by(~turn,~ok,y,Run{env,s},k,in_y),follows_by(~turn,~ok,n,Run{env,s},k,in_n))),
        goes_if32(code(y),code(n),code(p),q,locals(env),operands(s),k))
    case If32{+y,+n,+p} Run{_,Empty{}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Byte{_},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Word{_},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Big{_},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Long{_},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Place{_,_,_},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Pointer{},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Upper{},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Head{_,_,_,_,_},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Table{_,_,_,_},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Floor{_,_,_,_},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Low{_},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Scale{_,_},_}}: {==}
    case If32{+y,+n,+p} Run{_,Push{Cell{_,_,_,_,_},_}}: {==}
    case If64{+y,+n,+p} Run{+env,Push{Bit{+q},+s}}:
      (+in_y,+more) = shaped
      (+in_n,+in_p) = more
      onward(~turn,p,joined(Fork{q,run_by(~turn,y,Run{env,s},k),run_by(~turn,n,Run{env,s},k)},s),
        W.leave(W.Fork{q,go(code(y),W.Run{locals(env),operands(s),state()},k),go(code(n),W.Run{locals(env),operands(s),state()},k)}),
        go(code(If64{y,n,p}),W.Run{locals(env),operands(Push{Bit{q},s}),state()},k),k,follows_by(~turn,~ok,p,joined(Fork{q,run_by(~turn,y,Run{env,s},k),run_by(~turn,n,Run{env,s},k)},s),k,in_p),
        beside(s,Fork{q,run_by(~turn,y,Run{env,s},k),run_by(~turn,n,Run{env,s},k)},W.Fork{q,go(code(y),W.Run{locals(env),operands(s),state()},k),go(code(n),W.Run{locals(env),operands(s),state()},k)},forked(q,flow(run_by(~turn,y,Run{env,s},k)),flow(run_by(~turn,n,Run{env,s},k)),go(code(y),W.Run{locals(env),operands(s),state()},k),go(code(n),W.Run{locals(env),operands(s),state()},k),follows_by(~turn,~ok,y,Run{env,s},k,in_y),follows_by(~turn,~ok,n,Run{env,s},k,in_n))),
        goes_if64(code(y),code(n),code(p),q,locals(env),operands(s),k))
    case If64{+y,+n,+p} Run{_,Empty{}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Byte{_},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Word{_},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Big{_},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Long{_},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Place{_,_,_},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Pointer{},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Upper{},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Head{_,_,_,_,_},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Table{_,_,_,_},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Floor{_,_,_,_},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Low{_},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Scale{_,_},_}}: {==}
    case If64{+y,+n,+p} Run{_,Push{Cell{_,_,_,_,_},_}}: {==}
    case IfElse{+y,+n,+p} Run{+env,Push{Bit{+q},+s}}:
      (+in_y,+more) = shaped
      (+in_n,+in_p) = more
      onward(~turn,p,restore(leave(Fork{q,run_by(~turn,y,Run{env,Empty{}},k),run_by(~turn,n,Run{env,Empty{}},k)}),s),
        W.restore(operands(s),W.leave(W.Fork{q,go(code(y),W.Run{locals(env),W.EmptyStack{},state()},k),go(code(n),W.Run{locals(env),W.EmptyStack{},state()},k)})),
        go(code(IfElse{y,n,p}),W.Run{locals(env),operands(Push{Bit{q},s}),state()},k),k,follows_by(~turn,~ok,p,restore(leave(Fork{q,run_by(~turn,y,Run{env,Empty{}},k),run_by(~turn,n,Run{env,Empty{}},k)}),s),k,in_p),
        within(s,Fork{q,run_by(~turn,y,Run{env,Empty{}},k),run_by(~turn,n,Run{env,Empty{}},k)},W.Fork{q,go(code(y),W.Run{locals(env),W.EmptyStack{},state()},k),go(code(n),W.Run{locals(env),W.EmptyStack{},state()},k)},forked(q,flow(run_by(~turn,y,Run{env,Empty{}},k)),flow(run_by(~turn,n,Run{env,Empty{}},k)),go(code(y),W.Run{locals(env),W.EmptyStack{},state()},k),go(code(n),W.Run{locals(env),W.EmptyStack{},state()},k),follows_by(~turn,~ok,y,Run{env,Empty{}},k,in_y),follows_by(~turn,~ok,n,Run{env,Empty{}},k,in_n))),
        goes_else(code(y),code(n),code(p),q,locals(env),operands(s),k))
    case IfElse{+y,+n,+p} Run{_,Empty{}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Byte{_},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Word{_},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Big{_},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Long{_},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Place{_,_,_},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Pointer{},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Upper{},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Head{_,_,_,_,_},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Table{_,_,_,_},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Floor{_,_,_,_},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Low{_},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Scale{_,_},_}}: {==}
    case IfElse{+y,+n,+p} Run{_,Push{Cell{_,_,_,_,_},_}}: {==}
    case IfVoid{+y,+p} Run{+env,Push{Bit{+q},+s}}:
      (+in_y,+in_p) = shaped
      onward(~turn,p,restore(leave(Fork{q,run_by(~turn,y,Run{env,Empty{}},k),Run{env,Empty{}}}),s),
        W.restore(operands(s),W.leave(W.Fork{q,go(code(y),W.Run{locals(env),W.EmptyStack{},state()},k),W.Run{locals(env),W.EmptyStack{},state()}})),
        go(code(IfVoid{y,p}),W.Run{locals(env),operands(Push{Bit{q},s}),state()},k),k,follows_by(~turn,~ok,p,restore(leave(Fork{q,run_by(~turn,y,Run{env,Empty{}},k),Run{env,Empty{}}}),s),k,in_p),
        within(s,Fork{q,run_by(~turn,y,Run{env,Empty{}},k),Run{env,Empty{}}},W.Fork{q,go(code(y),W.Run{locals(env),W.EmptyStack{},state()},k),W.Run{locals(env),W.EmptyStack{},state()}},forked(q,flow(run_by(~turn,y,Run{env,Empty{}},k)),W.Run{locals(env),W.EmptyStack{},state()},go(code(y),W.Run{locals(env),W.EmptyStack{},state()},k),W.Run{locals(env),W.EmptyStack{},state()},follows_by(~turn,~ok,y,Run{env,Empty{}},k,in_y),{==})),
        goes_if(code(y),code(p),q,locals(env),operands(s),k))
    case IfVoid{+y,+p} Run{_,Empty{}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Byte{_},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Word{_},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Big{_},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Long{_},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Place{_,_,_},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Pointer{},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Upper{},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Head{_,_,_,_,_},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Table{_,_,_,_},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Floor{_,_,_,_},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Low{_},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Scale{_,_},_}}: {==}
    case IfVoid{+y,+p} Run{_,Push{Cell{_,_,_,_,_},_}}: {==}
    case Call{+i,+n,+b,+p} Run{+env,+s}:
      (+in_b,+in_p) = shaped
      onward(~turn,p,restore(resume(run_by(~turn,b,enter(n,s,Base{}),k),env),pending(n,s)),
        W.restore(W.pending(n,operands(s)),W.resume(go(code(b),W.enter(n,operands(s),W.BaseLocals{},state()),k),locals(env))),
        go(code(Call{i,n,b,p}),W.Run{locals(env),operands(s),state()},k),k,follows_by(~turn,~ok,p,restore(resume(run_by(~turn,b,enter(n,s,Base{}),k),env),pending(n,s)),k,in_p),
        called(n,env,s,run_by(~turn,b,enter(n,s,Base{}),k),go(code(b),W.enter(n,operands(s),W.BaseLocals{},state()),k),entered(~turn,b,n,s,k,follows_by(~turn,~ok,b,enter(n,s,Base{}),k,in_b))),
        goes_call(i,n,code(b),code(p),env,s,k))
    case Resolve{+i,+p} Run{+env,Push{Bit{+q},Push{Place{+a,+o,+r},+s}}}:
      +in_p : Loops(p) = shaped
      onward(~turn,p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},
        flow(Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}}),
        go(code(Resolve{i,p}),W.Run{locals(env),operands(Push{Bit{q},Push{Place{a,o,r},s}}),state()},k),k,follows_by(~turn,~ok,p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},k,in_p),
        {==},
        goes_kept_place(i,code(p),env,Tiny{q},a,o,r,s,k))
    case Resolve{+i,+p} Run{+env,Push{Bit{+q},Push{Head{+h,+b,+st,+cs,+xs},+s}}}:
      +in_p : Loops(p) = shaped
      onward(~turn,p,Fork{True{},Run{env,Push{Head{h,b,st,cs,xs},s}},Trap{}},
        flow(Fork{True{},Run{env,Push{Head{h,b,st,cs,xs},s}},Trap{}}),
        go(code(Resolve{i,p}),W.Run{locals(env),operands(Push{Bit{q},Push{Head{h,b,st,cs,xs},s}}),state()},k),k,follows_by(~turn,~ok,p,Fork{True{},Run{env,Push{Head{h,b,st,cs,xs},s}},Trap{}},k,in_p),
        {==},
        goes_kept_head(i,code(p),env,Tiny{q},h,b,st,cs,xs,s,k))
    case Resolve{+i,+p} Run{+env,Push{Bit{+q},Push{Cell{+a,+o,+st,+cs,+ys},+s}}}:
      +in_p : Loops(p) = shaped
      onward(~turn,p,Fork{True{},Run{env,Push{Cell{a,o,st,cs,ys},s}},Trap{}},
        flow(Fork{True{},Run{env,Push{Cell{a,o,st,cs,ys},s}},Trap{}}),
        go(code(Resolve{i,p}),W.Run{locals(env),operands(Push{Bit{q},Push{Cell{a,o,st,cs,ys},s}}),state()},k),k,follows_by(~turn,~ok,p,Fork{True{},Run{env,Push{Cell{a,o,st,cs,ys},s}},Trap{}},k,in_p),
        {==},
        goes_kept_cell(i,code(p),env,Tiny{q},a,o,st,cs,ys,s,k))
    case Resolve{+i,+p} Run{_,Push{Bit{_},Empty{}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Bit{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Byte{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Word{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Big{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Long{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Pointer{},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Upper{},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Table{_,_,_,_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Floor{_,_,_,_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Low{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Scale{_,_},_}}}: {==}
    case Resolve{+i,+p} Run{+env,Push{Byte{+q},Push{Place{+a,+o,+r},+s}}}:
      +in_p : Loops(p) = shaped
      onward(~turn,p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},
        flow(Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}}),
        go(code(Resolve{i,p}),W.Run{locals(env),operands(Push{Byte{q},Push{Place{a,o,r},s}}),state()},k),k,follows_by(~turn,~ok,p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},k,in_p),
        {==},
        goes_kept_place(i,code(p),env,Less{q},a,o,r,s,k))
    case Resolve{+i,+p} Run{+env,Push{Byte{+q},Push{Head{+h,+b,+st,+cs,+xs},+s}}}:
      +in_p : Loops(p) = shaped
      onward(~turn,p,Fork{True{},Run{env,Push{Head{h,b,st,cs,xs},s}},Trap{}},
        flow(Fork{True{},Run{env,Push{Head{h,b,st,cs,xs},s}},Trap{}}),
        go(code(Resolve{i,p}),W.Run{locals(env),operands(Push{Byte{q},Push{Head{h,b,st,cs,xs},s}}),state()},k),k,follows_by(~turn,~ok,p,Fork{True{},Run{env,Push{Head{h,b,st,cs,xs},s}},Trap{}},k,in_p),
        {==},
        goes_kept_head(i,code(p),env,Less{q},h,b,st,cs,xs,s,k))
    case Resolve{+i,+p} Run{+env,Push{Byte{+q},Push{Cell{+a,+o,+st,+cs,+ys},+s}}}:
      +in_p : Loops(p) = shaped
      onward(~turn,p,Fork{True{},Run{env,Push{Cell{a,o,st,cs,ys},s}},Trap{}},
        flow(Fork{True{},Run{env,Push{Cell{a,o,st,cs,ys},s}},Trap{}}),
        go(code(Resolve{i,p}),W.Run{locals(env),operands(Push{Byte{q},Push{Cell{a,o,st,cs,ys},s}}),state()},k),k,follows_by(~turn,~ok,p,Fork{True{},Run{env,Push{Cell{a,o,st,cs,ys},s}},Trap{}},k,in_p),
        {==},
        goes_kept_cell(i,code(p),env,Less{q},a,o,st,cs,ys,s,k))
    case Resolve{+i,+p} Run{_,Push{Byte{_},Empty{}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Bit{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Byte{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Word{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Big{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Long{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Pointer{},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Upper{},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Table{_,_,_,_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Floor{_,_,_,_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Low{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Scale{_,_},_}}}: {==}
    case Resolve{+i,+p} Run{+env,Push{Big{+q},Push{Place{+a,+o,+r},+s}}}:
      +in_p : Loops(p) = shaped
      onward(~turn,p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},
        flow(Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}}),
        go(code(Resolve{i,p}),W.Run{locals(env),operands(Push{Big{q},Push{Place{a,o,r},s}}),state()},k),k,follows_by(~turn,~ok,p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},k,in_p),
        {==},
        goes_kept_place(i,code(p),env,More{q},a,o,r,s,k))
    case Resolve{+i,+p} Run{+env,Push{Big{+q},Push{Head{+h,+b,+st,+cs,+xs},+s}}}:
      +in_p : Loops(p) = shaped
      onward(~turn,p,Fork{True{},Run{env,Push{Head{h,b,st,cs,xs},s}},Trap{}},
        flow(Fork{True{},Run{env,Push{Head{h,b,st,cs,xs},s}},Trap{}}),
        go(code(Resolve{i,p}),W.Run{locals(env),operands(Push{Big{q},Push{Head{h,b,st,cs,xs},s}}),state()},k),k,follows_by(~turn,~ok,p,Fork{True{},Run{env,Push{Head{h,b,st,cs,xs},s}},Trap{}},k,in_p),
        {==},
        goes_kept_head(i,code(p),env,More{q},h,b,st,cs,xs,s,k))
    case Resolve{+i,+p} Run{+env,Push{Big{+q},Push{Cell{+a,+o,+st,+cs,+ys},+s}}}:
      +in_p : Loops(p) = shaped
      onward(~turn,p,Fork{True{},Run{env,Push{Cell{a,o,st,cs,ys},s}},Trap{}},
        flow(Fork{True{},Run{env,Push{Cell{a,o,st,cs,ys},s}},Trap{}}),
        go(code(Resolve{i,p}),W.Run{locals(env),operands(Push{Big{q},Push{Cell{a,o,st,cs,ys},s}}),state()},k),k,follows_by(~turn,~ok,p,Fork{True{},Run{env,Push{Cell{a,o,st,cs,ys},s}},Trap{}},k,in_p),
        {==},
        goes_kept_cell(i,code(p),env,More{q},a,o,st,cs,ys,s,k))
    case Resolve{+i,+p} Run{_,Push{Big{_},Empty{}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Bit{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Byte{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Word{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Big{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Long{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Pointer{},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Upper{},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Table{_,_,_,_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Floor{_,_,_,_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Low{_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Scale{_,_},_}}}: {==}
    case Resolve{+i,+p} Run{_,Empty{}}: {==}
    case Resolve{+i,+p} Run{_,Push{Word{_},_}}: {==}
    case Resolve{+i,+p} Run{_,Push{Long{_},_}}: {==}
    case Resolve{+i,+p} Run{_,Push{Place{_,_,_},_}}: {==}
    case Resolve{+i,+p} Run{_,Push{Pointer{},_}}: {==}
    case Resolve{+i,+p} Run{_,Push{Upper{},_}}: {==}
    case Resolve{+i,+p} Run{_,Push{Head{_,_,_,_,_},_}}: {==}
    case Resolve{+i,+p} Run{_,Push{Table{_,_,_,_},_}}: {==}
    case Resolve{+i,+p} Run{_,Push{Floor{_,_,_,_},_}}: {==}
    case Resolve{+i,+p} Run{_,Push{Low{_},_}}: {==}
    case Resolve{+i,+p} Run{_,Push{Scale{_,_},_}}: {==}
    case Resolve{+i,+p} Run{_,Push{Cell{_,_,_,_,_},_}}: {==}
    case Loop{+n,+bound,+b,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run_by(~turn,Loop{n,bound,b,p},l,k)),flow(run_by(~turn,Loop{n,bound,b,p},r,k))},
        W.Fork{q,go(code(Loop{n,bound,b,p}),flow(l),k),go(code(Loop{n,bound,b,p}),flow(r),k)},go(code(Loop{n,bound,b,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run_by(~turn,Loop{n,bound,b,p},l,k)),flow(run_by(~turn,Loop{n,bound,b,p},r,k)),go(code(Loop{n,bound,b,p}),flow(l),k),go(code(Loop{n,bound,b,p}),flow(r),k),
          follows_by(~turn,~ok,Loop{n,bound,b,p},l,k,shaped),follows_by(~turn,~ok,Loop{n,bound,b,p},r,k,shaped)),
        Equal.sym(W.Flow,go(code(Loop{n,bound,b,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(Loop{n,bound,b,p}),flow(l),k),go(code(Loop{n,bound,b,p}),flow(r),k)},
          goes_fork(code(Loop{n,bound,b,p}),q,flow(l),flow(r),k)))
    case Loop{+n,+bound,+b,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(Loop{n,bound,b,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(Loop{n,bound,b,p}),d,locals(env),k))
    case Loop{+n,+bound,+b,+p} Trap{}: Equal.sym(W.Flow,go(code(Loop{n,bound,b,p}),W.Trap{},k),W.Trap{},goes_trap(code(Loop{n,bound,b,p}),k))
    case Loop{+n,+bound,+b,+p} Other{_}: {==}
    case Do{+op,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run_by(~turn,Do{op,p},l,k)),flow(run_by(~turn,Do{op,p},r,k))},
        W.Fork{q,go(code(Do{op,p}),flow(l),k),go(code(Do{op,p}),flow(r),k)},go(code(Do{op,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run_by(~turn,Do{op,p},l,k)),flow(run_by(~turn,Do{op,p},r,k)),go(code(Do{op,p}),flow(l),k),go(code(Do{op,p}),flow(r),k),
          follows_by(~turn,~ok,Do{op,p},l,k,shaped),follows_by(~turn,~ok,Do{op,p},r,k,shaped)),
        Equal.sym(W.Flow,go(code(Do{op,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(Do{op,p}),flow(l),k),go(code(Do{op,p}),flow(r),k)},
          goes_fork(code(Do{op,p}),q,flow(l),flow(r),k)))
    case Do{+op,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(Do{op,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(Do{op,p}),d,locals(env),k))
    case Do{+op,+p} Trap{}: Equal.sym(W.Flow,go(code(Do{op,p}),W.Trap{},k),W.Trap{},goes_trap(code(Do{op,p}),k))
    case Do{+op,+p} Other{_}: {==}
    case Block{+b,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run_by(~turn,Block{b,p},l,k)),flow(run_by(~turn,Block{b,p},r,k))},
        W.Fork{q,go(code(Block{b,p}),flow(l),k),go(code(Block{b,p}),flow(r),k)},go(code(Block{b,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run_by(~turn,Block{b,p},l,k)),flow(run_by(~turn,Block{b,p},r,k)),go(code(Block{b,p}),flow(l),k),go(code(Block{b,p}),flow(r),k),
          follows_by(~turn,~ok,Block{b,p},l,k,shaped),follows_by(~turn,~ok,Block{b,p},r,k,shaped)),
        Equal.sym(W.Flow,go(code(Block{b,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(Block{b,p}),flow(l),k),go(code(Block{b,p}),flow(r),k)},
          goes_fork(code(Block{b,p}),q,flow(l),flow(r),k)))
    case Block{+b,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(Block{b,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(Block{b,p}),d,locals(env),k))
    case Block{+b,+p} Trap{}: Equal.sym(W.Flow,go(code(Block{b,p}),W.Trap{},k),W.Trap{},goes_trap(code(Block{b,p}),k))
    case Block{+b,+p} Other{_}: {==}
    case If32{+y,+n,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run_by(~turn,If32{y,n,p},l,k)),flow(run_by(~turn,If32{y,n,p},r,k))},
        W.Fork{q,go(code(If32{y,n,p}),flow(l),k),go(code(If32{y,n,p}),flow(r),k)},go(code(If32{y,n,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run_by(~turn,If32{y,n,p},l,k)),flow(run_by(~turn,If32{y,n,p},r,k)),go(code(If32{y,n,p}),flow(l),k),go(code(If32{y,n,p}),flow(r),k),
          follows_by(~turn,~ok,If32{y,n,p},l,k,shaped),follows_by(~turn,~ok,If32{y,n,p},r,k,shaped)),
        Equal.sym(W.Flow,go(code(If32{y,n,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(If32{y,n,p}),flow(l),k),go(code(If32{y,n,p}),flow(r),k)},
          goes_fork(code(If32{y,n,p}),q,flow(l),flow(r),k)))
    case If32{+y,+n,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(If32{y,n,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(If32{y,n,p}),d,locals(env),k))
    case If32{+y,+n,+p} Trap{}: Equal.sym(W.Flow,go(code(If32{y,n,p}),W.Trap{},k),W.Trap{},goes_trap(code(If32{y,n,p}),k))
    case If32{+y,+n,+p} Other{_}: {==}
    case If64{+y,+n,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run_by(~turn,If64{y,n,p},l,k)),flow(run_by(~turn,If64{y,n,p},r,k))},
        W.Fork{q,go(code(If64{y,n,p}),flow(l),k),go(code(If64{y,n,p}),flow(r),k)},go(code(If64{y,n,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run_by(~turn,If64{y,n,p},l,k)),flow(run_by(~turn,If64{y,n,p},r,k)),go(code(If64{y,n,p}),flow(l),k),go(code(If64{y,n,p}),flow(r),k),
          follows_by(~turn,~ok,If64{y,n,p},l,k,shaped),follows_by(~turn,~ok,If64{y,n,p},r,k,shaped)),
        Equal.sym(W.Flow,go(code(If64{y,n,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(If64{y,n,p}),flow(l),k),go(code(If64{y,n,p}),flow(r),k)},
          goes_fork(code(If64{y,n,p}),q,flow(l),flow(r),k)))
    case If64{+y,+n,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(If64{y,n,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(If64{y,n,p}),d,locals(env),k))
    case If64{+y,+n,+p} Trap{}: Equal.sym(W.Flow,go(code(If64{y,n,p}),W.Trap{},k),W.Trap{},goes_trap(code(If64{y,n,p}),k))
    case If64{+y,+n,+p} Other{_}: {==}
    case IfElse{+y,+n,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run_by(~turn,IfElse{y,n,p},l,k)),flow(run_by(~turn,IfElse{y,n,p},r,k))},
        W.Fork{q,go(code(IfElse{y,n,p}),flow(l),k),go(code(IfElse{y,n,p}),flow(r),k)},go(code(IfElse{y,n,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run_by(~turn,IfElse{y,n,p},l,k)),flow(run_by(~turn,IfElse{y,n,p},r,k)),go(code(IfElse{y,n,p}),flow(l),k),go(code(IfElse{y,n,p}),flow(r),k),
          follows_by(~turn,~ok,IfElse{y,n,p},l,k,shaped),follows_by(~turn,~ok,IfElse{y,n,p},r,k,shaped)),
        Equal.sym(W.Flow,go(code(IfElse{y,n,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(IfElse{y,n,p}),flow(l),k),go(code(IfElse{y,n,p}),flow(r),k)},
          goes_fork(code(IfElse{y,n,p}),q,flow(l),flow(r),k)))
    case IfElse{+y,+n,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(IfElse{y,n,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(IfElse{y,n,p}),d,locals(env),k))
    case IfElse{+y,+n,+p} Trap{}: Equal.sym(W.Flow,go(code(IfElse{y,n,p}),W.Trap{},k),W.Trap{},goes_trap(code(IfElse{y,n,p}),k))
    case IfElse{+y,+n,+p} Other{_}: {==}
    case IfVoid{+y,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run_by(~turn,IfVoid{y,p},l,k)),flow(run_by(~turn,IfVoid{y,p},r,k))},
        W.Fork{q,go(code(IfVoid{y,p}),flow(l),k),go(code(IfVoid{y,p}),flow(r),k)},go(code(IfVoid{y,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run_by(~turn,IfVoid{y,p},l,k)),flow(run_by(~turn,IfVoid{y,p},r,k)),go(code(IfVoid{y,p}),flow(l),k),go(code(IfVoid{y,p}),flow(r),k),
          follows_by(~turn,~ok,IfVoid{y,p},l,k,shaped),follows_by(~turn,~ok,IfVoid{y,p},r,k,shaped)),
        Equal.sym(W.Flow,go(code(IfVoid{y,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(IfVoid{y,p}),flow(l),k),go(code(IfVoid{y,p}),flow(r),k)},
          goes_fork(code(IfVoid{y,p}),q,flow(l),flow(r),k)))
    case IfVoid{+y,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(IfVoid{y,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(IfVoid{y,p}),d,locals(env),k))
    case IfVoid{+y,+p} Trap{}: Equal.sym(W.Flow,go(code(IfVoid{y,p}),W.Trap{},k),W.Trap{},goes_trap(code(IfVoid{y,p}),k))
    case IfVoid{+y,+p} Other{_}: {==}
    case Call{+i,+n,+b,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run_by(~turn,Call{i,n,b,p},l,k)),flow(run_by(~turn,Call{i,n,b,p},r,k))},
        W.Fork{q,go(code(Call{i,n,b,p}),flow(l),k),go(code(Call{i,n,b,p}),flow(r),k)},go(code(Call{i,n,b,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run_by(~turn,Call{i,n,b,p},l,k)),flow(run_by(~turn,Call{i,n,b,p},r,k)),go(code(Call{i,n,b,p}),flow(l),k),go(code(Call{i,n,b,p}),flow(r),k),
          follows_by(~turn,~ok,Call{i,n,b,p},l,k,shaped),follows_by(~turn,~ok,Call{i,n,b,p},r,k,shaped)),
        Equal.sym(W.Flow,go(code(Call{i,n,b,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(Call{i,n,b,p}),flow(l),k),go(code(Call{i,n,b,p}),flow(r),k)},
          goes_fork(code(Call{i,n,b,p}),q,flow(l),flow(r),k)))
    case Call{+i,+n,+b,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(Call{i,n,b,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(Call{i,n,b,p}),d,locals(env),k))
    case Call{+i,+n,+b,+p} Trap{}: Equal.sym(W.Flow,go(code(Call{i,n,b,p}),W.Trap{},k),W.Trap{},goes_trap(code(Call{i,n,b,p}),k))
    case Call{+i,+n,+b,+p} Other{_}: {==}
    case Resolve{+i,+p} Fork{+q,+l,+r}:
      Equal.trans(W.Flow,W.Fork{q,flow(run_by(~turn,Resolve{i,p},l,k)),flow(run_by(~turn,Resolve{i,p},r,k))},
        W.Fork{q,go(code(Resolve{i,p}),flow(l),k),go(code(Resolve{i,p}),flow(r),k)},go(code(Resolve{i,p}),W.Fork{q,flow(l),flow(r)},k),
        forked(q,flow(run_by(~turn,Resolve{i,p},l,k)),flow(run_by(~turn,Resolve{i,p},r,k)),go(code(Resolve{i,p}),flow(l),k),go(code(Resolve{i,p}),flow(r),k),
          follows_by(~turn,~ok,Resolve{i,p},l,k,shaped),follows_by(~turn,~ok,Resolve{i,p},r,k,shaped)),
        Equal.sym(W.Flow,go(code(Resolve{i,p}),W.Fork{q,flow(l),flow(r)},k),W.Fork{q,go(code(Resolve{i,p}),flow(l),k),go(code(Resolve{i,p}),flow(r),k)},
          goes_fork(code(Resolve{i,p}),q,flow(l),flow(r),k)))
    case Resolve{+i,+p} Jump{+d,+env}:
      Equal.sym(W.Flow,go(code(Resolve{i,p}),W.Jump{d,locals(env),state()},k),W.Jump{d,locals(env),state()},goes_jump(code(Resolve{i,p}),d,locals(env),k))
    case Resolve{+i,+p} Trap{}: Equal.sym(W.Flow,go(code(Resolve{i,p}),W.Trap{},k),W.Trap{},goes_trap(code(Resolve{i,p}),k))
    case Resolve{+i,+p} Other{_}: {==}
    case Loop{+n,+bound,+b,+p} Run{+env,Empty{}}:
      (+shape,+more) = shaped
      (+in_b,+in_p) = more
      onward(~turn,p,turn(n,bound,b,env,k),
        handling(code(b),locals(env),k),
        go(code(Loop{n,bound,b,p}),W.Run{locals(env),operands(Empty{}),state()},k),k,follows_by(~turn,~ok,p,turn(n,bound,b,env,k),k,in_p),
        ok(n,bound,b,env,k,shape,in_b),
        goes_loop(code(b),code(p),locals(env),k))
    case Loop{+n,+bound,+b,+p} Run{+env,Push{_,_}}: {==}

def never_follows(+n: Nat, +bound: Maybe<&2,Nat>, +b: Code, +env: Env, +k: Knobs, +shaped: Shaped(code(b),n,bound), +deep: Loops(b)) ->
  {flow(never(n,bound,b,env,k)) == handling(code(b),locals(env),k) : W.Flow}:
  {==}

def scheduled(q: Nat, +b: W.Code, +ls: W.Locals, +m: Nat) ->
  {W.scheduled(q,b,ls,state(),m) == go(b,W.Run{ls,W.EmptyStack{},state()},round_knobs(m)) : W.Flow}:
  match q:
    case 0n: {==}
    case 1n+_: {==}

def round_of(+b: W.Code, +n: Nat, +env: Env, +q: Nat, +m: Nat,
             same: {(ls => W.resume_locals(b,ls)) == (ls => W.prefix(n,ls)) : @+ls:W.Locals -> W.Locals}) ->
  {go(b,W.Run{locals(Again{n,env}),W.EmptyStack{},state()},round_knobs(m)) == W.scheduled(q,b,W.resume_locals(b,locals(env)),state(),m) : W.Flow}:
  %Equal.sym(@+ls:W.Locals -> W.Locals,(ls => W.resume_locals(b,ls)),(ls => W.prefix(n,ls)),same) :
    {go(b,W.Run{locals(Again{n,env}),W.EmptyStack{},state()},round_knobs(m)) == W.scheduled(q,b,_(locals(env)),state(),m) : W.Flow}
  Equal.sym(W.Flow,W.scheduled(q,b,W.prefix(n,locals(env)),state(),m),go(b,W.Run{locals(Again{n,env}),W.EmptyStack{},state()},round_knobs(m)),
    scheduled(q,b,W.prefix(n,locals(env)),m))

def turned(q: Nat, f: Flow, +n: Nat, +b: Code, +m: Nat, +deep: Loops(b),
           +same: {(ls => W.resume_locals(code(b),ls)) == (ls => W.prefix(n,ls)) : @+ls:W.Locals -> W.Locals}) ->
  {flow(turns(q,f,n,b,m)) == W.rounds(q,code(b),flow(f),m) : W.Flow}:
  match q f:
    case 0n Fork{+c,+l,+r}:
      forked(c,flow(turns(0n,l,n,b,m)),flow(turns(0n,r,n,b,m)),W.rounds(0n,code(b),flow(l),m),W.rounds(0n,code(b),flow(r),m),
        turned(0n,l,n,b,m,deep,same),turned(0n,r,n,b,m,deep,same))
    case 1n+ +q Fork{+c,+l,+r}:
      forked(c,flow(turns(1n+q,l,n,b,m)),flow(turns(1n+q,r,n,b,m)),W.rounds(1n+q,code(b),flow(l),m),W.rounds(1n+q,code(b),flow(r),m),
        turned(1n+q,l,n,b,m,deep,same),turned(1n+q,r,n,b,m,deep,same))
    case 0n Jump{0n,_}: {==}
    case 1n+ +q Jump{0n,+env}:
      %round_of(code(b),n,env,q,m,same) :
        {flow(turns(q,run_by(~never,b,Run{Again{n,env},Empty{}},round_knobs(m)),n,b,m)) == W.rounds(q,code(b),_,m) : W.Flow}
      %follows_by(~never,~never_follows,b,Run{Again{n,env},Empty{}},round_knobs(m),deep) :
        {flow(turns(q,run_by(~never,b,Run{Again{n,env},Empty{}},round_knobs(m)),n,b,m)) == W.rounds(q,code(b),_,m) : W.Flow}
      turned(q,run_by(~never,b,Run{Again{n,env},Empty{}},round_knobs(m)),n,b,m,deep,same)
    case 0n Jump{1n+_,_}: {==}
    case 1n+_ Jump{1n+_,_}: {==}
    case 0n Run{_,_}: {==}
    case 1n+_ Run{_,_}: {==}
    case 0n Trap{}: {==}
    case 1n+_ Trap{}: {==}
    case 0n Other{_}: {==}
    case 1n+_ Other{_}: {==}

def counts(v: Maybe<&2,V>, +n: Nat, +b: Code, +env: Env, +m: Nat, +limit: Nat, +k: Knobs, +first: W.Flow, +deep: Loops(b),
           +same: {(ls => W.resume_locals(code(b),ls)) == (ls => W.prefix(n,ls)) : @+ls:W.Locals -> W.Locals},
           rule: {handling(code(b),locals(env),k) == W.signed_rounds(slots(v),code(b),locals(env),state(),first,m,limit) : W.Flow}) ->
  {flow(counted(v,n,b,env,m,limit,k)) == handling(code(b),locals(env),k) : W.Flow}:
  match v:
    case Some{Long{_}}:
      %Equal.sym(W.Flow,handling(code(b),locals(env),k),W.rounds(limit,code(b),W.Jump{0n,locals(env),state()},m),rule) :
        {flow(turns(limit,Jump{0n,env},n,b,m)) == _ : W.Flow}
      turned(limit,Jump{0n,env},n,b,m,deep,same)
    case None{}: {==}
    case Some{Bit{_}}: {==}
    case Some{Byte{_}}: {==}
    case Some{Word{_}}: {==}
    case Some{Big{_}}: {==}
    case Some{Place{_,_,_}}: {==}
    case Some{Pointer{}}: {==}
    case Some{Upper{}}: {==}
    case Some{Head{_,_,_,_,_}}: {==}
    case Some{Table{_,_,_,_}}: {==}
    case Some{Floor{_,_,_,_}}: {==}
    case Some{Low{_}}: {==}
    case Some{Scale{_,_}}: {==}
    case Some{Cell{_,_,_,_,_}}: {==}

def signed(+b: W.Code, +j: Nat, +env: Env, +m: Nat, +limit: Nat, +first: W.Flow,
           rule: {(ls => first => m => limit => W.bounded(b,ls,state(),first,m,limit)) ==
                  (ls => first => m => limit => W.signed_rounds(W.get(ls,j),b,ls,state(),first,m,limit)) :
                  @+ls:W.Locals -> @+first:W.Flow -> @+m:Nat -> @+limit:Nat -> W.Flow}) ->
  {W.bounded(b,locals(env),state(),first,m,limit) == W.signed_rounds(slots(look(env,j)),b,locals(env),state(),first,m,limit) : W.Flow}:
  %looked(env,j) : {W.bounded(b,locals(env),state(),first,m,limit) == W.signed_rounds(_,b,locals(env),state(),first,m,limit) : W.Flow}
  %rule : {W.bounded(b,locals(env),state(),first,m,limit) == _(locals(env),first,m,limit) : W.Flow}
  {==}

def starts_follow(bound: Maybe<&2,Nat>, +n: Nat, +b: Code, +env: Env, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat,
                  +shaped: Shaped(code(b),n,bound), +deep: Loops(b)) ->
  {flow(starts(bound,n,b,env,m,limit,Knobs{m,limit,inner,budget,False{}})) == handling(code(b),locals(env),Knobs{m,limit,inner,budget,False{}}) : W.Flow}:
  match bound:
    case None{}:
      (+same,rule) = shaped
      %Equal.sym(@+ls:W.Locals -> @+first:W.Flow -> @+m:Nat -> @+limit:Nat -> W.Flow,
          (ls => first => m => limit => W.bounded(code(b),ls,state(),first,m,limit)),
          (ls => first => m => limit => W.rounds(limit,code(b),W.Jump{0n,ls,state()},m)),rule) :
        {flow(turns(limit,Jump{0n,env},n,b,m)) ==
         _(locals(env),engine(False{},code(b),W.Run{locals(env),W.EmptyStack{},state()},m,limit,inner,budget),m,limit) : W.Flow}
      turned(limit,Jump{0n,env},n,b,m,deep,same)
    case Some{+j}:
      (+same,rule) = shaped
      counts(look(env,j),n,b,env,m,limit,Knobs{m,limit,inner,budget,False{}},
        engine(False{},code(b),W.Run{locals(env),W.EmptyStack{},state()},m,limit,inner,budget),deep,same,
        signed(code(b),j,env,m,limit,engine(False{},code(b),W.Run{locals(env),W.EmptyStack{},state()},m,limit,inner,budget),rule))

def looped_follows(+n: Nat, +bound: Maybe<&2,Nat>, +b: Code, +env: Env, +k: Knobs, +shaped: Shaped(code(b),n,bound), +deep: Loops(b)) ->
  {flow(looped(n,bound,b,env,k)) == handling(code(b),locals(env),k) : W.Flow}:
  match k:
    case Knobs{+m,+limit,+inner,+budget,False{}}: starts_follow(bound,n,b,env,m,limit,inner,budget,shaped,deep)
    case Knobs{_,_,_,_,True{}}: {==}

def follows(+p: Code, +f: Flow, +k: Knobs, +shaped: Loops(p)) -> {flow(run(p,f,k)) == go(code(p),flow(f),k) : W.Flow}:
  follows_by(~looped,~looped_follows,p,f,k,shaped)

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
    case M.Part{M.Array{_,_,_,_,_}}: {==}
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
           record: Sound(Place{a,n,r},memory), +framed: Framed(env,memory), +stacked: Stacked(s,memory)) ->
  Same(moved(field,a,n,r,env,s),C.Run{frame(env,sp),C.Push{C.I32{S.sum(w,Nat.add(a,0n),n)},values(s,sp)},memory,sp},memory,sp):
  match field:
    case None{}: Unit{}
    case Some{+v}:
      %Equal.sym(Nat,Nat.add(a,0n),a,A.right_zero(a)) :
        Same(moved(Some{v},a,n,r,env,s),C.Run{frame(env,sp),C.Push{C.I32{S.sum(w,_,n)},values(s,sp)},memory,sp},memory,sp)
      %Equal.sym(Nat,S.sum(w,a,n),Nat.add(a,n),in_range(w,v,a,n,memory,here,room)) :
        Same(moved(Some{v},a,n,r,env,s),C.Run{frame(env,sp),C.Push{C.I32{_},values(s,sp)},memory,sp},memory,sp)
      ({==},(framed,(record,stacked)))

def displaced_cell(+w: Nat, field: Maybe<&2,M.Value>, +a: Nat, +n: Nat, +st: Nat, +cs: M.Columns, +ys: List<&2,Nat>, +env: Env, +s: Stack,
           +memory: List<&2,Nat>, +sp: Nat, +room: Room(w,memory), here: M.Found(field,Nat.add(a,n),memory),
           record: M.Placed(L.row(cs,ys),a,memory), +framed: Framed(env,memory), +stacked: Stacked(s,memory)) ->
  Same(moved_cell(field,a,n,st,cs,ys,env,s),C.Run{frame(env,sp),C.Push{C.I32{S.sum(w,Nat.add(a,0n),n)},values(s,sp)},memory,sp},memory,sp):
  match field:
    case None{}: Unit{}
    case Some{+v}:
      %Equal.sym(Nat,Nat.add(a,0n),a,A.right_zero(a)) :
        Same(moved_cell(Some{v},a,n,st,cs,ys,env,s),C.Run{frame(env,sp),C.Push{C.I32{S.sum(w,_,n)},values(s,sp)},memory,sp},memory,sp)
      %Equal.sym(Nat,S.sum(w,a,n),Nat.add(a,n),in_range(w,v,a,n,memory,here,room)) :
        Same(moved_cell(Some{v},a,n,st,cs,ys,env,s),C.Run{frame(env,sp),C.Push{C.I32{_},values(s,sp)},memory,sp},memory,sp)
      ({==},(framed,(record,stacked)))

# What a field's pointer leads to is in memory with the record.
def reached(b: Bool, +v: M.Value, +more: Maybe<&2,M.Value>, +memory: List<&2,Nat>, here: Leads(v,memory), there: Reached(more,memory)) ->
  Reached(M.first(b,v,more),memory):
  match b:
    case True{}: here
    case False{}: there

def reaches(r: M.Record, +at: Nat, +memory: List<&2,Nat>, all: Behind(r,memory)) -> Reached(M.get(r,at),memory):
  match r:
    case M.End{}: Unit{}
    case M.Field{+key,_,+v,+rest}:
      (here,there) = all
      reached(Nat.is_eq(key,at),v,M.get(rest,at),memory,here,reaches(rest,at,memory,there))

# The columns of a row are numbers.
def leaf(w: W.Width, +v: Nat, +memory: List<&2,Nat>) -> Leads(L.value(w,v),memory):
  match w:
    case W.Boolean{}: Unit{}
    case W.Byte{}: Unit{}
    case W.Halfword{}: Unit{}
    case W.Unsigned16{}: Unit{}
    case W.Dword{}: Unit{}
    case W.Word{}: Unit{}

def leaves_row(cs: M.Columns, +ys: List<&2,Nat>, +memory: List<&2,Nat>) -> Behind(L.row(cs,ys),memory):
  match cs:
    case M.Last{}: Unit{}
    case M.Column{+at,+key,+w,+rest}: (leaf(w,S.cell(ys,key),memory),leaves_row(rest,ys,memory))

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
           +room: Room(w,memory), +record: Sound(Place{a,n,r},memory),
           +framed: Framed(env,memory), +stacked: Stacked(s,memory)) ->
  Same(moved(M.get(r,n),a,n,r,env,s),C.Run{frame(env,sp),C.Push{C.I32{S.sum(w,Nat.add(a,0n),n)},values(s,sp)},memory,sp},memory,sp):
  (placed,_) = record
  displaced(w,M.get(r,n),a,n,r,env,s,memory,sp,room,M.find(r,n,a,memory,placed),record,framed,stacked)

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
    case Again{_,+prev}: got(prev,i,sp)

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
    case Again{_,+prev}: kept(prev,i,memory,framed)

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
    case Push{Upper{},+s}:
      (top,rest) = stacked
      ({==},((top,framed),rest))
    case Push{Head{+h,+p,+st,+cs,+xs},+s}:
      (top,rest) = stacked
      ({==},((top,framed),rest))
    case Push{Table{+p,+st,+cs,+xs},+s}:
      (top,rest) = stacked
      ({==},((top,framed),rest))
    case Push{Floor{+p,+st,+cs,+xs},+s}:
      (top,rest) = stacked
      ({==},((top,framed),rest))
    case Push{Low{+n},+s}:
      (top,rest) = stacked
      ({==},((top,framed),rest))
    case Push{Scale{+i,+n},+s}:
      (top,rest) = stacked
      ({==},((top,framed),rest))
    case Push{Cell{+a,+o,+st,+cs,+ys},+s}:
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
    case Push{Upper{},+s}:
      (top,rest) = stacked
      ({==},(framed,rest))
    case Push{Head{+h,+p,+st,+cs,+xs},+s}:
      (top,rest) = stacked
      ({==},(framed,rest))
    case Push{Table{+p,+st,+cs,+xs},+s}:
      (top,rest) = stacked
      ({==},(framed,rest))
    case Push{Floor{+p,+st,+cs,+xs},+s}:
      (top,rest) = stacked
      ({==},(framed,rest))
    case Push{Low{+n},+s}:
      (top,rest) = stacked
      ({==},(framed,rest))
    case Push{Scale{+i,+n},+s}:
      (top,rest) = stacked
      ({==},(framed,rest))
    case Push{Cell{+a,+o,+st,+cs,+ys},+s}:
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
    case Push{Upper{},_}: Unit{}
    case Push{Head{_,_,_,_,_},_}: Unit{}
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{_,_,_,_,_},_}: Unit{}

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
    case Push{Upper{},_}: Unit{}
    case Push{Head{_,_,_,_,_},_}: Unit{}
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{_,_,_,_,_},_}: Unit{}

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
    case Push{Upper{},_}: Unit{}
    case Push{Head{_,_,_,_,_},_}: Unit{}
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{_,_,_,_,_},_}: Unit{}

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
    case Push{Upper{},_}: Unit{}
    case Push{Head{_,_,_,_,_},_}: Unit{}
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{_,_,_,_,_},_}: Unit{}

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
    case Push{Upper{},_}: Unit{}
    case Push{Head{_,_,_,_,_},_}: Unit{}
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{_,_,_,_,_},_}: Unit{}

# The address of a row that is in memory. Its first column shows that
# the sum does not wrap.
def low_row(+w: Nat, +v: M.Value, +p: Nat, +j: Nat, +at: Nat, +memory: List<&2,Nat>, here: M.Holds(v,Nat.add(Nat.add(p,j),at),memory),
            +room: Room(w,memory)) -> Z.Below(Nat.add(p,j),Z.weight(w)):
  A.first_addend(Nat.add(p,j),at,Z.weight(w),address(w,v,Nat.add(Nat.add(p,j),at),memory,here,room))

def row_sum(+w: Nat, +v: M.Value, +p: Nat, +i: Nat, +st: Nat, +at: Nat, +memory: List<&2,Nat>,
            +here: M.Holds(v,Nat.add(Nat.add(p,Nat.mul(i,st)),at),memory), +room: Room(w,memory)) ->
  {S.sum(w,p,S.multiply(w,B.low(w,i),st)) == Nat.add(p,Nat.mul(i,st)) : Nat}:
  +j = Nat.mul(i,st)
  %Equal.sym(Nat,S.multiply(w,B.low(w,i),st),j,K.product(w,i,st,Q.smaller(j,Z.weight(w),
      A.second_addend(p,j,Z.weight(w),low_row(w,v,p,j,at,memory,here,room))))) :
    {S.sum(w,p,_) == Nat.add(p,j) : Nat}
  exact_sum(w,p,j,low_row(w,v,p,j,at,memory,here,room))

def top_column(+at: Nat, +key: Nat, +cw: W.Width, +rest: M.Columns, +ys: List<&2,Nat>, +a: Nat, +memory: List<&2,Nat>,
               all: M.Placed(L.row(M.Column{at,key,cw,rest},ys),a,memory)) -> M.Holds(L.value(cw,S.cell(ys,key)),Nat.add(a,at),memory):
  (here,_) = all
  here

def arrives(+w: Nat, same: Bool, inside: Bool, +i: Nat, +n: Nat, +p: Nat, +st: Nat, +at: Nat, +key: Nat, +cw: W.Width, +rest: M.Columns,
            +xs: List<&2,List<&2,Nat>>, +env: Env, +s: Stack, +memory: List<&2,Nat>, +sp: Nat,
            equal: {Nat.is_eq(st,n) == same : Bool}, +low: {Nat.is_lt(i,S.rows(xs)) == inside : Bool},
            +room: Room(w,memory), +rows: L.Rows(xs,M.Column{at,key,cw,rest},st,p,memory),
            +framed: Framed(env,memory), +stacked: Stacked(s,memory)) ->
  Same(Fork{same,Fork{inside,Run{env,Push{Cell{Nat.add(p,Nat.mul(i,st)),0n,st,M.Column{at,key,cw,rest},S.row_at(xs,i)},s}},Trap{}},Trap{}},
    C.Run{frame(env,sp),C.Push{C.I32{S.sum(w,p,S.multiply(w,B.low(w,i),n))},values(s,sp)},memory,sp},memory,sp):
  match same inside:
    case False{} _: Unit{}
    case True{} False{}: Unit{}
    case True{} True{}:
      +a = Nat.add(p,Nat.mul(i,st))
      %M.equal(st,n,equal) :
        Same(Run{env,Push{Cell{a,0n,st,M.Column{at,key,cw,rest},S.row_at(xs,i)},s}},
          C.Run{frame(env,sp),C.Push{C.I32{S.sum(w,p,S.multiply(w,B.low(w,i),_))},values(s,sp)},memory,sp},memory,sp)
      %Equal.sym(Nat,S.sum(w,p,S.multiply(w,B.low(w,i),st)),a,row_sum(w,L.value(cw,S.cell(S.row_at(xs,i),key)),p,i,st,at,memory,
          top_column(at,key,cw,rest,S.row_at(xs,i),a,memory,L.select(xs,i,M.Column{at,key,cw,rest},st,p,memory,low,rows)),room)) :
        Same(Run{env,Push{Cell{a,0n,st,M.Column{at,key,cw,rest},S.row_at(xs,i)},s}},
          C.Run{frame(env,sp),C.Push{C.I32{_},values(s,sp)},memory,sp},memory,sp)
      %A.right_zero(a) :
        Same(Run{env,Push{Cell{a,0n,st,M.Column{at,key,cw,rest},S.row_at(xs,i)},s}},
          C.Run{frame(env,sp),C.Push{C.I32{_},values(s,sp)},memory,sp},memory,sp)
      ({==},(framed,(L.select(xs,i,M.Column{at,key,cw,rest},st,p,memory,low,rows),stacked)))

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
    case Push{Bit{True{}},Push{Upper{},_}}: Unit{}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}}: Unit{}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}}: Unit{}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}}: Unit{}
    case Push{Bit{True{}},Push{Low{_},_}}: Unit{}
    case Push{Bit{True{}},Push{Scale{_,_},_}}: Unit{}
    case Push{Bit{True{}},Push{Cell{+a,0n,+st,+cs,+ys},+s}}:
      (_,below) = stacked
      (+record,rest) = below
      displaced_cell(32n,M.get(L.row(cs,ys),1n),a,1n,st,cs,ys,env,s,memory,sp,room,M.find(L.row(cs,ys),1n,a,memory,record),record,framed,rest)
    case Push{Bit{True{}},Push{Cell{_,1n+_,_,_,_},_}}: Unit{}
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
    case Push{Byte{+n},Push{Upper{},_}}: Unit{}
    case Push{Byte{+n},Push{Head{_,_,_,_,_},_}}: Unit{}
    case Push{Byte{+n},Push{Table{_,_,_,_},_}}: Unit{}
    case Push{Byte{+n},Push{Floor{_,_,_,_},_}}: Unit{}
    case Push{Byte{+n},Push{Low{_},_}}: Unit{}
    case Push{Byte{+n},Push{Scale{_,_},_}}: Unit{}
    case Push{Byte{+n},Push{Cell{+a,0n,+st,+cs,+ys},+s}}:
      (_,below) = stacked
      (+record,rest) = below
      displaced_cell(32n,M.get(L.row(cs,ys),n),a,n,st,cs,ys,env,s,memory,sp,room,M.find(L.row(cs,ys),n,a,memory,record),record,framed,rest)
    case Push{Byte{+n},Push{Cell{_,1n+_,_,_,_},_}}: Unit{}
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
    case Push{Big{+n},Push{Upper{},_}}: Unit{}
    case Push{Big{+n},Push{Head{_,_,_,_,_},_}}: Unit{}
    case Push{Big{+n},Push{Table{_,_,_,_},_}}: Unit{}
    case Push{Big{+n},Push{Floor{_,_,_,_},_}}: Unit{}
    case Push{Big{+n},Push{Low{_},_}}: Unit{}
    case Push{Big{+n},Push{Scale{_,_},_}}: Unit{}
    case Push{Big{+n},Push{Cell{+a,0n,+st,+cs,+ys},+s}}:
      (_,below) = stacked
      (+record,rest) = below
      displaced_cell(32n,M.get(L.row(cs,ys),n),a,n,st,cs,ys,env,s,memory,sp,room,M.find(L.row(cs,ys),n,a,memory,record),record,framed,rest)
    case Push{Big{+n},Push{Cell{_,1n+_,_,_,_},_}}: Unit{}
    case Push{Long{_},_}: Unit{}
    case Push{Place{_,_,_},_}: Unit{}
    case Push{Pointer{},_}: Unit{}
    case Push{Upper{},_}: Unit{}
    case Push{Head{_,_,_,_,_},_}: Unit{}
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},Empty{}}: Unit{}
    case Push{Scale{_,_},Push{Bit{_},_}}: Unit{}
    case Push{Scale{_,_},Push{Byte{_},_}}: Unit{}
    case Push{Scale{_,_},Push{Word{_},_}}: Unit{}
    case Push{Scale{_,_},Push{Big{_},_}}: Unit{}
    case Push{Scale{_,_},Push{Long{_},_}}: Unit{}
    case Push{Scale{_,_},Push{Place{_,_,_},_}}: Unit{}
    case Push{Scale{_,_},Push{Pointer{},_}}: Unit{}
    case Push{Scale{_,_},Push{Upper{},_}}: Unit{}
    case Push{Scale{_,_},Push{Head{_,_,_,_,_},_}}: Unit{}
    case Push{Scale{_,_},Push{Table{_,_,_,_},_}}: Unit{}
    case Push{Scale{_,_},Push{Low{_},_}}: Unit{}
    case Push{Scale{_,_},Push{Scale{_,_},_}}: Unit{}
    case Push{Scale{_,_},Push{Cell{_,_,_,_,_},_}}: Unit{}
    case Push{Scale{_,_},Push{Floor{_,_,M.Last{},_},_}}: Unit{}
    case Push{Scale{+i,+n},Push{Floor{+p,+st,M.Column{+at,+key,+cw,+rest},+xs},+s}}:
      (_,below) = stacked
      (table,others) = below
      (_,rows) = table
      arrives(32n,Nat.is_eq(st,n),Nat.is_lt(i,S.rows(xs)),i,n,p,st,at,key,cw,rest,xs,env,s,memory,sp,{==},{==},room,rows,framed,others)
    case Push{Cell{_,_,_,_,_},_}: Unit{}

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
      (record,rest) = stacked
      (top,_) = record
      %Equal.sym(C.Flow,C.step(W.LoadField{wide,o},C.Push{C.I32{Nat.add(a,at)},values(s,sp)},frame(env,sp),memory,sp),
        load_at(wide,Nat.add(Nat.add(a,at),W.number(o)),frame(env,sp),values(s,sp),memory,sp),
        load_step(wide,o,Nat.add(a,at),frame(env,sp),values(s,sp),memory,sp)) :
        Same(fetched(M.get(r,Nat.add(at,W.number(o))),wide,env,s),_,memory,sp)
      %Equal.sym(Nat,Nat.add(Nat.add(a,at),W.number(o)),Nat.add(a,Nat.add(at,W.number(o))),B.associate(a,at,W.number(o))) :
        Same(fetched(M.get(r,Nat.add(at,W.number(o))),wide,env,s),load_at(wide,_,frame(env,sp),values(s,sp),memory,sp),memory,sp)
      read_back(M.get(r,Nat.add(at,W.number(o))),wide,Nat.add(a,Nat.add(at,W.number(o))),env,s,memory,sp,
        M.find(r,Nat.add(at,W.number(o)),a,memory,top),framed,rest)
    case Push{Pointer{},_}: Unit{}
    case Push{Upper{},_}: Unit{}
    case Push{Head{_,_,_,_,_},_}: Unit{}
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{+a,+at,+st,+cs,+ys},+s}:
      (top,rest) = stacked
      %Equal.sym(C.Flow,C.step(W.LoadField{wide,o},C.Push{C.I32{Nat.add(a,at)},values(s,sp)},frame(env,sp),memory,sp),
        load_at(wide,Nat.add(Nat.add(a,at),W.number(o)),frame(env,sp),values(s,sp),memory,sp),
        load_step(wide,o,Nat.add(a,at),frame(env,sp),values(s,sp),memory,sp)) :
        Same(fetched(M.get(L.row(cs,ys),Nat.add(at,W.number(o))),wide,env,s),_,memory,sp)
      %Equal.sym(Nat,Nat.add(Nat.add(a,at),W.number(o)),Nat.add(a,Nat.add(at,W.number(o))),B.associate(a,at,W.number(o))) :
        Same(fetched(M.get(L.row(cs,ys),Nat.add(at,W.number(o))),wide,env,s),load_at(wide,_,frame(env,sp),values(s,sp),memory,sp),memory,sp)
      read_back(M.get(L.row(cs,ys),Nat.add(at,W.number(o))),wide,Nat.add(a,Nat.add(at,W.number(o))),env,s,memory,sp,
        M.find(L.row(cs,ys),Nat.add(at,W.number(o)),a,memory,top),framed,rest)

def three(at: Nat, +x: Nat) -> {Nat.add(Nat.add(at,4n),x) == Nat.add(at,Nat.add(4n,x)) : Nat}:
  B.associate(at,4n,x)

def head_word(+h: Nat, +p: Nat, +n: Nat, +memory: List<&2,Nat>, +ws: M.Words([0n,p,4n,n,20n,0n],h,memory)) ->
  M.Reads(T.Eight{},B.join(32n,p,n),h,memory):
  (first,more) = ws
  (_,low) = first
  (second,_) = more
  (_,+up) = second
  K.pair(p,n,h,memory,
    %A.right_zero(h) : M.Reads(T.Four{},p,_,memory)
    low,up,
    %three(h,4n) : {Nat.is_le(_,S.count(memory)) == True{} : Bool}
    M.loads(T.Four{},n,Nat.add(h,4n),memory,up))

def headed(+h: Nat, +p: Nat, +st: Nat, +cs: M.Columns, +xs: List<&2,List<&2,Nat>>, +memory: List<&2,Nat>, all: Headed(h,p,st,cs,xs,memory)) ->
  M.Words([0n,p,4n,S.rows(xs),20n,0n],h,memory):
  (header,_) = all
  (_,ws) = header
  ws

def listed(+h: Nat, +p: Nat, +st: Nat, +cs: M.Columns, +xs: List<&2,List<&2,Nat>>, +memory: List<&2,Nat>, all: Headed(h,p,st,cs,xs,memory)) ->
  Rows(p,st,cs,xs,memory):
  (_,rows) = all
  rows

def tag_word(+h: Nat, +p: Nat, +n: Nat, +memory: List<&2,Nat>, ws: M.Words([0n,p,4n,n,20n,0n],h,memory)) ->
  M.Reads(T.Four{},0n,Nat.add(h,20n),memory):
  (_,more) = ws
  (_,last) = more
  (third,_) = last
  (_,reads) = third
  reads

def opens(wide: Bool, +h: Nat, +p: Nat, +st: Nat, +cs: M.Columns, +xs: List<&2,List<&2,Nat>>, +s: Stack, +env: Env, +k: Knobs,
          +memory: List<&2,Nat>, +sp: Nat, +framed: Framed(env,memory), +stacked: Stacked(Push{Head{h,p,st,cs,xs},s},memory)) ->
  Steps(Here{wide},Push{Head{h,p,st,cs,xs},s},env,k,memory,sp):
  match wide:
    case False{}: Unit{}
    case True{}:
      (+header,rest) = stacked
      %Equal.sym(F.Access,F.load(T.Eight{},h,memory),F.Loaded{B.join(32n,p,S.rows(xs))},
          head_word(h,p,S.rows(xs),memory,headed(h,p,st,cs,xs,memory,header))) :
        Same(Run{env,Push{Table{p,st,cs,xs},s}},C.loaded(_,True{},frame(env,sp),values(s,sp),memory,sp),memory,sp)
      ({==},(framed,(listed(h,p,st,cs,xs,memory,header),rest)))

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
      (record,rest) = stacked
      (top,_) = record
      %Equal.sym(C.Flow,C.step(M.read(wide),C.Push{C.I32{Nat.add(a,o)},values(s,sp)},frame(env,sp),memory,sp),
        load_at(wide,Nat.add(a,o),frame(env,sp),values(s,sp),memory,sp),here_step(wide,Nat.add(a,o),frame(env,sp),values(s,sp),memory,sp)) :
        Same(fetched(M.get(r,o),wide,env,s),_,memory,sp)
      read_back(M.get(r,o),wide,Nat.add(a,o),env,s,memory,sp,M.find(r,o,a,memory,top),framed,rest)
    case Push{Pointer{},_}: Unit{}
    case Push{Upper{},_}: Unit{}
    case Push{Head{+h,+p,+st,+cs,+xs},+s}: opens(wide,h,p,st,cs,xs,s,env,k,memory,sp,framed,stacked)
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{+a,+o,+st,+cs,+ys},+s}:
      (top,rest) = stacked
      %Equal.sym(C.Flow,C.step(M.read(wide),C.Push{C.I32{Nat.add(a,o)},values(s,sp)},frame(env,sp),memory,sp),
        load_at(wide,Nat.add(a,o),frame(env,sp),values(s,sp),memory,sp),here_step(wide,Nat.add(a,o),frame(env,sp),values(s,sp),memory,sp)) :
        Same(fetched(M.get(L.row(cs,ys),o),wide,env,s),_,memory,sp)
      read_back(M.get(L.row(cs,ys),o),wide,Nat.add(a,o),env,s,memory,sp,M.find(L.row(cs,ys),o,a,memory,top),framed,rest)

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
    case Push{Long{_},Push{Upper{},_}}: Unit{}
    case Push{Long{_},Push{Head{_,_,_,_,_},_}}: Unit{}
    case Push{Long{_},Push{Table{_,_,_,_},_}}: Unit{}
    case Push{Long{_},Push{Floor{_,_,_,_},_}}: Unit{}
    case Push{Long{_},Push{Low{_},_}}: Unit{}
    case Push{Long{_},Push{Scale{_,_},_}}: Unit{}
    case Push{Long{_},Push{Cell{_,_,_,_,_},_}}: Unit{}
    case Push{Long{+b},Push{Long{+a},+s}}:
      (_,(_,rest)) = stacked
      %Equal.sym(C.Flow,C.step(relation(r),C.Push{C.I64{b},C.Push{C.I64{a},values(s,sp)}},frame(env,sp),memory,sp),
        C.pushed(C.binary64(relation(r),a,b),frame(env,sp),values(s,sp),memory,sp),pairs(r,a,b,frame(env,sp),values(s,sp),memory,sp)) :
        Same(Run{env,Push{related(r,a,b),s}},_,memory,sp)
      numbers(r,a,b,s,env,memory,sp,framed,rest)
    case Push{Place{_,_,_},_}: Unit{}
    case Push{Pointer{},_}: Unit{}
    case Push{Upper{},_}: Unit{}
    case Push{Head{_,_,_,_,_},_}: Unit{}
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{_,_,_,_,_},_}: Unit{}

def wraps(+w: Nat, +n: Nat, +p: Nat, +low: {B.low(w,p) == p : Nat}) -> {B.low(w,B.join(w,p,n)) == p : Nat}:
  Equal.trans(Nat,B.low(w,B.join(w,p,n)),B.low(w,p),p,K.low_pair(w,p,n),low)

def steps_wrap(s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Wrap{},s,env,k,memory,sp):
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
    case Push{Upper{},_}: Unit{}
    case Push{Head{_,_,_,_,_},_}: Unit{}
    case Push{Table{+p,+st,+cs,+xs},+s}:
      (+table,rest) = stacked
      (low,_) = table
      %Equal.sym(Nat,B.low(32n,B.join(32n,p,S.rows(xs))),p,wraps(32n,S.rows(xs),p,low)) :
        Same(Run{env,Push{Floor{p,st,cs,xs},s}},C.Run{frame(env,sp),C.Push{C.I32{_},values(s,sp)},memory,sp},memory,sp)
      ({==},(framed,(table,rest)))
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{_,_,_,_,_},_}: Unit{}

def steps_widen(s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Widen{},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{_},_}: Unit{}
    case Push{Byte{_},_}: Unit{}
    case Push{Word{+n},+s}:
      (top,rest) = stacked
      ({==},(framed,(Unit{},rest)))
    case Push{Big{_},_}: Unit{}
    case Push{Long{_},_}: Unit{}
    case Push{Place{_,_,_},_}: Unit{}
    case Push{Pointer{},_}: Unit{}
    case Push{Upper{},_}: Unit{}
    case Push{Head{_,_,_,_,_},_}: Unit{}
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{_,_,_,_,_},_}: Unit{}

def steps_restore(s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Restore{},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{True{}},_}: Unit{}
    case Push{Bit{False{}},+s}:
      (top,rest) = stacked
      ({==},(framed,rest))
    case Push{Byte{_},_}: Unit{}
    case Push{Word{_},_}: Unit{}
    case Push{Big{_},_}: Unit{}
    case Push{Long{_},_}: Unit{}
    case Push{Place{_,_,_},_}: Unit{}
    case Push{Pointer{},_}: Unit{}
    case Push{Upper{},_}: Unit{}
    case Push{Head{_,_,_,_,_},_}: Unit{}
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{_,_,_,_,_},_}: Unit{}

def steps_shift64(s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Shift64{},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{_},_}: Unit{}
    case Push{Byte{_},_}: Unit{}
    case Push{Word{_},_}: Unit{}
    case Push{Big{_},_}: Unit{}
    case Push{Long{+j},Empty{}}: Unit{}
    case Push{Long{+j},Push{Bit{_},_}}: Unit{}
    case Push{Long{+j},Push{Byte{_},_}}: Unit{}
    case Push{Long{+j},Push{Word{_},_}}: Unit{}
    case Push{Long{+j},Push{Big{_},_}}: Unit{}
    case Push{Long{+j},Push{Long{+n},+s}}:
      (_,below) = stacked
      (_,rest) = below
      ({==},(framed,(Unit{},rest)))
    case Push{Long{+j},Push{Place{_,_,_},_}}: Unit{}
    case Push{Long{+j},Push{Pointer{},_}}: Unit{}
    case Push{Long{+j},Push{Upper{},_}}: Unit{}
    case Push{Long{+j},Push{Head{_,_,_,_,_},_}}: Unit{}
    case Push{Long{+j},Push{Table{_,_,_,_},_}}: Unit{}
    case Push{Long{+j},Push{Floor{_,_,_,_},_}}: Unit{}
    case Push{Long{+j},Push{Low{_},_}}: Unit{}
    case Push{Long{+j},Push{Scale{_,_},_}}: Unit{}
    case Push{Long{+j},Push{Cell{_,_,_,_,_},_}}: Unit{}
    case Push{Place{_,_,_},_}: Unit{}
    case Push{Pointer{},_}: Unit{}
    case Push{Upper{},Empty{}}: Unit{}
    case Push{Upper{},Push{Bit{_},_}}: Unit{}
    case Push{Upper{},Push{Byte{_},_}}: Unit{}
    case Push{Upper{},Push{Word{_},_}}: Unit{}
    case Push{Upper{},Push{Big{_},_}}: Unit{}
    case Push{Upper{},Push{Long{+n},+s}}:
      (_,below) = stacked
      (_,rest) = below
      ({==},(framed,(Unit{},rest)))
    case Push{Upper{},Push{Place{_,_,_},_}}: Unit{}
    case Push{Upper{},Push{Pointer{},_}}: Unit{}
    case Push{Upper{},Push{Upper{},_}}: Unit{}
    case Push{Upper{},Push{Head{_,_,_,_,_},_}}: Unit{}
    case Push{Upper{},Push{Table{+p,+st,+cs,+xs},+s}}:
      (_,below) = stacked
      (table,rest) = below
      (low,_) = table
      %Equal.sym(Nat,B.high(32n,B.join(32n,p,S.rows(xs))),S.rows(xs),K.high_pair(32n,p,S.rows(xs),low)) :
        Same(Run{env,Push{Long{S.rows(xs)},s}},C.Run{frame(env,sp),C.Push{C.I64{_},values(s,sp)},memory,sp},memory,sp)
      ({==},(framed,(Unit{},rest)))
    case Push{Upper{},Push{Floor{_,_,_,_},_}}: Unit{}
    case Push{Upper{},Push{Low{_},_}}: Unit{}
    case Push{Upper{},Push{Scale{_,_},_}}: Unit{}
    case Push{Upper{},Push{Cell{_,_,_,_,_},_}}: Unit{}
    case Push{Head{_,_,_,_,_},_}: Unit{}
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{_,_,_,_,_},_}: Unit{}

def count_low(+n: Nat, small: {Nat.is_lt(n,32n) == True{} : Bool}) -> {B.low(5n,n) == n : Nat}:
  K.low_exact(5n,n,K.under(n,32n,small))

def scales(+w: Nat, b: Bool, +n: Nat, +i: Nat, +env: Env, +s: Stack, +memory: List<&2,Nat>, +sp: Nat,
           small: {b == True{} : Bool} -> {B.low(5n,n) == n : Nat}, same: {w == 32n : Nat},
           +framed: Framed(env,memory), +stacked: Stacked(s,memory)) ->
  Same(shifted(b,n,i,env,s),C.Run{frame(env,sp),C.Push{C.I32{S.multiply(w,B.low(w,i),Z.weight(B.low(5n,n)))},values(s,sp)},memory,sp},memory,sp):
  match b:
    case False{}: Unit{}
    case True{}:
      %Equal.sym(Nat,w,32n,same) :
        Same(shifted(True{},n,i,env,s),C.Run{frame(env,sp),C.Push{C.I32{S.multiply(_,B.low(_,i),Z.weight(B.low(5n,n)))},values(s,sp)},memory,sp},memory,sp)
      %Equal.sym(Nat,B.low(5n,n),n,small({==})) :
        Same(shifted(True{},n,i,env,s),C.Run{frame(env,sp),C.Push{C.I32{S.multiply(32n,B.low(32n,i),Z.weight(_))},values(s,sp)},memory,sp},memory,sp)
      ({==},(framed,(Unit{},stacked)))

def steps_shift32(s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Shift32{},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{True{}},Empty{}}: Unit{}
    case Push{Bit{True{}},Push{Bit{_},_}}: Unit{}
    case Push{Bit{True{}},Push{Byte{_},_}}: Unit{}
    case Push{Bit{True{}},Push{Word{_},_}}: Unit{}
    case Push{Bit{True{}},Push{Big{_},_}}: Unit{}
    case Push{Bit{True{}},Push{Long{_},_}}: Unit{}
    case Push{Bit{True{}},Push{Place{_,_,_},_}}: Unit{}
    case Push{Bit{True{}},Push{Pointer{},_}}: Unit{}
    case Push{Bit{True{}},Push{Upper{},_}}: Unit{}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}}: Unit{}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}}: Unit{}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}}: Unit{}
    case Push{Bit{True{}},Push{Low{+i},+s}}:
      (_,below) = stacked
      (_,rest) = below
      ({==},(framed,(Unit{},rest)))
    case Push{Bit{True{}},Push{Scale{_,_},_}}: Unit{}
    case Push{Bit{True{}},Push{Cell{_,_,_,_,_},_}}: Unit{}
    case Push{Bit{False{}},_}: Unit{}
    case Push{Byte{+n},Empty{}}: Unit{}
    case Push{Byte{+n},Push{Bit{_},_}}: Unit{}
    case Push{Byte{+n},Push{Byte{_},_}}: Unit{}
    case Push{Byte{+n},Push{Word{_},_}}: Unit{}
    case Push{Byte{+n},Push{Big{_},_}}: Unit{}
    case Push{Byte{+n},Push{Long{_},_}}: Unit{}
    case Push{Byte{+n},Push{Place{_,_,_},_}}: Unit{}
    case Push{Byte{+n},Push{Pointer{},_}}: Unit{}
    case Push{Byte{+n},Push{Upper{},_}}: Unit{}
    case Push{Byte{+n},Push{Head{_,_,_,_,_},_}}: Unit{}
    case Push{Byte{+n},Push{Table{_,_,_,_},_}}: Unit{}
    case Push{Byte{+n},Push{Floor{_,_,_,_},_}}: Unit{}
    case Push{Byte{+n},Push{Low{+i},+s}}:
      (_,below) = stacked
      (_,rest) = below
      scales(32n,Nat.is_lt(n,32n),n,i,env,s,memory,sp,small => count_low(n,small),{==},framed,rest)
    case Push{Byte{+n},Push{Scale{_,_},_}}: Unit{}
    case Push{Byte{+n},Push{Cell{_,_,_,_,_},_}}: Unit{}
    case Push{Word{_},_}: Unit{}
    case Push{Big{_},_}: Unit{}
    case Push{Long{_},_}: Unit{}
    case Push{Place{_,_,_},_}: Unit{}
    case Push{Pointer{},_}: Unit{}
    case Push{Upper{},_}: Unit{}
    case Push{Head{_,_,_,_,_},_}: Unit{}
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{_,_,_,_,_},_}: Unit{}

def steps_times32(s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Times32{},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{True{}},Empty{}}: Unit{}
    case Push{Bit{True{}},Push{Bit{_},_}}: Unit{}
    case Push{Bit{True{}},Push{Byte{_},_}}: Unit{}
    case Push{Bit{True{}},Push{Word{_},_}}: Unit{}
    case Push{Bit{True{}},Push{Big{_},_}}: Unit{}
    case Push{Bit{True{}},Push{Long{_},_}}: Unit{}
    case Push{Bit{True{}},Push{Place{_,_,_},_}}: Unit{}
    case Push{Bit{True{}},Push{Pointer{},_}}: Unit{}
    case Push{Bit{True{}},Push{Upper{},_}}: Unit{}
    case Push{Bit{True{}},Push{Head{_,_,_,_,_},_}}: Unit{}
    case Push{Bit{True{}},Push{Table{_,_,_,_},_}}: Unit{}
    case Push{Bit{True{}},Push{Floor{_,_,_,_},_}}: Unit{}
    case Push{Bit{True{}},Push{Low{+i},+s}}:
      (_,below) = stacked
      (_,rest) = below
      %Equal.sym(Nat,S.multiply(32n,B.low(32n,i),1n),B.low(32n,i),K.times_one(32n,i)) :
        Same(Run{env,Push{Low{i},s}},C.Run{frame(env,sp),C.Push{C.I32{_},values(s,sp)},memory,sp},memory,sp)
      ({==},(framed,(Unit{},rest)))
    case Push{Bit{True{}},Push{Scale{_,_},_}}: Unit{}
    case Push{Bit{True{}},Push{Cell{_,_,_,_,_},_}}: Unit{}
    case Push{Bit{False{}},_}: Unit{}
    case Push{Byte{+n},Empty{}}: Unit{}
    case Push{Byte{+n},Push{Bit{_},_}}: Unit{}
    case Push{Byte{+n},Push{Byte{_},_}}: Unit{}
    case Push{Byte{+n},Push{Word{_},_}}: Unit{}
    case Push{Byte{+n},Push{Big{_},_}}: Unit{}
    case Push{Byte{+n},Push{Long{_},_}}: Unit{}
    case Push{Byte{+n},Push{Place{_,_,_},_}}: Unit{}
    case Push{Byte{+n},Push{Pointer{},_}}: Unit{}
    case Push{Byte{+n},Push{Upper{},_}}: Unit{}
    case Push{Byte{+n},Push{Head{_,_,_,_,_},_}}: Unit{}
    case Push{Byte{+n},Push{Table{_,_,_,_},_}}: Unit{}
    case Push{Byte{+n},Push{Floor{_,_,_,_},_}}: Unit{}
    case Push{Byte{+n},Push{Low{+i},+s}}:
      (_,below) = stacked
      (_,rest) = below
      ({==},(framed,(Unit{},rest)))
    case Push{Byte{+n},Push{Scale{_,_},_}}: Unit{}
    case Push{Byte{+n},Push{Cell{_,_,_,_,_},_}}: Unit{}
    case Push{Word{_},_}: Unit{}
    case Push{Big{+n},Empty{}}: Unit{}
    case Push{Big{+n},Push{Bit{_},_}}: Unit{}
    case Push{Big{+n},Push{Byte{_},_}}: Unit{}
    case Push{Big{+n},Push{Word{_},_}}: Unit{}
    case Push{Big{+n},Push{Big{_},_}}: Unit{}
    case Push{Big{+n},Push{Long{_},_}}: Unit{}
    case Push{Big{+n},Push{Place{_,_,_},_}}: Unit{}
    case Push{Big{+n},Push{Pointer{},_}}: Unit{}
    case Push{Big{+n},Push{Upper{},_}}: Unit{}
    case Push{Big{+n},Push{Head{_,_,_,_,_},_}}: Unit{}
    case Push{Big{+n},Push{Table{_,_,_,_},_}}: Unit{}
    case Push{Big{+n},Push{Floor{_,_,_,_},_}}: Unit{}
    case Push{Big{+n},Push{Low{+i},+s}}:
      (_,below) = stacked
      (_,rest) = below
      ({==},(framed,(Unit{},rest)))
    case Push{Big{+n},Push{Scale{_,_},_}}: Unit{}
    case Push{Big{+n},Push{Cell{_,_,_,_,_},_}}: Unit{}
    case Push{Long{_},_}: Unit{}
    case Push{Place{_,_,_},_}: Unit{}
    case Push{Pointer{},_}: Unit{}
    case Push{Upper{},_}: Unit{}
    case Push{Head{_,_,_,_,_},_}: Unit{}
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{_,_,_,_,_},_}: Unit{}

def orders(o: Order, +a: Nat, +b: Nat, +env: C.Env, +s: C.Stack, +memory: List<&2,Nat>, +sp: Nat) ->
  {C.step(order(o),C.Push{C.I32{b},C.Push{C.I32{a},s}},env,memory,sp) == C.Run{env,C.Push{C.truth(ordered(o,a,b)),s},memory,sp} : C.Flow}:
  match o:
    case Eq32{}: {==}
    case Ne32{}: {==}
    case LtS32{}: {==}
    case GtS32{}: {==}
    case LeS32{}: {==}
    case GeS32{}: {==}
    case Lt32{}: {==}
    case Gt32{}: {==}
    case Le32{}: {==}
    case Ge32{}: {==}

def compares(+o: Order, +a: Nat, +b: Nat, +s: Stack, +env: Env, +memory: List<&2,Nat>, +sp: Nat,
             +framed: Framed(env,memory), +stacked: Stacked(s,memory)) ->
  Same(Run{env,Push{Bit{ordered(o,a,b)},s}},C.step(order(o),C.Push{C.I32{b},C.Push{C.I32{a},values(s,sp)}},frame(env,sp),memory,sp),memory,sp):
  %Equal.sym(C.Flow,C.step(order(o),C.Push{C.I32{b},C.Push{C.I32{a},values(s,sp)}},frame(env,sp),memory,sp),
    C.Run{frame(env,sp),C.Push{C.truth(ordered(o,a,b)),values(s,sp)},memory,sp},orders(o,a,b,frame(env,sp),values(s,sp),memory,sp)) :
    Same(Run{env,Push{Bit{ordered(o,a,b)},s}},_,memory,sp)
  ({==},(framed,(Unit{},stacked)))

def steps_compare(s: Stack, +o: Order, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Compare{o},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{+b},Empty{}}: Unit{}
    case Push{Bit{+b},Push{Bit{_},_}}: Unit{}
    case Push{Bit{+b},Push{Byte{+a},+s}}:
      (_,below) = stacked
      (_,rest) = below
      compares(o,a,C.bit(b),s,env,memory,sp,framed,rest)
    case Push{Bit{+b},Push{Word{+a},+s}}:
      (_,below) = stacked
      (_,rest) = below
      compares(o,a,C.bit(b),s,env,memory,sp,framed,rest)
    case Push{Bit{+b},Push{Big{_},_}}: Unit{}
    case Push{Bit{+b},Push{Long{_},_}}: Unit{}
    case Push{Bit{+b},Push{Place{_,_,_},_}}: Unit{}
    case Push{Bit{+b},Push{Pointer{},_}}: Unit{}
    case Push{Bit{+b},Push{Upper{},_}}: Unit{}
    case Push{Bit{+b},Push{Head{_,_,_,_,_},_}}: Unit{}
    case Push{Bit{+b},Push{Table{_,_,_,_},_}}: Unit{}
    case Push{Bit{+b},Push{Floor{_,_,_,_},_}}: Unit{}
    case Push{Bit{+b},Push{Low{_},_}}: Unit{}
    case Push{Bit{+b},Push{Scale{_,_},_}}: Unit{}
    case Push{Bit{+b},Push{Cell{_,_,_,_,_},_}}: Unit{}
    case Push{Byte{+b},Empty{}}: Unit{}
    case Push{Byte{+b},Push{Bit{+a},+s}}:
      (_,below) = stacked
      (_,rest) = below
      compares(o,C.bit(a),b,s,env,memory,sp,framed,rest)
    case Push{Byte{+b},Push{Byte{+a},+s}}:
      (_,below) = stacked
      (_,rest) = below
      compares(o,a,b,s,env,memory,sp,framed,rest)
    case Push{Byte{+b},Push{Word{+a},+s}}:
      (_,below) = stacked
      (_,rest) = below
      compares(o,a,b,s,env,memory,sp,framed,rest)
    case Push{Byte{+b},Push{Big{_},_}}: Unit{}
    case Push{Byte{+b},Push{Long{_},_}}: Unit{}
    case Push{Byte{+b},Push{Place{_,_,_},_}}: Unit{}
    case Push{Byte{+b},Push{Pointer{},_}}: Unit{}
    case Push{Byte{+b},Push{Upper{},_}}: Unit{}
    case Push{Byte{+b},Push{Head{_,_,_,_,_},_}}: Unit{}
    case Push{Byte{+b},Push{Table{_,_,_,_},_}}: Unit{}
    case Push{Byte{+b},Push{Floor{_,_,_,_},_}}: Unit{}
    case Push{Byte{+b},Push{Low{_},_}}: Unit{}
    case Push{Byte{+b},Push{Scale{_,_},_}}: Unit{}
    case Push{Byte{+b},Push{Cell{_,_,_,_,_},_}}: Unit{}
    case Push{Word{+b},Empty{}}: Unit{}
    case Push{Word{+b},Push{Bit{+a},+s}}:
      (_,below) = stacked
      (_,rest) = below
      compares(o,C.bit(a),b,s,env,memory,sp,framed,rest)
    case Push{Word{+b},Push{Byte{+a},+s}}:
      (_,below) = stacked
      (_,rest) = below
      compares(o,a,b,s,env,memory,sp,framed,rest)
    case Push{Word{+b},Push{Word{+a},+s}}:
      (_,below) = stacked
      (_,rest) = below
      compares(o,a,b,s,env,memory,sp,framed,rest)
    case Push{Word{+b},Push{Big{+a},+s}}:
      (_,below) = stacked
      (_,rest) = below
      compares(o,a,b,s,env,memory,sp,framed,rest)
    case Push{Word{+b},Push{Long{_},_}}: Unit{}
    case Push{Word{+b},Push{Place{_,_,_},_}}: Unit{}
    case Push{Word{+b},Push{Pointer{},_}}: Unit{}
    case Push{Word{+b},Push{Upper{},_}}: Unit{}
    case Push{Word{+b},Push{Head{_,_,_,_,_},_}}: Unit{}
    case Push{Word{+b},Push{Table{_,_,_,_},_}}: Unit{}
    case Push{Word{+b},Push{Floor{_,_,_,_},_}}: Unit{}
    case Push{Word{+b},Push{Low{_},_}}: Unit{}
    case Push{Word{+b},Push{Scale{_,_},_}}: Unit{}
    case Push{Word{+b},Push{Cell{_,_,_,_,_},_}}: Unit{}
    case Push{Big{+b},Empty{}}: Unit{}
    case Push{Big{+b},Push{Bit{_},_}}: Unit{}
    case Push{Big{+b},Push{Byte{_},_}}: Unit{}
    case Push{Big{+b},Push{Word{+a},+s}}:
      (_,below) = stacked
      (_,rest) = below
      compares(o,a,b,s,env,memory,sp,framed,rest)
    case Push{Big{+b},Push{Big{_},_}}: Unit{}
    case Push{Big{+b},Push{Long{_},_}}: Unit{}
    case Push{Big{+b},Push{Place{_,_,_},_}}: Unit{}
    case Push{Big{+b},Push{Pointer{},_}}: Unit{}
    case Push{Big{+b},Push{Upper{},_}}: Unit{}
    case Push{Big{+b},Push{Head{_,_,_,_,_},_}}: Unit{}
    case Push{Big{+b},Push{Table{_,_,_,_},_}}: Unit{}
    case Push{Big{+b},Push{Floor{_,_,_,_},_}}: Unit{}
    case Push{Big{+b},Push{Low{_},_}}: Unit{}
    case Push{Big{+b},Push{Scale{_,_},_}}: Unit{}
    case Push{Big{+b},Push{Cell{_,_,_,_,_},_}}: Unit{}
    case Push{Long{_},_}: Unit{}
    case Push{Place{_,_,_},_}: Unit{}
    case Push{Pointer{},_}: Unit{}
    case Push{Upper{},_}: Unit{}
    case Push{Head{_,_,_,_,_},_}: Unit{}
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{_,_,_,_,_},_}: Unit{}

def pointed(+at: Nat, field: Maybe<&2,M.Value>, +env: Env, +s: Stack, +memory: List<&2,Nat>, +sp: Nat,
            here: M.Found(field,at,memory), leads: Reached(field,memory), +framed: Framed(env,memory), +stacked: Stacked(s,memory)) ->
  Same(followed(field,env,s),C.load(False{},T.Four{},at,frame(env,sp),values(s,sp),memory,sp),memory,sp):
  match field:
    case None{}: Unit{}
    case Some{M.Number{M.Long{_}}}: Unit{}
    case Some{M.Number{M.Ones{_}}}: Unit{}
    case Some{M.Number{M.Small{_}}}: Unit{}
    case Some{M.Number{M.Flag{_}}}: Unit{}
    case Some{M.Other{_}}: Unit{}
    case Some{M.Part{M.Signed{_}}}: Unit{}
    case Some{M.Part{M.Unsigned{_}}}: Unit{}
    case Some{M.Part{M.Header{_,_}}}: Unit{}
    case Some{M.Part{M.Word{+x}}}:
      (_,reads) = here
      %Equal.sym(F.Access,F.load(T.Four{},at,memory),F.Loaded{x},reads) :
        Same(Run{env,Push{Word{x},s}},C.loaded(_,False{},frame(env,sp),values(s,sp),memory,sp),memory,sp)
      ({==},(framed,(Unit{},stacked)))
    case Some{M.Part{M.Array{+h,+p,+st,+cs,+xs}}}:
      (_,reads) = here
      %Equal.sym(F.Access,F.load(T.Four{},at,memory),F.Loaded{h},reads) :
        Same(Run{env,Push{Head{h,p,st,cs,xs},s}},C.loaded(_,False{},frame(env,sp),values(s,sp),memory,sp),memory,sp)
      ({==},(framed,(leads,stacked)))

def steps_word(s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Word32{},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{_},_}: Unit{}
    case Push{Byte{_},_}: Unit{}
    case Push{Word{_},_}: Unit{}
    case Push{Big{_},_}: Unit{}
    case Push{Long{_},_}: Unit{}
    case Push{Place{+a,+o,+r},+s}:
      (record,rest) = stacked
      (placed,behind) = record
      %Equal.sym(Nat,Nat.add(Nat.add(a,o),0n),Nat.add(a,o),A.right_zero(Nat.add(a,o))) :
        Same(followed(M.get(r,o),env,s),C.load(False{},T.Four{},_,frame(env,sp),values(s,sp),memory,sp),memory,sp)
      pointed(Nat.add(a,o),M.get(r,o),env,s,memory,sp,M.find(r,o,a,memory,placed),reaches(r,o,memory,behind),framed,rest)
    case Push{Pointer{},_}: Unit{}
    case Push{Upper{},_}: Unit{}
    case Push{Head{_,_,_,_,_},_}: Unit{}
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{+a,+o,+st,+cs,+ys},+s}:
      (record,rest) = stacked
      placed : M.Placed(L.row(cs,ys),a,memory) = record
      %Equal.sym(Nat,Nat.add(Nat.add(a,o),0n),Nat.add(a,o),A.right_zero(Nat.add(a,o))) :
        Same(followed(M.get(L.row(cs,ys),o),env,s),C.load(False{},T.Four{},_,frame(env,sp),values(s,sp),memory,sp),memory,sp)
      pointed(Nat.add(a,o),M.get(L.row(cs,ys),o),env,s,memory,sp,M.find(L.row(cs,ys),o,a,memory,placed),reaches(L.row(cs,ys),o,memory,leaves_row(cs,ys,memory)),framed,rest)

def steps_tag(s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Tag{},s,env,k,memory,sp):
  match s:
    case Empty{}: Unit{}
    case Push{Bit{_},_}: Unit{}
    case Push{Byte{_},_}: Unit{}
    case Push{Word{_},_}: Unit{}
    case Push{Big{_},_}: Unit{}
    case Push{Long{_},_}: Unit{}
    case Push{Place{_,_,_},_}: Unit{}
    case Push{Pointer{},_}: Unit{}
    case Push{Upper{},_}: Unit{}
    case Push{Head{+h,+p,+st,+cs,+xs},+s}:
      (header,rest) = stacked
      %Equal.sym(F.Access,F.load(T.Four{},Nat.add(h,20n),memory),F.Loaded{0n},
          tag_word(h,p,S.rows(xs),memory,headed(h,p,st,cs,xs,memory,header))) :
        Same(Run{env,Push{Bit{False{}},s}},C.loaded(_,False{},frame(env,sp),values(s,sp),memory,sp),memory,sp)
      ({==},(framed,(Unit{},rest)))
    case Push{Table{_,_,_,_},_}: Unit{}
    case Push{Floor{_,_,_,_},_}: Unit{}
    case Push{Low{_},_}: Unit{}
    case Push{Scale{_,_},_}: Unit{}
    case Push{Cell{_,_,_,_,_},_}: Unit{}

def steps_constant(c: Constant, +s: Stack, +env: Env, +k: Knobs, +memory: List<&2,Nat>, +sp: Nat,
                   +framed: Framed(env,memory), +stacked: Stacked(s,memory)) -> Steps(Literal{c},s,env,k,memory,sp):
  match c:
    case No{}: ({==},(framed,(Unit{},stacked)))
    case Yes{}: ({==},(framed,(Unit{},stacked)))
    case Small{_}: ({==},(framed,(Unit{},stacked)))
    case Large{_}: ({==},(framed,(Unit{},stacked)))
    case Wide{_}: ({==},(framed,(Unit{},stacked)))
    case Count{}: ({==},(framed,(Unit{},stacked)))
    case Aliases{}: ({==},(framed,(Unit{},stacked)))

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
    case Wrap{}: steps_wrap(s,env,k,memory,sp,room,framed,stacked)
    case Widen{}: steps_widen(s,env,k,memory,sp,room,framed,stacked)
    case Shift64{}: steps_shift64(s,env,k,memory,sp,room,framed,stacked)
    case Shift32{}: steps_shift32(s,env,k,memory,sp,room,framed,stacked)
    case Times32{}: steps_times32(s,env,k,memory,sp,room,framed,stacked)
    case Word32{}: steps_word(s,env,k,memory,sp,room,framed,stacked)
    case Tag{}: steps_tag(s,env,k,memory,sp,room,framed,stacked)
    case Restore{}: steps_restore(s,env,k,memory,sp,room,framed,stacked)
    case Compare{+o}: steps_compare(s,o,env,k,memory,sp,room,framed,stacked)
    case Abort{_}: Unit{}
    case Dead{_}: Unit{}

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
  Same(f,C.run(1n+z,W.End{},c),memory,sp):
  match f:
    case Run{+env,+s}:
      (here,rest) = same
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(s,sp),memory,sp},here) : Same(Run{env,s},C.run(1n+z,W.End{},_),memory,sp)
      ({==},rest)
    case Jump{+d,+env}:
      (here,rest) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(1n+z,W.End{},_),memory,sp)
      ({==},rest)
    case Fork{b,+l,+r}:
      either(b,l,r,l,r,c,C.run(1n+z,W.End{},c),memory,sp,same,x => finishes(l,c,z,memory,sp,x),x => finishes(r,c,z,memory,sp,x))
    case Trap{}: Unit{}
    case Other{_}: Unit{}

# The rounds of a loop on bytes, which starts with an empty stack.
def round_bytes(+b: W.Code, +z: Nat, +env: C.Env, +memory: List<&2,Nat>, +sp: Nat) -> C.Flow:
  +first = C.run(1n+z,b,C.Run{env,C.Empty{},memory,sp})
  C.ended(first,C.run(z,W.Loop{b,W.End{}},C.repeated(first,C.Empty{})),C.leave(first,C.Empty{}))

# The fuel allows as many rounds as the model.
def Enough(k: Knobs, +z: Nat) -> Data:
  match k:
    case Knobs{_,limit,_,_,_}: {Nat.is_le(limit,1n+z) == True{} : Bool}

def carries_by(~turn: @+n:Nat -> @+bound:Maybe<&2,Nat> -> @+b:Code -> @+env:Env -> @+k:Knobs -> Flow,
    ~ok: @+n:Nat -> @+bound:Maybe<&2,Nat> -> @+b:Code -> @+env:Env -> @+k:Knobs -> @+z:Nat -> @+memory:List<&2,Nat> -> @+sp:Nat ->
        @+w:Nat -> @+full:{w == 32n : Nat} -> @+room:Room(w,memory) -> @+low:Enough(k,z) -> @+framed:Framed(env,memory) ->
        Same(turn(n,bound,b,env,k),round_bytes(code(b),z,frame(env,sp),memory,sp),memory,sp),
    p: Code, f: Flow, +c: C.Flow, +k: Knobs, +z: Nat, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
    same: Same(f,c,memory,sp), +low: Enough(k,z)) -> Same(run_by(~turn,p,f,k),C.run(1n+z,code(p),c),memory,sp):
  match p f:
    case End{} Run{+env,+s}: finishes(Run{env,s},c,z,memory,sp,same)
    case End{} Jump{+d,+env}: finishes(Jump{d,env},c,z,memory,sp,same)
    case End{} Fork{+q,+l,+r}: finishes(Fork{q,l,r},c,z,memory,sp,same)
    case Do{+op,+p} Run{+env,+s}:
      (here,rest) = same
      (+framed,tops) = rest
      +stacked : Stacked(s,memory) = tops
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(s,sp),memory,sp},here) :
        Same(run_by(~turn,Do{op,p},Run{env,s},k),C.run(1n+z,code(Do{op,p}),_),memory,sp)
      carries_by(~turn,~ok,p,step(op,s,env,k),
        C.step(instruction(op),values(s,sp),frame(env,sp),memory,sp),k,z,memory,sp,room,
        steps(op,s,env,k,memory,sp,room,framed,stacked),low)
    case Block{+b,+p} Run{+env,+s}:
      (here,rest) = same
      (+framed,tops) = rest
      +stacked : Stacked(s,memory) = tops
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(s,sp),memory,sp},here) :
        Same(run_by(~turn,Block{b,p},Run{env,s},k),C.run(1n+z,code(Block{b,p}),_),memory,sp)
      carries_by(~turn,~ok,p,restore(leave(run_by(~turn,b,Run{env,Empty{}},k)),s),
        C.leave(C.run(1n+z,code(b),C.Run{frame(env,sp),C.Empty{},memory,sp}),values(s,sp)),k,z,memory,sp,room,
        closes(run_by(~turn,b,Run{env,Empty{}},k),C.run(1n+z,code(b),C.Run{frame(env,sp),C.Empty{},memory,sp}),s,memory,sp,carries_by(~turn,~ok,b,Run{env,Empty{}},C.Run{frame(env,sp),C.Empty{},memory,sp},k,z,memory,sp,room,({==},(framed,Unit{})),low),stacked),low)
    case If32{+y,+n,+p} Run{+env,Push{Bit{+q},+s}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(s,memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Bit{q},s},sp),memory,sp},here) :
        Same(run_by(~turn,If32{y,n,p},Run{env,Push{Bit{q},s}},k),C.run(1n+z,code(If32{y,n,p}),_),memory,sp)
      carries_by(~turn,~ok,p,joined(Fork{q,run_by(~turn,y,Run{env,s},k),run_by(~turn,n,Run{env,s},k)},s),
        C.joined(C.branch(C.bit(q),C.run(1n+z,code(y),C.Run{frame(env,sp),values(s,sp),memory,sp}),C.run(1n+z,code(n),C.Run{frame(env,sp),values(s,sp),memory,sp})),values(s,sp)),k,z,memory,sp,room,
        rejoins(Fork{q,run_by(~turn,y,Run{env,s},k),run_by(~turn,n,Run{env,s},k)},s,C.branch(C.bit(q),C.run(1n+z,code(y),C.Run{frame(env,sp),values(s,sp),memory,sp}),C.run(1n+z,code(n),C.Run{frame(env,sp),values(s,sp),memory,sp})),memory,sp,
          branches(q,run_by(~turn,y,Run{env,s},k),run_by(~turn,n,Run{env,s},k),C.run(1n+z,code(y),C.Run{frame(env,sp),values(s,sp),memory,sp}),C.run(1n+z,code(n),C.Run{frame(env,sp),values(s,sp),memory,sp}),memory,sp,
            carries_by(~turn,~ok,y,Run{env,s},C.Run{frame(env,sp),values(s,sp),memory,sp},k,z,memory,sp,room,({==},(framed,below)),low),carries_by(~turn,~ok,n,Run{env,s},C.Run{frame(env,sp),values(s,sp),memory,sp},k,z,memory,sp,room,({==},(framed,below)),low))),low)
    case If32{+y,+n,+p} Run{_,Empty{}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Byte{_},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Word{_},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Big{_},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Long{_},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Place{_,_,_},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Pointer{},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Upper{},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Head{_,_,_,_,_},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Table{_,_,_,_},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Floor{_,_,_,_},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Low{_},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Scale{_,_},_}}: Unit{}
    case If32{+y,+n,+p} Run{_,Push{Cell{_,_,_,_,_},_}}: Unit{}
    case If64{+y,+n,+p} Run{+env,Push{Bit{+q},+s}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(s,memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Bit{q},s},sp),memory,sp},here) :
        Same(run_by(~turn,If64{y,n,p},Run{env,Push{Bit{q},s}},k),C.run(1n+z,code(If64{y,n,p}),_),memory,sp)
      carries_by(~turn,~ok,p,joined(Fork{q,run_by(~turn,y,Run{env,s},k),run_by(~turn,n,Run{env,s},k)},s),
        C.joined(C.branch(C.bit(q),C.run(1n+z,code(y),C.Run{frame(env,sp),values(s,sp),memory,sp}),C.run(1n+z,code(n),C.Run{frame(env,sp),values(s,sp),memory,sp})),values(s,sp)),k,z,memory,sp,room,
        rejoins(Fork{q,run_by(~turn,y,Run{env,s},k),run_by(~turn,n,Run{env,s},k)},s,C.branch(C.bit(q),C.run(1n+z,code(y),C.Run{frame(env,sp),values(s,sp),memory,sp}),C.run(1n+z,code(n),C.Run{frame(env,sp),values(s,sp),memory,sp})),memory,sp,
          branches(q,run_by(~turn,y,Run{env,s},k),run_by(~turn,n,Run{env,s},k),C.run(1n+z,code(y),C.Run{frame(env,sp),values(s,sp),memory,sp}),C.run(1n+z,code(n),C.Run{frame(env,sp),values(s,sp),memory,sp}),memory,sp,
            carries_by(~turn,~ok,y,Run{env,s},C.Run{frame(env,sp),values(s,sp),memory,sp},k,z,memory,sp,room,({==},(framed,below)),low),carries_by(~turn,~ok,n,Run{env,s},C.Run{frame(env,sp),values(s,sp),memory,sp},k,z,memory,sp,room,({==},(framed,below)),low))),low)
    case If64{+y,+n,+p} Run{_,Empty{}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Byte{_},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Word{_},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Big{_},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Long{_},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Place{_,_,_},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Pointer{},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Upper{},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Head{_,_,_,_,_},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Table{_,_,_,_},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Floor{_,_,_,_},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Low{_},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Scale{_,_},_}}: Unit{}
    case If64{+y,+n,+p} Run{_,Push{Cell{_,_,_,_,_},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{+env,Push{Bit{+q},+s}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(s,memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Bit{q},s},sp),memory,sp},here) :
        Same(run_by(~turn,IfElse{y,n,p},Run{env,Push{Bit{q},s}},k),C.run(1n+z,code(IfElse{y,n,p}),_),memory,sp)
      carries_by(~turn,~ok,p,restore(leave(Fork{q,run_by(~turn,y,Run{env,Empty{}},k),run_by(~turn,n,Run{env,Empty{}},k)}),s),
        C.leave(C.branch(C.bit(q),C.run(1n+z,code(y),C.Run{frame(env,sp),C.Empty{},memory,sp}),C.run(1n+z,code(n),C.Run{frame(env,sp),C.Empty{},memory,sp})),values(s,sp)),k,z,memory,sp,room,
        closes(Fork{q,run_by(~turn,y,Run{env,Empty{}},k),run_by(~turn,n,Run{env,Empty{}},k)},C.branch(C.bit(q),C.run(1n+z,code(y),C.Run{frame(env,sp),C.Empty{},memory,sp}),C.run(1n+z,code(n),C.Run{frame(env,sp),C.Empty{},memory,sp})),s,memory,sp,
          branches(q,run_by(~turn,y,Run{env,Empty{}},k),run_by(~turn,n,Run{env,Empty{}},k),C.run(1n+z,code(y),C.Run{frame(env,sp),C.Empty{},memory,sp}),C.run(1n+z,code(n),C.Run{frame(env,sp),C.Empty{},memory,sp}),memory,sp,
            carries_by(~turn,~ok,y,Run{env,Empty{}},C.Run{frame(env,sp),C.Empty{},memory,sp},k,z,memory,sp,room,({==},(framed,Unit{})),low),carries_by(~turn,~ok,n,Run{env,Empty{}},C.Run{frame(env,sp),C.Empty{},memory,sp},k,z,memory,sp,room,({==},(framed,Unit{})),low)),below),low)
    case IfElse{+y,+n,+p} Run{_,Empty{}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Byte{_},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Word{_},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Big{_},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Long{_},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Place{_,_,_},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Pointer{},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Upper{},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Head{_,_,_,_,_},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Table{_,_,_,_},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Floor{_,_,_,_},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Low{_},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Scale{_,_},_}}: Unit{}
    case IfElse{+y,+n,+p} Run{_,Push{Cell{_,_,_,_,_},_}}: Unit{}
    case IfVoid{+y,+p} Run{+env,Push{Bit{+q},+s}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(s,memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Bit{q},s},sp),memory,sp},here) :
        Same(run_by(~turn,IfVoid{y,p},Run{env,Push{Bit{q},s}},k),C.run(1n+z,code(IfVoid{y,p}),_),memory,sp)
      carries_by(~turn,~ok,p,restore(leave(Fork{q,run_by(~turn,y,Run{env,Empty{}},k),Run{env,Empty{}}}),s),
        C.leave(C.branch(C.bit(q),C.run(1n+z,code(y),C.Run{frame(env,sp),C.Empty{},memory,sp}),C.Run{frame(env,sp),C.Empty{},memory,sp}),values(s,sp)),k,z,memory,sp,room,
        closes(Fork{q,run_by(~turn,y,Run{env,Empty{}},k),Run{env,Empty{}}},C.branch(C.bit(q),C.run(1n+z,code(y),C.Run{frame(env,sp),C.Empty{},memory,sp}),C.Run{frame(env,sp),C.Empty{},memory,sp}),s,memory,sp,
          branches(q,run_by(~turn,y,Run{env,Empty{}},k),Run{env,Empty{}},C.run(1n+z,code(y),C.Run{frame(env,sp),C.Empty{},memory,sp}),C.Run{frame(env,sp),C.Empty{},memory,sp},memory,sp,
            carries_by(~turn,~ok,y,Run{env,Empty{}},C.Run{frame(env,sp),C.Empty{},memory,sp},k,z,memory,sp,room,({==},(framed,Unit{})),low),({==},(framed,Unit{}))),below),low)
    case IfVoid{+y,+p} Run{_,Empty{}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Byte{_},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Word{_},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Big{_},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Long{_},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Place{_,_,_},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Pointer{},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Upper{},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Head{_,_,_,_,_},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Table{_,_,_,_},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Floor{_,_,_,_},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Low{_},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Scale{_,_},_}}: Unit{}
    case IfVoid{+y,+p} Run{_,Push{Cell{_,_,_,_,_},_}}: Unit{}
    case Call{+i,+n,+b,+p} Run{+env,+s}:
      (here,rest) = same
      (+framed,tops) = rest
      +stacked : Stacked(s,memory) = tops
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(s,sp),memory,sp},here) :
        Same(run_by(~turn,Call{i,n,b,p},Run{env,s},k),C.run(1n+z,code(Call{i,n,b,p}),_),memory,sp)
      %Equal.sym(C.Stack,C.dropped(n,values(s,sp)),values(pending(n,s),sp),drops(n,s,sp)) :
        Same(run_by(~turn,p,restore(resume(run_by(~turn,b,enter(n,s,Base{}),k),env),pending(n,s)),k),
          C.run(1n+z,code(p),C.back(C.run(1n+z,code(b),C.enter(n,values(s,sp),C.Base{},memory,sp)),frame(env,sp),_)),memory,sp)
      carries_by(~turn,~ok,p,restore(resume(run_by(~turn,b,enter(n,s,Base{}),k),env),pending(n,s)),
        C.back(C.run(1n+z,code(b),C.enter(n,values(s,sp),C.Base{},memory,sp)),frame(env,sp),values(pending(n,s),sp)),k,z,memory,sp,room,
        goes_back(run_by(~turn,b,enter(n,s,Base{}),k),C.run(1n+z,code(b),C.enter(n,values(s,sp),C.Base{},memory,sp)),env,pending(n,s),memory,sp,
          carries_by(~turn,~ok,b,enter(n,s,Base{}),C.enter(n,values(s,sp),C.Base{},memory,sp),k,z,memory,sp,room,enters_bytes(n,s,Base{},memory,sp,Unit{},stacked),low),framed,left_stacked(n,s,memory,stacked)),low)
    case Resolve{+i,+p} Run{+env,Push{Bit{+q},Push{Place{+a,+o,+r},+s}}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(Push{Place{a,o,r},s},memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Bit{q},Push{Place{a,o,r},s}},sp),memory,sp},here) :
        Same(run_by(~turn,Resolve{i,p},Run{env,Push{Bit{q},Push{Place{a,o,r},s}}},k),C.run(1n+z,code(Resolve{i,p}),_),memory,sp)
      carries_by(~turn,~ok,p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},
        C.Run{frame(env,sp),values(Push{Place{a,o,r},s},sp),memory,sp},k,z,memory,sp,room,
        ({==},(framed,below)),low)
    case Resolve{+i,+p} Run{+env,Push{Bit{+q},Push{Head{+h,+b,+st,+cs,+xs},+s}}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(Push{Head{h,b,st,cs,xs},s},memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Bit{q},Push{Head{h,b,st,cs,xs},s}},sp),memory,sp},here) :
        Same(run_by(~turn,Resolve{i,p},Run{env,Push{Bit{q},Push{Head{h,b,st,cs,xs},s}}},k),C.run(1n+z,code(Resolve{i,p}),_),memory,sp)
      carries_by(~turn,~ok,p,Fork{True{},Run{env,Push{Head{h,b,st,cs,xs},s}},Trap{}},
        C.Run{frame(env,sp),values(Push{Head{h,b,st,cs,xs},s},sp),memory,sp},k,z,memory,sp,room,
        ({==},(framed,below)),low)
    case Resolve{+i,+p} Run{+env,Push{Bit{+q},Push{Cell{+a,+o,+st,+cs,+ys},+s}}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(Push{Cell{a,o,st,cs,ys},s},memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Bit{q},Push{Cell{a,o,st,cs,ys},s}},sp),memory,sp},here) :
        Same(run_by(~turn,Resolve{i,p},Run{env,Push{Bit{q},Push{Cell{a,o,st,cs,ys},s}}},k),C.run(1n+z,code(Resolve{i,p}),_),memory,sp)
      carries_by(~turn,~ok,p,Fork{True{},Run{env,Push{Cell{a,o,st,cs,ys},s}},Trap{}},
        C.Run{frame(env,sp),values(Push{Cell{a,o,st,cs,ys},s},sp),memory,sp},k,z,memory,sp,room,
        ({==},(framed,below)),low)
    case Resolve{+i,+p} Run{_,Push{Bit{_},Empty{}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Bit{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Byte{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Word{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Big{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Long{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Pointer{},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Upper{},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Table{_,_,_,_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Floor{_,_,_,_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Low{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Bit{_},Push{Scale{_,_},_}}}: Unit{}
    case Resolve{+i,+p} Run{+env,Push{Byte{+q},Push{Place{+a,+o,+r},+s}}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(Push{Place{a,o,r},s},memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Byte{q},Push{Place{a,o,r},s}},sp),memory,sp},here) :
        Same(run_by(~turn,Resolve{i,p},Run{env,Push{Byte{q},Push{Place{a,o,r},s}}},k),C.run(1n+z,code(Resolve{i,p}),_),memory,sp)
      carries_by(~turn,~ok,p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},
        C.Run{frame(env,sp),values(Push{Place{a,o,r},s},sp),memory,sp},k,z,memory,sp,room,
        ({==},(framed,below)),low)
    case Resolve{+i,+p} Run{+env,Push{Byte{+q},Push{Head{+h,+b,+st,+cs,+xs},+s}}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(Push{Head{h,b,st,cs,xs},s},memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Byte{q},Push{Head{h,b,st,cs,xs},s}},sp),memory,sp},here) :
        Same(run_by(~turn,Resolve{i,p},Run{env,Push{Byte{q},Push{Head{h,b,st,cs,xs},s}}},k),C.run(1n+z,code(Resolve{i,p}),_),memory,sp)
      carries_by(~turn,~ok,p,Fork{True{},Run{env,Push{Head{h,b,st,cs,xs},s}},Trap{}},
        C.Run{frame(env,sp),values(Push{Head{h,b,st,cs,xs},s},sp),memory,sp},k,z,memory,sp,room,
        ({==},(framed,below)),low)
    case Resolve{+i,+p} Run{+env,Push{Byte{+q},Push{Cell{+a,+o,+st,+cs,+ys},+s}}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(Push{Cell{a,o,st,cs,ys},s},memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Byte{q},Push{Cell{a,o,st,cs,ys},s}},sp),memory,sp},here) :
        Same(run_by(~turn,Resolve{i,p},Run{env,Push{Byte{q},Push{Cell{a,o,st,cs,ys},s}}},k),C.run(1n+z,code(Resolve{i,p}),_),memory,sp)
      carries_by(~turn,~ok,p,Fork{True{},Run{env,Push{Cell{a,o,st,cs,ys},s}},Trap{}},
        C.Run{frame(env,sp),values(Push{Cell{a,o,st,cs,ys},s},sp),memory,sp},k,z,memory,sp,room,
        ({==},(framed,below)),low)
    case Resolve{+i,+p} Run{_,Push{Byte{_},Empty{}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Bit{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Byte{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Word{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Big{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Long{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Pointer{},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Upper{},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Table{_,_,_,_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Floor{_,_,_,_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Low{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Byte{_},Push{Scale{_,_},_}}}: Unit{}
    case Resolve{+i,+p} Run{+env,Push{Big{+q},Push{Place{+a,+o,+r},+s}}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(Push{Place{a,o,r},s},memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Big{q},Push{Place{a,o,r},s}},sp),memory,sp},here) :
        Same(run_by(~turn,Resolve{i,p},Run{env,Push{Big{q},Push{Place{a,o,r},s}}},k),C.run(1n+z,code(Resolve{i,p}),_),memory,sp)
      carries_by(~turn,~ok,p,Fork{True{},Run{env,Push{Place{a,o,r},s}},Trap{}},
        C.Run{frame(env,sp),values(Push{Place{a,o,r},s},sp),memory,sp},k,z,memory,sp,room,
        ({==},(framed,below)),low)
    case Resolve{+i,+p} Run{+env,Push{Big{+q},Push{Head{+h,+b,+st,+cs,+xs},+s}}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(Push{Head{h,b,st,cs,xs},s},memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Big{q},Push{Head{h,b,st,cs,xs},s}},sp),memory,sp},here) :
        Same(run_by(~turn,Resolve{i,p},Run{env,Push{Big{q},Push{Head{h,b,st,cs,xs},s}}},k),C.run(1n+z,code(Resolve{i,p}),_),memory,sp)
      carries_by(~turn,~ok,p,Fork{True{},Run{env,Push{Head{h,b,st,cs,xs},s}},Trap{}},
        C.Run{frame(env,sp),values(Push{Head{h,b,st,cs,xs},s},sp),memory,sp},k,z,memory,sp,room,
        ({==},(framed,below)),low)
    case Resolve{+i,+p} Run{+env,Push{Big{+q},Push{Cell{+a,+o,+st,+cs,+ys},+s}}}:
      (here,rest) = same
      (+framed,tops) = rest
      (_,tail) = tops
      +below : Stacked(Push{Cell{a,o,st,cs,ys},s},memory) = tail
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(Push{Big{q},Push{Cell{a,o,st,cs,ys},s}},sp),memory,sp},here) :
        Same(run_by(~turn,Resolve{i,p},Run{env,Push{Big{q},Push{Cell{a,o,st,cs,ys},s}}},k),C.run(1n+z,code(Resolve{i,p}),_),memory,sp)
      carries_by(~turn,~ok,p,Fork{True{},Run{env,Push{Cell{a,o,st,cs,ys},s}},Trap{}},
        C.Run{frame(env,sp),values(Push{Cell{a,o,st,cs,ys},s},sp),memory,sp},k,z,memory,sp,room,
        ({==},(framed,below)),low)
    case Resolve{+i,+p} Run{_,Push{Big{_},Empty{}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Bit{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Byte{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Word{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Big{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Long{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Pointer{},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Upper{},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Table{_,_,_,_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Floor{_,_,_,_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Low{_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Big{_},Push{Scale{_,_},_}}}: Unit{}
    case Resolve{+i,+p} Run{_,Empty{}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Word{_},_}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Long{_},_}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Place{_,_,_},_}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Pointer{},_}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Upper{},_}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Head{_,_,_,_,_},_}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Table{_,_,_,_},_}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Floor{_,_,_,_},_}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Low{_},_}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Scale{_,_},_}}: Unit{}
    case Resolve{+i,+p} Run{_,Push{Cell{_,_,_,_,_},_}}: Unit{}
    case End{} Trap{}: Unit{}
    case End{} Other{_}: Unit{}
    case Loop{+n,+bound,+b,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(1n+z,code(Loop{n,bound,b,p}),_),memory,sp)
      ({==},framed)
    case Loop{+n,+bound,+b,+p} Fork{+q,+l,+r}:
      either(q,l,r,run_by(~turn,Loop{n,bound,b,p},l,k),run_by(~turn,Loop{n,bound,b,p},r,k),c,C.run(1n+z,code(Loop{n,bound,b,p}),c),memory,sp,same,
        x => carries_by(~turn,~ok,Loop{n,bound,b,p},l,c,k,z,memory,sp,room,x,low),x => carries_by(~turn,~ok,Loop{n,bound,b,p},r,c,k,z,memory,sp,room,x,low))
    case Loop{+n,+bound,+b,+p} Trap{}: Unit{}
    case Loop{+n,+bound,+b,+p} Other{_}: Unit{}
    case Do{+op,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(1n+z,code(Do{op,p}),_),memory,sp)
      ({==},framed)
    case Do{+op,+p} Fork{+q,+l,+r}:
      either(q,l,r,run_by(~turn,Do{op,p},l,k),run_by(~turn,Do{op,p},r,k),c,C.run(1n+z,code(Do{op,p}),c),memory,sp,same,
        x => carries_by(~turn,~ok,Do{op,p},l,c,k,z,memory,sp,room,x,low),x => carries_by(~turn,~ok,Do{op,p},r,c,k,z,memory,sp,room,x,low))
    case Do{+op,+p} Trap{}: Unit{}
    case Do{+op,+p} Other{_}: Unit{}
    case Block{+b,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(1n+z,code(Block{b,p}),_),memory,sp)
      ({==},framed)
    case Block{+b,+p} Fork{+q,+l,+r}:
      either(q,l,r,run_by(~turn,Block{b,p},l,k),run_by(~turn,Block{b,p},r,k),c,C.run(1n+z,code(Block{b,p}),c),memory,sp,same,
        x => carries_by(~turn,~ok,Block{b,p},l,c,k,z,memory,sp,room,x,low),x => carries_by(~turn,~ok,Block{b,p},r,c,k,z,memory,sp,room,x,low))
    case Block{+b,+p} Trap{}: Unit{}
    case Block{+b,+p} Other{_}: Unit{}
    case If32{+y,+n,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(1n+z,code(If32{y,n,p}),_),memory,sp)
      ({==},framed)
    case If32{+y,+n,+p} Fork{+q,+l,+r}:
      either(q,l,r,run_by(~turn,If32{y,n,p},l,k),run_by(~turn,If32{y,n,p},r,k),c,C.run(1n+z,code(If32{y,n,p}),c),memory,sp,same,
        x => carries_by(~turn,~ok,If32{y,n,p},l,c,k,z,memory,sp,room,x,low),x => carries_by(~turn,~ok,If32{y,n,p},r,c,k,z,memory,sp,room,x,low))
    case If32{+y,+n,+p} Trap{}: Unit{}
    case If32{+y,+n,+p} Other{_}: Unit{}
    case If64{+y,+n,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(1n+z,code(If64{y,n,p}),_),memory,sp)
      ({==},framed)
    case If64{+y,+n,+p} Fork{+q,+l,+r}:
      either(q,l,r,run_by(~turn,If64{y,n,p},l,k),run_by(~turn,If64{y,n,p},r,k),c,C.run(1n+z,code(If64{y,n,p}),c),memory,sp,same,
        x => carries_by(~turn,~ok,If64{y,n,p},l,c,k,z,memory,sp,room,x,low),x => carries_by(~turn,~ok,If64{y,n,p},r,c,k,z,memory,sp,room,x,low))
    case If64{+y,+n,+p} Trap{}: Unit{}
    case If64{+y,+n,+p} Other{_}: Unit{}
    case IfElse{+y,+n,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(1n+z,code(IfElse{y,n,p}),_),memory,sp)
      ({==},framed)
    case IfElse{+y,+n,+p} Fork{+q,+l,+r}:
      either(q,l,r,run_by(~turn,IfElse{y,n,p},l,k),run_by(~turn,IfElse{y,n,p},r,k),c,C.run(1n+z,code(IfElse{y,n,p}),c),memory,sp,same,
        x => carries_by(~turn,~ok,IfElse{y,n,p},l,c,k,z,memory,sp,room,x,low),x => carries_by(~turn,~ok,IfElse{y,n,p},r,c,k,z,memory,sp,room,x,low))
    case IfElse{+y,+n,+p} Trap{}: Unit{}
    case IfElse{+y,+n,+p} Other{_}: Unit{}
    case IfVoid{+y,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(1n+z,code(IfVoid{y,p}),_),memory,sp)
      ({==},framed)
    case IfVoid{+y,+p} Fork{+q,+l,+r}:
      either(q,l,r,run_by(~turn,IfVoid{y,p},l,k),run_by(~turn,IfVoid{y,p},r,k),c,C.run(1n+z,code(IfVoid{y,p}),c),memory,sp,same,
        x => carries_by(~turn,~ok,IfVoid{y,p},l,c,k,z,memory,sp,room,x,low),x => carries_by(~turn,~ok,IfVoid{y,p},r,c,k,z,memory,sp,room,x,low))
    case IfVoid{+y,+p} Trap{}: Unit{}
    case IfVoid{+y,+p} Other{_}: Unit{}
    case Call{+i,+n,+b,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(1n+z,code(Call{i,n,b,p}),_),memory,sp)
      ({==},framed)
    case Call{+i,+n,+b,+p} Fork{+q,+l,+r}:
      either(q,l,r,run_by(~turn,Call{i,n,b,p},l,k),run_by(~turn,Call{i,n,b,p},r,k),c,C.run(1n+z,code(Call{i,n,b,p}),c),memory,sp,same,
        x => carries_by(~turn,~ok,Call{i,n,b,p},l,c,k,z,memory,sp,room,x,low),x => carries_by(~turn,~ok,Call{i,n,b,p},r,c,k,z,memory,sp,room,x,low))
    case Call{+i,+n,+b,+p} Trap{}: Unit{}
    case Call{+i,+n,+b,+p} Other{_}: Unit{}
    case Resolve{+i,+p} Jump{+d,+env}:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{d,frame(env,sp),memory,sp},here) : Same(Jump{d,env},C.run(1n+z,code(Resolve{i,p}),_),memory,sp)
      ({==},framed)
    case Resolve{+i,+p} Fork{+q,+l,+r}:
      either(q,l,r,run_by(~turn,Resolve{i,p},l,k),run_by(~turn,Resolve{i,p},r,k),c,C.run(1n+z,code(Resolve{i,p}),c),memory,sp,same,
        x => carries_by(~turn,~ok,Resolve{i,p},l,c,k,z,memory,sp,room,x,low),x => carries_by(~turn,~ok,Resolve{i,p},r,c,k,z,memory,sp,room,x,low))
    case Resolve{+i,+p} Trap{}: Unit{}
    case Resolve{+i,+p} Other{_}: Unit{}
    case Loop{+n,+bound,+b,+p} Run{+env,Empty{}}:
      (here,rest) = same
      (+framed,_) = rest
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),C.Empty{},memory,sp},here) :
        Same(run_by(~turn,Loop{n,bound,b,p},Run{env,Empty{}},k),C.run(1n+z,code(Loop{n,bound,b,p}),_),memory,sp)
      carries_by(~turn,~ok,p,turn(n,bound,b,env,k),round_bytes(code(b),z,frame(env,sp),memory,sp),k,z,memory,sp,room,
        ok(n,bound,b,env,k,z,memory,sp,32n,{==},room,low,framed),low)
    case Loop{+n,+bound,+b,+p} Run{+env,Push{_,_}}: Unit{}

def never_carries(+n: Nat, +bound: Maybe<&2,Nat>, +b: Code, +env: Env, +k: Knobs, +z: Nat, +memory: List<&2,Nat>, +sp: Nat,
                  +w: Nat, +full: {w == 32n : Nat}, +room: Room(w,memory), +low: Enough(k,z), +framed: Framed(env,memory)) ->
  Same(never(n,bound,b,env,k),round_bytes(code(b),z,frame(env,sp),memory,sp),memory,sp):
  Unit{}

def wide_room(+w: Nat, +memory: List<&2,Nat>, room: Room(w,memory), full: {w == 32n : Nat}) -> Room(32n,memory):
  %full : Room(_,memory)
  room

def bare_bytes(s: C.Stack) -> {C.append(s,C.Empty{}) == s : C.Stack}:
  match s:
    case C.Empty{}: {==}
    case C.Push{+v,+rest}:
      %bare_bytes(rest) : {C.Push{v,C.append(rest,C.Empty{})} == C.Push{v,_} : C.Stack}
      {==}

# The rounds after a run f of the body, which is c on bytes.
def rounds_carry(q: Nat, f: Flow, +c: C.Flow, x: Nat, +n: Nat, +b: Code, +m: Nat, +memory: List<&2,Nat>, +sp: Nat,
                 +w: Nat, +full: {w == 32n : Nat}, +room: Room(w,memory), same: Same(f,c,memory,sp), low: {Nat.is_le(q,x) == True{} : Bool}) ->
  Same(turns(q,f,n,b,m),C.ended(c,C.run(x,W.Loop{code(b),W.End{}},C.repeated(c,C.Empty{})),C.leave(c,C.Empty{})),memory,sp):
  match q f x:
    case +q Fork{d,+l,+r} +x:
      +low = low
      either(d,l,r,turns(q,l,n,b,m),turns(q,r,n,b,m),c,
        C.ended(c,C.run(x,W.Loop{code(b),W.End{}},C.repeated(c,C.Empty{})),C.leave(c,C.Empty{})),memory,sp,same,
        y => rounds_carry(q,l,c,x,n,b,m,memory,sp,w,full,room,y,low),y => rounds_carry(q,r,c,x,n,b,m,memory,sp,w,full,room,y,low))
    case 0n Jump{0n,_} _: Unit{}
    case 1n+q Jump{0n,+env} 0n:
      Empty.absurd(Same(turns(1n+q,Jump{0n,env},n,b,m),
        C.ended(c,C.run(0n,W.Loop{code(b),W.End{}},C.repeated(c,C.Empty{})),C.leave(c,C.Empty{})),memory,sp),F.no(low))
    case 1n+ +q Jump{0n,+env} 1n+ +x:
      (here,+framed) = same
      %Equal.sym(C.Flow,c,C.Jump{0n,frame(env,sp),memory,sp},here) :
        Same(turns(1n+q,Jump{0n,env},n,b,m),C.ended(_,C.run(1n+x,W.Loop{code(b),W.End{}},C.repeated(_,C.Empty{})),C.leave(_,C.Empty{})),memory,sp)
      finishes(turns(q,run_by(~never,b,Run{Again{n,env},Empty{}},round_knobs(m)),n,b,m),round_bytes(code(b),x,frame(env,sp),memory,sp),x,memory,sp,
      rounds_carry(q,run_by(~never,b,Run{Again{n,env},Empty{}},round_knobs(m)),C.run(1n+x,code(b),C.Run{frame(env,sp),C.Empty{},memory,sp}),
        x,n,b,m,memory,sp,w,full,room,
        carries_by(~never,~never_carries,b,Run{Again{n,env},Empty{}},C.Run{frame(env,sp),C.Empty{},memory,sp},round_knobs(m),x,memory,sp,wide_room(w,memory,room,full),
          ({==},(framed,Unit{})),{==}),low))
    case +q Jump{1n+ +d,+env} +x:
      (here,framed) = same
      %Equal.sym(C.Flow,c,C.Jump{1n+d,frame(env,sp),memory,sp},here) :
        Same(Jump{d,env},C.ended(_,C.run(x,W.Loop{code(b),W.End{}},C.repeated(_,C.Empty{})),C.leave(_,C.Empty{})),memory,sp)
      ({==},framed)
    case +q Run{+env,+s} +x:
      (here,rest) = same
      %Equal.sym(C.Flow,c,C.Run{frame(env,sp),values(s,sp),memory,sp},here) :
        Same(Run{env,s},C.ended(_,C.run(x,W.Loop{code(b),W.End{}},C.repeated(_,C.Empty{})),C.leave(_,C.Empty{})),memory,sp)
      %Equal.sym(C.Stack,C.append(values(s,sp),C.Empty{}),values(s,sp),bare_bytes(values(s,sp))) :
        Same(Run{env,s},C.Run{frame(env,sp),_,memory,sp},memory,sp)
      ({==},rest)
    case _ Trap{} _: Unit{}
    case _ Other{_} _: Unit{}

# The first round starts with the locals as they are.
def loop_carries(limit: Nat, +n: Nat, +b: Code, +env: Env, +m: Nat, +z: Nat, +memory: List<&2,Nat>, +sp: Nat,
                 +w: Nat, +full: {w == 32n : Nat}, +room: Room(w,memory), low: {Nat.is_le(limit,1n+z) == True{} : Bool}, +framed: Framed(env,memory)) ->
  Same(turns(limit,Jump{0n,env},n,b,m),round_bytes(code(b),z,frame(env,sp),memory,sp),memory,sp):
  match limit:
    case 0n: Unit{}
    case 1n+ +q:
      rounds_carry(q,run_by(~never,b,Run{Again{n,env},Empty{}},round_knobs(m)),C.run(1n+z,code(b),C.Run{frame(env,sp),C.Empty{},memory,sp}),
        z,n,b,m,memory,sp,w,full,room,
        carries_by(~never,~never_carries,b,Run{Again{n,env},Empty{}},C.Run{frame(env,sp),C.Empty{},memory,sp},round_knobs(m),z,memory,sp,wide_room(w,memory,room,full),
          ({==},(framed,Unit{})),{==}),low)

def counted_carries(v: Maybe<&2,V>, +n: Nat, +b: Code, +env: Env, +m: Nat, +limit: Nat, +k: Knobs, +z: Nat, +memory: List<&2,Nat>, +sp: Nat,
                    +w: Nat, +full: {w == 32n : Nat}, +room: Room(w,memory), low: {Nat.is_le(limit,1n+z) == True{} : Bool}, +framed: Framed(env,memory)) ->
  Same(counted(v,n,b,env,m,limit,k),round_bytes(code(b),z,frame(env,sp),memory,sp),memory,sp):
  match v:
    case Some{Long{_}}: loop_carries(limit,n,b,env,m,z,memory,sp,w,full,room,low,framed)
    case None{}: Unit{}
    case Some{Bit{_}}: Unit{}
    case Some{Byte{_}}: Unit{}
    case Some{Word{_}}: Unit{}
    case Some{Big{_}}: Unit{}
    case Some{Place{_,_,_}}: Unit{}
    case Some{Pointer{}}: Unit{}
    case Some{Upper{}}: Unit{}
    case Some{Head{_,_,_,_,_}}: Unit{}
    case Some{Table{_,_,_,_}}: Unit{}
    case Some{Floor{_,_,_,_}}: Unit{}
    case Some{Low{_}}: Unit{}
    case Some{Scale{_,_}}: Unit{}
    case Some{Cell{_,_,_,_,_}}: Unit{}

def starts_carry(bound: Maybe<&2,Nat>, +n: Nat, +b: Code, +env: Env, +m: Nat, +limit: Nat, +k: Knobs, +z: Nat, +memory: List<&2,Nat>, +sp: Nat,
                 +w: Nat, +full: {w == 32n : Nat}, +room: Room(w,memory), low: {Nat.is_le(limit,1n+z) == True{} : Bool}, +framed: Framed(env,memory)) ->
  Same(starts(bound,n,b,env,m,limit,k),round_bytes(code(b),z,frame(env,sp),memory,sp),memory,sp):
  match bound:
    case None{}: loop_carries(limit,n,b,env,m,z,memory,sp,w,full,room,low,framed)
    case Some{+j}: counted_carries(look(env,j),n,b,env,m,limit,k,z,memory,sp,w,full,room,low,framed)

def looped_carries(+n: Nat, +bound: Maybe<&2,Nat>, +b: Code, +env: Env, +k: Knobs, +z: Nat, +memory: List<&2,Nat>, +sp: Nat,
                   +w: Nat, +full: {w == 32n : Nat}, +room: Room(w,memory), +low: Enough(k,z), +framed: Framed(env,memory)) ->
  Same(looped(n,bound,b,env,k),round_bytes(code(b),z,frame(env,sp),memory,sp),memory,sp):
  match k:
    case Knobs{+m,+limit,+inner,+budget,False{}}:
      starts_carry(bound,n,b,env,m,limit,Knobs{m,limit,inner,budget,False{}},z,memory,sp,w,full,room,low,framed)
    case Knobs{_,_,_,_,True{}}: Unit{}

# Every run has the same result on bytes, with enough fuel for its loops.
def carries(+p: Code, +f: Flow, +c: C.Flow, +k: Knobs, +z: Nat, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory),
            same: Same(f,c,memory,sp), +low: Enough(k,z)) -> Same(run(p,f,k),C.run(1n+z,code(p),c),memory,sp):
  carries_by(~looped,~looped_carries,p,f,c,k,z,memory,sp,room,same,low)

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
    case Upper{} _: False{}
    case Head{_,_,_,_,_} _: False{}
    case Table{_,_,_,_} _: False{}
    case Floor{_,_,_,_} _: False{}
    case Low{_} _: False{}
    case Scale{_,_} _: False{}
    case Cell{_,_,_,_,_} _: False{}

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
    case Upper{} True{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Upper{},Empty{}}})),True{},C.outcome(c),memory,sp),F.no(ok))
    case Upper{} False{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Upper{},Empty{}}})),False{},C.outcome(c),memory,sp),F.no(ok))
    case Head{+h,+p,+st,+cs,+xs} True{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Head{h,p,st,cs,xs},Empty{}}})),True{},C.outcome(c),memory,sp),F.no(ok))
    case Head{+h,+p,+st,+cs,+xs} False{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Head{h,p,st,cs,xs},Empty{}}})),False{},C.outcome(c),memory,sp),F.no(ok))
    case Table{+p,+st,+cs,+xs} True{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Table{p,st,cs,xs},Empty{}}})),True{},C.outcome(c),memory,sp),F.no(ok))
    case Table{+p,+st,+cs,+xs} False{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Table{p,st,cs,xs},Empty{}}})),False{},C.outcome(c),memory,sp),F.no(ok))
    case Floor{+p,+st,+cs,+xs} True{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Floor{p,st,cs,xs},Empty{}}})),True{},C.outcome(c),memory,sp),F.no(ok))
    case Floor{+p,+st,+cs,+xs} False{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Floor{p,st,cs,xs},Empty{}}})),False{},C.outcome(c),memory,sp),F.no(ok))
    case Low{+n} True{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Low{n},Empty{}}})),True{},C.outcome(c),memory,sp),F.no(ok))
    case Low{+n} False{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Low{n},Empty{}}})),False{},C.outcome(c),memory,sp),F.no(ok))
    case Scale{+i,+n} True{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Scale{i,n},Empty{}}})),True{},C.outcome(c),memory,sp),F.no(ok))
    case Scale{+i,+n} False{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Scale{i,n},Empty{}}})),False{},C.outcome(c),memory,sp),F.no(ok))
    case Cell{+a,+o,+st,+cs,+ys} True{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Cell{a,o,st,cs,ys},Empty{}}})),True{},C.outcome(c),memory,sp),F.no(ok))
    case Cell{+a,+o,+st,+cs,+ys} False{}: Empty.absurd(Answer(W.observe(flow(Run{env,Push{Cell{a,o,st,cs,ys},Empty{}}})),False{},C.outcome(c),memory,sp),F.no(ok))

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

# The knobs of the model's ordinary runner. Loops start at most limit rounds.
def ordinary(p: Code, +m: Nat, +limit: Nat) -> Knobs:
  Knobs{m,limit,limit,W.allowance(code(p)),False{}}

# The model starts without a writable record or buffer.
def Plain(+env: Env) -> Type:
  {W.prepare(locals(env),W.initial(W.get(locals(env),0n))) == state() : W.State}

def from_zero(n: Nat) -> {Nat.is_le(0n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+ +n: {==}

def at_least(n: Nat, +more: Nat) -> {Nat.is_le(n,Nat.add(n,more)) == True{} : Bool}:
  match n:
    case 0n: from_zero(more)
    case 1n+ +n: at_least(n,more)

def agrees(+p: Code, +wide: Bool, +env: Env, +k: Knobs, +z: Nat, +memory: List<&2,Nat>, +sp: Nat, +room: Room(32n,memory), +shaped: Loops(p),
           +low: Enough(k,z), framed: Framed(env,memory), +ok: {covered(run(p,Run{env,Empty{}},k),wide) == True{} : Bool}) ->
  Answer(W.observe(go(code(p),flow(Run{env,Empty{}}),k)),wide,
    C.outcome(C.run(1n+z,code(p),C.Run{frame(env,sp),C.Empty{},memory,sp})),memory,sp):
  %follows(p,Run{env,Empty{}},k,shaped) :
    Answer(W.observe(_),wide,C.outcome(C.run(1n+z,code(p),C.Run{frame(env,sp),C.Empty{},memory,sp})),memory,sp)
  concludes(run(p,Run{env,Empty{}},k),wide,C.run(1n+z,code(p),C.Run{frame(env,sp),C.Empty{},memory,sp}),memory,sp,
    carries(p,Run{env,Empty{}},C.Run{frame(env,sp),C.Empty{},memory,sp},k,z,memory,sp,room,({==},(framed,Unit{})),low),ok)

# What a receipt states about the model holds on bytes. The machine may
# start at least as many rounds of a loop as the model.
def refined(+p: Code, +wide: Bool, +env: Env, +m: Nat, +limit: Nat, +v: S.Value, +z: Nat, +memory: List<&2,Nat>, +sp: Nat,
            +room: Room(32n,memory), framed: Framed(env,memory), plain: Plain(env), +shaped: Loops(p), +low: {Nat.is_le(limit,1n+z) == True{} : Bool},
            +ok: {covered(run(p,Run{env,Empty{}},ordinary(p,m,limit)),wide) == True{} : Bool},
            ran: {W.run_with(code(p),locals(env),m,limit) == v : S.Value}) ->
  Answer(v,wide,C.outcome(C.run(1n+z,code(p),C.Run{frame(env,sp),C.Empty{},memory,sp})),memory,sp):
  %ran : Answer(_,wide,C.outcome(C.run(1n+z,code(p),C.Run{frame(env,sp),C.Empty{},memory,sp})),memory,sp)
  %Equal.sym(W.State,W.prepare(locals(env),W.initial(W.get(locals(env),0n))),state(),plain) :
    Answer(W.observe(W.limited_in(code(p),W.Run{locals(env),W.EmptyStack{},_},m,limit,W.allowance(code(p)))),wide,
      C.outcome(C.run(1n+z,code(p),C.Run{frame(env,sp),C.Empty{},memory,sp})),memory,sp)
  agrees(p,wide,env,ordinary(p,m,limit),z,memory,sp,room,shaped,low,framed,ok)
