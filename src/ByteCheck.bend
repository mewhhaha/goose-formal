import Base
import ./Bits.bend as B
import ./ByteMachine.bend as C
import ./ByteModel.bend as D
import ./FlatMemory.bend as F
import ./RecordMemory.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TableMemory.bend as L
import ./Wasm.bend as W

# Which programs of ByteModel.bend never reach a state that only the model
# describes. A run depends on the arguments and on the length of tables, so
# this follows the kinds of the operands instead: that a local holds an
# i64, for example, or a pointer to a certain offset of a record with
# certain fields. A loop has to keep the kinds that it started with.

# The kind of a field of a record.
type Field is Data:
  LongField{}
  SmallField{}
  FlagField{}
  WordField{}
  ArrayField{columns: M.Columns}
  OtherField{}

type Fields is Data:
  NoFields{}
  AndField{at: Nat, kind: Field, rest: Fields}

type Sort is Data:
  No{}
  Yes{}
  AnyBit{}
  Known{n: Nat}
  AnyByte{}
  AnyWord{}
  IsBig{n: Nat}
  AnyLong{}
  InRecord{offset: Nat, fields: Fields}
  IsPointer{}
  IsUpper{}
  IsHead{columns: M.Columns}
  IsTable{columns: M.Columns}
  IsFloor{columns: M.Columns}
  IsLow{}
  IsScale{}
  InRow{offset: Nat, columns: M.Columns}

type Sorts is Data:
  NoSorts{}
  AndSort{kind: Sort, rest: Sorts}

# The kinds of some locals.
type Frame is Data:
  NoLocals{}
  Local{index: Nat, kind: Sort, rest: Frame}

type State is Data:
  At{frame: Frame, stack: Sorts}

# What a branch over each number of blocks carries.
type Exits is Data:
  NoExit{}
  Way{frame: Maybe<&2,Frame>, rest: Exits}

# All ends of a run: none or one state after its last instruction, and its
# branches. None of an Ends means that nothing is known.
type Ends is Data:
  Ends{state: Maybe<&2,State>, exits: Exits}

def field(v: M.Value) -> Field:
  match v:
    case M.Number{M.Long{_}}: LongField{}
    case M.Number{M.Ones{_}}: OtherField{}
    case M.Number{M.Small{_}}: SmallField{}
    case M.Number{M.Flag{_}}: FlagField{}
    case M.Part{M.Word{_}}: WordField{}
    case M.Part{M.Signed{_}}: OtherField{}
    case M.Part{M.Unsigned{_}}: OtherField{}
    case M.Part{M.Header{_,_}}: OtherField{}
    case M.Part{M.Array{_,_,_,cs,_}}: ArrayField{cs}
    case M.Other{_}: OtherField{}

def fields(r: M.Record) -> Fields:
  match r:
    case M.End{}: NoFields{}
    case M.Field{at,_,v,rest}: AndField{at,field(v),fields(rest)}

def column(w: W.Width) -> Field:
  match w:
    case W.Boolean{}: FlagField{}
    case W.Byte{}: SmallField{}
    case W.Halfword{}: OtherField{}
    case W.Unsigned16{}: OtherField{}
    case W.Dword{}: WordField{}
    case W.Word{}: LongField{}

def row(cs: M.Columns) -> Fields:
  match cs:
    case M.Last{}: NoFields{}
    case M.Column{at,_,w,rest}: AndField{at,column(w),row(rest)}

def at(fs: Fields, +o: Nat) -> Maybe<&2,Field>:
  match fs:
    case NoFields{}: None{}
    case AndField{key,f,rest}: Bool.pick(Maybe<&2,Field>,Nat.is_eq(key,o),Some{f},at(rest,o))

# Which operands have a kind.
def Fits(+v: D.V, k: Sort) -> Data:
  match k:
    case No{}: {v == D.Bit{False{}} : D.V}
    case Yes{}: {v == D.Bit{True{}} : D.V}
    case AnyBit{}: +Sigma<Bool, b => {v == D.Bit{b} : D.V}>
    case Known{+n}: {v == D.Byte{n} : D.V}
    case AnyByte{}: +Sigma<Nat, x => {v == D.Byte{x} : D.V}>
    case AnyWord{}: +Sigma<Nat, x => {v == D.Word{x} : D.V}>
    case IsBig{+n}: {v == D.Big{n} : D.V}
    case AnyLong{}: +Sigma<Nat, x => {v == D.Long{x} : D.V}>
    case InRecord{+o,+fs}: +Sigma<Nat, a => +Sigma<M.Record, r => +Sigma<{fields(r) == fs : Fields}, _ => {v == D.Place{a,o,r} : D.V}>>>
    case IsPointer{}: {v == D.Pointer{} : D.V}
    case IsUpper{}: {v == D.Upper{} : D.V}
    case IsHead{+cs}: +Sigma<Nat, h => +Sigma<Nat, p => +Sigma<Nat, st => +Sigma<List<&2,List<&2,Nat>>, xs => {v == D.Head{h,p,st,cs,xs} : D.V}>>>>
    case IsTable{+cs}: +Sigma<Nat, p => +Sigma<Nat, st => +Sigma<List<&2,List<&2,Nat>>, xs => {v == D.Table{p,st,cs,xs} : D.V}>>>
    case IsFloor{+cs}: +Sigma<Nat, p => +Sigma<Nat, st => +Sigma<List<&2,List<&2,Nat>>, xs => {v == D.Floor{p,st,cs,xs} : D.V}>>>
    case IsLow{}: +Sigma<Nat, x => {v == D.Low{x} : D.V}>
    case IsScale{}: +Sigma<Nat, i => +Sigma<Nat, x => {v == D.Scale{i,x} : D.V}>>
    case InRow{+o,+cs}: +Sigma<Nat, a => +Sigma<Nat, st => +Sigma<List<&2,Nat>, ys => {v == D.Cell{a,o,st,cs,ys} : D.V}>>>

def FitsAll(s: D.Stack, ks: Sorts) -> Data:
  match s ks:
    case D.Empty{} NoSorts{}: Unit
    case D.Push{+v,s} AndSort{k,ks}: +Sigma<Fits(v,k), _ => FitsAll(s,ks)>
    case D.Empty{} AndSort{_,_}: Empty
    case D.Push{_,_} NoSorts{}: Empty

def Holds(v: Maybe<&2,D.V>, k: Sort) -> Data:
  match v:
    case None{}: Empty
    case Some{+v}: Fits(v,k)

def Framed(+env: D.Env, e: Frame) -> Data:
  match e:
    case NoLocals{}: Unit
    case Local{i,k,rest}: +Sigma<Holds(D.look(env,i),k), _ => Framed(env,rest)>

def Holds_frame(e: Maybe<&2,Frame>, +env: D.Env) -> Data:
  match e:
    case None{}: Empty
    case Some{e}: Framed(env,e)

def Leaves(ex: Exits, d: Nat, +env: D.Env) -> Data:
  match ex d:
    case NoExit{} _: Empty
    case Way{e,_} 0n: Holds_frame(e,env)
    case Way{_,rest} 1n+d: Leaves(rest,d,env)

def Falls(state: Maybe<&2,State>, +env: D.Env, +s: D.Stack) -> Data:
  match state:
    case None{}: Empty
    case Some{At{e,ks}}: +Sigma<Framed(env,e), _ => FitsAll(s,ks)>

def Within(f: D.Flow, +state: Maybe<&2,State>, +ex: Exits) -> Data:
  match f:
    case D.Run{+env,+s}: Falls(state,env,s)
    case D.Jump{d,+env}: Leaves(ex,d,env)
    case D.Fork{_,l,r}: +Sigma<Within(l,state,ex), _ => Within(r,state,ex)>
    case D.Trap{}: Unit
    case D.Other{_}: Empty

def Fine(+f: D.Flow, o: Maybe<&2,Ends>) -> Data:
  match o:
    case None{}: Unit
    case Some{Ends{+state,+ex}}: Within(f,state,ex)

# Joins. Wide forgets which number a constant is.
def wide(k: Sort) -> Sort:
  match k:
    case No{}: AnyBit{}
    case Yes{}: AnyBit{}
    case Known{_}: AnyByte{}
    case k: k

def same_width(a: W.Width, b: W.Width) -> Bool:
  match a b:
    case W.Boolean{} W.Boolean{}: True{}
    case W.Byte{} W.Byte{}: True{}
    case W.Halfword{} W.Halfword{}: True{}
    case W.Unsigned16{} W.Unsigned16{}: True{}
    case W.Dword{} W.Dword{}: True{}
    case W.Word{} W.Word{}: True{}
    case _ _: False{}

def same_columns(a: M.Columns, b: M.Columns) -> Bool:
  match a b:
    case M.Last{} M.Last{}: True{}
    case M.Column{i,j,w,cs} M.Column{k,l,v,ds}:
      Bool.and(Nat.is_eq(i,k),Bool.and(Nat.is_eq(j,l),Bool.and(same_width(w,v),same_columns(cs,ds))))
    case _ _: False{}

def same_field(a: Field, b: Field) -> Bool:
  match a b:
    case LongField{} LongField{}: True{}
    case SmallField{} SmallField{}: True{}
    case FlagField{} FlagField{}: True{}
    case WordField{} WordField{}: True{}
    case ArrayField{cs} ArrayField{ds}: same_columns(cs,ds)
    case OtherField{} OtherField{}: True{}
    case _ _: False{}

def same_fields(a: Fields, b: Fields) -> Bool:
  match a b:
    case NoFields{} NoFields{}: True{}
    case AndField{i,f,fs} AndField{j,g,gs}: Bool.and(Nat.is_eq(i,j),Bool.and(same_field(f,g),same_fields(fs,gs)))
    case _ _: False{}

# Every operand of the second kind also has the first.
def covers(k: Sort, j: Sort) -> Bool:
  match k j:
    case No{} No{}: True{}
    case Yes{} Yes{}: True{}
    case AnyBit{} No{}: True{}
    case AnyBit{} Yes{}: True{}
    case AnyBit{} AnyBit{}: True{}
    case Known{n} Known{m}: Nat.is_eq(n,m)
    case AnyByte{} Known{_}: True{}
    case AnyByte{} AnyByte{}: True{}
    case AnyWord{} AnyWord{}: True{}
    case IsBig{n} IsBig{m}: Nat.is_eq(n,m)
    case AnyLong{} AnyLong{}: True{}
    case InRecord{o,fs} InRecord{q,gs}: Bool.and(Nat.is_eq(o,q),same_fields(fs,gs))
    case IsPointer{} IsPointer{}: True{}
    case IsUpper{} IsUpper{}: True{}
    case IsHead{cs} IsHead{ds}: same_columns(cs,ds)
    case IsTable{cs} IsTable{ds}: same_columns(cs,ds)
    case IsFloor{cs} IsFloor{ds}: same_columns(cs,ds)
    case IsLow{} IsLow{}: True{}
    case IsScale{} IsScale{}: True{}
    case InRow{o,cs} InRow{q,ds}: Bool.and(Nat.is_eq(o,q),same_columns(cs,ds))
    case _ _: False{}

def look(e: Frame, +n: Nat) -> Maybe<&2,Sort>:
  match e:
    case NoLocals{}: None{}
    case Local{i,k,rest}: Bool.pick(Maybe<&2,Sort>,Nat.is_eq(n,i),Some{k},look(rest,n))

def without(e: Frame, +n: Nat) -> Frame:
  match e:
    case NoLocals{}: NoLocals{}
    case Local{+i,+k,+rest}: Bool.pick(Frame,Nat.is_eq(i,n),without(rest,n),Local{i,k,without(rest,n)})

def bind(+n: Nat, k: Sort, e: Frame) -> Frame:
  Local{n,k,without(e,n)}

def widened(b: Bool, +i: Nat, +k: Sort, +rest: Frame) -> Frame:
  match b:
    case True{}: Local{i,wide(k),rest}
    case False{}: rest

def kept(b: Bool, +i: Nat, +k: Sort, +j: Sort, +rest: Frame) -> Frame:
  match b:
    case True{}: Local{i,k,rest}
    case False{}: widened(covers(wide(k),j),i,k,rest)

def entry(j: Maybe<&2,Sort>, +i: Nat, +k: Sort, +rest: Frame) -> Frame:
  match j:
    case None{}: rest
    case Some{+j}: kept(covers(k,j),i,k,j,rest)

def join(a: Frame, +b: Frame) -> Frame:
  match a:
    case NoLocals{}: NoLocals{}
    case Local{+i,k,rest}: entry(look(b,i),i,k,join(rest,b))

def join_frames(a: Maybe<&2,Frame>, b: Maybe<&2,Frame>) -> Maybe<&2,Frame>:
  match a b:
    case None{} b: b
    case Some{a} None{}: Some{a}
    case Some{a} Some{b}: Some{join(a,b)}

def join_exits(a: Exits, b: Exits) -> Exits:
  match a b:
    case NoExit{} b: b
    case Way{e,r} NoExit{}: Way{e,r}
    case Way{e,r} Way{f,s}: Way{join_frames(e,f),join_exits(r,s)}

def first_of(a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: ok

def second_of(a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: ok
    case False{}: Empty.absurd({b == True{} : Bool},F.no(ok))

def width_is(a: W.Width, b: W.Width, ok: {same_width(a,b) == True{} : Bool}) -> {a == b : W.Width}:
  match a b:
    case W.Boolean{} W.Boolean{}: {==}
    case W.Boolean{} W.Byte{}: Empty.absurd({W.Boolean{} == W.Byte{} : W.Width},F.no(ok))
    case W.Boolean{} W.Halfword{}: Empty.absurd({W.Boolean{} == W.Halfword{} : W.Width},F.no(ok))
    case W.Boolean{} W.Unsigned16{}: Empty.absurd({W.Boolean{} == W.Unsigned16{} : W.Width},F.no(ok))
    case W.Boolean{} W.Dword{}: Empty.absurd({W.Boolean{} == W.Dword{} : W.Width},F.no(ok))
    case W.Boolean{} W.Word{}: Empty.absurd({W.Boolean{} == W.Word{} : W.Width},F.no(ok))
    case W.Byte{} W.Boolean{}: Empty.absurd({W.Byte{} == W.Boolean{} : W.Width},F.no(ok))
    case W.Byte{} W.Byte{}: {==}
    case W.Byte{} W.Halfword{}: Empty.absurd({W.Byte{} == W.Halfword{} : W.Width},F.no(ok))
    case W.Byte{} W.Unsigned16{}: Empty.absurd({W.Byte{} == W.Unsigned16{} : W.Width},F.no(ok))
    case W.Byte{} W.Dword{}: Empty.absurd({W.Byte{} == W.Dword{} : W.Width},F.no(ok))
    case W.Byte{} W.Word{}: Empty.absurd({W.Byte{} == W.Word{} : W.Width},F.no(ok))
    case W.Halfword{} W.Boolean{}: Empty.absurd({W.Halfword{} == W.Boolean{} : W.Width},F.no(ok))
    case W.Halfword{} W.Byte{}: Empty.absurd({W.Halfword{} == W.Byte{} : W.Width},F.no(ok))
    case W.Halfword{} W.Halfword{}: {==}
    case W.Halfword{} W.Unsigned16{}: Empty.absurd({W.Halfword{} == W.Unsigned16{} : W.Width},F.no(ok))
    case W.Halfword{} W.Dword{}: Empty.absurd({W.Halfword{} == W.Dword{} : W.Width},F.no(ok))
    case W.Halfword{} W.Word{}: Empty.absurd({W.Halfword{} == W.Word{} : W.Width},F.no(ok))
    case W.Unsigned16{} W.Boolean{}: Empty.absurd({W.Unsigned16{} == W.Boolean{} : W.Width},F.no(ok))
    case W.Unsigned16{} W.Byte{}: Empty.absurd({W.Unsigned16{} == W.Byte{} : W.Width},F.no(ok))
    case W.Unsigned16{} W.Halfword{}: Empty.absurd({W.Unsigned16{} == W.Halfword{} : W.Width},F.no(ok))
    case W.Unsigned16{} W.Unsigned16{}: {==}
    case W.Unsigned16{} W.Dword{}: Empty.absurd({W.Unsigned16{} == W.Dword{} : W.Width},F.no(ok))
    case W.Unsigned16{} W.Word{}: Empty.absurd({W.Unsigned16{} == W.Word{} : W.Width},F.no(ok))
    case W.Dword{} W.Boolean{}: Empty.absurd({W.Dword{} == W.Boolean{} : W.Width},F.no(ok))
    case W.Dword{} W.Byte{}: Empty.absurd({W.Dword{} == W.Byte{} : W.Width},F.no(ok))
    case W.Dword{} W.Halfword{}: Empty.absurd({W.Dword{} == W.Halfword{} : W.Width},F.no(ok))
    case W.Dword{} W.Unsigned16{}: Empty.absurd({W.Dword{} == W.Unsigned16{} : W.Width},F.no(ok))
    case W.Dword{} W.Dword{}: {==}
    case W.Dword{} W.Word{}: Empty.absurd({W.Dword{} == W.Word{} : W.Width},F.no(ok))
    case W.Word{} W.Boolean{}: Empty.absurd({W.Word{} == W.Boolean{} : W.Width},F.no(ok))
    case W.Word{} W.Byte{}: Empty.absurd({W.Word{} == W.Byte{} : W.Width},F.no(ok))
    case W.Word{} W.Halfword{}: Empty.absurd({W.Word{} == W.Halfword{} : W.Width},F.no(ok))
    case W.Word{} W.Unsigned16{}: Empty.absurd({W.Word{} == W.Unsigned16{} : W.Width},F.no(ok))
    case W.Word{} W.Dword{}: Empty.absurd({W.Word{} == W.Dword{} : W.Width},F.no(ok))
    case W.Word{} W.Word{}: {==}

def columns_are(a: M.Columns, b: M.Columns, +ok: {same_columns(a,b) == True{} : Bool}) -> {a == b : M.Columns}:
  match a b:
    case M.Last{} M.Last{}: {==}
    case M.Last{} M.Column{+k,+l,+v,+ds}: Empty.absurd({M.Last{} == M.Column{k,l,v,ds} : M.Columns},F.no(ok))
    case M.Column{+k,+l,+v,+ds} M.Last{}: Empty.absurd({M.Column{k,l,v,ds} == M.Last{} : M.Columns},F.no(ok))
    case M.Column{+i,+j,+w,+cs} M.Column{+k,+l,+v,+ds}:
      +one = first_of(Nat.is_eq(i,k),Bool.and(Nat.is_eq(j,l),Bool.and(same_width(w,v),same_columns(cs,ds))),ok)
      +more = second_of(Nat.is_eq(i,k),Bool.and(Nat.is_eq(j,l),Bool.and(same_width(w,v),same_columns(cs,ds))),ok)
      +two = first_of(Nat.is_eq(j,l),Bool.and(same_width(w,v),same_columns(cs,ds)),more)
      +rest = second_of(Nat.is_eq(j,l),Bool.and(same_width(w,v),same_columns(cs,ds)),more)
      +three = first_of(same_width(w,v),same_columns(cs,ds),rest)
      +four = second_of(same_width(w,v),same_columns(cs,ds),rest)
      %M.equal(i,k,one) : {M.Column{i,j,w,cs} == M.Column{_,l,v,ds} : M.Columns}
      %M.equal(j,l,two) : {M.Column{i,j,w,cs} == M.Column{i,_,v,ds} : M.Columns}
      %width_is(w,v,three) : {M.Column{i,j,w,cs} == M.Column{i,j,_,ds} : M.Columns}
      %columns_are(cs,ds,four) : {M.Column{i,j,w,cs} == M.Column{i,j,w,_} : M.Columns}
      {==}

def field_is(a: Field, b: Field, ok: {same_field(a,b) == True{} : Bool}) -> {a == b : Field}:
  match a b:
    case LongField{} LongField{}: {==}
    case LongField{} SmallField{}: Empty.absurd({LongField{} == SmallField{} : Field},F.no(ok))
    case LongField{} FlagField{}: Empty.absurd({LongField{} == FlagField{} : Field},F.no(ok))
    case LongField{} WordField{}: Empty.absurd({LongField{} == WordField{} : Field},F.no(ok))
    case LongField{} ArrayField{+ds}: Empty.absurd({LongField{} == ArrayField{ds} : Field},F.no(ok))
    case LongField{} OtherField{}: Empty.absurd({LongField{} == OtherField{} : Field},F.no(ok))
    case SmallField{} LongField{}: Empty.absurd({SmallField{} == LongField{} : Field},F.no(ok))
    case SmallField{} SmallField{}: {==}
    case SmallField{} FlagField{}: Empty.absurd({SmallField{} == FlagField{} : Field},F.no(ok))
    case SmallField{} WordField{}: Empty.absurd({SmallField{} == WordField{} : Field},F.no(ok))
    case SmallField{} ArrayField{+ds}: Empty.absurd({SmallField{} == ArrayField{ds} : Field},F.no(ok))
    case SmallField{} OtherField{}: Empty.absurd({SmallField{} == OtherField{} : Field},F.no(ok))
    case FlagField{} LongField{}: Empty.absurd({FlagField{} == LongField{} : Field},F.no(ok))
    case FlagField{} SmallField{}: Empty.absurd({FlagField{} == SmallField{} : Field},F.no(ok))
    case FlagField{} FlagField{}: {==}
    case FlagField{} WordField{}: Empty.absurd({FlagField{} == WordField{} : Field},F.no(ok))
    case FlagField{} ArrayField{+ds}: Empty.absurd({FlagField{} == ArrayField{ds} : Field},F.no(ok))
    case FlagField{} OtherField{}: Empty.absurd({FlagField{} == OtherField{} : Field},F.no(ok))
    case WordField{} LongField{}: Empty.absurd({WordField{} == LongField{} : Field},F.no(ok))
    case WordField{} SmallField{}: Empty.absurd({WordField{} == SmallField{} : Field},F.no(ok))
    case WordField{} FlagField{}: Empty.absurd({WordField{} == FlagField{} : Field},F.no(ok))
    case WordField{} WordField{}: {==}
    case WordField{} ArrayField{+ds}: Empty.absurd({WordField{} == ArrayField{ds} : Field},F.no(ok))
    case WordField{} OtherField{}: Empty.absurd({WordField{} == OtherField{} : Field},F.no(ok))
    case ArrayField{+cs} LongField{}: Empty.absurd({ArrayField{cs} == LongField{} : Field},F.no(ok))
    case ArrayField{+cs} SmallField{}: Empty.absurd({ArrayField{cs} == SmallField{} : Field},F.no(ok))
    case ArrayField{+cs} FlagField{}: Empty.absurd({ArrayField{cs} == FlagField{} : Field},F.no(ok))
    case ArrayField{+cs} WordField{}: Empty.absurd({ArrayField{cs} == WordField{} : Field},F.no(ok))
    case ArrayField{+cs} ArrayField{+ds}: 
      %columns_are(cs,ds,ok) : {ArrayField{cs} == ArrayField{_} : Field}
      {==}
    case ArrayField{+cs} OtherField{}: Empty.absurd({ArrayField{cs} == OtherField{} : Field},F.no(ok))
    case OtherField{} LongField{}: Empty.absurd({OtherField{} == LongField{} : Field},F.no(ok))
    case OtherField{} SmallField{}: Empty.absurd({OtherField{} == SmallField{} : Field},F.no(ok))
    case OtherField{} FlagField{}: Empty.absurd({OtherField{} == FlagField{} : Field},F.no(ok))
    case OtherField{} WordField{}: Empty.absurd({OtherField{} == WordField{} : Field},F.no(ok))
    case OtherField{} ArrayField{+ds}: Empty.absurd({OtherField{} == ArrayField{ds} : Field},F.no(ok))
    case OtherField{} OtherField{}: {==}

def fields_are(a: Fields, b: Fields, +ok: {same_fields(a,b) == True{} : Bool}) -> {a == b : Fields}:
  match a b:
    case NoFields{} NoFields{}: {==}
    case NoFields{} AndField{+j,+g,+gs}: Empty.absurd({NoFields{} == AndField{j,g,gs} : Fields},F.no(ok))
    case AndField{+j,+g,+gs} NoFields{}: Empty.absurd({AndField{j,g,gs} == NoFields{} : Fields},F.no(ok))
    case AndField{+i,+f,+fs} AndField{+j,+g,+gs}:
      +one = first_of(Nat.is_eq(i,j),Bool.and(same_field(f,g),same_fields(fs,gs)),ok)
      +more = second_of(Nat.is_eq(i,j),Bool.and(same_field(f,g),same_fields(fs,gs)),ok)
      +two = first_of(same_field(f,g),same_fields(fs,gs),more)
      +three = second_of(same_field(f,g),same_fields(fs,gs),more)
      %M.equal(i,j,one) : {AndField{i,f,fs} == AndField{_,g,gs} : Fields}
      %field_is(f,g,two) : {AndField{i,f,fs} == AndField{i,_,gs} : Fields}
      %fields_are(fs,gs,three) : {AndField{i,f,fs} == AndField{i,f,_} : Fields}
      {==}

def covers_fits(k: Sort, j: Sort, +v: D.V, +ok: {covers(k,j) == True{} : Bool}, fit: Fits(v,j)) -> Fits(v,k):
  match k j:
    case No{} No{}: fit
    case No{} Yes{}: Empty.absurd(Fits(v,No{}),F.no(ok))
    case No{} AnyBit{}: Empty.absurd(Fits(v,No{}),F.no(ok))
    case No{} Known{+n2}: Empty.absurd(Fits(v,No{}),F.no(ok))
    case No{} AnyByte{}: Empty.absurd(Fits(v,No{}),F.no(ok))
    case No{} AnyWord{}: Empty.absurd(Fits(v,No{}),F.no(ok))
    case No{} IsBig{+n2}: Empty.absurd(Fits(v,No{}),F.no(ok))
    case No{} AnyLong{}: Empty.absurd(Fits(v,No{}),F.no(ok))
    case No{} InRecord{+o2,+fs2}: Empty.absurd(Fits(v,No{}),F.no(ok))
    case No{} IsPointer{}: Empty.absurd(Fits(v,No{}),F.no(ok))
    case No{} IsUpper{}: Empty.absurd(Fits(v,No{}),F.no(ok))
    case No{} IsHead{+cs2}: Empty.absurd(Fits(v,No{}),F.no(ok))
    case No{} IsTable{+cs2}: Empty.absurd(Fits(v,No{}),F.no(ok))
    case No{} IsFloor{+cs2}: Empty.absurd(Fits(v,No{}),F.no(ok))
    case No{} IsLow{}: Empty.absurd(Fits(v,No{}),F.no(ok))
    case No{} IsScale{}: Empty.absurd(Fits(v,No{}),F.no(ok))
    case No{} InRow{+o2,+cs2}: Empty.absurd(Fits(v,No{}),F.no(ok))
    case Yes{} No{}: Empty.absurd(Fits(v,Yes{}),F.no(ok))
    case Yes{} Yes{}: fit
    case Yes{} AnyBit{}: Empty.absurd(Fits(v,Yes{}),F.no(ok))
    case Yes{} Known{+n2}: Empty.absurd(Fits(v,Yes{}),F.no(ok))
    case Yes{} AnyByte{}: Empty.absurd(Fits(v,Yes{}),F.no(ok))
    case Yes{} AnyWord{}: Empty.absurd(Fits(v,Yes{}),F.no(ok))
    case Yes{} IsBig{+n2}: Empty.absurd(Fits(v,Yes{}),F.no(ok))
    case Yes{} AnyLong{}: Empty.absurd(Fits(v,Yes{}),F.no(ok))
    case Yes{} InRecord{+o2,+fs2}: Empty.absurd(Fits(v,Yes{}),F.no(ok))
    case Yes{} IsPointer{}: Empty.absurd(Fits(v,Yes{}),F.no(ok))
    case Yes{} IsUpper{}: Empty.absurd(Fits(v,Yes{}),F.no(ok))
    case Yes{} IsHead{+cs2}: Empty.absurd(Fits(v,Yes{}),F.no(ok))
    case Yes{} IsTable{+cs2}: Empty.absurd(Fits(v,Yes{}),F.no(ok))
    case Yes{} IsFloor{+cs2}: Empty.absurd(Fits(v,Yes{}),F.no(ok))
    case Yes{} IsLow{}: Empty.absurd(Fits(v,Yes{}),F.no(ok))
    case Yes{} IsScale{}: Empty.absurd(Fits(v,Yes{}),F.no(ok))
    case Yes{} InRow{+o2,+cs2}: Empty.absurd(Fits(v,Yes{}),F.no(ok))
    case AnyBit{} No{}: (False{},fit)
    case AnyBit{} Yes{}: (True{},fit)
    case AnyBit{} AnyBit{}: fit
    case AnyBit{} Known{+n2}: Empty.absurd(Fits(v,AnyBit{}),F.no(ok))
    case AnyBit{} AnyByte{}: Empty.absurd(Fits(v,AnyBit{}),F.no(ok))
    case AnyBit{} AnyWord{}: Empty.absurd(Fits(v,AnyBit{}),F.no(ok))
    case AnyBit{} IsBig{+n2}: Empty.absurd(Fits(v,AnyBit{}),F.no(ok))
    case AnyBit{} AnyLong{}: Empty.absurd(Fits(v,AnyBit{}),F.no(ok))
    case AnyBit{} InRecord{+o2,+fs2}: Empty.absurd(Fits(v,AnyBit{}),F.no(ok))
    case AnyBit{} IsPointer{}: Empty.absurd(Fits(v,AnyBit{}),F.no(ok))
    case AnyBit{} IsUpper{}: Empty.absurd(Fits(v,AnyBit{}),F.no(ok))
    case AnyBit{} IsHead{+cs2}: Empty.absurd(Fits(v,AnyBit{}),F.no(ok))
    case AnyBit{} IsTable{+cs2}: Empty.absurd(Fits(v,AnyBit{}),F.no(ok))
    case AnyBit{} IsFloor{+cs2}: Empty.absurd(Fits(v,AnyBit{}),F.no(ok))
    case AnyBit{} IsLow{}: Empty.absurd(Fits(v,AnyBit{}),F.no(ok))
    case AnyBit{} IsScale{}: Empty.absurd(Fits(v,AnyBit{}),F.no(ok))
    case AnyBit{} InRow{+o2,+cs2}: Empty.absurd(Fits(v,AnyBit{}),F.no(ok))
    case Known{+n} No{}: Empty.absurd(Fits(v,Known{n}),F.no(ok))
    case Known{+n} Yes{}: Empty.absurd(Fits(v,Known{n}),F.no(ok))
    case Known{+n} AnyBit{}: Empty.absurd(Fits(v,Known{n}),F.no(ok))
    case Known{+n} Known{+n2}: 
      %Equal.sym(Nat,n,n2,M.equal(n,n2,ok)) : Fits(v,Known{_})
      fit
    case Known{+n} AnyByte{}: Empty.absurd(Fits(v,Known{n}),F.no(ok))
    case Known{+n} AnyWord{}: Empty.absurd(Fits(v,Known{n}),F.no(ok))
    case Known{+n} IsBig{+n2}: Empty.absurd(Fits(v,Known{n}),F.no(ok))
    case Known{+n} AnyLong{}: Empty.absurd(Fits(v,Known{n}),F.no(ok))
    case Known{+n} InRecord{+o2,+fs2}: Empty.absurd(Fits(v,Known{n}),F.no(ok))
    case Known{+n} IsPointer{}: Empty.absurd(Fits(v,Known{n}),F.no(ok))
    case Known{+n} IsUpper{}: Empty.absurd(Fits(v,Known{n}),F.no(ok))
    case Known{+n} IsHead{+cs2}: Empty.absurd(Fits(v,Known{n}),F.no(ok))
    case Known{+n} IsTable{+cs2}: Empty.absurd(Fits(v,Known{n}),F.no(ok))
    case Known{+n} IsFloor{+cs2}: Empty.absurd(Fits(v,Known{n}),F.no(ok))
    case Known{+n} IsLow{}: Empty.absurd(Fits(v,Known{n}),F.no(ok))
    case Known{+n} IsScale{}: Empty.absurd(Fits(v,Known{n}),F.no(ok))
    case Known{+n} InRow{+o2,+cs2}: Empty.absurd(Fits(v,Known{n}),F.no(ok))
    case AnyByte{} No{}: Empty.absurd(Fits(v,AnyByte{}),F.no(ok))
    case AnyByte{} Yes{}: Empty.absurd(Fits(v,AnyByte{}),F.no(ok))
    case AnyByte{} AnyBit{}: Empty.absurd(Fits(v,AnyByte{}),F.no(ok))
    case AnyByte{} Known{+n2}: (n2,fit)
    case AnyByte{} AnyByte{}: fit
    case AnyByte{} AnyWord{}: Empty.absurd(Fits(v,AnyByte{}),F.no(ok))
    case AnyByte{} IsBig{+n2}: Empty.absurd(Fits(v,AnyByte{}),F.no(ok))
    case AnyByte{} AnyLong{}: Empty.absurd(Fits(v,AnyByte{}),F.no(ok))
    case AnyByte{} InRecord{+o2,+fs2}: Empty.absurd(Fits(v,AnyByte{}),F.no(ok))
    case AnyByte{} IsPointer{}: Empty.absurd(Fits(v,AnyByte{}),F.no(ok))
    case AnyByte{} IsUpper{}: Empty.absurd(Fits(v,AnyByte{}),F.no(ok))
    case AnyByte{} IsHead{+cs2}: Empty.absurd(Fits(v,AnyByte{}),F.no(ok))
    case AnyByte{} IsTable{+cs2}: Empty.absurd(Fits(v,AnyByte{}),F.no(ok))
    case AnyByte{} IsFloor{+cs2}: Empty.absurd(Fits(v,AnyByte{}),F.no(ok))
    case AnyByte{} IsLow{}: Empty.absurd(Fits(v,AnyByte{}),F.no(ok))
    case AnyByte{} IsScale{}: Empty.absurd(Fits(v,AnyByte{}),F.no(ok))
    case AnyByte{} InRow{+o2,+cs2}: Empty.absurd(Fits(v,AnyByte{}),F.no(ok))
    case AnyWord{} No{}: Empty.absurd(Fits(v,AnyWord{}),F.no(ok))
    case AnyWord{} Yes{}: Empty.absurd(Fits(v,AnyWord{}),F.no(ok))
    case AnyWord{} AnyBit{}: Empty.absurd(Fits(v,AnyWord{}),F.no(ok))
    case AnyWord{} Known{+n2}: Empty.absurd(Fits(v,AnyWord{}),F.no(ok))
    case AnyWord{} AnyByte{}: Empty.absurd(Fits(v,AnyWord{}),F.no(ok))
    case AnyWord{} AnyWord{}: fit
    case AnyWord{} IsBig{+n2}: Empty.absurd(Fits(v,AnyWord{}),F.no(ok))
    case AnyWord{} AnyLong{}: Empty.absurd(Fits(v,AnyWord{}),F.no(ok))
    case AnyWord{} InRecord{+o2,+fs2}: Empty.absurd(Fits(v,AnyWord{}),F.no(ok))
    case AnyWord{} IsPointer{}: Empty.absurd(Fits(v,AnyWord{}),F.no(ok))
    case AnyWord{} IsUpper{}: Empty.absurd(Fits(v,AnyWord{}),F.no(ok))
    case AnyWord{} IsHead{+cs2}: Empty.absurd(Fits(v,AnyWord{}),F.no(ok))
    case AnyWord{} IsTable{+cs2}: Empty.absurd(Fits(v,AnyWord{}),F.no(ok))
    case AnyWord{} IsFloor{+cs2}: Empty.absurd(Fits(v,AnyWord{}),F.no(ok))
    case AnyWord{} IsLow{}: Empty.absurd(Fits(v,AnyWord{}),F.no(ok))
    case AnyWord{} IsScale{}: Empty.absurd(Fits(v,AnyWord{}),F.no(ok))
    case AnyWord{} InRow{+o2,+cs2}: Empty.absurd(Fits(v,AnyWord{}),F.no(ok))
    case IsBig{+n} No{}: Empty.absurd(Fits(v,IsBig{n}),F.no(ok))
    case IsBig{+n} Yes{}: Empty.absurd(Fits(v,IsBig{n}),F.no(ok))
    case IsBig{+n} AnyBit{}: Empty.absurd(Fits(v,IsBig{n}),F.no(ok))
    case IsBig{+n} Known{+n2}: Empty.absurd(Fits(v,IsBig{n}),F.no(ok))
    case IsBig{+n} AnyByte{}: Empty.absurd(Fits(v,IsBig{n}),F.no(ok))
    case IsBig{+n} AnyWord{}: Empty.absurd(Fits(v,IsBig{n}),F.no(ok))
    case IsBig{+n} IsBig{+n2}: 
      %Equal.sym(Nat,n,n2,M.equal(n,n2,ok)) : Fits(v,IsBig{_})
      fit
    case IsBig{+n} AnyLong{}: Empty.absurd(Fits(v,IsBig{n}),F.no(ok))
    case IsBig{+n} InRecord{+o2,+fs2}: Empty.absurd(Fits(v,IsBig{n}),F.no(ok))
    case IsBig{+n} IsPointer{}: Empty.absurd(Fits(v,IsBig{n}),F.no(ok))
    case IsBig{+n} IsUpper{}: Empty.absurd(Fits(v,IsBig{n}),F.no(ok))
    case IsBig{+n} IsHead{+cs2}: Empty.absurd(Fits(v,IsBig{n}),F.no(ok))
    case IsBig{+n} IsTable{+cs2}: Empty.absurd(Fits(v,IsBig{n}),F.no(ok))
    case IsBig{+n} IsFloor{+cs2}: Empty.absurd(Fits(v,IsBig{n}),F.no(ok))
    case IsBig{+n} IsLow{}: Empty.absurd(Fits(v,IsBig{n}),F.no(ok))
    case IsBig{+n} IsScale{}: Empty.absurd(Fits(v,IsBig{n}),F.no(ok))
    case IsBig{+n} InRow{+o2,+cs2}: Empty.absurd(Fits(v,IsBig{n}),F.no(ok))
    case AnyLong{} No{}: Empty.absurd(Fits(v,AnyLong{}),F.no(ok))
    case AnyLong{} Yes{}: Empty.absurd(Fits(v,AnyLong{}),F.no(ok))
    case AnyLong{} AnyBit{}: Empty.absurd(Fits(v,AnyLong{}),F.no(ok))
    case AnyLong{} Known{+n2}: Empty.absurd(Fits(v,AnyLong{}),F.no(ok))
    case AnyLong{} AnyByte{}: Empty.absurd(Fits(v,AnyLong{}),F.no(ok))
    case AnyLong{} AnyWord{}: Empty.absurd(Fits(v,AnyLong{}),F.no(ok))
    case AnyLong{} IsBig{+n2}: Empty.absurd(Fits(v,AnyLong{}),F.no(ok))
    case AnyLong{} AnyLong{}: fit
    case AnyLong{} InRecord{+o2,+fs2}: Empty.absurd(Fits(v,AnyLong{}),F.no(ok))
    case AnyLong{} IsPointer{}: Empty.absurd(Fits(v,AnyLong{}),F.no(ok))
    case AnyLong{} IsUpper{}: Empty.absurd(Fits(v,AnyLong{}),F.no(ok))
    case AnyLong{} IsHead{+cs2}: Empty.absurd(Fits(v,AnyLong{}),F.no(ok))
    case AnyLong{} IsTable{+cs2}: Empty.absurd(Fits(v,AnyLong{}),F.no(ok))
    case AnyLong{} IsFloor{+cs2}: Empty.absurd(Fits(v,AnyLong{}),F.no(ok))
    case AnyLong{} IsLow{}: Empty.absurd(Fits(v,AnyLong{}),F.no(ok))
    case AnyLong{} IsScale{}: Empty.absurd(Fits(v,AnyLong{}),F.no(ok))
    case AnyLong{} InRow{+o2,+cs2}: Empty.absurd(Fits(v,AnyLong{}),F.no(ok))
    case InRecord{+o,+fs} No{}: Empty.absurd(Fits(v,InRecord{o,fs}),F.no(ok))
    case InRecord{+o,+fs} Yes{}: Empty.absurd(Fits(v,InRecord{o,fs}),F.no(ok))
    case InRecord{+o,+fs} AnyBit{}: Empty.absurd(Fits(v,InRecord{o,fs}),F.no(ok))
    case InRecord{+o,+fs} Known{+n2}: Empty.absurd(Fits(v,InRecord{o,fs}),F.no(ok))
    case InRecord{+o,+fs} AnyByte{}: Empty.absurd(Fits(v,InRecord{o,fs}),F.no(ok))
    case InRecord{+o,+fs} AnyWord{}: Empty.absurd(Fits(v,InRecord{o,fs}),F.no(ok))
    case InRecord{+o,+fs} IsBig{+n2}: Empty.absurd(Fits(v,InRecord{o,fs}),F.no(ok))
    case InRecord{+o,+fs} AnyLong{}: Empty.absurd(Fits(v,InRecord{o,fs}),F.no(ok))
    case InRecord{+o,+fs} InRecord{+o2,+fs2}: 
      +one = first_of(Nat.is_eq(o,o2),same_fields(fs,fs2),ok)
      +two = second_of(Nat.is_eq(o,o2),same_fields(fs,fs2),ok)
      %Equal.sym(Nat,o,o2,M.equal(o,o2,one)) : Fits(v,InRecord{_,fs})
      %Equal.sym(Fields,fs,fs2,fields_are(fs,fs2,two)) : Fits(v,InRecord{o2,_})
      fit
    case InRecord{+o,+fs} IsPointer{}: Empty.absurd(Fits(v,InRecord{o,fs}),F.no(ok))
    case InRecord{+o,+fs} IsUpper{}: Empty.absurd(Fits(v,InRecord{o,fs}),F.no(ok))
    case InRecord{+o,+fs} IsHead{+cs2}: Empty.absurd(Fits(v,InRecord{o,fs}),F.no(ok))
    case InRecord{+o,+fs} IsTable{+cs2}: Empty.absurd(Fits(v,InRecord{o,fs}),F.no(ok))
    case InRecord{+o,+fs} IsFloor{+cs2}: Empty.absurd(Fits(v,InRecord{o,fs}),F.no(ok))
    case InRecord{+o,+fs} IsLow{}: Empty.absurd(Fits(v,InRecord{o,fs}),F.no(ok))
    case InRecord{+o,+fs} IsScale{}: Empty.absurd(Fits(v,InRecord{o,fs}),F.no(ok))
    case InRecord{+o,+fs} InRow{+o2,+cs2}: Empty.absurd(Fits(v,InRecord{o,fs}),F.no(ok))
    case IsPointer{} No{}: Empty.absurd(Fits(v,IsPointer{}),F.no(ok))
    case IsPointer{} Yes{}: Empty.absurd(Fits(v,IsPointer{}),F.no(ok))
    case IsPointer{} AnyBit{}: Empty.absurd(Fits(v,IsPointer{}),F.no(ok))
    case IsPointer{} Known{+n2}: Empty.absurd(Fits(v,IsPointer{}),F.no(ok))
    case IsPointer{} AnyByte{}: Empty.absurd(Fits(v,IsPointer{}),F.no(ok))
    case IsPointer{} AnyWord{}: Empty.absurd(Fits(v,IsPointer{}),F.no(ok))
    case IsPointer{} IsBig{+n2}: Empty.absurd(Fits(v,IsPointer{}),F.no(ok))
    case IsPointer{} AnyLong{}: Empty.absurd(Fits(v,IsPointer{}),F.no(ok))
    case IsPointer{} InRecord{+o2,+fs2}: Empty.absurd(Fits(v,IsPointer{}),F.no(ok))
    case IsPointer{} IsPointer{}: fit
    case IsPointer{} IsUpper{}: Empty.absurd(Fits(v,IsPointer{}),F.no(ok))
    case IsPointer{} IsHead{+cs2}: Empty.absurd(Fits(v,IsPointer{}),F.no(ok))
    case IsPointer{} IsTable{+cs2}: Empty.absurd(Fits(v,IsPointer{}),F.no(ok))
    case IsPointer{} IsFloor{+cs2}: Empty.absurd(Fits(v,IsPointer{}),F.no(ok))
    case IsPointer{} IsLow{}: Empty.absurd(Fits(v,IsPointer{}),F.no(ok))
    case IsPointer{} IsScale{}: Empty.absurd(Fits(v,IsPointer{}),F.no(ok))
    case IsPointer{} InRow{+o2,+cs2}: Empty.absurd(Fits(v,IsPointer{}),F.no(ok))
    case IsUpper{} No{}: Empty.absurd(Fits(v,IsUpper{}),F.no(ok))
    case IsUpper{} Yes{}: Empty.absurd(Fits(v,IsUpper{}),F.no(ok))
    case IsUpper{} AnyBit{}: Empty.absurd(Fits(v,IsUpper{}),F.no(ok))
    case IsUpper{} Known{+n2}: Empty.absurd(Fits(v,IsUpper{}),F.no(ok))
    case IsUpper{} AnyByte{}: Empty.absurd(Fits(v,IsUpper{}),F.no(ok))
    case IsUpper{} AnyWord{}: Empty.absurd(Fits(v,IsUpper{}),F.no(ok))
    case IsUpper{} IsBig{+n2}: Empty.absurd(Fits(v,IsUpper{}),F.no(ok))
    case IsUpper{} AnyLong{}: Empty.absurd(Fits(v,IsUpper{}),F.no(ok))
    case IsUpper{} InRecord{+o2,+fs2}: Empty.absurd(Fits(v,IsUpper{}),F.no(ok))
    case IsUpper{} IsPointer{}: Empty.absurd(Fits(v,IsUpper{}),F.no(ok))
    case IsUpper{} IsUpper{}: fit
    case IsUpper{} IsHead{+cs2}: Empty.absurd(Fits(v,IsUpper{}),F.no(ok))
    case IsUpper{} IsTable{+cs2}: Empty.absurd(Fits(v,IsUpper{}),F.no(ok))
    case IsUpper{} IsFloor{+cs2}: Empty.absurd(Fits(v,IsUpper{}),F.no(ok))
    case IsUpper{} IsLow{}: Empty.absurd(Fits(v,IsUpper{}),F.no(ok))
    case IsUpper{} IsScale{}: Empty.absurd(Fits(v,IsUpper{}),F.no(ok))
    case IsUpper{} InRow{+o2,+cs2}: Empty.absurd(Fits(v,IsUpper{}),F.no(ok))
    case IsHead{+cs} No{}: Empty.absurd(Fits(v,IsHead{cs}),F.no(ok))
    case IsHead{+cs} Yes{}: Empty.absurd(Fits(v,IsHead{cs}),F.no(ok))
    case IsHead{+cs} AnyBit{}: Empty.absurd(Fits(v,IsHead{cs}),F.no(ok))
    case IsHead{+cs} Known{+n2}: Empty.absurd(Fits(v,IsHead{cs}),F.no(ok))
    case IsHead{+cs} AnyByte{}: Empty.absurd(Fits(v,IsHead{cs}),F.no(ok))
    case IsHead{+cs} AnyWord{}: Empty.absurd(Fits(v,IsHead{cs}),F.no(ok))
    case IsHead{+cs} IsBig{+n2}: Empty.absurd(Fits(v,IsHead{cs}),F.no(ok))
    case IsHead{+cs} AnyLong{}: Empty.absurd(Fits(v,IsHead{cs}),F.no(ok))
    case IsHead{+cs} InRecord{+o2,+fs2}: Empty.absurd(Fits(v,IsHead{cs}),F.no(ok))
    case IsHead{+cs} IsPointer{}: Empty.absurd(Fits(v,IsHead{cs}),F.no(ok))
    case IsHead{+cs} IsUpper{}: Empty.absurd(Fits(v,IsHead{cs}),F.no(ok))
    case IsHead{+cs} IsHead{+cs2}: 
      %Equal.sym(M.Columns,cs,cs2,columns_are(cs,cs2,ok)) : Fits(v,IsHead{_})
      fit
    case IsHead{+cs} IsTable{+cs2}: Empty.absurd(Fits(v,IsHead{cs}),F.no(ok))
    case IsHead{+cs} IsFloor{+cs2}: Empty.absurd(Fits(v,IsHead{cs}),F.no(ok))
    case IsHead{+cs} IsLow{}: Empty.absurd(Fits(v,IsHead{cs}),F.no(ok))
    case IsHead{+cs} IsScale{}: Empty.absurd(Fits(v,IsHead{cs}),F.no(ok))
    case IsHead{+cs} InRow{+o2,+cs2}: Empty.absurd(Fits(v,IsHead{cs}),F.no(ok))
    case IsTable{+cs} No{}: Empty.absurd(Fits(v,IsTable{cs}),F.no(ok))
    case IsTable{+cs} Yes{}: Empty.absurd(Fits(v,IsTable{cs}),F.no(ok))
    case IsTable{+cs} AnyBit{}: Empty.absurd(Fits(v,IsTable{cs}),F.no(ok))
    case IsTable{+cs} Known{+n2}: Empty.absurd(Fits(v,IsTable{cs}),F.no(ok))
    case IsTable{+cs} AnyByte{}: Empty.absurd(Fits(v,IsTable{cs}),F.no(ok))
    case IsTable{+cs} AnyWord{}: Empty.absurd(Fits(v,IsTable{cs}),F.no(ok))
    case IsTable{+cs} IsBig{+n2}: Empty.absurd(Fits(v,IsTable{cs}),F.no(ok))
    case IsTable{+cs} AnyLong{}: Empty.absurd(Fits(v,IsTable{cs}),F.no(ok))
    case IsTable{+cs} InRecord{+o2,+fs2}: Empty.absurd(Fits(v,IsTable{cs}),F.no(ok))
    case IsTable{+cs} IsPointer{}: Empty.absurd(Fits(v,IsTable{cs}),F.no(ok))
    case IsTable{+cs} IsUpper{}: Empty.absurd(Fits(v,IsTable{cs}),F.no(ok))
    case IsTable{+cs} IsHead{+cs2}: Empty.absurd(Fits(v,IsTable{cs}),F.no(ok))
    case IsTable{+cs} IsTable{+cs2}: 
      %Equal.sym(M.Columns,cs,cs2,columns_are(cs,cs2,ok)) : Fits(v,IsTable{_})
      fit
    case IsTable{+cs} IsFloor{+cs2}: Empty.absurd(Fits(v,IsTable{cs}),F.no(ok))
    case IsTable{+cs} IsLow{}: Empty.absurd(Fits(v,IsTable{cs}),F.no(ok))
    case IsTable{+cs} IsScale{}: Empty.absurd(Fits(v,IsTable{cs}),F.no(ok))
    case IsTable{+cs} InRow{+o2,+cs2}: Empty.absurd(Fits(v,IsTable{cs}),F.no(ok))
    case IsFloor{+cs} No{}: Empty.absurd(Fits(v,IsFloor{cs}),F.no(ok))
    case IsFloor{+cs} Yes{}: Empty.absurd(Fits(v,IsFloor{cs}),F.no(ok))
    case IsFloor{+cs} AnyBit{}: Empty.absurd(Fits(v,IsFloor{cs}),F.no(ok))
    case IsFloor{+cs} Known{+n2}: Empty.absurd(Fits(v,IsFloor{cs}),F.no(ok))
    case IsFloor{+cs} AnyByte{}: Empty.absurd(Fits(v,IsFloor{cs}),F.no(ok))
    case IsFloor{+cs} AnyWord{}: Empty.absurd(Fits(v,IsFloor{cs}),F.no(ok))
    case IsFloor{+cs} IsBig{+n2}: Empty.absurd(Fits(v,IsFloor{cs}),F.no(ok))
    case IsFloor{+cs} AnyLong{}: Empty.absurd(Fits(v,IsFloor{cs}),F.no(ok))
    case IsFloor{+cs} InRecord{+o2,+fs2}: Empty.absurd(Fits(v,IsFloor{cs}),F.no(ok))
    case IsFloor{+cs} IsPointer{}: Empty.absurd(Fits(v,IsFloor{cs}),F.no(ok))
    case IsFloor{+cs} IsUpper{}: Empty.absurd(Fits(v,IsFloor{cs}),F.no(ok))
    case IsFloor{+cs} IsHead{+cs2}: Empty.absurd(Fits(v,IsFloor{cs}),F.no(ok))
    case IsFloor{+cs} IsTable{+cs2}: Empty.absurd(Fits(v,IsFloor{cs}),F.no(ok))
    case IsFloor{+cs} IsFloor{+cs2}: 
      %Equal.sym(M.Columns,cs,cs2,columns_are(cs,cs2,ok)) : Fits(v,IsFloor{_})
      fit
    case IsFloor{+cs} IsLow{}: Empty.absurd(Fits(v,IsFloor{cs}),F.no(ok))
    case IsFloor{+cs} IsScale{}: Empty.absurd(Fits(v,IsFloor{cs}),F.no(ok))
    case IsFloor{+cs} InRow{+o2,+cs2}: Empty.absurd(Fits(v,IsFloor{cs}),F.no(ok))
    case IsLow{} No{}: Empty.absurd(Fits(v,IsLow{}),F.no(ok))
    case IsLow{} Yes{}: Empty.absurd(Fits(v,IsLow{}),F.no(ok))
    case IsLow{} AnyBit{}: Empty.absurd(Fits(v,IsLow{}),F.no(ok))
    case IsLow{} Known{+n2}: Empty.absurd(Fits(v,IsLow{}),F.no(ok))
    case IsLow{} AnyByte{}: Empty.absurd(Fits(v,IsLow{}),F.no(ok))
    case IsLow{} AnyWord{}: Empty.absurd(Fits(v,IsLow{}),F.no(ok))
    case IsLow{} IsBig{+n2}: Empty.absurd(Fits(v,IsLow{}),F.no(ok))
    case IsLow{} AnyLong{}: Empty.absurd(Fits(v,IsLow{}),F.no(ok))
    case IsLow{} InRecord{+o2,+fs2}: Empty.absurd(Fits(v,IsLow{}),F.no(ok))
    case IsLow{} IsPointer{}: Empty.absurd(Fits(v,IsLow{}),F.no(ok))
    case IsLow{} IsUpper{}: Empty.absurd(Fits(v,IsLow{}),F.no(ok))
    case IsLow{} IsHead{+cs2}: Empty.absurd(Fits(v,IsLow{}),F.no(ok))
    case IsLow{} IsTable{+cs2}: Empty.absurd(Fits(v,IsLow{}),F.no(ok))
    case IsLow{} IsFloor{+cs2}: Empty.absurd(Fits(v,IsLow{}),F.no(ok))
    case IsLow{} IsLow{}: fit
    case IsLow{} IsScale{}: Empty.absurd(Fits(v,IsLow{}),F.no(ok))
    case IsLow{} InRow{+o2,+cs2}: Empty.absurd(Fits(v,IsLow{}),F.no(ok))
    case IsScale{} No{}: Empty.absurd(Fits(v,IsScale{}),F.no(ok))
    case IsScale{} Yes{}: Empty.absurd(Fits(v,IsScale{}),F.no(ok))
    case IsScale{} AnyBit{}: Empty.absurd(Fits(v,IsScale{}),F.no(ok))
    case IsScale{} Known{+n2}: Empty.absurd(Fits(v,IsScale{}),F.no(ok))
    case IsScale{} AnyByte{}: Empty.absurd(Fits(v,IsScale{}),F.no(ok))
    case IsScale{} AnyWord{}: Empty.absurd(Fits(v,IsScale{}),F.no(ok))
    case IsScale{} IsBig{+n2}: Empty.absurd(Fits(v,IsScale{}),F.no(ok))
    case IsScale{} AnyLong{}: Empty.absurd(Fits(v,IsScale{}),F.no(ok))
    case IsScale{} InRecord{+o2,+fs2}: Empty.absurd(Fits(v,IsScale{}),F.no(ok))
    case IsScale{} IsPointer{}: Empty.absurd(Fits(v,IsScale{}),F.no(ok))
    case IsScale{} IsUpper{}: Empty.absurd(Fits(v,IsScale{}),F.no(ok))
    case IsScale{} IsHead{+cs2}: Empty.absurd(Fits(v,IsScale{}),F.no(ok))
    case IsScale{} IsTable{+cs2}: Empty.absurd(Fits(v,IsScale{}),F.no(ok))
    case IsScale{} IsFloor{+cs2}: Empty.absurd(Fits(v,IsScale{}),F.no(ok))
    case IsScale{} IsLow{}: Empty.absurd(Fits(v,IsScale{}),F.no(ok))
    case IsScale{} IsScale{}: fit
    case IsScale{} InRow{+o2,+cs2}: Empty.absurd(Fits(v,IsScale{}),F.no(ok))
    case InRow{+o,+cs} No{}: Empty.absurd(Fits(v,InRow{o,cs}),F.no(ok))
    case InRow{+o,+cs} Yes{}: Empty.absurd(Fits(v,InRow{o,cs}),F.no(ok))
    case InRow{+o,+cs} AnyBit{}: Empty.absurd(Fits(v,InRow{o,cs}),F.no(ok))
    case InRow{+o,+cs} Known{+n2}: Empty.absurd(Fits(v,InRow{o,cs}),F.no(ok))
    case InRow{+o,+cs} AnyByte{}: Empty.absurd(Fits(v,InRow{o,cs}),F.no(ok))
    case InRow{+o,+cs} AnyWord{}: Empty.absurd(Fits(v,InRow{o,cs}),F.no(ok))
    case InRow{+o,+cs} IsBig{+n2}: Empty.absurd(Fits(v,InRow{o,cs}),F.no(ok))
    case InRow{+o,+cs} AnyLong{}: Empty.absurd(Fits(v,InRow{o,cs}),F.no(ok))
    case InRow{+o,+cs} InRecord{+o2,+fs2}: Empty.absurd(Fits(v,InRow{o,cs}),F.no(ok))
    case InRow{+o,+cs} IsPointer{}: Empty.absurd(Fits(v,InRow{o,cs}),F.no(ok))
    case InRow{+o,+cs} IsUpper{}: Empty.absurd(Fits(v,InRow{o,cs}),F.no(ok))
    case InRow{+o,+cs} IsHead{+cs2}: Empty.absurd(Fits(v,InRow{o,cs}),F.no(ok))
    case InRow{+o,+cs} IsTable{+cs2}: Empty.absurd(Fits(v,InRow{o,cs}),F.no(ok))
    case InRow{+o,+cs} IsFloor{+cs2}: Empty.absurd(Fits(v,InRow{o,cs}),F.no(ok))
    case InRow{+o,+cs} IsLow{}: Empty.absurd(Fits(v,InRow{o,cs}),F.no(ok))
    case InRow{+o,+cs} IsScale{}: Empty.absurd(Fits(v,InRow{o,cs}),F.no(ok))
    case InRow{+o,+cs} InRow{+o2,+cs2}: 
      +one = first_of(Nat.is_eq(o,o2),same_columns(cs,cs2),ok)
      +two = second_of(Nat.is_eq(o,o2),same_columns(cs,cs2),ok)
      %Equal.sym(Nat,o,o2,M.equal(o,o2,one)) : Fits(v,InRow{_,cs})
      %Equal.sym(M.Columns,cs,cs2,columns_are(cs,cs2,two)) : Fits(v,InRow{o2,_})
      fit

def wide_fits(k: Sort, +v: D.V, fit: Fits(v,k)) -> Fits(v,wide(k)):
  match k:
    case No{}: (False{},fit)
    case Yes{}: (True{},fit)
    case Known{n}: (n,fit)
    case AnyBit{}: fit
    case AnyByte{}: fit
    case AnyWord{}: fit
    case IsBig{+n}: fit
    case AnyLong{}: fit
    case InRecord{+o,+fs}: fit
    case IsPointer{}: fit
    case IsUpper{}: fit
    case IsHead{+cs}: fit
    case IsTable{+cs}: fit
    case IsFloor{+cs}: fit
    case IsLow{}: fit
    case IsScale{}: fit
    case InRow{+o,+cs}: fit

# The facts about locals survive both operations on frames.
def Known_of(+v: Maybe<&2,D.V>, k: Maybe<&2,Sort>) -> Data:
  match k:
    case None{}: Unit
    case Some{k}: Holds(v,k)

def picked(b: Bool, +n: Nat, +i: Nat, +env: D.Env, +k: Sort, +more: Maybe<&2,Sort>, same: {b == Nat.is_eq(n,i) : Bool},
           here: Holds(D.look(env,i),k), there: Known_of(D.look(env,n),more)) ->
  Known_of(D.look(env,n),Bool.pick(Maybe<&2,Sort>,b,Some{k},more)):
  match b:
    case True{}:
      %Equal.sym(Nat,n,i,M.equal(n,i,Equal.sym(Bool,True{},Nat.is_eq(n,i),same))) : Holds(D.look(env,_),k)
      here
    case False{}: there

def looks(e: Frame, +n: Nat, +env: D.Env, framed: Framed(env,e)) -> Known_of(D.look(env,n),look(e,n)):
  match e:
    case NoLocals{}: Unit{}
    case Local{+i,+k,+rest}:
      (here,there) = framed
      picked(Nat.is_eq(n,i),n,i,env,k,look(rest,n),{==},here,looks(rest,n,env,there))

def left_out(b: Bool, +n: Nat, +i: Nat, +u: D.V, +env: D.Env, +k: Sort, +rest: Frame, same: {b == Nat.is_eq(i,n) : Bool},
             here: Holds(D.look(env,i),k), there: Framed(D.Bind{n,u,env},rest)) ->
  Framed(D.Bind{n,u,env},Bool.pick(Frame,b,rest,Local{i,k,rest})):
  match b:
    case True{}: there
    case False{}:
      %same : +Sigma<Holds(Bool.pick(Maybe<&2,D.V>,_,Some{u},D.look(env,i)),k), _ => Framed(D.Bind{n,u,env},rest)>
      (here,there)

def without_fits(e: Frame, +n: Nat, +u: D.V, +env: D.Env, framed: Framed(env,e)) -> Framed(D.Bind{n,u,env},without(e,n)):
  match e:
    case NoLocals{}: Unit{}
    case Local{+i,+k,+rest}:
      (here,there) = framed
      left_out(Nat.is_eq(i,n),n,i,u,env,k,without(rest,n),{==},here,without_fits(rest,n,u,env,there))

def itself(n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: itself(k)

def bind_fits(+n: Nat, +k: Sort, +e: Frame, +u: D.V, +env: D.Env, framed: Framed(env,e), +fit: Fits(u,k)) ->
  Framed(D.Bind{n,u,env},bind(n,k,e)):
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},itself(n)) :
    +Sigma<Holds(Bool.pick(Maybe<&2,D.V>,_,Some{u},D.look(env,n)),k), _ => Framed(D.Bind{n,u,env},without(e,n))>
  (fit,without_fits(e,n,u,env,framed))

def wide_holds(v: Maybe<&2,D.V>, +k: Sort, fit: Holds(v,k)) -> Holds(v,wide(k)):
  match v:
    case None{}: Empty.absurd(Holds(None{},wide(k)),fit)
    case Some{+v}: wide_fits(k,v,fit)

def covers_holds(v: Maybe<&2,D.V>, +k: Sort, +j: Sort, ok: {covers(k,j) == True{} : Bool}, fit: Holds(v,j)) -> Holds(v,k):
  match v:
    case None{}: Empty.absurd(Holds(None{},k),fit)
    case Some{+v}: covers_fits(k,j,v,ok,fit)

def widened_left(b: Bool, +i: Nat, +k: Sort, +rest: Frame, +env: D.Env, here: Holds(D.look(env,i),k), there: Framed(env,rest)) ->
  Framed(env,widened(b,i,k,rest)):
  match b:
    case True{}: (wide_holds(D.look(env,i),k,here),there)
    case False{}: there

def kept_left(b: Bool, +i: Nat, +k: Sort, +j: Sort, +rest: Frame, +env: D.Env, here: Holds(D.look(env,i),k), there: Framed(env,rest)) ->
  Framed(env,kept(b,i,k,j,rest)):
  match b:
    case True{}: (here,there)
    case False{}: widened_left(covers(wide(k),j),i,k,rest,env,here,there)

def entry_left(j: Maybe<&2,Sort>, +i: Nat, +k: Sort, +rest: Frame, +env: D.Env, here: Holds(D.look(env,i),k), there: Framed(env,rest)) ->
  Framed(env,entry(j,i,k,rest)):
  match j:
    case None{}: there
    case Some{+j}: kept_left(covers(k,j),i,k,j,rest,env,here,there)

def join_left(a: Frame, +b: Frame, +env: D.Env, framed: Framed(env,a)) -> Framed(env,join(a,b)):
  match a:
    case NoLocals{}: Unit{}
    case Local{+i,+k,+rest}:
      (here,there) = framed
      entry_left(look(b,i),i,k,join(rest,b),env,here,join_left(rest,b,env,there))

def widened_right(b: Bool, +i: Nat, +k: Sort, +j: Sort, +rest: Frame, +env: D.Env, same: {b == covers(wide(k),j) : Bool},
                  here: Holds(D.look(env,i),j), there: Framed(env,rest)) -> Framed(env,widened(b,i,k,rest)):
  match b:
    case True{}: (covers_holds(D.look(env,i),wide(k),j,Equal.sym(Bool,True{},covers(wide(k),j),same),here),there)
    case False{}: there

def kept_right(b: Bool, +i: Nat, +k: Sort, +j: Sort, +rest: Frame, +env: D.Env, same: {b == covers(k,j) : Bool},
               here: Holds(D.look(env,i),j), there: Framed(env,rest)) -> Framed(env,kept(b,i,k,j,rest)):
  match b:
    case True{}: (covers_holds(D.look(env,i),k,j,Equal.sym(Bool,True{},covers(k,j),same),here),there)
    case False{}: widened_right(covers(wide(k),j),i,k,j,rest,env,{==},here,there)

def entry_right(j: Maybe<&2,Sort>, +i: Nat, +k: Sort, +rest: Frame, +env: D.Env, here: Known_of(D.look(env,i),j), there: Framed(env,rest)) ->
  Framed(env,entry(j,i,k,rest)):
  match j:
    case None{}: there
    case Some{+j}: kept_right(covers(k,j),i,k,j,rest,env,{==},here,there)

def join_right(a: Frame, +b: Frame, +env: D.Env, +framed: Framed(env,b)) -> Framed(env,join(a,b)):
  match a:
    case NoLocals{}: Unit{}
    case Local{+i,+k,+rest}: entry_right(look(b,i),i,k,join(rest,b),env,looks(b,i,env,framed),join_right(rest,b,env,framed))

def exits_left(a: Exits, b: Exits, d: Nat, +env: D.Env, here: Leaves(a,d,env)) -> Leaves(join_exits(a,b),d,env):
  match a b d:
    case NoExit{} +b +d: Empty.absurd(Leaves(b,d,env),here)
    case Way{_,_} NoExit{} _: here
    case Way{None{},+r} Way{+f,+s} 0n: Empty.absurd(Leaves(Way{join_frames(None{},f),join_exits(r,s)},0n,env),here)
    case Way{Some{_},_} Way{None{},_} 0n: here
    case Way{Some{+a},_} Way{Some{+b},_} 0n: join_left(a,b,env,here)
    case Way{_,+r} Way{_,+s} 1n+ +d: exits_left(r,s,d,env,here)

def exits_right(a: Exits, b: Exits, d: Nat, +env: D.Env, here: Leaves(b,d,env)) -> Leaves(join_exits(a,b),d,env):
  match a b d:
    case NoExit{} _ _: here
    case Way{+e,+r} NoExit{} +d: Empty.absurd(Leaves(Way{e,r},d,env),here)
    case Way{None{},_} Way{_,_} 0n: here
    case Way{Some{+a},+r} Way{None{},+s} 0n: Empty.absurd(Leaves(Way{Some{a},join_exits(r,s)},0n,env),here)
    case Way{Some{+a},_} Way{Some{+b},_} 0n: join_right(a,b,env,here)
    case Way{_,+r} Way{_,+s} 1n+ +d: exits_right(r,s,d,env,here)

# The kernel evaluates an argument again wherever it is used. These hand on
# a value that is written out, and change nothing else.
def settle_sort(k: Sort, next: @+k:Sort -> Maybe<&2,Ends>) -> Maybe<&2,Ends>:
  match k:
    case No{}: next(No{})
    case Yes{}: next(Yes{})
    case AnyBit{}: next(AnyBit{})
    case Known{+n}: next(Known{n})
    case AnyByte{}: next(AnyByte{})
    case AnyWord{}: next(AnyWord{})
    case IsBig{+n}: next(IsBig{n})
    case AnyLong{}: next(AnyLong{})
    case InRecord{+o,+fs}: next(InRecord{o,fs})
    case IsPointer{}: next(IsPointer{})
    case IsUpper{}: next(IsUpper{})
    case IsHead{+cs}: next(IsHead{cs})
    case IsTable{+cs}: next(IsTable{cs})
    case IsFloor{+cs}: next(IsFloor{cs})
    case IsLow{}: next(IsLow{})
    case IsScale{}: next(IsScale{})
    case InRow{+o,+cs}: next(InRow{o,cs})

def settle_sorts(ks: Sorts, next: @+ks:Sorts -> Maybe<&2,Ends>) -> Maybe<&2,Ends>:
  match ks:
    case NoSorts{}: next(NoSorts{})
    case AndSort{k,ks}: settle_sort(k,+k => settle_sorts(ks,+ks => next(AndSort{k,ks})))

def settle_frame(e: Frame, next: @+e:Frame -> Maybe<&2,Ends>) -> Maybe<&2,Ends>:
  match e:
    case NoLocals{}: next(NoLocals{})
    case Local{+i,k,rest}: settle_sort(k,+k => settle_frame(rest,+rest => next(Local{i,k,rest})))

def settle_exits(ex: Exits, next: @+ex:Exits -> Maybe<&2,Ends>) -> Maybe<&2,Ends>:
  match ex:
    case NoExit{}: next(NoExit{})
    case Way{None{},rest}: settle_exits(rest,+rest => next(Way{None{},rest}))
    case Way{Some{e},rest}: settle_frame(e,+e => settle_exits(rest,+rest => next(Way{Some{e},rest})))

def settle_state(state: Maybe<&2,State>, next: @+state:Maybe<&2,State> -> Maybe<&2,Ends>) -> Maybe<&2,Ends>:
  match state:
    case None{}: next(None{})
    case Some{At{e,ks}}: settle_frame(e,+e => settle_sorts(ks,+ks => next(Some{At{e,ks}})))

def settle_ends(o: Maybe<&2,Ends>, next: @+o:Maybe<&2,Ends> -> Maybe<&2,Ends>) -> Maybe<&2,Ends>:
  match o:
    case None{}: next(None{})
    case Some{Ends{state,ex}}: settle_state(state,+state => settle_exits(ex,+ex => next(Some{Ends{state,ex}})))

def settled(o: Maybe<&2,Ends>) -> Maybe<&2,Ends>:
  settle_ends(o,+o => o)

def sort_same(k: Sort, -next: @+k:Sort -> Maybe<&2,Ends>) -> {settle_sort(k,next) == next(k) : Maybe<&2,Ends>}:
  match k:
    case No{}: {==}
    case Yes{}: {==}
    case AnyBit{}: {==}
    case Known{_}: {==}
    case AnyByte{}: {==}
    case AnyWord{}: {==}
    case IsBig{_}: {==}
    case AnyLong{}: {==}
    case InRecord{_,_}: {==}
    case IsPointer{}: {==}
    case IsUpper{}: {==}
    case IsHead{_}: {==}
    case IsTable{_}: {==}
    case IsFloor{_}: {==}
    case IsLow{}: {==}
    case IsScale{}: {==}
    case InRow{_,_}: {==}

def sorts_same(ks: Sorts, -next: @+ks:Sorts -> Maybe<&2,Ends>) -> {settle_sorts(ks,next) == next(ks) : Maybe<&2,Ends>}:
  match ks:
    case NoSorts{}: {==}
    case AndSort{+k,+ks}:
      %Equal.sym(Maybe<&2,Ends>,settle_sort(k,+k => settle_sorts(ks,+ks => next(AndSort{k,ks}))),settle_sorts(ks,+ks => next(AndSort{k,ks})),
          sort_same(k,+k => settle_sorts(ks,+ks => next(AndSort{k,ks})))) : {_ == next(AndSort{k,ks}) : Maybe<&2,Ends>}
      sorts_same(ks,+ks => next(AndSort{k,ks}))

def frame_same(e: Frame, -next: @+e:Frame -> Maybe<&2,Ends>) -> {settle_frame(e,next) == next(e) : Maybe<&2,Ends>}:
  match e:
    case NoLocals{}: {==}
    case Local{+i,+k,+rest}:
      %Equal.sym(Maybe<&2,Ends>,settle_sort(k,+k => settle_frame(rest,+rest => next(Local{i,k,rest}))),settle_frame(rest,+rest => next(Local{i,k,rest})),
          sort_same(k,+k => settle_frame(rest,+rest => next(Local{i,k,rest})))) : {_ == next(Local{i,k,rest}) : Maybe<&2,Ends>}
      frame_same(rest,+rest => next(Local{i,k,rest}))

def exits_same(ex: Exits, -next: @+ex:Exits -> Maybe<&2,Ends>) -> {settle_exits(ex,next) == next(ex) : Maybe<&2,Ends>}:
  match ex:
    case NoExit{}: {==}
    case Way{None{},+rest}: exits_same(rest,+rest => next(Way{None{},rest}))
    case Way{Some{+e},+rest}:
      %Equal.sym(Maybe<&2,Ends>,settle_frame(e,+e => settle_exits(rest,+rest => next(Way{Some{e},rest}))),settle_exits(rest,+rest => next(Way{Some{e},rest})),
          frame_same(e,+e => settle_exits(rest,+rest => next(Way{Some{e},rest})))) : {_ == next(Way{Some{e},rest}) : Maybe<&2,Ends>}
      exits_same(rest,+rest => next(Way{Some{e},rest}))

def state_same(state: Maybe<&2,State>, -next: @+state:Maybe<&2,State> -> Maybe<&2,Ends>) -> {settle_state(state,next) == next(state) : Maybe<&2,Ends>}:
  match state:
    case None{}: {==}
    case Some{At{+e,+ks}}:
      %Equal.sym(Maybe<&2,Ends>,settle_frame(e,+e => settle_sorts(ks,+ks => next(Some{At{e,ks}}))),settle_sorts(ks,+ks => next(Some{At{e,ks}})),
          frame_same(e,+e => settle_sorts(ks,+ks => next(Some{At{e,ks}})))) : {_ == next(Some{At{e,ks}}) : Maybe<&2,Ends>}
      sorts_same(ks,+ks => next(Some{At{e,ks}}))

def ends_same(o: Maybe<&2,Ends>, -next: @+o:Maybe<&2,Ends> -> Maybe<&2,Ends>) -> {settle_ends(o,next) == next(o) : Maybe<&2,Ends>}:
  match o:
    case None{}: {==}
    case Some{Ends{+state,+ex}}:
      %Equal.sym(Maybe<&2,Ends>,settle_state(state,+state => settle_exits(ex,+ex => next(Some{Ends{state,ex}}))),settle_exits(ex,+ex => next(Some{Ends{state,ex}})),
          state_same(state,+state => settle_exits(ex,+ex => next(Some{Ends{state,ex}})))) : {_ == next(Some{Ends{state,ex}}) : Maybe<&2,Ends>}
      exits_same(ex,+ex => next(Some{Ends{state,ex}}))

# One instruction. The operands become these, and the locals stay.
def leaves(+e: Frame, ks: Sorts) -> Maybe<&2,Ends>:
  Some{Ends{Some{At{e,ks}},NoExit{}}}

def got(k: Maybe<&2,Sort>, +e: Frame, ks: Sorts) -> Maybe<&2,Ends>:
  match k:
    case None{}: None{}
    case Some{k}: leaves(e,AndSort{k,ks})

def fetched(f: Maybe<&2,Field>, wide: Bool) -> Maybe<&2,Sort>:
  match f wide:
    case Some{LongField{}} True{}: Some{AnyLong{}}
    case Some{SmallField{}} False{}: Some{AnyByte{}}
    case Some{FlagField{}} False{}: Some{AnyBit{}}
    case _ _: None{}

def followed(f: Maybe<&2,Field>) -> Maybe<&2,Sort>:
  match f:
    case Some{WordField{}}: Some{AnyWord{}}
    case Some{ArrayField{cs}}: Some{IsHead{cs}}
    case _: None{}

def moved(f: Maybe<&2,Field>, +n: Nat, +fs: Fields) -> Maybe<&2,Sort>:
  match f:
    case Some{_}: Some{InRecord{n,fs}}
    case None{}: None{}

def moved_cell(f: Maybe<&2,Field>, +n: Nat, +cs: M.Columns) -> Maybe<&2,Sort>:
  match f:
    case Some{_}: Some{InRow{n,cs}}
    case None{}: None{}

def literal(c: D.Constant) -> Sort:
  match c:
    case D.No{}: No{}
    case D.Yes{}: Yes{}
    case D.Small{n}: Known{n}
    case D.Large{n}: IsBig{W.number(n)}
    case D.Wide{_}: AnyLong{}
    case D.Count{}: IsUpper{}
    case D.Aliases{}: No{}

def related(r: D.Relation) -> Sort:
  match r:
    case D.And{}: AnyLong{}
    case D.Or{}: AnyLong{}
    case D.Xor{}: AnyLong{}
    case D.Sub{}: AnyLong{}
    case _: AnyBit{}

# These compare two numbers of at most 32 bits.
def compared(top: Sort, next: Sort) -> Bool:
  match top next:
    case AnyByte{} AnyByte{}: True{}
    case AnyBit{} AnyByte{}: True{}
    case AnyByte{} AnyBit{}: True{}
    case AnyBit{} AnyWord{}: True{}
    case AnyWord{} AnyBit{}: True{}
    case AnyByte{} AnyWord{}: True{}
    case AnyWord{} AnyByte{}: True{}
    case IsBig{_} AnyWord{}: True{}
    case AnyWord{} IsBig{_}: True{}
    case AnyWord{} AnyWord{}: True{}
    case _ _: False{}

def when(b: Bool, k: Sort) -> Maybe<&2,Sort>:
  match b:
    case True{}: Some{k}
    case False{}: None{}

def is_bit(k: Sort) -> Bool:
  match k:
    case No{}: True{}
    case Yes{}: True{}
    case AnyBit{}: True{}
    case _: False{}

def exit_at(d: Nat, e: Frame) -> Exits:
  match d:
    case 0n: Way{Some{e},NoExit{}}
    case 1n+d: Way{None{},exit_at(d,e)}

def branched(b: Bool, +d: Nat, +e: Frame) -> Maybe<&2,Ends>:
  match b:
    case True{}: Some{Ends{Some{At{e,NoSorts{}}},exit_at(d,e)}}
    case False{}: None{}

def instruction(op: D.Op, ks: Sorts, +e: Frame) -> Maybe<&2,Ends>:
  match op ks:
    case D.Get{n} ks: got(look(e,n),e,ks)
    case D.Set{n} AndSort{k,ks}: leaves(bind(n,k,e),ks)
    case D.Tee{n} AndSort{+k,ks}: leaves(bind(n,k,e),AndSort{k,ks})
    case D.Drop{} AndSort{_,ks}: leaves(e,ks)
    case D.ReadSP{} ks: leaves(e,AndSort{IsPointer{},ks})
    case D.WriteSP{} AndSort{IsPointer{},ks}: leaves(e,ks)
    case D.Literal{c} ks: leaves(e,AndSort{literal(c),ks})
    case D.Zero32{} AndSort{No{},ks}: got(Some{AnyBit{}},e,ks)
    case D.Zero32{} AndSort{Yes{},ks}: got(Some{AnyBit{}},e,ks)
    case D.Zero32{} AndSort{AnyBit{},ks}: got(Some{AnyBit{}},e,ks)
    case D.Zero32{} AndSort{AnyWord{},ks}: got(Some{AnyBit{}},e,ks)
    case D.Zero64{} AndSort{AnyLong{},ks}: got(Some{AnyBit{}},e,ks)
    case D.Add32{} AndSort{Yes{},AndSort{InRecord{0n,+fs},ks}}: got(moved(at(fs,1n),1n,fs),e,ks)
    case D.Add32{} AndSort{Yes{},AndSort{InRow{0n,+cs},ks}}: got(moved_cell(at(row(cs),1n),1n,cs),e,ks)
    case D.Add32{} AndSort{Known{+n},AndSort{InRecord{0n,+fs},ks}}: got(moved(at(fs,n),n,fs),e,ks)
    case D.Add32{} AndSort{Known{+n},AndSort{InRow{0n,+cs},ks}}: got(moved_cell(at(row(cs),n),n,cs),e,ks)
    case D.Add32{} AndSort{IsBig{+n},AndSort{InRecord{0n,+fs},ks}}: got(moved(at(fs,n),n,fs),e,ks)
    case D.Add32{} AndSort{IsBig{+n},AndSort{InRow{0n,+cs},ks}}: got(moved_cell(at(row(cs),n),n,cs),e,ks)
    case D.Add32{} AndSort{IsScale{},AndSort{IsFloor{M.Column{+x,+y,+z,+cs}},ks}}: got(Some{InRow{0n,M.Column{x,y,z,cs}}},e,ks)
    case D.Load{wide,by} AndSort{InRecord{+o,+fs},ks}: got(fetched(at(fs,Nat.add(o,W.number(by))),wide),e,ks)
    case D.Load{wide,by} AndSort{InRow{+o,+cs},ks}: got(fetched(at(row(cs),Nat.add(o,W.number(by))),wide),e,ks)
    case D.Here{wide} AndSort{InRecord{+o,+fs},ks}: got(fetched(at(fs,o),wide),e,ks)
    case D.Here{wide} AndSort{InRow{+o,+cs},ks}: got(fetched(at(row(cs),o),wide),e,ks)
    case D.Here{True{}} AndSort{IsHead{+cs},ks}: got(Some{IsTable{cs}},e,ks)
    case D.Word32{} AndSort{InRecord{+o,+fs},ks}: got(followed(at(fs,o)),e,ks)
    case D.Word32{} AndSort{InRow{+o,+cs},ks}: got(followed(at(row(cs),o)),e,ks)
    case D.Tag{} AndSort{IsHead{+cs},ks}: got(Some{No{}},e,ks)
    case D.Wrap{} AndSort{AnyLong{},ks}: got(Some{IsLow{}},e,ks)
    case D.Wrap{} AndSort{IsTable{+cs},ks}: got(Some{IsFloor{cs}},e,ks)
    case D.Widen{} AndSort{AnyWord{},ks}: got(Some{AnyLong{}},e,ks)
    case D.Shift64{} AndSort{IsUpper{},AndSort{IsTable{+cs},ks}}: got(Some{AnyLong{}},e,ks)
    case D.Shift64{} AndSort{IsUpper{},AndSort{AnyLong{},ks}}: got(Some{AnyLong{}},e,ks)
    case D.Shift64{} AndSort{AnyLong{},AndSort{AnyLong{},ks}}: got(Some{AnyLong{}},e,ks)
    case D.Shift32{} AndSort{Yes{},AndSort{IsLow{},ks}}: got(Some{IsScale{}},e,ks)
    case D.Shift32{} AndSort{Known{+n},AndSort{IsLow{},ks}}: got(Some{IsScale{}},e,ks)
    case D.Times32{} AndSort{Yes{},AndSort{IsLow{},ks}}: got(Some{IsLow{}},e,ks)
    case D.Times32{} AndSort{Known{+n},AndSort{IsLow{},ks}}: got(Some{IsScale{}},e,ks)
    case D.Times32{} AndSort{IsBig{+n},AndSort{IsLow{},ks}}: got(Some{IsScale{}},e,ks)
    case D.Compare{_} AndSort{j,AndSort{k,ks}}: got(when(compared(wide(j),wide(k)),AnyBit{}),e,ks)
    case D.Pair{r} AndSort{AnyLong{},AndSort{AnyLong{},ks}}: leaves(e,AndSort{related(r),ks})
    case D.Restore{} AndSort{No{},ks}: leaves(e,ks)
    case D.Abort{_} _: Some{Ends{None{},NoExit{}}}
    case D.Dead{_} _: Some{Ends{None{},NoExit{}}}
    case D.Br{d} NoSorts{}: Some{Ends{None{},exit_at(d,e)}}
    case D.BrIf{d} AndSort{k,NoSorts{}}: branched(is_bit(k),d,e)
    case _ _: None{}

# The control flow of a program, given all ends of what runs before it.
def guarded(b: Bool, o: Maybe<&2,Ends>) -> Maybe<&2,Ends>:
  match b:
    case True{}: o
    case False{}: None{}

def beside(o: Maybe<&2,Ends>, ex: Exits) -> Maybe<&2,Ends>:
  match o:
    case None{}: None{}
    case Some{Ends{state,own}}: Some{Ends{state,join_exits(own,ex)}}

# The end of a block, where its fall and the branches to it meet.
def meets(e: Maybe<&2,Frame>, state: Maybe<&2,State>, rest: Exits) -> Maybe<&2,Ends>:
  match e state:
    case None{} state: Some{Ends{state,rest}}
    case Some{e} None{}: Some{Ends{Some{At{e,NoSorts{}}},rest}}
    case Some{e} Some{At{f,NoSorts{}}}: Some{Ends{Some{At{join(f,e),NoSorts{}}},rest}}
    case Some{_} Some{At{_,AndSort{_,_}}}: None{}

def after(o: Maybe<&2,Ends>, ex: Exits) -> Maybe<&2,Ends>:
  settled(beside(o,ex))

def left(o: Maybe<&2,Ends>) -> Maybe<&2,Ends>:
  match o:
    case None{}: None{}
    case Some{Ends{state,NoExit{}}}: Some{Ends{state,NoExit{}}}
    case Some{Ends{state,Way{e,rest}}}: meets(e,state,rest)

def append(ks: Sorts, js: Sorts) -> Sorts:
  match ks:
    case NoSorts{}: js
    case AndSort{k,rest}: AndSort{k,append(rest,js)}

def below(state: Maybe<&2,State>, js: Sorts) -> Maybe<&2,State>:
  match state:
    case None{}: None{}
    case Some{At{e,ks}}: Some{At{e,append(ks,js)}}

def restored(o: Maybe<&2,Ends>, js: Sorts) -> Maybe<&2,Ends>:
  match o:
    case None{}: None{}
    case Some{Ends{state,ex}}: Some{Ends{below(state,js),ex}}

# An arm that sees the operands from before it may not branch past them.
def rejoined(js: Sorts, o: Maybe<&2,Ends>) -> Maybe<&2,Ends>:
  match js o:
    case NoSorts{} o: left(o)
    case AndSort{_,_} Some{Ends{state,NoExit{}}}: Some{Ends{state,NoExit{}}}
    case AndSort{_,_} Some{Ends{state,Way{None{},rest}}}: Some{Ends{state,rest}}
    case AndSort{_,_} _: None{}

def one_sort(b: Bool, c: Bool, +k: Sort) -> Maybe<&2,Sort>:
  match b c:
    case True{} _: Some{k}
    case False{} True{}: Some{wide(k)}
    case False{} False{}: None{}

def put(k: Maybe<&2,Sort>, ks: Maybe<&2,Sorts>) -> Maybe<&2,Sorts>:
  match k ks:
    case Some{k} Some{ks}: Some{AndSort{k,ks}}
    case _ _: None{}

def join_sorts(ks: Sorts, js: Sorts) -> Maybe<&2,Sorts>:
  match ks js:
    case NoSorts{} NoSorts{}: Some{NoSorts{}}
    case AndSort{+k,ks} AndSort{+j,js}: put(one_sort(covers(k,j),covers(wide(k),j),k),join_sorts(ks,js))
    case _ _: None{}

def at_state(e: Frame, ks: Maybe<&2,Sorts>, ex: Exits) -> Maybe<&2,Ends>:
  match ks:
    case None{}: None{}
    case Some{ks}: Some{Ends{Some{At{e,ks}},ex}}

def either(o: Maybe<&2,Ends>, q: Maybe<&2,Ends>) -> Maybe<&2,Ends>:
  match o q:
    case Some{Ends{None{},ex}} Some{Ends{state,fx}}: Some{Ends{state,join_exits(ex,fx)}}
    case Some{Ends{Some{At{e,ks}},ex}} Some{Ends{None{},fx}}: Some{Ends{Some{At{e,ks}},join_exits(ex,fx)}}
    case Some{Ends{Some{At{e,ks}},ex}} Some{Ends{Some{At{f,js}},fx}}: at_state(join(e,f),join_sorts(ks,js),join_exits(ex,fx))
    case _ _: None{}

def resumed(o: Maybe<&2,Ends>, +e: Frame) -> Maybe<&2,Ends>:
  match o:
    case None{}: None{}
    case Some{Ends{None{},_}}: Some{Ends{None{},NoExit{}}}
    case Some{Ends{Some{At{_,ks}},_}}: Some{Ends{Some{At{e,ks}},NoExit{}}}

def entered(n: Nat, ks: Sorts, e: Frame) -> Maybe<&2,Ends>:
  match n ks:
    case 0n _: leaves(e,NoSorts{})
    case 1n+ +n AndSort{k,ks}: entered(n,ks,bind(n,k,e))
    case 1n+_ NoSorts{}: None{}

def pending(n: Nat, ks: Sorts) -> Sorts:
  match n ks:
    case 0n ks: ks
    case 1n+n AndSort{_,ks}: pending(n,ks)
    case 1n+_ NoSorts{}: NoSorts{}

# The arguments of the call that follows moved arrays.
def is_size(k: Sort) -> Bool:
  match k:
    case AnyBit{}: True{}
    case AnyByte{}: True{}
    case IsBig{_}: True{}
    case _: False{}

def is_pointer(k: Sort) -> Bool:
  match k:
    case InRecord{_,_}: True{}
    case IsHead{_}: True{}
    case InRow{_,_}: True{}
    case _: False{}

def check_by(~loop: @+bound:Maybe<&2,Nat> -> @+b:D.Code -> @+e:Frame -> Maybe<&2,Ends>, p: D.Code, o: Maybe<&2,Ends>) -> Maybe<&2,Ends>:
  match p o:
    case D.End{} o: o
    case _ None{}: None{}
    case _ Some{Ends{None{},ex}}: Some{Ends{None{},ex}}
    case D.Do{op,p} Some{Ends{Some{At{e,ks}},ex}}: check_by(~loop,p,after(instruction(op,ks,e),ex))
    case D.Block{b,p} Some{Ends{Some{At{e,ks}},ex}}:
      check_by(~loop,p,after(restored(left(check_by(~loop,b,leaves(e,NoSorts{}))),ks),ex))
    case D.Loop{_,bound,b,p} Some{Ends{Some{At{e,NoSorts{}}},ex}}: check_by(~loop,p,after(loop(bound,b,e),ex))
    case D.If32{y,n,p} Some{Ends{Some{At{+e,AndSort{k,+ks}}},ex}}:
      guarded(is_bit(k),check_by(~loop,p,after(rejoined(ks,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)))),ex)))
    case D.If64{y,n,p} Some{Ends{Some{At{+e,AndSort{k,+ks}}},ex}}:
      guarded(is_bit(k),check_by(~loop,p,after(rejoined(ks,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)))),ex)))
    case D.IfElse{y,n,p} Some{Ends{Some{At{+e,AndSort{k,ks}}},ex}}:
      guarded(is_bit(k),check_by(~loop,p,after(restored(left(either(check_by(~loop,y,leaves(e,NoSorts{})),check_by(~loop,n,leaves(e,NoSorts{})))),ks),ex)))
    case D.IfVoid{y,p} Some{Ends{Some{At{+e,AndSort{k,ks}}},ex}}:
      guarded(is_bit(k),check_by(~loop,p,after(restored(left(either(check_by(~loop,y,leaves(e,NoSorts{})),leaves(e,NoSorts{}))),ks),ex)))
    case D.Call{_,+n,b,p} Some{Ends{Some{At{e,+ks}},ex}}:
      check_by(~loop,p,after(restored(resumed(check_by(~loop,b,entered(n,ks,NoLocals{})),e),pending(n,ks)),ex))
    case D.Resolve{_,p} Some{Ends{Some{At{e,AndSort{k,AndSort{+j,ks}}}},ex}}:
      guarded(is_size(wide(k)),guarded(is_pointer(j),check_by(~loop,p,after(leaves(e,AndSort{j,ks}),ex))))
    case _ _: None{}

# A loop inside another one is not covered.
def no_loop(+bound: Maybe<&2,Nat>, +b: D.Code, +e: Frame) -> Maybe<&2,Ends>:
  None{}

def round(b: D.Code, e: Frame) -> Maybe<&2,Ends>:
  check_by(~no_loop,b,leaves(e,NoSorts{}))

def covers_local(+k: Sort, j: Maybe<&2,Sort>) -> Bool:
  match j:
    case None{}: False{}
    case Some{j}: covers(k,j)

def covers_frame(e: Frame, +f: Frame) -> Bool:
  match e:
    case NoLocals{}: True{}
    case Local{+i,k,rest}: Bool.and(covers_local(k,look(f,i)),covers_frame(rest,f))

# Join the locals at the end of a round into those at its start.
def grown(o: Maybe<&2,Ends>, +e: Frame) -> Frame:
  match o:
    case Some{Ends{_,Way{Some{f},_}}}: join(e,f)
    case _: e

def starts_again(+e: Frame, o: Maybe<&2,Ends>) -> Bool:
  match o:
    case Some{Ends{_,Way{Some{f},_}}}: covers_frame(e,f)
    case _: True{}

# A branch to the loop itself does not leave it.
def left_loop(o: Maybe<&2,Ends>) -> Maybe<&2,Ends>:
  match o:
    case None{}: None{}
    case Some{Ends{state,NoExit{}}}: Some{Ends{state,NoExit{}}}
    case Some{Ends{state,Way{_,rest}}}: Some{Ends{state,rest}}

# Whether the locals inv hold at the start of every round. If they do not,
# weaker ones may.
def judge(good: Bool, +o: Maybe<&2,Ends>, +inv: Frame, +e: Frame, weaker: Maybe<&2,Ends>) -> Maybe<&2,Ends>:
  match good:
    case True{}: guarded(covers_frame(inv,e),left_loop(o))
    case False{}: weaker

def turning(fuel: Nat, +b: D.Code, +inv: Frame, +e: Frame) -> Maybe<&2,Ends>:
  match fuel:
    case 0n: None{}
    case 1n+ +q:
      settle_ends(round(b,inv),+o => judge(starts_again(inv,o),o,inv,e,settle_frame(grown(o,inv),+f => turning(q,b,f,e))))

def limited(bound: Maybe<&2,Nat>, +e: Frame) -> Bool:
  match bound:
    case None{}: True{}
    case Some{+j}: covers_local(AnyLong{},look(e,j))

def one_loop(+bound: Maybe<&2,Nat>, +b: D.Code, +e: Frame) -> Maybe<&2,Ends>:
  guarded(limited(bound,e),turning(4n,b,e,e))

def check(p: D.Code, o: Maybe<&2,Ends>) -> Maybe<&2,Ends>:
  check_by(~one_loop,p,o)

# The result has the declared width and no branch leaves the function.
def result(k: Sort, wide: Bool) -> Bool:
  match k:
    case No{}: Bool.not(wide)
    case Yes{}: Bool.not(wide)
    case AnyBit{}: Bool.not(wide)
    case Known{_}: Bool.not(wide)
    case AnyByte{}: Bool.not(wide)
    case AnyWord{}: Bool.not(wide)
    case AnyLong{}: wide
    case _: False{}

def closed(ex: Exits) -> Bool:
  match ex:
    case NoExit{}: True{}
    case Way{None{},rest}: closed(rest)
    case Way{Some{_},_}: False{}

def returns(state: Maybe<&2,State>, wide: Bool) -> Bool:
  match state:
    case None{}: True{}
    case Some{At{_,AndSort{k,NoSorts{}}}}: result(k,wide)
    case _: False{}

def verdict(o: Maybe<&2,Ends>, wide: Bool) -> Bool:
  match o:
    case None{}: False{}
    case Some{Ends{state,ex}}: Bool.and(returns(state,wide),closed(ex))

# The kinds of the arguments.
def sort(v: D.V) -> Sort:
  match v:
    case D.Bit{_}: AnyBit{}
    case D.Byte{_}: AnyByte{}
    case D.Word{_}: AnyWord{}
    case D.Big{n}: IsBig{n}
    case D.Long{_}: AnyLong{}
    case D.Place{_,o,r}: InRecord{o,fields(r)}
    case D.Pointer{}: IsPointer{}
    case D.Upper{}: IsUpper{}
    case D.Head{_,_,_,cs,_}: IsHead{cs}
    case D.Table{_,_,cs,_}: IsTable{cs}
    case D.Floor{_,_,cs,_}: IsFloor{cs}
    case D.Low{_}: IsLow{}
    case D.Scale{_,_}: IsScale{}
    case D.Cell{_,o,_,cs,_}: InRow{o,cs}

def frame(env: D.Env) -> Frame:
  match env:
    case D.Base{}: NoLocals{}
    case D.Bind{+i,v,prev}: bind(i,sort(v),frame(prev))
    case D.Again{_,prev}: frame(prev)

def covers_program(p: D.Code, env: D.Env, wide: Bool) -> Bool:
  verdict(check(p,settled(leaves(frame(env),NoSorts{}))),wide)

def as_field(v: Maybe<&2,M.Value>) -> Maybe<&2,Field>:
  match v:
    case None{}: None{}
    case Some{v}: Some{field(v)}

def field_picked(b: Bool, +v: M.Value, +more: Maybe<&2,M.Value>) ->
  {as_field(M.first(b,v,more)) == Bool.pick(Maybe<&2,Field>,b,Some{field(v)},as_field(more)) : Maybe<&2,Field>}:
  match b:
    case True{}: {==}
    case False{}: {==}

def field_at(r: M.Record, +o: Nat) -> {as_field(M.get(r,o)) == at(fields(r),o) : Maybe<&2,Field>}:
  match r:
    case M.End{}: {==}
    case M.Field{+key,_,+v,+rest}:
      %field_at(rest,o) : {as_field(M.first(Nat.is_eq(key,o),v,M.get(rest,o))) == Bool.pick(Maybe<&2,Field>,Nat.is_eq(key,o),Some{field(v)},_) : Maybe<&2,Field>}
      field_picked(Nat.is_eq(key,o),v,M.get(rest,o))

def column_field(w: W.Width, +n: Nat) -> {field(L.value(w,n)) == column(w) : Field}:
  match w:
    case W.Boolean{}: {==}
    case W.Byte{}: {==}
    case W.Halfword{}: {==}
    case W.Unsigned16{}: {==}
    case W.Dword{}: {==}
    case W.Word{}: {==}

def row_fields(cs: M.Columns, +ys: List<&2,Nat>) -> {fields(L.row(cs,ys)) == row(cs) : Fields}:
  match cs:
    case M.Last{}: {==}
    case M.Column{+o,+key,+w,+rest}:
      %row_fields(rest,ys) : {AndField{o,field(L.value(w,S.cell(ys,key))),fields(L.row(rest,ys))} == AndField{o,column(w),_} : Fields}
      %column_field(w,S.cell(ys,key)) : {AndField{o,field(L.value(w,S.cell(ys,key))),fields(L.row(rest,ys))} == AndField{o,_,fields(L.row(rest,ys))} : Fields}
      {==}

def cell_at(+cs: M.Columns, +ys: List<&2,Nat>, +o: Nat) -> {as_field(M.get(L.row(cs,ys),o)) == at(row(cs),o) : Maybe<&2,Field>}:
  %row_fields(cs,ys) : {as_field(M.get(L.row(cs,ys),o)) == at(_,o) : Maybe<&2,Field>}
  field_at(L.row(cs,ys),o)

def moves(out: Maybe<&2,M.Value>, +a: Nat, +n: Nat, +r: M.Record, +e: Frame, +env: D.Env, +s: D.Stack, +ks: Sorts,
          framed: Framed(env,e), rest: FitsAll(s,ks)) ->
  Fine(D.moved(out,a,n,r,env,s),got(moved(as_field(out),n,fields(r)),e,ks)):
  match out:
    case None{}: Unit{}
    case Some{_}: (framed,((a,(r,({==},{==}))),rest))

def moves_cell(out: Maybe<&2,M.Value>, +a: Nat, +n: Nat, +st: Nat, +cs: M.Columns, +ys: List<&2,Nat>, +e: Frame, +env: D.Env, +s: D.Stack, +ks: Sorts,
               framed: Framed(env,e), rest: FitsAll(s,ks)) ->
  Fine(D.moved_cell(out,a,n,st,cs,ys,env,s),got(moved_cell(as_field(out),n,cs),e,ks)):
  match out:
    case None{}: Unit{}
    case Some{_}: (framed,((a,(st,(ys,{==}))),rest))

def fetches(out: Maybe<&2,M.Value>, wide: Bool, +e: Frame, +env: D.Env, +s: D.Stack, +ks: Sorts, framed: Framed(env,e), rest: FitsAll(s,ks)) ->
  Fine(D.fetched(out,wide,env,s),got(fetched(as_field(out),wide),e,ks)):
  match out wide:
    case None{} True{}: Unit{}
    case None{} False{}: Unit{}
    case Some{M.Number{M.Long{+x}}} True{}: (framed,((x,{==}),rest))
    case Some{M.Number{M.Long{+x}}} False{}: Unit{}
    case Some{M.Number{M.Ones{+x}}} True{}: Unit{}
    case Some{M.Number{M.Ones{+x}}} False{}: Unit{}
    case Some{M.Number{M.Small{+x}}} True{}: Unit{}
    case Some{M.Number{M.Small{+x}}} False{}: (framed,((x,{==}),rest))
    case Some{M.Number{M.Flag{+x}}} True{}: Unit{}
    case Some{M.Number{M.Flag{+x}}} False{}: (framed,((x,{==}),rest))
    case Some{M.Other{_}} True{}: Unit{}
    case Some{M.Other{_}} False{}: Unit{}
    case Some{M.Part{M.Word{_}}} True{}: Unit{}
    case Some{M.Part{M.Word{_}}} False{}: Unit{}
    case Some{M.Part{M.Signed{_}}} True{}: Unit{}
    case Some{M.Part{M.Signed{_}}} False{}: Unit{}
    case Some{M.Part{M.Unsigned{_}}} True{}: Unit{}
    case Some{M.Part{M.Unsigned{_}}} False{}: Unit{}
    case Some{M.Part{M.Header{_,_}}} True{}: Unit{}
    case Some{M.Part{M.Header{_,_}}} False{}: Unit{}
    case Some{M.Part{M.Array{_,_,_,_,_}}} True{}: Unit{}
    case Some{M.Part{M.Array{_,_,_,_,_}}} False{}: Unit{}

def follows(out: Maybe<&2,M.Value>, +e: Frame, +env: D.Env, +s: D.Stack, +ks: Sorts, framed: Framed(env,e), rest: FitsAll(s,ks)) ->
  Fine(D.followed(out,env,s),got(followed(as_field(out)),e,ks)):
  match out:
    case None{}: Unit{}
    case Some{M.Part{M.Word{+x}}}: (framed,((x,{==}),rest))
    case Some{M.Part{M.Array{+h,+p,+st,+cs,+xs}}}: (framed,((h,(p,(st,(xs,{==})))),rest))
    case Some{M.Number{M.Long{_}}}: Unit{}
    case Some{M.Number{M.Ones{_}}}: Unit{}
    case Some{M.Number{M.Small{_}}}: Unit{}
    case Some{M.Number{M.Flag{_}}}: Unit{}
    case Some{M.Other{_}}: Unit{}
    case Some{M.Part{M.Signed{_}}}: Unit{}
    case Some{M.Part{M.Unsigned{_}}}: Unit{}
    case Some{M.Part{M.Header{_,_}}}: Unit{}

def shifts(b: Bool, +n: Nat, +i: Nat, +e: Frame, +env: D.Env, +s: D.Stack, +ks: Sorts, framed: Framed(env,e), rest: FitsAll(s,ks)) ->
  Fine(D.shifted(b,n,i,env,s),got(Some{IsScale{}},e,ks)):
  match b:
    case True{}: (framed,((i,(Z.weight(n),{==})),rest))
    case False{}: Unit{}

def pushes(v: Maybe<&2,D.V>, j: Maybe<&2,Sort>, +e: Frame, +env: D.Env, +s: D.Stack, +ks: Sorts, known: Known_of(v,j),
           framed: Framed(env,e), rest: FitsAll(s,ks)) -> Fine(D.pushed(v,env,s),got(j,e,ks)):
  match v j:
    case None{} None{}: Unit{}
    case Some{_} None{}: Unit{}
    case None{} Some{_}: Unit{}
    case Some{_} Some{_}: (framed,(known,rest))

def literal_fits(c: D.Constant) -> Fits(D.literal(c),literal(c)):
  match c:
    case D.No{}: {==}
    case D.Yes{}: {==}
    case D.Small{_}: {==}
    case D.Large{_}: {==}
    case D.Wide{+n}: (n,{==})
    case D.Count{}: {==}
    case D.Aliases{}: {==}

def related_fits(r: D.Relation, +a: Nat, +b: Nat) -> Fits(D.related(r,a,b),related(r)):
  match r:
    case D.Eq{}: (Nat.is_eq(a,b),{==})
    case D.Ne{}: (Nat.is_ne(a,b),{==})
    case D.LtS{}: (Cmp.is_lt(Z.compare(a,b)),{==})
    case D.GtS{}: (Cmp.is_gt(Z.compare(a,b)),{==})
    case D.LeS{}: (Cmp.is_le(Z.compare(a,b)),{==})
    case D.GeS{}: (Cmp.is_ge(Z.compare(a,b)),{==})
    case D.Lt{}: (Nat.is_lt(a,b),{==})
    case D.Le{}: (Nat.is_le(a,b),{==})
    case D.Ge{}: (Nat.is_ge(a,b),{==})
    case D.And{}: (B.masked(64n,a,b),{==})
    case D.Or{}: (B.word_or(64n,a,b),{==})
    case D.Xor{}: (B.exclusive(64n,a,b),{==})
    case D.Sub{}: (S.difference(64n,a,b),{==})

def at_exit(d: Nat, +e: Frame, +env: D.Env, framed: Framed(env,e)) -> Leaves(exit_at(d,e),d,env):
  match d:
    case 0n: framed
    case 1n+d: at_exit(d,e,env,framed)

def zero32_fine(ks: Sorts, s: D.Stack, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), fit: FitsAll(s,ks)) ->
  Fine(D.step(D.Zero32{},s,env,k),instruction(D.Zero32{},ks,e)):
  match ks s:
    case NoSorts{} _: Unit{}
    case AndSort{No{},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Zero32{},D.Empty{},env,k),instruction(D.Zero32{},AndSort{No{},ks},e)),fit)
    case AndSort{No{},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      %Equal.sym(D.V,v,D.Bit{False{}},fit_v) : Fine(D.step(D.Zero32{},D.Push{_,s},env,k),instruction(D.Zero32{},AndSort{No{},ks},e))
      (framed,((True{},{==}),rest))
    case AndSort{Yes{},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Zero32{},D.Empty{},env,k),instruction(D.Zero32{},AndSort{Yes{},ks},e)),fit)
    case AndSort{Yes{},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      %Equal.sym(D.V,v,D.Bit{True{}},fit_v) : Fine(D.step(D.Zero32{},D.Push{_,s},env,k),instruction(D.Zero32{},AndSort{Yes{},ks},e))
      (framed,((False{},{==}),rest))
    case AndSort{AnyBit{},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Zero32{},D.Empty{},env,k),instruction(D.Zero32{},AndSort{AnyBit{},ks},e)),fit)
    case AndSort{AnyBit{},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      (+b1,fit_v0) = fit_v
      %Equal.sym(D.V,v,D.Bit{b1},fit_v0) : Fine(D.step(D.Zero32{},D.Push{_,s},env,k),instruction(D.Zero32{},AndSort{AnyBit{},ks},e))
      (framed,((Bool.not(b1),{==}),rest))
    case AndSort{Known{_},_} _: Unit{}
    case AndSort{AnyByte{},_} _: Unit{}
    case AndSort{AnyWord{},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Zero32{},D.Empty{},env,k),instruction(D.Zero32{},AndSort{AnyWord{},ks},e)),fit)
    case AndSort{AnyWord{},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      (+x1,fit_v0) = fit_v
      %Equal.sym(D.V,v,D.Word{x1},fit_v0) : Fine(D.step(D.Zero32{},D.Push{_,s},env,k),instruction(D.Zero32{},AndSort{AnyWord{},ks},e))
      (framed,((Nat.is_eq(x1,0n),{==}),rest))
    case AndSort{IsBig{_},_} _: Unit{}
    case AndSort{AnyLong{},_} _: Unit{}
    case AndSort{InRecord{_,_},_} _: Unit{}
    case AndSort{IsPointer{},_} _: Unit{}
    case AndSort{IsUpper{},_} _: Unit{}
    case AndSort{IsHead{_},_} _: Unit{}
    case AndSort{IsTable{_},_} _: Unit{}
    case AndSort{IsFloor{_},_} _: Unit{}
    case AndSort{IsLow{},_} _: Unit{}
    case AndSort{IsScale{},_} _: Unit{}
    case AndSort{InRow{_,_},_} _: Unit{}

def zero64_fine(ks: Sorts, s: D.Stack, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), fit: FitsAll(s,ks)) ->
  Fine(D.step(D.Zero64{},s,env,k),instruction(D.Zero64{},ks,e)):
  match ks s:
    case NoSorts{} _: Unit{}
    case AndSort{No{},_} _: Unit{}
    case AndSort{Yes{},_} _: Unit{}
    case AndSort{AnyBit{},_} _: Unit{}
    case AndSort{Known{_},_} _: Unit{}
    case AndSort{AnyByte{},_} _: Unit{}
    case AndSort{AnyWord{},_} _: Unit{}
    case AndSort{IsBig{_},_} _: Unit{}
    case AndSort{AnyLong{},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Zero64{},D.Empty{},env,k),instruction(D.Zero64{},AndSort{AnyLong{},ks},e)),fit)
    case AndSort{AnyLong{},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      (+x1,fit_v0) = fit_v
      %Equal.sym(D.V,v,D.Long{x1},fit_v0) : Fine(D.step(D.Zero64{},D.Push{_,s},env,k),instruction(D.Zero64{},AndSort{AnyLong{},ks},e))
      (framed,((Nat.is_eq(x1,0n),{==}),rest))
    case AndSort{InRecord{_,_},_} _: Unit{}
    case AndSort{IsPointer{},_} _: Unit{}
    case AndSort{IsUpper{},_} _: Unit{}
    case AndSort{IsHead{_},_} _: Unit{}
    case AndSort{IsTable{_},_} _: Unit{}
    case AndSort{IsFloor{_},_} _: Unit{}
    case AndSort{IsLow{},_} _: Unit{}
    case AndSort{IsScale{},_} _: Unit{}
    case AndSort{InRow{_,_},_} _: Unit{}

def add_fine(ks: Sorts, s: D.Stack, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), fit: FitsAll(s,ks)) ->
  Fine(D.step(D.Add32{},s,env,k),instruction(D.Add32{},ks,e)):
  match ks s:
    case NoSorts{} _: Unit{}
    case AndSort{No{},_} _: Unit{}
    case AndSort{Yes{},NoSorts{}} _: Unit{}
    case AndSort{Yes{},AndSort{InRecord{0n,+fs2},+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Add32{},D.Empty{},env,k),instruction(D.Add32{},AndSort{Yes{},AndSort{InRecord{0n,fs2},ks}},e)),fit)
    case AndSort{Yes{},AndSort{InRecord{0n,+fs2},+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Add32{},D.Push{v,D.Empty{}},env,k),instruction(D.Add32{},AndSort{Yes{},AndSort{InRecord{0n,fs2},ks}},e)),none)
    case AndSort{Yes{},AndSort{InRecord{0n,+fs2},+ks}} D.Push{+v,D.Push{+u,+s}}:
      (+fit_v,rest0) = fit
      (+fit_u,rest1) = rest0
      (+a2,fit_u0) = fit_u
      (+r2,fit_u1) = fit_u0
      (+is2,fit_u2) = fit_u1
      +rest : FitsAll(s,ks) = rest1
      %Equal.sym(D.V,v,D.Bit{True{}},fit_v) : Fine(D.step(D.Add32{},D.Push{_,D.Push{u,s}},env,k),instruction(D.Add32{},AndSort{Yes{},AndSort{InRecord{0n,fs2},ks}},e))
      %Equal.sym(D.V,u,D.Place{a2,0n,r2},fit_u2) : Fine(D.step(D.Add32{},D.Push{D.Bit{True{}},D.Push{_,s}},env,k),instruction(D.Add32{},AndSort{Yes{},AndSort{InRecord{0n,fs2},ks}},e))
      %is2 : Fine(D.step(D.Add32{},D.Push{D.Bit{True{}},D.Push{D.Place{a2,0n,r2},s}},env,k),instruction(D.Add32{},AndSort{Yes{},AndSort{InRecord{0n,_},ks}},e))
      %field_at(r2,1n) : Fine(D.moved(M.get(r2,1n),a2,1n,r2,env,s),got(moved(_,1n,fields(r2)),e,ks))
      moves(M.get(r2,1n),a2,1n,r2,e,env,s,ks,framed,rest)
    case AndSort{Yes{},AndSort{InRow{0n,+cs2},+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Add32{},D.Empty{},env,k),instruction(D.Add32{},AndSort{Yes{},AndSort{InRow{0n,cs2},ks}},e)),fit)
    case AndSort{Yes{},AndSort{InRow{0n,+cs2},+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Add32{},D.Push{v,D.Empty{}},env,k),instruction(D.Add32{},AndSort{Yes{},AndSort{InRow{0n,cs2},ks}},e)),none)
    case AndSort{Yes{},AndSort{InRow{0n,+cs2},+ks}} D.Push{+v,D.Push{+u,+s}}:
      (+fit_v,rest0) = fit
      (+fit_u,rest1) = rest0
      (+a2,fit_u0) = fit_u
      (+st2,fit_u1) = fit_u0
      (+ys2,fit_u2) = fit_u1
      +rest : FitsAll(s,ks) = rest1
      %Equal.sym(D.V,v,D.Bit{True{}},fit_v) : Fine(D.step(D.Add32{},D.Push{_,D.Push{u,s}},env,k),instruction(D.Add32{},AndSort{Yes{},AndSort{InRow{0n,cs2},ks}},e))
      %Equal.sym(D.V,u,D.Cell{a2,0n,st2,cs2,ys2},fit_u2) : Fine(D.step(D.Add32{},D.Push{D.Bit{True{}},D.Push{_,s}},env,k),instruction(D.Add32{},AndSort{Yes{},AndSort{InRow{0n,cs2},ks}},e))
      %cell_at(cs2,ys2,1n) : Fine(D.moved_cell(M.get(L.row(cs2,ys2),1n),a2,1n,st2,cs2,ys2,env,s),got(moved_cell(_,1n,cs2),e,ks))
      moves_cell(M.get(L.row(cs2,ys2),1n),a2,1n,st2,cs2,ys2,e,env,s,ks,framed,rest)
    case AndSort{Yes{},AndSort{No{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{Yes{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{AnyBit{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{Known{_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{AnyByte{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{AnyWord{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsBig{_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{AnyLong{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{InRecord{1n+_,_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsPointer{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsUpper{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsHead{_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsTable{_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsFloor{M.Last{}},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsFloor{M.Column{_,_,_,_}},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsLow{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsScale{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{InRow{1n+_,_},_}} _: Unit{}
    case AndSort{AnyBit{},_} _: Unit{}
    case AndSort{Known{_},NoSorts{}} _: Unit{}
    case AndSort{Known{+n1},AndSort{InRecord{0n,+fs2},+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Add32{},D.Empty{},env,k),instruction(D.Add32{},AndSort{Known{n1},AndSort{InRecord{0n,fs2},ks}},e)),fit)
    case AndSort{Known{+n1},AndSort{InRecord{0n,+fs2},+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Add32{},D.Push{v,D.Empty{}},env,k),instruction(D.Add32{},AndSort{Known{n1},AndSort{InRecord{0n,fs2},ks}},e)),none)
    case AndSort{Known{+n1},AndSort{InRecord{0n,+fs2},+ks}} D.Push{+v,D.Push{+u,+s}}:
      (+fit_v,rest0) = fit
      (+fit_u,rest1) = rest0
      (+a2,fit_u0) = fit_u
      (+r2,fit_u1) = fit_u0
      (+is2,fit_u2) = fit_u1
      +rest : FitsAll(s,ks) = rest1
      %Equal.sym(D.V,v,D.Byte{n1},fit_v) : Fine(D.step(D.Add32{},D.Push{_,D.Push{u,s}},env,k),instruction(D.Add32{},AndSort{Known{n1},AndSort{InRecord{0n,fs2},ks}},e))
      %Equal.sym(D.V,u,D.Place{a2,0n,r2},fit_u2) : Fine(D.step(D.Add32{},D.Push{D.Byte{n1},D.Push{_,s}},env,k),instruction(D.Add32{},AndSort{Known{n1},AndSort{InRecord{0n,fs2},ks}},e))
      %is2 : Fine(D.step(D.Add32{},D.Push{D.Byte{n1},D.Push{D.Place{a2,0n,r2},s}},env,k),instruction(D.Add32{},AndSort{Known{n1},AndSort{InRecord{0n,_},ks}},e))
      %field_at(r2,n1) : Fine(D.moved(M.get(r2,n1),a2,n1,r2,env,s),got(moved(_,n1,fields(r2)),e,ks))
      moves(M.get(r2,n1),a2,n1,r2,e,env,s,ks,framed,rest)
    case AndSort{Known{+n1},AndSort{InRow{0n,+cs2},+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Add32{},D.Empty{},env,k),instruction(D.Add32{},AndSort{Known{n1},AndSort{InRow{0n,cs2},ks}},e)),fit)
    case AndSort{Known{+n1},AndSort{InRow{0n,+cs2},+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Add32{},D.Push{v,D.Empty{}},env,k),instruction(D.Add32{},AndSort{Known{n1},AndSort{InRow{0n,cs2},ks}},e)),none)
    case AndSort{Known{+n1},AndSort{InRow{0n,+cs2},+ks}} D.Push{+v,D.Push{+u,+s}}:
      (+fit_v,rest0) = fit
      (+fit_u,rest1) = rest0
      (+a2,fit_u0) = fit_u
      (+st2,fit_u1) = fit_u0
      (+ys2,fit_u2) = fit_u1
      +rest : FitsAll(s,ks) = rest1
      %Equal.sym(D.V,v,D.Byte{n1},fit_v) : Fine(D.step(D.Add32{},D.Push{_,D.Push{u,s}},env,k),instruction(D.Add32{},AndSort{Known{n1},AndSort{InRow{0n,cs2},ks}},e))
      %Equal.sym(D.V,u,D.Cell{a2,0n,st2,cs2,ys2},fit_u2) : Fine(D.step(D.Add32{},D.Push{D.Byte{n1},D.Push{_,s}},env,k),instruction(D.Add32{},AndSort{Known{n1},AndSort{InRow{0n,cs2},ks}},e))
      %cell_at(cs2,ys2,n1) : Fine(D.moved_cell(M.get(L.row(cs2,ys2),n1),a2,n1,st2,cs2,ys2,env,s),got(moved_cell(_,n1,cs2),e,ks))
      moves_cell(M.get(L.row(cs2,ys2),n1),a2,n1,st2,cs2,ys2,e,env,s,ks,framed,rest)
    case AndSort{Known{_},AndSort{No{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{Yes{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{AnyBit{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{Known{_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{AnyByte{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{AnyWord{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsBig{_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{AnyLong{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{InRecord{1n+_,_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsPointer{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsUpper{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsHead{_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsTable{_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsFloor{M.Last{}},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsFloor{M.Column{_,_,_,_}},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsLow{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsScale{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{InRow{1n+_,_},_}} _: Unit{}
    case AndSort{AnyByte{},_} _: Unit{}
    case AndSort{AnyWord{},_} _: Unit{}
    case AndSort{IsBig{_},NoSorts{}} _: Unit{}
    case AndSort{IsBig{+n1},AndSort{InRecord{0n,+fs2},+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Add32{},D.Empty{},env,k),instruction(D.Add32{},AndSort{IsBig{n1},AndSort{InRecord{0n,fs2},ks}},e)),fit)
    case AndSort{IsBig{+n1},AndSort{InRecord{0n,+fs2},+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Add32{},D.Push{v,D.Empty{}},env,k),instruction(D.Add32{},AndSort{IsBig{n1},AndSort{InRecord{0n,fs2},ks}},e)),none)
    case AndSort{IsBig{+n1},AndSort{InRecord{0n,+fs2},+ks}} D.Push{+v,D.Push{+u,+s}}:
      (+fit_v,rest0) = fit
      (+fit_u,rest1) = rest0
      (+a2,fit_u0) = fit_u
      (+r2,fit_u1) = fit_u0
      (+is2,fit_u2) = fit_u1
      +rest : FitsAll(s,ks) = rest1
      %Equal.sym(D.V,v,D.Big{n1},fit_v) : Fine(D.step(D.Add32{},D.Push{_,D.Push{u,s}},env,k),instruction(D.Add32{},AndSort{IsBig{n1},AndSort{InRecord{0n,fs2},ks}},e))
      %Equal.sym(D.V,u,D.Place{a2,0n,r2},fit_u2) : Fine(D.step(D.Add32{},D.Push{D.Big{n1},D.Push{_,s}},env,k),instruction(D.Add32{},AndSort{IsBig{n1},AndSort{InRecord{0n,fs2},ks}},e))
      %is2 : Fine(D.step(D.Add32{},D.Push{D.Big{n1},D.Push{D.Place{a2,0n,r2},s}},env,k),instruction(D.Add32{},AndSort{IsBig{n1},AndSort{InRecord{0n,_},ks}},e))
      %field_at(r2,n1) : Fine(D.moved(M.get(r2,n1),a2,n1,r2,env,s),got(moved(_,n1,fields(r2)),e,ks))
      moves(M.get(r2,n1),a2,n1,r2,e,env,s,ks,framed,rest)
    case AndSort{IsBig{+n1},AndSort{InRow{0n,+cs2},+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Add32{},D.Empty{},env,k),instruction(D.Add32{},AndSort{IsBig{n1},AndSort{InRow{0n,cs2},ks}},e)),fit)
    case AndSort{IsBig{+n1},AndSort{InRow{0n,+cs2},+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Add32{},D.Push{v,D.Empty{}},env,k),instruction(D.Add32{},AndSort{IsBig{n1},AndSort{InRow{0n,cs2},ks}},e)),none)
    case AndSort{IsBig{+n1},AndSort{InRow{0n,+cs2},+ks}} D.Push{+v,D.Push{+u,+s}}:
      (+fit_v,rest0) = fit
      (+fit_u,rest1) = rest0
      (+a2,fit_u0) = fit_u
      (+st2,fit_u1) = fit_u0
      (+ys2,fit_u2) = fit_u1
      +rest : FitsAll(s,ks) = rest1
      %Equal.sym(D.V,v,D.Big{n1},fit_v) : Fine(D.step(D.Add32{},D.Push{_,D.Push{u,s}},env,k),instruction(D.Add32{},AndSort{IsBig{n1},AndSort{InRow{0n,cs2},ks}},e))
      %Equal.sym(D.V,u,D.Cell{a2,0n,st2,cs2,ys2},fit_u2) : Fine(D.step(D.Add32{},D.Push{D.Big{n1},D.Push{_,s}},env,k),instruction(D.Add32{},AndSort{IsBig{n1},AndSort{InRow{0n,cs2},ks}},e))
      %cell_at(cs2,ys2,n1) : Fine(D.moved_cell(M.get(L.row(cs2,ys2),n1),a2,n1,st2,cs2,ys2,env,s),got(moved_cell(_,n1,cs2),e,ks))
      moves_cell(M.get(L.row(cs2,ys2),n1),a2,n1,st2,cs2,ys2,e,env,s,ks,framed,rest)
    case AndSort{IsBig{_},AndSort{No{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{Yes{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{AnyBit{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{Known{_},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{AnyByte{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{AnyWord{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsBig{_},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{AnyLong{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{InRecord{1n+_,_},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsPointer{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsUpper{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsHead{_},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsTable{_},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsFloor{M.Last{}},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsFloor{M.Column{_,_,_,_}},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsLow{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsScale{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{InRow{1n+_,_},_}} _: Unit{}
    case AndSort{AnyLong{},_} _: Unit{}
    case AndSort{InRecord{_,_},_} _: Unit{}
    case AndSort{IsPointer{},_} _: Unit{}
    case AndSort{IsUpper{},_} _: Unit{}
    case AndSort{IsHead{_},_} _: Unit{}
    case AndSort{IsTable{_},_} _: Unit{}
    case AndSort{IsFloor{_},_} _: Unit{}
    case AndSort{IsLow{},_} _: Unit{}
    case AndSort{IsScale{},NoSorts{}} _: Unit{}
    case AndSort{IsScale{},AndSort{IsFloor{M.Column{+x,+y,+z,+cs2}},+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Add32{},D.Empty{},env,k),instruction(D.Add32{},AndSort{IsScale{},AndSort{IsFloor{M.Column{x,y,z,cs2}},ks}},e)),fit)
    case AndSort{IsScale{},AndSort{IsFloor{M.Column{+x,+y,+z,+cs2}},+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Add32{},D.Push{v,D.Empty{}},env,k),instruction(D.Add32{},AndSort{IsScale{},AndSort{IsFloor{M.Column{x,y,z,cs2}},ks}},e)),none)
    case AndSort{IsScale{},AndSort{IsFloor{M.Column{+x,+y,+z,+cs2}},+ks}} D.Push{+v,D.Push{+u,+s}}:
      (+fit_v,rest0) = fit
      (+i1,fit_v0) = fit_v
      (+x1,fit_v1) = fit_v0
      (+fit_u,rest1) = rest0
      (+p2,fit_u0) = fit_u
      (+st2,fit_u1) = fit_u0
      (+xs2,fit_u2) = fit_u1
      +rest : FitsAll(s,ks) = rest1
      %Equal.sym(D.V,v,D.Scale{i1,x1},fit_v1) : Fine(D.step(D.Add32{},D.Push{_,D.Push{u,s}},env,k),instruction(D.Add32{},AndSort{IsScale{},AndSort{IsFloor{M.Column{x,y,z,cs2}},ks}},e))
      %Equal.sym(D.V,u,D.Floor{p2,st2,M.Column{x,y,z,cs2},xs2},fit_u2) : Fine(D.step(D.Add32{},D.Push{D.Scale{i1,x1},D.Push{_,s}},env,k),instruction(D.Add32{},AndSort{IsScale{},AndSort{IsFloor{M.Column{x,y,z,cs2}},ks}},e))
      (((framed,((Nat.add(p2,Nat.mul(i1,st2)),(st2,(S.row_at(xs2,i1),{==}))),rest)),Unit{}),Unit{})
    case AndSort{IsScale{},AndSort{No{},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{Yes{},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{AnyBit{},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{Known{_},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{AnyByte{},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{AnyWord{},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{IsBig{_},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{AnyLong{},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{InRecord{0n,_},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{InRecord{1n+_,_},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{IsPointer{},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{IsUpper{},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{IsHead{_},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{IsTable{_},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{IsFloor{M.Last{}},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{IsLow{},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{IsScale{},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{InRow{0n,_},_}} _: Unit{}
    case AndSort{IsScale{},AndSort{InRow{1n+_,_},_}} _: Unit{}
    case AndSort{InRow{_,_},_} _: Unit{}

def load_fine(ks: Sorts, s: D.Stack, +wide: Bool, +by: W.Immediate, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), fit: FitsAll(s,ks)) ->
  Fine(D.step(D.Load{wide,by},s,env,k),instruction(D.Load{wide,by},ks,e)):
  match ks s:
    case NoSorts{} _: Unit{}
    case AndSort{No{},_} _: Unit{}
    case AndSort{Yes{},_} _: Unit{}
    case AndSort{AnyBit{},_} _: Unit{}
    case AndSort{Known{_},_} _: Unit{}
    case AndSort{AnyByte{},_} _: Unit{}
    case AndSort{AnyWord{},_} _: Unit{}
    case AndSort{IsBig{_},_} _: Unit{}
    case AndSort{AnyLong{},_} _: Unit{}
    case AndSort{InRecord{+o1,+fs1},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Load{wide,by},D.Empty{},env,k),instruction(D.Load{wide,by},AndSort{InRecord{o1,fs1},ks},e)),fit)
    case AndSort{InRecord{+o1,+fs1},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      (+a1,fit_v0) = fit_v
      (+r1,fit_v1) = fit_v0
      (+is1,fit_v2) = fit_v1
      %Equal.sym(D.V,v,D.Place{a1,o1,r1},fit_v2) : Fine(D.step(D.Load{wide,by},D.Push{_,s},env,k),instruction(D.Load{wide,by},AndSort{InRecord{o1,fs1},ks},e))
      %is1 : Fine(D.step(D.Load{wide,by},D.Push{D.Place{a1,o1,r1},s},env,k),instruction(D.Load{wide,by},AndSort{InRecord{o1,_},ks},e))
      %field_at(r1,Nat.add(o1,W.number(by))) : Fine(D.fetched(M.get(r1,Nat.add(o1,W.number(by))),wide,env,s),got(fetched(_,wide),e,ks))
      fetches(M.get(r1,Nat.add(o1,W.number(by))),wide,e,env,s,ks,framed,rest)
    case AndSort{IsPointer{},_} _: Unit{}
    case AndSort{IsUpper{},_} _: Unit{}
    case AndSort{IsHead{_},_} _: Unit{}
    case AndSort{IsTable{_},_} _: Unit{}
    case AndSort{IsFloor{_},_} _: Unit{}
    case AndSort{IsLow{},_} _: Unit{}
    case AndSort{IsScale{},_} _: Unit{}
    case AndSort{InRow{+o1,+cs1},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Load{wide,by},D.Empty{},env,k),instruction(D.Load{wide,by},AndSort{InRow{o1,cs1},ks},e)),fit)
    case AndSort{InRow{+o1,+cs1},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      (+a1,fit_v0) = fit_v
      (+st1,fit_v1) = fit_v0
      (+ys1,fit_v2) = fit_v1
      %Equal.sym(D.V,v,D.Cell{a1,o1,st1,cs1,ys1},fit_v2) : Fine(D.step(D.Load{wide,by},D.Push{_,s},env,k),instruction(D.Load{wide,by},AndSort{InRow{o1,cs1},ks},e))
      %cell_at(cs1,ys1,Nat.add(o1,W.number(by))) : Fine(D.fetched(M.get(L.row(cs1,ys1),Nat.add(o1,W.number(by))),wide,env,s),got(fetched(_,wide),e,ks))
      fetches(M.get(L.row(cs1,ys1),Nat.add(o1,W.number(by))),wide,e,env,s,ks,framed,rest)

def read_wide(ks: Sorts, s: D.Stack, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), fit: FitsAll(s,ks)) ->
  Fine(D.step(D.Here{True{}},s,env,k),instruction(D.Here{True{}},ks,e)):
  match ks s:
    case NoSorts{} _: Unit{}
    case AndSort{No{},_} _: Unit{}
    case AndSort{Yes{},_} _: Unit{}
    case AndSort{AnyBit{},_} _: Unit{}
    case AndSort{Known{_},_} _: Unit{}
    case AndSort{AnyByte{},_} _: Unit{}
    case AndSort{AnyWord{},_} _: Unit{}
    case AndSort{IsBig{_},_} _: Unit{}
    case AndSort{AnyLong{},_} _: Unit{}
    case AndSort{InRecord{+o1,+fs1},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Here{True{}},D.Empty{},env,k),instruction(D.Here{True{}},AndSort{InRecord{o1,fs1},ks},e)),fit)
    case AndSort{InRecord{+o1,+fs1},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      (+a1,fit_v0) = fit_v
      (+r1,fit_v1) = fit_v0
      (+is1,fit_v2) = fit_v1
      %Equal.sym(D.V,v,D.Place{a1,o1,r1},fit_v2) : Fine(D.step(D.Here{True{}},D.Push{_,s},env,k),instruction(D.Here{True{}},AndSort{InRecord{o1,fs1},ks},e))
      %is1 : Fine(D.step(D.Here{True{}},D.Push{D.Place{a1,o1,r1},s},env,k),instruction(D.Here{True{}},AndSort{InRecord{o1,_},ks},e))
      %field_at(r1,o1) : Fine(D.fetched(M.get(r1,o1),True{},env,s),got(fetched(_,True{}),e,ks))
      fetches(M.get(r1,o1),True{},e,env,s,ks,framed,rest)
    case AndSort{IsPointer{},_} _: Unit{}
    case AndSort{IsUpper{},_} _: Unit{}
    case AndSort{IsHead{+cs1},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Here{True{}},D.Empty{},env,k),instruction(D.Here{True{}},AndSort{IsHead{cs1},ks},e)),fit)
    case AndSort{IsHead{+cs1},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      (+h1,fit_v0) = fit_v
      (+p1,fit_v1) = fit_v0
      (+st1,fit_v2) = fit_v1
      (+xs1,fit_v3) = fit_v2
      %Equal.sym(D.V,v,D.Head{h1,p1,st1,cs1,xs1},fit_v3) : Fine(D.step(D.Here{True{}},D.Push{_,s},env,k),instruction(D.Here{True{}},AndSort{IsHead{cs1},ks},e))
      (framed,((p1,(st1,(xs1,{==}))),rest))
    case AndSort{IsTable{_},_} _: Unit{}
    case AndSort{IsFloor{_},_} _: Unit{}
    case AndSort{IsLow{},_} _: Unit{}
    case AndSort{IsScale{},_} _: Unit{}
    case AndSort{InRow{+o1,+cs1},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Here{True{}},D.Empty{},env,k),instruction(D.Here{True{}},AndSort{InRow{o1,cs1},ks},e)),fit)
    case AndSort{InRow{+o1,+cs1},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      (+a1,fit_v0) = fit_v
      (+st1,fit_v1) = fit_v0
      (+ys1,fit_v2) = fit_v1
      %Equal.sym(D.V,v,D.Cell{a1,o1,st1,cs1,ys1},fit_v2) : Fine(D.step(D.Here{True{}},D.Push{_,s},env,k),instruction(D.Here{True{}},AndSort{InRow{o1,cs1},ks},e))
      %cell_at(cs1,ys1,o1) : Fine(D.fetched(M.get(L.row(cs1,ys1),o1),True{},env,s),got(fetched(_,True{}),e,ks))
      fetches(M.get(L.row(cs1,ys1),o1),True{},e,env,s,ks,framed,rest)

def read_byte(ks: Sorts, s: D.Stack, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), fit: FitsAll(s,ks)) ->
  Fine(D.step(D.Here{False{}},s,env,k),instruction(D.Here{False{}},ks,e)):
  match ks s:
    case NoSorts{} _: Unit{}
    case AndSort{No{},_} _: Unit{}
    case AndSort{Yes{},_} _: Unit{}
    case AndSort{AnyBit{},_} _: Unit{}
    case AndSort{Known{_},_} _: Unit{}
    case AndSort{AnyByte{},_} _: Unit{}
    case AndSort{AnyWord{},_} _: Unit{}
    case AndSort{IsBig{_},_} _: Unit{}
    case AndSort{AnyLong{},_} _: Unit{}
    case AndSort{InRecord{+o1,+fs1},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Here{False{}},D.Empty{},env,k),instruction(D.Here{False{}},AndSort{InRecord{o1,fs1},ks},e)),fit)
    case AndSort{InRecord{+o1,+fs1},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      (+a1,fit_v0) = fit_v
      (+r1,fit_v1) = fit_v0
      (+is1,fit_v2) = fit_v1
      %Equal.sym(D.V,v,D.Place{a1,o1,r1},fit_v2) : Fine(D.step(D.Here{False{}},D.Push{_,s},env,k),instruction(D.Here{False{}},AndSort{InRecord{o1,fs1},ks},e))
      %is1 : Fine(D.step(D.Here{False{}},D.Push{D.Place{a1,o1,r1},s},env,k),instruction(D.Here{False{}},AndSort{InRecord{o1,_},ks},e))
      %field_at(r1,o1) : Fine(D.fetched(M.get(r1,o1),False{},env,s),got(fetched(_,False{}),e,ks))
      fetches(M.get(r1,o1),False{},e,env,s,ks,framed,rest)
    case AndSort{IsPointer{},_} _: Unit{}
    case AndSort{IsUpper{},_} _: Unit{}
    case AndSort{IsHead{_},_} _: Unit{}
    case AndSort{IsTable{_},_} _: Unit{}
    case AndSort{IsFloor{_},_} _: Unit{}
    case AndSort{IsLow{},_} _: Unit{}
    case AndSort{IsScale{},_} _: Unit{}
    case AndSort{InRow{+o1,+cs1},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Here{False{}},D.Empty{},env,k),instruction(D.Here{False{}},AndSort{InRow{o1,cs1},ks},e)),fit)
    case AndSort{InRow{+o1,+cs1},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      (+a1,fit_v0) = fit_v
      (+st1,fit_v1) = fit_v0
      (+ys1,fit_v2) = fit_v1
      %Equal.sym(D.V,v,D.Cell{a1,o1,st1,cs1,ys1},fit_v2) : Fine(D.step(D.Here{False{}},D.Push{_,s},env,k),instruction(D.Here{False{}},AndSort{InRow{o1,cs1},ks},e))
      %cell_at(cs1,ys1,o1) : Fine(D.fetched(M.get(L.row(cs1,ys1),o1),False{},env,s),got(fetched(_,False{}),e,ks))
      fetches(M.get(L.row(cs1,ys1),o1),False{},e,env,s,ks,framed,rest)

def word_fine(ks: Sorts, s: D.Stack, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), fit: FitsAll(s,ks)) ->
  Fine(D.step(D.Word32{},s,env,k),instruction(D.Word32{},ks,e)):
  match ks s:
    case NoSorts{} _: Unit{}
    case AndSort{No{},_} _: Unit{}
    case AndSort{Yes{},_} _: Unit{}
    case AndSort{AnyBit{},_} _: Unit{}
    case AndSort{Known{_},_} _: Unit{}
    case AndSort{AnyByte{},_} _: Unit{}
    case AndSort{AnyWord{},_} _: Unit{}
    case AndSort{IsBig{_},_} _: Unit{}
    case AndSort{AnyLong{},_} _: Unit{}
    case AndSort{InRecord{+o1,+fs1},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Word32{},D.Empty{},env,k),instruction(D.Word32{},AndSort{InRecord{o1,fs1},ks},e)),fit)
    case AndSort{InRecord{+o1,+fs1},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      (+a1,fit_v0) = fit_v
      (+r1,fit_v1) = fit_v0
      (+is1,fit_v2) = fit_v1
      %Equal.sym(D.V,v,D.Place{a1,o1,r1},fit_v2) : Fine(D.step(D.Word32{},D.Push{_,s},env,k),instruction(D.Word32{},AndSort{InRecord{o1,fs1},ks},e))
      %is1 : Fine(D.step(D.Word32{},D.Push{D.Place{a1,o1,r1},s},env,k),instruction(D.Word32{},AndSort{InRecord{o1,_},ks},e))
      %field_at(r1,o1) : Fine(D.followed(M.get(r1,o1),env,s),got(followed(_),e,ks))
      follows(M.get(r1,o1),e,env,s,ks,framed,rest)
    case AndSort{IsPointer{},_} _: Unit{}
    case AndSort{IsUpper{},_} _: Unit{}
    case AndSort{IsHead{_},_} _: Unit{}
    case AndSort{IsTable{_},_} _: Unit{}
    case AndSort{IsFloor{_},_} _: Unit{}
    case AndSort{IsLow{},_} _: Unit{}
    case AndSort{IsScale{},_} _: Unit{}
    case AndSort{InRow{+o1,+cs1},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Word32{},D.Empty{},env,k),instruction(D.Word32{},AndSort{InRow{o1,cs1},ks},e)),fit)
    case AndSort{InRow{+o1,+cs1},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      (+a1,fit_v0) = fit_v
      (+st1,fit_v1) = fit_v0
      (+ys1,fit_v2) = fit_v1
      %Equal.sym(D.V,v,D.Cell{a1,o1,st1,cs1,ys1},fit_v2) : Fine(D.step(D.Word32{},D.Push{_,s},env,k),instruction(D.Word32{},AndSort{InRow{o1,cs1},ks},e))
      %cell_at(cs1,ys1,o1) : Fine(D.followed(M.get(L.row(cs1,ys1),o1),env,s),got(followed(_),e,ks))
      follows(M.get(L.row(cs1,ys1),o1),e,env,s,ks,framed,rest)

def tag_fine(ks: Sorts, s: D.Stack, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), fit: FitsAll(s,ks)) ->
  Fine(D.step(D.Tag{},s,env,k),instruction(D.Tag{},ks,e)):
  match ks s:
    case NoSorts{} _: Unit{}
    case AndSort{No{},_} _: Unit{}
    case AndSort{Yes{},_} _: Unit{}
    case AndSort{AnyBit{},_} _: Unit{}
    case AndSort{Known{_},_} _: Unit{}
    case AndSort{AnyByte{},_} _: Unit{}
    case AndSort{AnyWord{},_} _: Unit{}
    case AndSort{IsBig{_},_} _: Unit{}
    case AndSort{AnyLong{},_} _: Unit{}
    case AndSort{InRecord{_,_},_} _: Unit{}
    case AndSort{IsPointer{},_} _: Unit{}
    case AndSort{IsUpper{},_} _: Unit{}
    case AndSort{IsHead{+cs1},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Tag{},D.Empty{},env,k),instruction(D.Tag{},AndSort{IsHead{cs1},ks},e)),fit)
    case AndSort{IsHead{+cs1},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      (+h1,fit_v0) = fit_v
      (+p1,fit_v1) = fit_v0
      (+st1,fit_v2) = fit_v1
      (+xs1,fit_v3) = fit_v2
      %Equal.sym(D.V,v,D.Head{h1,p1,st1,cs1,xs1},fit_v3) : Fine(D.step(D.Tag{},D.Push{_,s},env,k),instruction(D.Tag{},AndSort{IsHead{cs1},ks},e))
      (framed,({==},rest))
    case AndSort{IsTable{_},_} _: Unit{}
    case AndSort{IsFloor{_},_} _: Unit{}
    case AndSort{IsLow{},_} _: Unit{}
    case AndSort{IsScale{},_} _: Unit{}
    case AndSort{InRow{_,_},_} _: Unit{}

def wrap_fine(ks: Sorts, s: D.Stack, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), fit: FitsAll(s,ks)) ->
  Fine(D.step(D.Wrap{},s,env,k),instruction(D.Wrap{},ks,e)):
  match ks s:
    case NoSorts{} _: Unit{}
    case AndSort{No{},_} _: Unit{}
    case AndSort{Yes{},_} _: Unit{}
    case AndSort{AnyBit{},_} _: Unit{}
    case AndSort{Known{_},_} _: Unit{}
    case AndSort{AnyByte{},_} _: Unit{}
    case AndSort{AnyWord{},_} _: Unit{}
    case AndSort{IsBig{_},_} _: Unit{}
    case AndSort{AnyLong{},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Wrap{},D.Empty{},env,k),instruction(D.Wrap{},AndSort{AnyLong{},ks},e)),fit)
    case AndSort{AnyLong{},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      (+x1,fit_v0) = fit_v
      %Equal.sym(D.V,v,D.Long{x1},fit_v0) : Fine(D.step(D.Wrap{},D.Push{_,s},env,k),instruction(D.Wrap{},AndSort{AnyLong{},ks},e))
      (framed,((x1,{==}),rest))
    case AndSort{InRecord{_,_},_} _: Unit{}
    case AndSort{IsPointer{},_} _: Unit{}
    case AndSort{IsUpper{},_} _: Unit{}
    case AndSort{IsHead{_},_} _: Unit{}
    case AndSort{IsTable{+cs1},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Wrap{},D.Empty{},env,k),instruction(D.Wrap{},AndSort{IsTable{cs1},ks},e)),fit)
    case AndSort{IsTable{+cs1},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      (+p1,fit_v0) = fit_v
      (+st1,fit_v1) = fit_v0
      (+xs1,fit_v2) = fit_v1
      %Equal.sym(D.V,v,D.Table{p1,st1,cs1,xs1},fit_v2) : Fine(D.step(D.Wrap{},D.Push{_,s},env,k),instruction(D.Wrap{},AndSort{IsTable{cs1},ks},e))
      (framed,((p1,(st1,(xs1,{==}))),rest))
    case AndSort{IsFloor{_},_} _: Unit{}
    case AndSort{IsLow{},_} _: Unit{}
    case AndSort{IsScale{},_} _: Unit{}
    case AndSort{InRow{_,_},_} _: Unit{}

def widen_fine(ks: Sorts, s: D.Stack, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), fit: FitsAll(s,ks)) ->
  Fine(D.step(D.Widen{},s,env,k),instruction(D.Widen{},ks,e)):
  match ks s:
    case NoSorts{} _: Unit{}
    case AndSort{No{},_} _: Unit{}
    case AndSort{Yes{},_} _: Unit{}
    case AndSort{AnyBit{},_} _: Unit{}
    case AndSort{Known{_},_} _: Unit{}
    case AndSort{AnyByte{},_} _: Unit{}
    case AndSort{AnyWord{},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Widen{},D.Empty{},env,k),instruction(D.Widen{},AndSort{AnyWord{},ks},e)),fit)
    case AndSort{AnyWord{},+ks} D.Push{+v,+s}:
      (+fit_v,+rest) = fit
      (+x1,fit_v0) = fit_v
      %Equal.sym(D.V,v,D.Word{x1},fit_v0) : Fine(D.step(D.Widen{},D.Push{_,s},env,k),instruction(D.Widen{},AndSort{AnyWord{},ks},e))
      (framed,((B.extend(31n,32n,x1),{==}),rest))
    case AndSort{IsBig{_},_} _: Unit{}
    case AndSort{AnyLong{},_} _: Unit{}
    case AndSort{InRecord{_,_},_} _: Unit{}
    case AndSort{IsPointer{},_} _: Unit{}
    case AndSort{IsUpper{},_} _: Unit{}
    case AndSort{IsHead{_},_} _: Unit{}
    case AndSort{IsTable{_},_} _: Unit{}
    case AndSort{IsFloor{_},_} _: Unit{}
    case AndSort{IsLow{},_} _: Unit{}
    case AndSort{IsScale{},_} _: Unit{}
    case AndSort{InRow{_,_},_} _: Unit{}

def shift64_fine(ks: Sorts, s: D.Stack, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), fit: FitsAll(s,ks)) ->
  Fine(D.step(D.Shift64{},s,env,k),instruction(D.Shift64{},ks,e)):
  match ks s:
    case NoSorts{} _: Unit{}
    case AndSort{No{},_} _: Unit{}
    case AndSort{Yes{},_} _: Unit{}
    case AndSort{AnyBit{},_} _: Unit{}
    case AndSort{Known{_},_} _: Unit{}
    case AndSort{AnyByte{},_} _: Unit{}
    case AndSort{AnyWord{},_} _: Unit{}
    case AndSort{IsBig{_},_} _: Unit{}
    case AndSort{AnyLong{},NoSorts{}} _: Unit{}
    case AndSort{AnyLong{},AndSort{AnyLong{},+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Shift64{},D.Empty{},env,k),instruction(D.Shift64{},AndSort{AnyLong{},AndSort{AnyLong{},ks}},e)),fit)
    case AndSort{AnyLong{},AndSort{AnyLong{},+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Shift64{},D.Push{v,D.Empty{}},env,k),instruction(D.Shift64{},AndSort{AnyLong{},AndSort{AnyLong{},ks}},e)),none)
    case AndSort{AnyLong{},AndSort{AnyLong{},+ks}} D.Push{+v,D.Push{+u,+s}}:
      (+fit_v,rest0) = fit
      (+x1,fit_v0) = fit_v
      (+fit_u,rest1) = rest0
      (+x2,fit_u0) = fit_u
      +rest : FitsAll(s,ks) = rest1
      %Equal.sym(D.V,v,D.Long{x1},fit_v0) : Fine(D.step(D.Shift64{},D.Push{_,D.Push{u,s}},env,k),instruction(D.Shift64{},AndSort{AnyLong{},AndSort{AnyLong{},ks}},e))
      %Equal.sym(D.V,u,D.Long{x2},fit_u0) : Fine(D.step(D.Shift64{},D.Push{D.Long{x1},D.Push{_,s}},env,k),instruction(D.Shift64{},AndSort{AnyLong{},AndSort{AnyLong{},ks}},e))
      (framed,((B.high(B.low(6n,x1),x2),{==}),rest))
    case AndSort{AnyLong{},AndSort{No{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{Yes{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{AnyBit{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{Known{_},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{AnyByte{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{AnyWord{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsBig{_},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{InRecord{0n,_},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{InRecord{1n+_,_},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsPointer{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsUpper{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsHead{_},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsTable{_},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsFloor{M.Last{}},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsFloor{M.Column{_,_,_,_}},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsLow{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsScale{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{InRow{0n,_},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{InRow{1n+_,_},_}} _: Unit{}
    case AndSort{InRecord{_,_},_} _: Unit{}
    case AndSort{IsPointer{},_} _: Unit{}
    case AndSort{IsUpper{},NoSorts{}} _: Unit{}
    case AndSort{IsUpper{},AndSort{IsTable{+cs2},+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Shift64{},D.Empty{},env,k),instruction(D.Shift64{},AndSort{IsUpper{},AndSort{IsTable{cs2},ks}},e)),fit)
    case AndSort{IsUpper{},AndSort{IsTable{+cs2},+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Shift64{},D.Push{v,D.Empty{}},env,k),instruction(D.Shift64{},AndSort{IsUpper{},AndSort{IsTable{cs2},ks}},e)),none)
    case AndSort{IsUpper{},AndSort{IsTable{+cs2},+ks}} D.Push{+v,D.Push{+u,+s}}:
      (+fit_v,rest0) = fit
      (+fit_u,rest1) = rest0
      (+p2,fit_u0) = fit_u
      (+st2,fit_u1) = fit_u0
      (+xs2,fit_u2) = fit_u1
      +rest : FitsAll(s,ks) = rest1
      %Equal.sym(D.V,v,D.Upper{},fit_v) : Fine(D.step(D.Shift64{},D.Push{_,D.Push{u,s}},env,k),instruction(D.Shift64{},AndSort{IsUpper{},AndSort{IsTable{cs2},ks}},e))
      %Equal.sym(D.V,u,D.Table{p2,st2,cs2,xs2},fit_u2) : Fine(D.step(D.Shift64{},D.Push{D.Upper{},D.Push{_,s}},env,k),instruction(D.Shift64{},AndSort{IsUpper{},AndSort{IsTable{cs2},ks}},e))
      (framed,((S.rows(xs2),{==}),rest))
    case AndSort{IsUpper{},AndSort{AnyLong{},+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Shift64{},D.Empty{},env,k),instruction(D.Shift64{},AndSort{IsUpper{},AndSort{AnyLong{},ks}},e)),fit)
    case AndSort{IsUpper{},AndSort{AnyLong{},+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Shift64{},D.Push{v,D.Empty{}},env,k),instruction(D.Shift64{},AndSort{IsUpper{},AndSort{AnyLong{},ks}},e)),none)
    case AndSort{IsUpper{},AndSort{AnyLong{},+ks}} D.Push{+v,D.Push{+u,+s}}:
      (+fit_v,rest0) = fit
      (+fit_u,rest1) = rest0
      (+x2,fit_u0) = fit_u
      +rest : FitsAll(s,ks) = rest1
      %Equal.sym(D.V,v,D.Upper{},fit_v) : Fine(D.step(D.Shift64{},D.Push{_,D.Push{u,s}},env,k),instruction(D.Shift64{},AndSort{IsUpper{},AndSort{AnyLong{},ks}},e))
      %Equal.sym(D.V,u,D.Long{x2},fit_u0) : Fine(D.step(D.Shift64{},D.Push{D.Upper{},D.Push{_,s}},env,k),instruction(D.Shift64{},AndSort{IsUpper{},AndSort{AnyLong{},ks}},e))
      (framed,((B.high(32n,x2),{==}),rest))
    case AndSort{IsUpper{},AndSort{No{},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{Yes{},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{AnyBit{},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{Known{_},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{AnyByte{},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{AnyWord{},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{IsBig{_},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{InRecord{0n,_},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{InRecord{1n+_,_},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{IsPointer{},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{IsUpper{},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{IsHead{_},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{IsFloor{M.Last{}},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{IsFloor{M.Column{_,_,_,_}},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{IsLow{},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{IsScale{},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{InRow{0n,_},_}} _: Unit{}
    case AndSort{IsUpper{},AndSort{InRow{1n+_,_},_}} _: Unit{}
    case AndSort{IsHead{_},_} _: Unit{}
    case AndSort{IsTable{_},_} _: Unit{}
    case AndSort{IsFloor{_},_} _: Unit{}
    case AndSort{IsLow{},_} _: Unit{}
    case AndSort{IsScale{},_} _: Unit{}
    case AndSort{InRow{_,_},_} _: Unit{}

def shift32_fine(ks: Sorts, s: D.Stack, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), fit: FitsAll(s,ks)) ->
  Fine(D.step(D.Shift32{},s,env,k),instruction(D.Shift32{},ks,e)):
  match ks s:
    case NoSorts{} _: Unit{}
    case AndSort{No{},_} _: Unit{}
    case AndSort{Yes{},NoSorts{}} _: Unit{}
    case AndSort{Yes{},AndSort{IsLow{},+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Shift32{},D.Empty{},env,k),instruction(D.Shift32{},AndSort{Yes{},AndSort{IsLow{},ks}},e)),fit)
    case AndSort{Yes{},AndSort{IsLow{},+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Shift32{},D.Push{v,D.Empty{}},env,k),instruction(D.Shift32{},AndSort{Yes{},AndSort{IsLow{},ks}},e)),none)
    case AndSort{Yes{},AndSort{IsLow{},+ks}} D.Push{+v,D.Push{+u,+s}}:
      (+fit_v,rest0) = fit
      (+fit_u,rest1) = rest0
      (+x2,fit_u0) = fit_u
      +rest : FitsAll(s,ks) = rest1
      %Equal.sym(D.V,v,D.Bit{True{}},fit_v) : Fine(D.step(D.Shift32{},D.Push{_,D.Push{u,s}},env,k),instruction(D.Shift32{},AndSort{Yes{},AndSort{IsLow{},ks}},e))
      %Equal.sym(D.V,u,D.Low{x2},fit_u0) : Fine(D.step(D.Shift32{},D.Push{D.Bit{True{}},D.Push{_,s}},env,k),instruction(D.Shift32{},AndSort{Yes{},AndSort{IsLow{},ks}},e))
      (framed,((x2,(2n,{==})),rest))
    case AndSort{Yes{},AndSort{No{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{Yes{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{AnyBit{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{Known{_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{AnyByte{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{AnyWord{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsBig{_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{AnyLong{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{InRecord{0n,_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{InRecord{1n+_,_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsPointer{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsUpper{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsHead{_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsTable{_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsFloor{M.Last{}},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsFloor{M.Column{_,_,_,_}},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsScale{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{InRow{0n,_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{InRow{1n+_,_},_}} _: Unit{}
    case AndSort{AnyBit{},_} _: Unit{}
    case AndSort{Known{_},NoSorts{}} _: Unit{}
    case AndSort{Known{+n1},AndSort{IsLow{},+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Shift32{},D.Empty{},env,k),instruction(D.Shift32{},AndSort{Known{n1},AndSort{IsLow{},ks}},e)),fit)
    case AndSort{Known{+n1},AndSort{IsLow{},+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Shift32{},D.Push{v,D.Empty{}},env,k),instruction(D.Shift32{},AndSort{Known{n1},AndSort{IsLow{},ks}},e)),none)
    case AndSort{Known{+n1},AndSort{IsLow{},+ks}} D.Push{+v,D.Push{+u,+s}}:
      (+fit_v,rest0) = fit
      (+fit_u,rest1) = rest0
      (+x2,fit_u0) = fit_u
      +rest : FitsAll(s,ks) = rest1
      %Equal.sym(D.V,v,D.Byte{n1},fit_v) : Fine(D.step(D.Shift32{},D.Push{_,D.Push{u,s}},env,k),instruction(D.Shift32{},AndSort{Known{n1},AndSort{IsLow{},ks}},e))
      %Equal.sym(D.V,u,D.Low{x2},fit_u0) : Fine(D.step(D.Shift32{},D.Push{D.Byte{n1},D.Push{_,s}},env,k),instruction(D.Shift32{},AndSort{Known{n1},AndSort{IsLow{},ks}},e))
      shifts(Nat.is_lt(n1,32n),n1,x2,e,env,s,ks,framed,rest)
    case AndSort{Known{_},AndSort{No{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{Yes{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{AnyBit{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{Known{_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{AnyByte{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{AnyWord{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsBig{_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{AnyLong{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{InRecord{0n,_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{InRecord{1n+_,_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsPointer{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsUpper{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsHead{_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsTable{_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsFloor{M.Last{}},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsFloor{M.Column{_,_,_,_}},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsScale{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{InRow{0n,_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{InRow{1n+_,_},_}} _: Unit{}
    case AndSort{AnyByte{},_} _: Unit{}
    case AndSort{AnyWord{},_} _: Unit{}
    case AndSort{IsBig{_},_} _: Unit{}
    case AndSort{AnyLong{},_} _: Unit{}
    case AndSort{InRecord{_,_},_} _: Unit{}
    case AndSort{IsPointer{},_} _: Unit{}
    case AndSort{IsUpper{},_} _: Unit{}
    case AndSort{IsHead{_},_} _: Unit{}
    case AndSort{IsTable{_},_} _: Unit{}
    case AndSort{IsFloor{_},_} _: Unit{}
    case AndSort{IsLow{},_} _: Unit{}
    case AndSort{IsScale{},_} _: Unit{}
    case AndSort{InRow{_,_},_} _: Unit{}

def times_fine(ks: Sorts, s: D.Stack, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), fit: FitsAll(s,ks)) ->
  Fine(D.step(D.Times32{},s,env,k),instruction(D.Times32{},ks,e)):
  match ks s:
    case NoSorts{} _: Unit{}
    case AndSort{No{},_} _: Unit{}
    case AndSort{Yes{},NoSorts{}} _: Unit{}
    case AndSort{Yes{},AndSort{IsLow{},+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Times32{},D.Empty{},env,k),instruction(D.Times32{},AndSort{Yes{},AndSort{IsLow{},ks}},e)),fit)
    case AndSort{Yes{},AndSort{IsLow{},+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Times32{},D.Push{v,D.Empty{}},env,k),instruction(D.Times32{},AndSort{Yes{},AndSort{IsLow{},ks}},e)),none)
    case AndSort{Yes{},AndSort{IsLow{},+ks}} D.Push{+v,D.Push{+u,+s}}:
      (+fit_v,rest0) = fit
      (+fit_u,rest1) = rest0
      (+x2,fit_u0) = fit_u
      +rest : FitsAll(s,ks) = rest1
      %Equal.sym(D.V,v,D.Bit{True{}},fit_v) : Fine(D.step(D.Times32{},D.Push{_,D.Push{u,s}},env,k),instruction(D.Times32{},AndSort{Yes{},AndSort{IsLow{},ks}},e))
      %Equal.sym(D.V,u,D.Low{x2},fit_u0) : Fine(D.step(D.Times32{},D.Push{D.Bit{True{}},D.Push{_,s}},env,k),instruction(D.Times32{},AndSort{Yes{},AndSort{IsLow{},ks}},e))
      (framed,((x2,{==}),rest))
    case AndSort{Yes{},AndSort{No{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{Yes{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{AnyBit{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{Known{_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{AnyByte{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{AnyWord{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsBig{_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{AnyLong{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{InRecord{0n,_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{InRecord{1n+_,_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsPointer{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsUpper{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsHead{_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsTable{_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsFloor{M.Last{}},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsFloor{M.Column{_,_,_,_}},_}} _: Unit{}
    case AndSort{Yes{},AndSort{IsScale{},_}} _: Unit{}
    case AndSort{Yes{},AndSort{InRow{0n,_},_}} _: Unit{}
    case AndSort{Yes{},AndSort{InRow{1n+_,_},_}} _: Unit{}
    case AndSort{AnyBit{},_} _: Unit{}
    case AndSort{Known{_},NoSorts{}} _: Unit{}
    case AndSort{Known{+n1},AndSort{IsLow{},+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Times32{},D.Empty{},env,k),instruction(D.Times32{},AndSort{Known{n1},AndSort{IsLow{},ks}},e)),fit)
    case AndSort{Known{+n1},AndSort{IsLow{},+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Times32{},D.Push{v,D.Empty{}},env,k),instruction(D.Times32{},AndSort{Known{n1},AndSort{IsLow{},ks}},e)),none)
    case AndSort{Known{+n1},AndSort{IsLow{},+ks}} D.Push{+v,D.Push{+u,+s}}:
      (+fit_v,rest0) = fit
      (+fit_u,rest1) = rest0
      (+x2,fit_u0) = fit_u
      +rest : FitsAll(s,ks) = rest1
      %Equal.sym(D.V,v,D.Byte{n1},fit_v) : Fine(D.step(D.Times32{},D.Push{_,D.Push{u,s}},env,k),instruction(D.Times32{},AndSort{Known{n1},AndSort{IsLow{},ks}},e))
      %Equal.sym(D.V,u,D.Low{x2},fit_u0) : Fine(D.step(D.Times32{},D.Push{D.Byte{n1},D.Push{_,s}},env,k),instruction(D.Times32{},AndSort{Known{n1},AndSort{IsLow{},ks}},e))
      (framed,((x2,(n1,{==})),rest))
    case AndSort{Known{_},AndSort{No{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{Yes{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{AnyBit{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{Known{_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{AnyByte{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{AnyWord{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsBig{_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{AnyLong{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{InRecord{0n,_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{InRecord{1n+_,_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsPointer{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsUpper{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsHead{_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsTable{_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsFloor{M.Last{}},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsFloor{M.Column{_,_,_,_}},_}} _: Unit{}
    case AndSort{Known{_},AndSort{IsScale{},_}} _: Unit{}
    case AndSort{Known{_},AndSort{InRow{0n,_},_}} _: Unit{}
    case AndSort{Known{_},AndSort{InRow{1n+_,_},_}} _: Unit{}
    case AndSort{AnyByte{},_} _: Unit{}
    case AndSort{AnyWord{},_} _: Unit{}
    case AndSort{IsBig{_},NoSorts{}} _: Unit{}
    case AndSort{IsBig{+n1},AndSort{IsLow{},+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Times32{},D.Empty{},env,k),instruction(D.Times32{},AndSort{IsBig{n1},AndSort{IsLow{},ks}},e)),fit)
    case AndSort{IsBig{+n1},AndSort{IsLow{},+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Times32{},D.Push{v,D.Empty{}},env,k),instruction(D.Times32{},AndSort{IsBig{n1},AndSort{IsLow{},ks}},e)),none)
    case AndSort{IsBig{+n1},AndSort{IsLow{},+ks}} D.Push{+v,D.Push{+u,+s}}:
      (+fit_v,rest0) = fit
      (+fit_u,rest1) = rest0
      (+x2,fit_u0) = fit_u
      +rest : FitsAll(s,ks) = rest1
      %Equal.sym(D.V,v,D.Big{n1},fit_v) : Fine(D.step(D.Times32{},D.Push{_,D.Push{u,s}},env,k),instruction(D.Times32{},AndSort{IsBig{n1},AndSort{IsLow{},ks}},e))
      %Equal.sym(D.V,u,D.Low{x2},fit_u0) : Fine(D.step(D.Times32{},D.Push{D.Big{n1},D.Push{_,s}},env,k),instruction(D.Times32{},AndSort{IsBig{n1},AndSort{IsLow{},ks}},e))
      (framed,((x2,(n1,{==})),rest))
    case AndSort{IsBig{_},AndSort{No{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{Yes{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{AnyBit{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{Known{_},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{AnyByte{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{AnyWord{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsBig{_},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{AnyLong{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{InRecord{0n,_},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{InRecord{1n+_,_},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsPointer{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsUpper{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsHead{_},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsTable{_},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsFloor{M.Last{}},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsFloor{M.Column{_,_,_,_}},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{IsScale{},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{InRow{0n,_},_}} _: Unit{}
    case AndSort{IsBig{_},AndSort{InRow{1n+_,_},_}} _: Unit{}
    case AndSort{AnyLong{},_} _: Unit{}
    case AndSort{InRecord{_,_},_} _: Unit{}
    case AndSort{IsPointer{},_} _: Unit{}
    case AndSort{IsUpper{},_} _: Unit{}
    case AndSort{IsHead{_},_} _: Unit{}
    case AndSort{IsTable{_},_} _: Unit{}
    case AndSort{IsFloor{_},_} _: Unit{}
    case AndSort{IsLow{},_} _: Unit{}
    case AndSort{IsScale{},_} _: Unit{}
    case AndSort{InRow{_,_},_} _: Unit{}

def compares(j: Sort, l: Sort, +o: D.Order, +v: D.V, +u: D.V, +s: D.Stack, +ks: Sorts, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), one: Fits(v,j), two: Fits(u,l), rest: FitsAll(s,ks)) ->
  Fine(D.step(D.Compare{o},D.Push{v,D.Push{u,s}},env,k),got(when(compared(j,l),AnyBit{}),e,ks)):
  match j l:
    case No{} No{}: Unit{}
    case No{} Yes{}: Unit{}
    case No{} AnyBit{}: Unit{}
    case No{} Known{_}: Unit{}
    case No{} AnyByte{}: Unit{}
    case No{} AnyWord{}: Unit{}
    case No{} IsBig{_}: Unit{}
    case No{} AnyLong{}: Unit{}
    case No{} InRecord{_,_}: Unit{}
    case No{} IsPointer{}: Unit{}
    case No{} IsUpper{}: Unit{}
    case No{} IsHead{_}: Unit{}
    case No{} IsTable{_}: Unit{}
    case No{} IsFloor{_}: Unit{}
    case No{} IsLow{}: Unit{}
    case No{} IsScale{}: Unit{}
    case No{} InRow{_,_}: Unit{}
    case Yes{} No{}: Unit{}
    case Yes{} Yes{}: Unit{}
    case Yes{} AnyBit{}: Unit{}
    case Yes{} Known{_}: Unit{}
    case Yes{} AnyByte{}: Unit{}
    case Yes{} AnyWord{}: Unit{}
    case Yes{} IsBig{_}: Unit{}
    case Yes{} AnyLong{}: Unit{}
    case Yes{} InRecord{_,_}: Unit{}
    case Yes{} IsPointer{}: Unit{}
    case Yes{} IsUpper{}: Unit{}
    case Yes{} IsHead{_}: Unit{}
    case Yes{} IsTable{_}: Unit{}
    case Yes{} IsFloor{_}: Unit{}
    case Yes{} IsLow{}: Unit{}
    case Yes{} IsScale{}: Unit{}
    case Yes{} InRow{_,_}: Unit{}
    case AnyBit{} No{}: Unit{}
    case AnyBit{} Yes{}: Unit{}
    case AnyBit{} AnyBit{}: Unit{}
    case AnyBit{} Known{_}: Unit{}
    case AnyBit{} AnyByte{}:
      (+b1,one0) = one
      (+x2,two0) = two
      %Equal.sym(D.V,v,D.Bit{b1},one0) : Fine(D.step(D.Compare{o},D.Push{_,D.Push{u,s}},env,k),got(when(compared(AnyBit{},AnyByte{}),AnyBit{}),e,ks))
      %Equal.sym(D.V,u,D.Byte{x2},two0) : Fine(D.step(D.Compare{o},D.Push{D.Bit{b1},D.Push{_,s}},env,k),got(when(compared(AnyBit{},AnyByte{}),AnyBit{}),e,ks))
      (framed,((D.ordered(o,x2,C.bit(b1)),{==}),rest))
    case AnyBit{} AnyWord{}:
      (+b1,one0) = one
      (+x2,two0) = two
      %Equal.sym(D.V,v,D.Bit{b1},one0) : Fine(D.step(D.Compare{o},D.Push{_,D.Push{u,s}},env,k),got(when(compared(AnyBit{},AnyWord{}),AnyBit{}),e,ks))
      %Equal.sym(D.V,u,D.Word{x2},two0) : Fine(D.step(D.Compare{o},D.Push{D.Bit{b1},D.Push{_,s}},env,k),got(when(compared(AnyBit{},AnyWord{}),AnyBit{}),e,ks))
      (framed,((D.ordered(o,x2,C.bit(b1)),{==}),rest))
    case AnyBit{} IsBig{_}: Unit{}
    case AnyBit{} AnyLong{}: Unit{}
    case AnyBit{} InRecord{_,_}: Unit{}
    case AnyBit{} IsPointer{}: Unit{}
    case AnyBit{} IsUpper{}: Unit{}
    case AnyBit{} IsHead{_}: Unit{}
    case AnyBit{} IsTable{_}: Unit{}
    case AnyBit{} IsFloor{_}: Unit{}
    case AnyBit{} IsLow{}: Unit{}
    case AnyBit{} IsScale{}: Unit{}
    case AnyBit{} InRow{_,_}: Unit{}
    case Known{_} No{}: Unit{}
    case Known{_} Yes{}: Unit{}
    case Known{_} AnyBit{}: Unit{}
    case Known{_} Known{_}: Unit{}
    case Known{_} AnyByte{}: Unit{}
    case Known{_} AnyWord{}: Unit{}
    case Known{_} IsBig{_}: Unit{}
    case Known{_} AnyLong{}: Unit{}
    case Known{_} InRecord{_,_}: Unit{}
    case Known{_} IsPointer{}: Unit{}
    case Known{_} IsUpper{}: Unit{}
    case Known{_} IsHead{_}: Unit{}
    case Known{_} IsTable{_}: Unit{}
    case Known{_} IsFloor{_}: Unit{}
    case Known{_} IsLow{}: Unit{}
    case Known{_} IsScale{}: Unit{}
    case Known{_} InRow{_,_}: Unit{}
    case AnyByte{} No{}: Unit{}
    case AnyByte{} Yes{}: Unit{}
    case AnyByte{} AnyBit{}:
      (+x1,one0) = one
      (+b2,two0) = two
      %Equal.sym(D.V,v,D.Byte{x1},one0) : Fine(D.step(D.Compare{o},D.Push{_,D.Push{u,s}},env,k),got(when(compared(AnyByte{},AnyBit{}),AnyBit{}),e,ks))
      %Equal.sym(D.V,u,D.Bit{b2},two0) : Fine(D.step(D.Compare{o},D.Push{D.Byte{x1},D.Push{_,s}},env,k),got(when(compared(AnyByte{},AnyBit{}),AnyBit{}),e,ks))
      (framed,((D.ordered(o,C.bit(b2),x1),{==}),rest))
    case AnyByte{} Known{_}: Unit{}
    case AnyByte{} AnyByte{}:
      (+x1,one0) = one
      (+x2,two0) = two
      %Equal.sym(D.V,v,D.Byte{x1},one0) : Fine(D.step(D.Compare{o},D.Push{_,D.Push{u,s}},env,k),got(when(compared(AnyByte{},AnyByte{}),AnyBit{}),e,ks))
      %Equal.sym(D.V,u,D.Byte{x2},two0) : Fine(D.step(D.Compare{o},D.Push{D.Byte{x1},D.Push{_,s}},env,k),got(when(compared(AnyByte{},AnyByte{}),AnyBit{}),e,ks))
      (framed,((D.ordered(o,x2,x1),{==}),rest))
    case AnyByte{} AnyWord{}:
      (+x1,one0) = one
      (+x2,two0) = two
      %Equal.sym(D.V,v,D.Byte{x1},one0) : Fine(D.step(D.Compare{o},D.Push{_,D.Push{u,s}},env,k),got(when(compared(AnyByte{},AnyWord{}),AnyBit{}),e,ks))
      %Equal.sym(D.V,u,D.Word{x2},two0) : Fine(D.step(D.Compare{o},D.Push{D.Byte{x1},D.Push{_,s}},env,k),got(when(compared(AnyByte{},AnyWord{}),AnyBit{}),e,ks))
      (framed,((D.ordered(o,x2,x1),{==}),rest))
    case AnyByte{} IsBig{_}: Unit{}
    case AnyByte{} AnyLong{}: Unit{}
    case AnyByte{} InRecord{_,_}: Unit{}
    case AnyByte{} IsPointer{}: Unit{}
    case AnyByte{} IsUpper{}: Unit{}
    case AnyByte{} IsHead{_}: Unit{}
    case AnyByte{} IsTable{_}: Unit{}
    case AnyByte{} IsFloor{_}: Unit{}
    case AnyByte{} IsLow{}: Unit{}
    case AnyByte{} IsScale{}: Unit{}
    case AnyByte{} InRow{_,_}: Unit{}
    case AnyWord{} No{}: Unit{}
    case AnyWord{} Yes{}: Unit{}
    case AnyWord{} AnyBit{}:
      (+x1,one0) = one
      (+b2,two0) = two
      %Equal.sym(D.V,v,D.Word{x1},one0) : Fine(D.step(D.Compare{o},D.Push{_,D.Push{u,s}},env,k),got(when(compared(AnyWord{},AnyBit{}),AnyBit{}),e,ks))
      %Equal.sym(D.V,u,D.Bit{b2},two0) : Fine(D.step(D.Compare{o},D.Push{D.Word{x1},D.Push{_,s}},env,k),got(when(compared(AnyWord{},AnyBit{}),AnyBit{}),e,ks))
      (framed,((D.ordered(o,C.bit(b2),x1),{==}),rest))
    case AnyWord{} Known{_}: Unit{}
    case AnyWord{} AnyByte{}:
      (+x1,one0) = one
      (+x2,two0) = two
      %Equal.sym(D.V,v,D.Word{x1},one0) : Fine(D.step(D.Compare{o},D.Push{_,D.Push{u,s}},env,k),got(when(compared(AnyWord{},AnyByte{}),AnyBit{}),e,ks))
      %Equal.sym(D.V,u,D.Byte{x2},two0) : Fine(D.step(D.Compare{o},D.Push{D.Word{x1},D.Push{_,s}},env,k),got(when(compared(AnyWord{},AnyByte{}),AnyBit{}),e,ks))
      (framed,((D.ordered(o,x2,x1),{==}),rest))
    case AnyWord{} AnyWord{}:
      (+x1,one0) = one
      (+x2,two0) = two
      %Equal.sym(D.V,v,D.Word{x1},one0) : Fine(D.step(D.Compare{o},D.Push{_,D.Push{u,s}},env,k),got(when(compared(AnyWord{},AnyWord{}),AnyBit{}),e,ks))
      %Equal.sym(D.V,u,D.Word{x2},two0) : Fine(D.step(D.Compare{o},D.Push{D.Word{x1},D.Push{_,s}},env,k),got(when(compared(AnyWord{},AnyWord{}),AnyBit{}),e,ks))
      (framed,((D.ordered(o,x2,x1),{==}),rest))
    case AnyWord{} IsBig{+n2}:
      (+x1,one0) = one
      %Equal.sym(D.V,v,D.Word{x1},one0) : Fine(D.step(D.Compare{o},D.Push{_,D.Push{u,s}},env,k),got(when(compared(AnyWord{},IsBig{n2}),AnyBit{}),e,ks))
      %Equal.sym(D.V,u,D.Big{n2},two) : Fine(D.step(D.Compare{o},D.Push{D.Word{x1},D.Push{_,s}},env,k),got(when(compared(AnyWord{},IsBig{n2}),AnyBit{}),e,ks))
      (framed,((D.ordered(o,n2,x1),{==}),rest))
    case AnyWord{} AnyLong{}: Unit{}
    case AnyWord{} InRecord{_,_}: Unit{}
    case AnyWord{} IsPointer{}: Unit{}
    case AnyWord{} IsUpper{}: Unit{}
    case AnyWord{} IsHead{_}: Unit{}
    case AnyWord{} IsTable{_}: Unit{}
    case AnyWord{} IsFloor{_}: Unit{}
    case AnyWord{} IsLow{}: Unit{}
    case AnyWord{} IsScale{}: Unit{}
    case AnyWord{} InRow{_,_}: Unit{}
    case IsBig{_} No{}: Unit{}
    case IsBig{_} Yes{}: Unit{}
    case IsBig{_} AnyBit{}: Unit{}
    case IsBig{_} Known{_}: Unit{}
    case IsBig{_} AnyByte{}: Unit{}
    case IsBig{+n1} AnyWord{}:
      (+x2,two0) = two
      %Equal.sym(D.V,v,D.Big{n1},one) : Fine(D.step(D.Compare{o},D.Push{_,D.Push{u,s}},env,k),got(when(compared(IsBig{n1},AnyWord{}),AnyBit{}),e,ks))
      %Equal.sym(D.V,u,D.Word{x2},two0) : Fine(D.step(D.Compare{o},D.Push{D.Big{n1},D.Push{_,s}},env,k),got(when(compared(IsBig{n1},AnyWord{}),AnyBit{}),e,ks))
      (framed,((D.ordered(o,x2,n1),{==}),rest))
    case IsBig{_} IsBig{_}: Unit{}
    case IsBig{_} AnyLong{}: Unit{}
    case IsBig{_} InRecord{_,_}: Unit{}
    case IsBig{_} IsPointer{}: Unit{}
    case IsBig{_} IsUpper{}: Unit{}
    case IsBig{_} IsHead{_}: Unit{}
    case IsBig{_} IsTable{_}: Unit{}
    case IsBig{_} IsFloor{_}: Unit{}
    case IsBig{_} IsLow{}: Unit{}
    case IsBig{_} IsScale{}: Unit{}
    case IsBig{_} InRow{_,_}: Unit{}
    case AnyLong{} No{}: Unit{}
    case AnyLong{} Yes{}: Unit{}
    case AnyLong{} AnyBit{}: Unit{}
    case AnyLong{} Known{_}: Unit{}
    case AnyLong{} AnyByte{}: Unit{}
    case AnyLong{} AnyWord{}: Unit{}
    case AnyLong{} IsBig{_}: Unit{}
    case AnyLong{} AnyLong{}: Unit{}
    case AnyLong{} InRecord{_,_}: Unit{}
    case AnyLong{} IsPointer{}: Unit{}
    case AnyLong{} IsUpper{}: Unit{}
    case AnyLong{} IsHead{_}: Unit{}
    case AnyLong{} IsTable{_}: Unit{}
    case AnyLong{} IsFloor{_}: Unit{}
    case AnyLong{} IsLow{}: Unit{}
    case AnyLong{} IsScale{}: Unit{}
    case AnyLong{} InRow{_,_}: Unit{}
    case InRecord{_,_} No{}: Unit{}
    case InRecord{_,_} Yes{}: Unit{}
    case InRecord{_,_} AnyBit{}: Unit{}
    case InRecord{_,_} Known{_}: Unit{}
    case InRecord{_,_} AnyByte{}: Unit{}
    case InRecord{_,_} AnyWord{}: Unit{}
    case InRecord{_,_} IsBig{_}: Unit{}
    case InRecord{_,_} AnyLong{}: Unit{}
    case InRecord{_,_} InRecord{_,_}: Unit{}
    case InRecord{_,_} IsPointer{}: Unit{}
    case InRecord{_,_} IsUpper{}: Unit{}
    case InRecord{_,_} IsHead{_}: Unit{}
    case InRecord{_,_} IsTable{_}: Unit{}
    case InRecord{_,_} IsFloor{_}: Unit{}
    case InRecord{_,_} IsLow{}: Unit{}
    case InRecord{_,_} IsScale{}: Unit{}
    case InRecord{_,_} InRow{_,_}: Unit{}
    case IsPointer{} No{}: Unit{}
    case IsPointer{} Yes{}: Unit{}
    case IsPointer{} AnyBit{}: Unit{}
    case IsPointer{} Known{_}: Unit{}
    case IsPointer{} AnyByte{}: Unit{}
    case IsPointer{} AnyWord{}: Unit{}
    case IsPointer{} IsBig{_}: Unit{}
    case IsPointer{} AnyLong{}: Unit{}
    case IsPointer{} InRecord{_,_}: Unit{}
    case IsPointer{} IsPointer{}: Unit{}
    case IsPointer{} IsUpper{}: Unit{}
    case IsPointer{} IsHead{_}: Unit{}
    case IsPointer{} IsTable{_}: Unit{}
    case IsPointer{} IsFloor{_}: Unit{}
    case IsPointer{} IsLow{}: Unit{}
    case IsPointer{} IsScale{}: Unit{}
    case IsPointer{} InRow{_,_}: Unit{}
    case IsUpper{} No{}: Unit{}
    case IsUpper{} Yes{}: Unit{}
    case IsUpper{} AnyBit{}: Unit{}
    case IsUpper{} Known{_}: Unit{}
    case IsUpper{} AnyByte{}: Unit{}
    case IsUpper{} AnyWord{}: Unit{}
    case IsUpper{} IsBig{_}: Unit{}
    case IsUpper{} AnyLong{}: Unit{}
    case IsUpper{} InRecord{_,_}: Unit{}
    case IsUpper{} IsPointer{}: Unit{}
    case IsUpper{} IsUpper{}: Unit{}
    case IsUpper{} IsHead{_}: Unit{}
    case IsUpper{} IsTable{_}: Unit{}
    case IsUpper{} IsFloor{_}: Unit{}
    case IsUpper{} IsLow{}: Unit{}
    case IsUpper{} IsScale{}: Unit{}
    case IsUpper{} InRow{_,_}: Unit{}
    case IsHead{_} No{}: Unit{}
    case IsHead{_} Yes{}: Unit{}
    case IsHead{_} AnyBit{}: Unit{}
    case IsHead{_} Known{_}: Unit{}
    case IsHead{_} AnyByte{}: Unit{}
    case IsHead{_} AnyWord{}: Unit{}
    case IsHead{_} IsBig{_}: Unit{}
    case IsHead{_} AnyLong{}: Unit{}
    case IsHead{_} InRecord{_,_}: Unit{}
    case IsHead{_} IsPointer{}: Unit{}
    case IsHead{_} IsUpper{}: Unit{}
    case IsHead{_} IsHead{_}: Unit{}
    case IsHead{_} IsTable{_}: Unit{}
    case IsHead{_} IsFloor{_}: Unit{}
    case IsHead{_} IsLow{}: Unit{}
    case IsHead{_} IsScale{}: Unit{}
    case IsHead{_} InRow{_,_}: Unit{}
    case IsTable{_} No{}: Unit{}
    case IsTable{_} Yes{}: Unit{}
    case IsTable{_} AnyBit{}: Unit{}
    case IsTable{_} Known{_}: Unit{}
    case IsTable{_} AnyByte{}: Unit{}
    case IsTable{_} AnyWord{}: Unit{}
    case IsTable{_} IsBig{_}: Unit{}
    case IsTable{_} AnyLong{}: Unit{}
    case IsTable{_} InRecord{_,_}: Unit{}
    case IsTable{_} IsPointer{}: Unit{}
    case IsTable{_} IsUpper{}: Unit{}
    case IsTable{_} IsHead{_}: Unit{}
    case IsTable{_} IsTable{_}: Unit{}
    case IsTable{_} IsFloor{_}: Unit{}
    case IsTable{_} IsLow{}: Unit{}
    case IsTable{_} IsScale{}: Unit{}
    case IsTable{_} InRow{_,_}: Unit{}
    case IsFloor{_} No{}: Unit{}
    case IsFloor{_} Yes{}: Unit{}
    case IsFloor{_} AnyBit{}: Unit{}
    case IsFloor{_} Known{_}: Unit{}
    case IsFloor{_} AnyByte{}: Unit{}
    case IsFloor{_} AnyWord{}: Unit{}
    case IsFloor{_} IsBig{_}: Unit{}
    case IsFloor{_} AnyLong{}: Unit{}
    case IsFloor{_} InRecord{_,_}: Unit{}
    case IsFloor{_} IsPointer{}: Unit{}
    case IsFloor{_} IsUpper{}: Unit{}
    case IsFloor{_} IsHead{_}: Unit{}
    case IsFloor{_} IsTable{_}: Unit{}
    case IsFloor{_} IsFloor{_}: Unit{}
    case IsFloor{_} IsLow{}: Unit{}
    case IsFloor{_} IsScale{}: Unit{}
    case IsFloor{_} InRow{_,_}: Unit{}
    case IsLow{} No{}: Unit{}
    case IsLow{} Yes{}: Unit{}
    case IsLow{} AnyBit{}: Unit{}
    case IsLow{} Known{_}: Unit{}
    case IsLow{} AnyByte{}: Unit{}
    case IsLow{} AnyWord{}: Unit{}
    case IsLow{} IsBig{_}: Unit{}
    case IsLow{} AnyLong{}: Unit{}
    case IsLow{} InRecord{_,_}: Unit{}
    case IsLow{} IsPointer{}: Unit{}
    case IsLow{} IsUpper{}: Unit{}
    case IsLow{} IsHead{_}: Unit{}
    case IsLow{} IsTable{_}: Unit{}
    case IsLow{} IsFloor{_}: Unit{}
    case IsLow{} IsLow{}: Unit{}
    case IsLow{} IsScale{}: Unit{}
    case IsLow{} InRow{_,_}: Unit{}
    case IsScale{} No{}: Unit{}
    case IsScale{} Yes{}: Unit{}
    case IsScale{} AnyBit{}: Unit{}
    case IsScale{} Known{_}: Unit{}
    case IsScale{} AnyByte{}: Unit{}
    case IsScale{} AnyWord{}: Unit{}
    case IsScale{} IsBig{_}: Unit{}
    case IsScale{} AnyLong{}: Unit{}
    case IsScale{} InRecord{_,_}: Unit{}
    case IsScale{} IsPointer{}: Unit{}
    case IsScale{} IsUpper{}: Unit{}
    case IsScale{} IsHead{_}: Unit{}
    case IsScale{} IsTable{_}: Unit{}
    case IsScale{} IsFloor{_}: Unit{}
    case IsScale{} IsLow{}: Unit{}
    case IsScale{} IsScale{}: Unit{}
    case IsScale{} InRow{_,_}: Unit{}
    case InRow{_,_} No{}: Unit{}
    case InRow{_,_} Yes{}: Unit{}
    case InRow{_,_} AnyBit{}: Unit{}
    case InRow{_,_} Known{_}: Unit{}
    case InRow{_,_} AnyByte{}: Unit{}
    case InRow{_,_} AnyWord{}: Unit{}
    case InRow{_,_} IsBig{_}: Unit{}
    case InRow{_,_} AnyLong{}: Unit{}
    case InRow{_,_} InRecord{_,_}: Unit{}
    case InRow{_,_} IsPointer{}: Unit{}
    case InRow{_,_} IsUpper{}: Unit{}
    case InRow{_,_} IsHead{_}: Unit{}
    case InRow{_,_} IsTable{_}: Unit{}
    case InRow{_,_} IsFloor{_}: Unit{}
    case InRow{_,_} IsLow{}: Unit{}
    case InRow{_,_} IsScale{}: Unit{}
    case InRow{_,_} InRow{_,_}: Unit{}

# An operand of one of the kinds for bits is a bit.
def a_bit(k: Sort, +v: D.V, ok: {is_bit(k) == True{} : Bool}, fit: Fits(v,k)) -> +Sigma<Bool, b => {v == D.Bit{b} : D.V}>:
  match k:
    case No{}: (False{},fit)
    case Yes{}: (True{},fit)
    case AnyBit{}: fit
    case Known{_}: Empty.absurd(+Sigma<Bool, b => {v == D.Bit{b} : D.V}>,F.no(ok))
    case AnyByte{}: Empty.absurd(+Sigma<Bool, b => {v == D.Bit{b} : D.V}>,F.no(ok))
    case AnyWord{}: Empty.absurd(+Sigma<Bool, b => {v == D.Bit{b} : D.V}>,F.no(ok))
    case IsBig{_}: Empty.absurd(+Sigma<Bool, b => {v == D.Bit{b} : D.V}>,F.no(ok))
    case AnyLong{}: Empty.absurd(+Sigma<Bool, b => {v == D.Bit{b} : D.V}>,F.no(ok))
    case InRecord{_,_}: Empty.absurd(+Sigma<Bool, b => {v == D.Bit{b} : D.V}>,F.no(ok))
    case IsPointer{}: Empty.absurd(+Sigma<Bool, b => {v == D.Bit{b} : D.V}>,F.no(ok))
    case IsUpper{}: Empty.absurd(+Sigma<Bool, b => {v == D.Bit{b} : D.V}>,F.no(ok))
    case IsHead{_}: Empty.absurd(+Sigma<Bool, b => {v == D.Bit{b} : D.V}>,F.no(ok))
    case IsTable{_}: Empty.absurd(+Sigma<Bool, b => {v == D.Bit{b} : D.V}>,F.no(ok))
    case IsFloor{_}: Empty.absurd(+Sigma<Bool, b => {v == D.Bit{b} : D.V}>,F.no(ok))
    case IsLow{}: Empty.absurd(+Sigma<Bool, b => {v == D.Bit{b} : D.V}>,F.no(ok))
    case IsScale{}: Empty.absurd(+Sigma<Bool, b => {v == D.Bit{b} : D.V}>,F.no(ok))
    case InRow{_,_}: Empty.absurd(+Sigma<Bool, b => {v == D.Bit{b} : D.V}>,F.no(ok))

def branch_on(+v: D.V, some: +Sigma<Bool, b => {v == D.Bit{b} : D.V}>, +d: Nat, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e)) ->
  Fine(D.step(D.BrIf{d},D.Push{v,D.Empty{}},env,k),branched(True{},d,e)):
  (+q,known_as) = some
  %Equal.sym(D.V,v,D.Bit{q},known_as) : Fine(D.step(D.BrIf{d},D.Push{_,D.Empty{}},env,k),branched(True{},d,e))
  (at_exit(d,e,env,framed),(framed,Unit{}))

def branch_fine(b: Bool, +j: Sort, +v: D.V, +d: Nat, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), same: {b == is_bit(j) : Bool}, fit: Fits(v,j)) ->
  Fine(D.step(D.BrIf{d},D.Push{v,D.Empty{}},env,k),branched(b,d,e)):
  match b:
    case False{}: Unit{}
    case True{}: branch_on(v,a_bit(j,v,Equal.sym(Bool,True{},is_bit(j),same),fit),d,e,env,k,framed)

def pair_fine(ks: Sorts, s: D.Stack, +r: D.Relation, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), fit: FitsAll(s,ks)) ->
  Fine(D.step(D.Pair{r},s,env,k),instruction(D.Pair{r},ks,e)):
  match ks s:
    case NoSorts{} _: Unit{}
    case AndSort{No{},_} _: Unit{}
    case AndSort{Yes{},_} _: Unit{}
    case AndSort{AnyBit{},_} _: Unit{}
    case AndSort{Known{_},_} _: Unit{}
    case AndSort{AnyByte{},_} _: Unit{}
    case AndSort{AnyWord{},_} _: Unit{}
    case AndSort{IsBig{_},_} _: Unit{}
    case AndSort{AnyLong{},NoSorts{}} _: Unit{}
    case AndSort{AnyLong{},AndSort{AnyLong{},+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Pair{r},D.Empty{},env,k),instruction(D.Pair{r},AndSort{AnyLong{},AndSort{AnyLong{},ks}},e)),fit)
    case AndSort{AnyLong{},AndSort{AnyLong{},+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Pair{r},D.Push{v,D.Empty{}},env,k),instruction(D.Pair{r},AndSort{AnyLong{},AndSort{AnyLong{},ks}},e)),none)
    case AndSort{AnyLong{},AndSort{AnyLong{},+ks}} D.Push{+v,D.Push{+u,+s}}:
      (+fit_v,rest0) = fit
      (+x1,fit_v0) = fit_v
      (+fit_u,rest1) = rest0
      (+x2,fit_u0) = fit_u
      +rest : FitsAll(s,ks) = rest1
      %Equal.sym(D.V,v,D.Long{x1},fit_v0) : Fine(D.step(D.Pair{r},D.Push{_,D.Push{u,s}},env,k),instruction(D.Pair{r},AndSort{AnyLong{},AndSort{AnyLong{},ks}},e))
      %Equal.sym(D.V,u,D.Long{x2},fit_u0) : Fine(D.step(D.Pair{r},D.Push{D.Long{x1},D.Push{_,s}},env,k),instruction(D.Pair{r},AndSort{AnyLong{},AndSort{AnyLong{},ks}},e))
      (framed,(related_fits(r,x2,x1),rest))
    case AndSort{AnyLong{},AndSort{No{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{Yes{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{AnyBit{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{Known{_},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{AnyByte{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{AnyWord{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsBig{_},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{InRecord{0n,_},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{InRecord{1n+_,_},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsPointer{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsUpper{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsHead{_},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsTable{_},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsFloor{M.Last{}},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsFloor{M.Column{_,_,_,_}},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsLow{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{IsScale{},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{InRow{0n,_},_}} _: Unit{}
    case AndSort{AnyLong{},AndSort{InRow{1n+_,_},_}} _: Unit{}
    case AndSort{InRecord{_,_},_} _: Unit{}
    case AndSort{IsPointer{},_} _: Unit{}
    case AndSort{IsUpper{},_} _: Unit{}
    case AndSort{IsHead{_},_} _: Unit{}
    case AndSort{IsTable{_},_} _: Unit{}
    case AndSort{IsFloor{_},_} _: Unit{}
    case AndSort{IsLow{},_} _: Unit{}
    case AndSort{IsScale{},_} _: Unit{}
    case AndSort{InRow{_,_},_} _: Unit{}

def step_fine(op: D.Op, ks: Sorts, s: D.Stack, +e: Frame, +env: D.Env, +k: D.Knobs, +framed: Framed(env,e), +fit: FitsAll(s,ks)) ->
  Fine(D.step(op,s,env,k),instruction(op,ks,e)):
  match op ks s:
    case D.Get{+n} +ks +s: pushes(D.look(env,n),look(e,n),e,env,s,ks,looks(e,n,env,framed),framed,fit)
    case D.Set{_} NoSorts{} _: Unit{}
    case D.Set{+n} AndSort{+j,+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Set{n},D.Empty{},env,k),instruction(D.Set{n},AndSort{j,ks},e)),fit)
    case D.Set{+n} AndSort{+j,+ks} D.Push{+v,+s}:
      (+here,+rest) = fit
      (bind_fits(n,j,e,v,env,framed,here),rest)
    case D.Tee{_} NoSorts{} _: Unit{}
    case D.Tee{+n} AndSort{+j,+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Tee{n},D.Empty{},env,k),instruction(D.Tee{n},AndSort{j,ks},e)),fit)
    case D.Tee{+n} AndSort{+j,+ks} D.Push{+v,+s}:
      (+here,+rest) = fit
      (bind_fits(n,j,e,v,env,framed,here),(here,rest))
    case D.Drop{} NoSorts{} _: Unit{}
    case D.Drop{} AndSort{+j,+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Drop{},D.Empty{},env,k),instruction(D.Drop{},AndSort{j,ks},e)),fit)
    case D.Drop{} AndSort{+j,+ks} D.Push{+v,+s}:
      (+here,+rest) = fit
      (framed,rest)
    case D.ReadSP{} +ks +s: (framed,({==},fit))
    case D.Literal{+c} +ks +s: (framed,(literal_fits(c),fit))
    case D.WriteSP{} NoSorts{} _: Unit{}
    case D.WriteSP{} AndSort{No{},_} _: Unit{}
    case D.WriteSP{} AndSort{Yes{},_} _: Unit{}
    case D.WriteSP{} AndSort{AnyBit{},_} _: Unit{}
    case D.WriteSP{} AndSort{Known{_},_} _: Unit{}
    case D.WriteSP{} AndSort{AnyByte{},_} _: Unit{}
    case D.WriteSP{} AndSort{AnyWord{},_} _: Unit{}
    case D.WriteSP{} AndSort{IsBig{_},_} _: Unit{}
    case D.WriteSP{} AndSort{AnyLong{},_} _: Unit{}
    case D.WriteSP{} AndSort{InRecord{_,_},_} _: Unit{}
    case D.WriteSP{} AndSort{IsPointer{},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.WriteSP{},D.Empty{},env,k),instruction(D.WriteSP{},AndSort{IsPointer{},ks},e)),fit)
    case D.WriteSP{} AndSort{IsPointer{},+ks} D.Push{+v,+s}:
      (here,rest) = fit
      %Equal.sym(D.V,v,D.Pointer{},here) : Fine(D.step(D.WriteSP{},D.Push{_,s},env,k),instruction(D.WriteSP{},AndSort{IsPointer{},ks},e))
      (framed,rest)
    case D.WriteSP{} AndSort{IsUpper{},_} _: Unit{}
    case D.WriteSP{} AndSort{IsHead{_},_} _: Unit{}
    case D.WriteSP{} AndSort{IsTable{_},_} _: Unit{}
    case D.WriteSP{} AndSort{IsFloor{_},_} _: Unit{}
    case D.WriteSP{} AndSort{IsLow{},_} _: Unit{}
    case D.WriteSP{} AndSort{IsScale{},_} _: Unit{}
    case D.WriteSP{} AndSort{InRow{_,_},_} _: Unit{}
    case D.Restore{} NoSorts{} _: Unit{}
    case D.Restore{} AndSort{No{},+ks} D.Empty{}: Empty.absurd(Fine(D.step(D.Restore{},D.Empty{},env,k),instruction(D.Restore{},AndSort{No{},ks},e)),fit)
    case D.Restore{} AndSort{No{},+ks} D.Push{+v,+s}:
      (here,rest) = fit
      %Equal.sym(D.V,v,D.Bit{False{}},here) : Fine(D.step(D.Restore{},D.Push{_,s},env,k),instruction(D.Restore{},AndSort{No{},ks},e))
      (framed,rest)
    case D.Restore{} AndSort{Yes{},_} _: Unit{}
    case D.Restore{} AndSort{AnyBit{},_} _: Unit{}
    case D.Restore{} AndSort{Known{_},_} _: Unit{}
    case D.Restore{} AndSort{AnyByte{},_} _: Unit{}
    case D.Restore{} AndSort{AnyWord{},_} _: Unit{}
    case D.Restore{} AndSort{IsBig{_},_} _: Unit{}
    case D.Restore{} AndSort{AnyLong{},_} _: Unit{}
    case D.Restore{} AndSort{InRecord{_,_},_} _: Unit{}
    case D.Restore{} AndSort{IsPointer{},_} _: Unit{}
    case D.Restore{} AndSort{IsUpper{},_} _: Unit{}
    case D.Restore{} AndSort{IsHead{_},_} _: Unit{}
    case D.Restore{} AndSort{IsTable{_},_} _: Unit{}
    case D.Restore{} AndSort{IsFloor{_},_} _: Unit{}
    case D.Restore{} AndSort{IsLow{},_} _: Unit{}
    case D.Restore{} AndSort{IsScale{},_} _: Unit{}
    case D.Restore{} AndSort{InRow{_,_},_} _: Unit{}
    case D.Zero32{} +ks +s: zero32_fine(ks,s,e,env,k,framed,fit)
    case D.Zero64{} +ks +s: zero64_fine(ks,s,e,env,k,framed,fit)
    case D.Add32{} +ks +s: add_fine(ks,s,e,env,k,framed,fit)
    case D.Load{+wide,+by} +ks +s: load_fine(ks,s,wide,by,e,env,k,framed,fit)
    case D.Here{True{}} +ks +s: read_wide(ks,s,e,env,k,framed,fit)
    case D.Here{False{}} +ks +s: read_byte(ks,s,e,env,k,framed,fit)
    case D.Word32{} +ks +s: word_fine(ks,s,e,env,k,framed,fit)
    case D.Tag{} +ks +s: tag_fine(ks,s,e,env,k,framed,fit)
    case D.Wrap{} +ks +s: wrap_fine(ks,s,e,env,k,framed,fit)
    case D.Widen{} +ks +s: widen_fine(ks,s,e,env,k,framed,fit)
    case D.Shift64{} +ks +s: shift64_fine(ks,s,e,env,k,framed,fit)
    case D.Shift32{} +ks +s: shift32_fine(ks,s,e,env,k,framed,fit)
    case D.Times32{} +ks +s: times_fine(ks,s,e,env,k,framed,fit)
    case D.Compare{_} NoSorts{} _: Unit{}
    case D.Compare{_} AndSort{_,NoSorts{}} _: Unit{}
    case D.Compare{+o} AndSort{+j,AndSort{+l,+ks}} D.Empty{}:
      Empty.absurd(Fine(D.step(D.Compare{o},D.Empty{},env,k),instruction(D.Compare{o},AndSort{j,AndSort{l,ks}},e)),fit)
    case D.Compare{+o} AndSort{+j,AndSort{+l,+ks}} D.Push{+v,D.Empty{}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.Compare{o},D.Push{v,D.Empty{}},env,k),instruction(D.Compare{o},AndSort{j,AndSort{l,ks}},e)),none)
    case D.Compare{+o} AndSort{+j,AndSort{+l,+ks}} D.Push{+v,D.Push{+u,+s}}:
      (one,more) = fit
      (two,rest) = more
      compares(wide(j),wide(l),o,v,u,s,ks,e,env,k,framed,wide_fits(j,v,one),wide_fits(l,u,two),rest)
    case D.Pair{+r} +ks +s: pair_fine(ks,s,r,e,env,k,framed,fit)
    case D.Abort{_} _ _: Unit{}
    case D.Dead{_} _ _: Unit{}
    case D.Br{_} AndSort{_,_} _: Unit{}
    case D.Br{+d} NoSorts{} D.Empty{}: at_exit(d,e,env,framed)
    case D.Br{+d} NoSorts{} D.Push{+v,+s}: Empty.absurd(Fine(D.step(D.Br{d},D.Push{v,s},env,k),instruction(D.Br{d},NoSorts{},e)),fit)
    case D.BrIf{_} NoSorts{} _: Unit{}
    case D.BrIf{_} AndSort{_,AndSort{_,_}} _: Unit{}
    case D.BrIf{+d} AndSort{+j,NoSorts{}} D.Empty{}: Empty.absurd(Fine(D.step(D.BrIf{d},D.Empty{},env,k),instruction(D.BrIf{d},AndSort{j,NoSorts{}},e)),fit)
    case D.BrIf{+d} AndSort{+j,NoSorts{}} D.Push{+v,D.Push{+u,+s}}:
      (_,none) = fit
      Empty.absurd(Fine(D.step(D.BrIf{d},D.Push{v,D.Push{u,s}},env,k),instruction(D.BrIf{d},AndSort{j,NoSorts{}},e)),none)
    case D.BrIf{+d} AndSort{+j,NoSorts{}} D.Push{+v,D.Empty{}}:
      (here,_) = fit
      branch_fine(is_bit(j),j,v,d,e,env,k,framed,{==},here)

def left_arm(+b: Bool, +l: D.Flow, +r: D.Flow, o: Maybe<&2,Ends>, fine: Fine(D.Fork{b,l,r},o)) -> Fine(l,o):
  match o:
    case None{}: Unit{}
    case Some{Ends{_,_}}:
      (one,_) = fine
      one

def right_arm(+b: Bool, +l: D.Flow, +r: D.Flow, o: Maybe<&2,Ends>, fine: Fine(D.Fork{b,l,r},o)) -> Fine(r,o):
  match o:
    case None{}: Unit{}
    case Some{Ends{_,_}}:
      (_,two) = fine
      two

def fork(+b: Bool, +l: D.Flow, +r: D.Flow, o: Maybe<&2,Ends>, one: Fine(l,o), two: Fine(r,o)) -> Fine(D.Fork{b,l,r},o):
  match o:
    case None{}: Unit{}
    case Some{Ends{_,_}}: (one,two)

def trapped(o: Maybe<&2,Ends>) -> Fine(D.Trap{},o):
  match o:
    case None{}: Unit{}
    case Some{Ends{_,_}}: Unit{}

def within_beside(f: D.Flow, +state: Maybe<&2,State>, +ex: Exits, +more: Exits, fine: Within(f,state,ex)) -> Within(f,state,join_exits(ex,more)):
  match f:
    case D.Run{_,_}: fine
    case D.Jump{+d,+env}: exits_left(ex,more,d,env,fine)
    case D.Fork{_,+l,+r}:
      (one,two) = fine
      (within_beside(l,state,ex,more,one),within_beside(r,state,ex,more,two))
    case D.Trap{}: Unit{}
    case D.Other{_}: fine

def beside_fine(+f: D.Flow, o: Maybe<&2,Ends>, +more: Exits, fine: Fine(f,o)) -> Fine(f,beside(o,more)):
  match o:
    case None{}: Unit{}
    case Some{Ends{+state,+ex}}: within_beside(f,state,ex,more,fine)

def leaves_beside(o: Maybe<&2,Ends>, +more: Exits, +d: Nat, +env: D.Env, fine: Leaves(more,d,env)) -> Fine(D.Jump{d,env},beside(o,more)):
  match o:
    case None{}: Unit{}
    case Some{Ends{_,+ex}}: exits_right(ex,more,d,env,fine)

def after_same(+f: D.Flow, +o: Maybe<&2,Ends>, fine: Fine(f,o)) -> Fine(f,settled(o)):
  %Equal.sym(Maybe<&2,Ends>,settled(o),o,ends_same(o,+o => o)) : Fine(f,_)
  fine

def after_fine(+f: D.Flow, +o: Maybe<&2,Ends>, +more: Exits, fine: Fine(f,o)) -> Fine(f,after(o,more)):
  after_same(f,beside(o,more),beside_fine(f,o,more,fine))

def leaves_after(+o: Maybe<&2,Ends>, +more: Exits, +d: Nat, +env: D.Env, fine: Leaves(more,d,env)) -> Fine(D.Jump{d,env},after(o,more)):
  after_same(D.Jump{d,env},beside(o,more),leaves_beside(o,more,d,env,fine))

def guard_fine(b: Bool, +f: D.Flow, +o: Maybe<&2,Ends>, fine: {b == True{} : Bool} -> Fine(f,o)) -> Fine(f,guarded(b,o)):
  match b:
    case False{}: Unit{}
    case True{}: fine({==})

# The end of a block.
def left_none(f: D.Flow, +state: Maybe<&2,State>, +rest: Exits, fine: Within(f,state,Way{None{},rest})) -> Within(D.leave(f),state,rest):
  match f:
    case D.Run{_,_}: fine
    case D.Jump{0n,+env}: Empty.absurd(Within(D.Run{env,D.Empty{}},state,rest),fine)
    case D.Jump{1n+_,_}: fine
    case D.Fork{_,+l,+r}:
      (one,two) = fine
      (left_none(l,state,rest,one),left_none(r,state,rest,two))
    case D.Trap{}: Unit{}
    case D.Other{_}: fine

def left_jump(f: D.Flow, +e: Frame, +rest: Exits, fine: Within(f,None{},Way{Some{e},rest})) ->
  Within(D.leave(f),Some{At{e,NoSorts{}}},rest):
  match f:
    case D.Run{+env,+s}: Empty.absurd(Within(D.Run{env,s},Some{At{e,NoSorts{}}},rest),fine)
    case D.Jump{0n,_}: (fine,Unit{})
    case D.Jump{1n+_,_}: fine
    case D.Fork{_,+l,+r}:
      (one,two) = fine
      (left_jump(l,e,rest,one),left_jump(r,e,rest,two))
    case D.Trap{}: Unit{}
    case D.Other{_}: fine

def left_both(f: D.Flow, +g: Frame, +e: Frame, +rest: Exits, fine: Within(f,Some{At{g,NoSorts{}}},Way{Some{e},rest})) ->
  Within(D.leave(f),Some{At{join(g,e),NoSorts{}}},rest):
  match f:
    case D.Run{+env,_}:
      (framed,fit) = fine
      (join_left(g,e,env,framed),fit)
    case D.Jump{0n,+env}: (join_right(g,e,env,fine),Unit{})
    case D.Jump{1n+_,_}: fine
    case D.Fork{_,+l,+r}:
      (one,two) = fine
      (left_both(l,g,e,rest,one),left_both(r,g,e,rest,two))
    case D.Trap{}: Unit{}
    case D.Other{_}: fine

def left_closed(f: D.Flow, +state: Maybe<&2,State>, fine: Within(f,state,NoExit{})) -> Within(D.leave(f),state,NoExit{}):
  match f:
    case D.Run{_,_}: fine
    case D.Jump{0n,+env}: Empty.absurd(Within(D.Run{env,D.Empty{}},state,NoExit{}),fine)
    case D.Jump{1n+_,_}: fine
    case D.Fork{_,+l,+r}:
      (one,two) = fine
      (left_closed(l,state,one),left_closed(r,state,two))
    case D.Trap{}: Unit{}
    case D.Other{_}: fine

def left_fine(+f: D.Flow, o: Maybe<&2,Ends>, fine: Fine(f,o)) -> Fine(D.leave(f),left(o)):
  match o:
    case None{}: Unit{}
    case Some{Ends{+state,NoExit{}}}: left_closed(f,state,fine)
    case Some{Ends{+state,Way{None{},+rest}}}: left_none(f,state,rest,fine)
    case Some{Ends{None{},Way{Some{+e},+rest}}}: left_jump(f,e,rest,fine)
    case Some{Ends{Some{At{+g,NoSorts{}}},Way{Some{+e},+rest}}}: left_both(f,g,e,rest,fine)
    case Some{Ends{Some{At{_,AndSort{_,_}}},Way{Some{_},_}}}: Unit{}

def append_fits(s: D.Stack, ks: Sorts, +t: D.Stack, +js: Sorts, top: FitsAll(s,ks), rest: FitsAll(t,js)) -> FitsAll(D.append(s,t),append(ks,js)):
  match s ks:
    case D.Empty{} NoSorts{}: rest
    case D.Empty{} AndSort{+k,+ks}: Empty.absurd(FitsAll(t,append(AndSort{k,ks},js)),top)
    case D.Push{+v,+s} NoSorts{}: Empty.absurd(FitsAll(D.append(D.Push{v,s},t),js),top)
    case D.Push{_,+s} AndSort{_,+ks}:
      (here,more) = top
      (here,append_fits(s,ks,t,js,more,rest))

def below_falls(state: Maybe<&2,State>, +env: D.Env, +s: D.Stack, +t: D.Stack, +js: Sorts, fine: Falls(state,env,s), rest: FitsAll(t,js)) ->
  Falls(below(state,js),env,D.append(s,t)):
  match state:
    case None{}: Empty.absurd(Falls(None{},env,D.append(s,t)),fine)
    case Some{At{_,+ks}}:
      (framed,fit) = fine
      (framed,append_fits(s,ks,t,js,fit,rest))

def within_restored(f: D.Flow, +state: Maybe<&2,State>, +ex: Exits, +t: D.Stack, +js: Sorts, fine: Within(f,state,ex), +rest: FitsAll(t,js)) ->
  Within(D.restore(f,t),below(state,js),ex):
  match f:
    case D.Run{+env,+s}: below_falls(state,env,s,t,js,fine,rest)
    case D.Jump{_,_}: fine
    case D.Fork{_,+l,+r}:
      (one,two) = fine
      (within_restored(l,state,ex,t,js,one,rest),within_restored(r,state,ex,t,js,two,rest))
    case D.Trap{}: Unit{}
    case D.Other{_}: fine

def restored_fine(+f: D.Flow, o: Maybe<&2,Ends>, +t: D.Stack, +js: Sorts, fine: Fine(f,o), rest: FitsAll(t,js)) ->
  Fine(D.restore(f,t),restored(o,js)):
  match o:
    case None{}: Unit{}
    case Some{Ends{+state,+ex}}: within_restored(f,state,ex,t,js,fine,rest)

# An arm on top of other operands.
def joined_empty(f: D.Flow) -> {D.joined(f,D.Empty{}) == D.leave(f) : D.Flow}:
  match f:
    case D.Run{_,_}: {==}
    case D.Jump{0n,_}: {==}
    case D.Jump{1n+_,_}: {==}
    case D.Trap{}: {==}
    case D.Other{_}: {==}
    case D.Fork{+b,+l,+r}:
      %joined_empty(l) : {D.Fork{b,D.joined(l,D.Empty{}),D.joined(r,D.Empty{})} == D.Fork{b,_,D.leave(r)} : D.Flow}
      %joined_empty(r) : {D.Fork{b,D.joined(l,D.Empty{}),D.joined(r,D.Empty{})} == D.Fork{b,D.joined(l,D.Empty{}),_} : D.Flow}
      {==}

def joined_closed(f: D.Flow, +t: D.Stack, +state: Maybe<&2,State>, fine: Within(f,state,NoExit{})) -> Within(D.joined(f,t),state,NoExit{}):
  match f t:
    case D.Run{_,_} _: fine
    case D.Jump{0n,+env} +t: Empty.absurd(Within(D.joined(D.Jump{0n,env},t),state,NoExit{}),fine)
    case D.Jump{1n+_,_} _: fine
    case D.Fork{_,+l,+r} +t:
      (one,two) = fine
      (joined_closed(l,t,state,one),joined_closed(r,t,state,two))
    case D.Trap{} _: Unit{}
    case D.Other{_} _: fine

def joined_none(f: D.Flow, +t: D.Stack, +state: Maybe<&2,State>, +rest: Exits, fine: Within(f,state,Way{None{},rest})) -> Within(D.joined(f,t),state,rest):
  match f t:
    case D.Run{_,_} _: fine
    case D.Jump{0n,+env} +t: Empty.absurd(Within(D.joined(D.Jump{0n,env},t),state,rest),fine)
    case D.Jump{1n+_,_} _: fine
    case D.Fork{_,+l,+r} +t:
      (one,two) = fine
      (joined_none(l,t,state,rest,one),joined_none(r,t,state,rest,two))
    case D.Trap{} _: Unit{}
    case D.Other{_} _: fine

def rejoined_fine(+f: D.Flow, js: Sorts, t: D.Stack, o: Maybe<&2,Ends>, fine: Fine(f,o), rest: FitsAll(t,js)) ->
  Fine(D.joined(f,t),rejoined(js,o)):
  match js t o:
    case NoSorts{} D.Empty{} +o:
      %Equal.sym(D.Flow,D.joined(f,D.Empty{}),D.leave(f),joined_empty(f)) : Fine(_,left(o))
      left_fine(f,o,fine)
    case NoSorts{} D.Push{+v,+t} +o: Empty.absurd(Fine(D.joined(f,D.Push{v,t}),left(o)),rest)
    case AndSort{_,_} _ None{}: Unit{}
    case AndSort{_,_} +t Some{Ends{+state,NoExit{}}}: joined_closed(f,t,state,fine)
    case AndSort{_,_} +t Some{Ends{+state,Way{None{},+more}}}: joined_none(f,t,state,more,fine)
    case AndSort{_,_} _ Some{Ends{_,Way{Some{_},_}}}: Unit{}

# Two arms.
def one_sort_left(b: Bool, c: Bool, +k: Sort, +v: D.V, fit: Fits(v,k)) -> Known_of(Some{v},one_sort(b,c,k)):
  match b c:
    case True{} _: fit
    case False{} True{}: wide_fits(k,v,fit)
    case False{} False{}: Unit{}

def one_sort_right(b: Bool, c: Bool, +k: Sort, +j: Sort, +v: D.V, known_as: {b == covers(k,j) : Bool}, wider: {c == covers(wide(k),j) : Bool}, fit: Fits(v,j)) ->
  Known_of(Some{v},one_sort(b,c,k)):
  match b c:
    case True{} _: covers_fits(k,j,v,Equal.sym(Bool,True{},covers(k,j),known_as),fit)
    case False{} True{}: covers_fits(wide(k),j,v,Equal.sym(Bool,True{},covers(wide(k),j),wider),fit)
    case False{} False{}: Unit{}

def All_of(+s: D.Stack, ks: Maybe<&2,Sorts>) -> Data:
  match ks:
    case None{}: Unit
    case Some{ks}: FitsAll(s,ks)

def put_fits(j: Maybe<&2,Sort>, ks: Maybe<&2,Sorts>, +v: D.V, +s: D.Stack, here: Known_of(Some{v},j), rest: All_of(s,ks)) -> All_of(D.Push{v,s},put(j,ks)):
  match j ks:
    case None{} None{}: Unit{}
    case None{} Some{_}: Unit{}
    case Some{_} None{}: Unit{}
    case Some{_} Some{_}: (here,rest)

def join_sorts_left(ks: Sorts, js: Sorts, s: D.Stack, fit: FitsAll(s,ks)) -> All_of(s,join_sorts(ks,js)):
  match ks js s:
    case NoSorts{} NoSorts{} _: fit
    case NoSorts{} AndSort{_,_} _: Unit{}
    case AndSort{_,_} NoSorts{} _: Unit{}
    case AndSort{+k,+ks} AndSort{+j,+js} D.Empty{}: Empty.absurd(All_of(D.Empty{},join_sorts(AndSort{k,ks},AndSort{j,js})),fit)
    case AndSort{+k,+ks} AndSort{+j,+js} D.Push{+v,+s}:
      (here,rest) = fit
      put_fits(one_sort(covers(k,j),covers(wide(k),j),k),join_sorts(ks,js),v,s,one_sort_left(covers(k,j),covers(wide(k),j),k,v,here),join_sorts_left(ks,js,s,rest))

def join_sorts_right(ks: Sorts, js: Sorts, s: D.Stack, fit: FitsAll(s,js)) -> All_of(s,join_sorts(ks,js)):
  match ks js s:
    case NoSorts{} NoSorts{} _: fit
    case NoSorts{} AndSort{_,_} _: Unit{}
    case AndSort{_,_} NoSorts{} _: Unit{}
    case AndSort{+k,+ks} AndSort{+j,+js} D.Empty{}: Empty.absurd(All_of(D.Empty{},join_sorts(AndSort{k,ks},AndSort{j,js})),fit)
    case AndSort{+k,+ks} AndSort{+j,+js} D.Push{+v,+s}:
      (here,rest) = fit
      put_fits(one_sort(covers(k,j),covers(wide(k),j),k),join_sorts(ks,js),v,s,one_sort_right(covers(k,j),covers(wide(k),j),k,j,v,{==},{==},here),join_sorts_right(ks,js,s,rest))

def within_exits(f: D.Flow, +e: Maybe<&2,State>, +ex: Exits, +fx: Exits, fine: Within(f,e,fx)) -> Within(f,e,join_exits(ex,fx)):
  match f:
    case D.Run{_,_}: fine
    case D.Jump{+d,+env}: exits_right(ex,fx,d,env,fine)
    case D.Fork{_,+l,+r}:
      (one,two) = fine
      (within_exits(l,e,ex,fx,one),within_exits(r,e,ex,fx,two))
    case D.Trap{}: Unit{}
    case D.Other{_}: fine

def without_state(f: D.Flow, +state: Maybe<&2,State>, +ex: Exits, fine: Within(f,None{},ex)) -> Within(f,state,ex):
  match f:
    case D.Run{+env,+s}: Empty.absurd(Falls(state,env,s),fine)
    case D.Jump{_,_}: fine
    case D.Fork{_,+l,+r}:
      (one,two) = fine
      (without_state(l,state,ex,one),without_state(r,state,ex,two))
    case D.Trap{}: Unit{}
    case D.Other{_}: fine

def known_sorts(m: Maybe<&2,Sorts>, +us: Sorts, +s: D.Stack, same: {m == Some{us} : Maybe<&2,Sorts>}, all: All_of(s,m)) -> FitsAll(s,us):
  %same : All_of(s,_)
  all

def meet_left(f: D.Flow, +e: Frame, +g: Frame, +ks: Sorts, +js: Sorts, +ex: Exits, +fx: Exits, +us: Sorts, +known_as: {join_sorts(ks,js) == Some{us} : Maybe<&2,Sorts>},
              fine: Within(f,Some{At{e,ks}},ex)) -> Within(f,Some{At{join(e,g),us}},join_exits(ex,fx)):
  match f:
    case D.Run{+env,+s}:
      (framed,fit) = fine
      (join_left(e,g,env,framed),known_sorts(join_sorts(ks,js),us,s,known_as,join_sorts_left(ks,js,s,fit)))
    case D.Jump{+d,+env}: exits_left(ex,fx,d,env,fine)
    case D.Fork{_,+l,+r}:
      (one,two) = fine
      (meet_left(l,e,g,ks,js,ex,fx,us,known_as,one),meet_left(r,e,g,ks,js,ex,fx,us,known_as,two))
    case D.Trap{}: Unit{}
    case D.Other{_}: fine

def meet_right(f: D.Flow, +e: Frame, +g: Frame, +ks: Sorts, +js: Sorts, +ex: Exits, +fx: Exits, +us: Sorts, +known_as: {join_sorts(ks,js) == Some{us} : Maybe<&2,Sorts>},
               fine: Within(f,Some{At{g,js}},fx)) -> Within(f,Some{At{join(e,g),us}},join_exits(ex,fx)):
  match f:
    case D.Run{+env,+s}:
      (framed,fit) = fine
      (join_right(e,g,env,framed),known_sorts(join_sorts(ks,js),us,s,known_as,join_sorts_right(ks,js,s,fit)))
    case D.Jump{+d,+env}: exits_right(ex,fx,d,env,fine)
    case D.Fork{_,+l,+r}:
      (one,two) = fine
      (meet_right(l,e,g,ks,js,ex,fx,us,known_as,one),meet_right(r,e,g,ks,js,ex,fx,us,known_as,two))
    case D.Trap{}: Unit{}
    case D.Other{_}: fine

def at_left(us: Maybe<&2,Sorts>, +f: D.Flow, +e: Frame, +g: Frame, +ks: Sorts, +js: Sorts, +ex: Exits, +fx: Exits,
            known_as: {join_sorts(ks,js) == us : Maybe<&2,Sorts>}, fine: Within(f,Some{At{e,ks}},ex)) -> Fine(f,at_state(join(e,g),us,join_exits(ex,fx))):
  match us:
    case None{}: Unit{}
    case Some{+us}: meet_left(f,e,g,ks,js,ex,fx,us,known_as,fine)

def at_right(us: Maybe<&2,Sorts>, +f: D.Flow, +e: Frame, +g: Frame, +ks: Sorts, +js: Sorts, +ex: Exits, +fx: Exits,
             known_as: {join_sorts(ks,js) == us : Maybe<&2,Sorts>}, fine: Within(f,Some{At{g,js}},fx)) -> Fine(f,at_state(join(e,g),us,join_exits(ex,fx))):
  match us:
    case None{}: Unit{}
    case Some{+us}: meet_right(f,e,g,ks,js,ex,fx,us,known_as,fine)

def either_left(+f: D.Flow, o: Maybe<&2,Ends>, q: Maybe<&2,Ends>, fine: Fine(f,o)) -> Fine(f,either(o,q)):
  match o q:
    case None{} _: Unit{}
    case Some{Ends{None{},_}} None{}: Unit{}
    case Some{Ends{Some{At{_,_}},_}} None{}: Unit{}
    case Some{Ends{None{},+ex}} Some{Ends{+state,+fx}}: without_state(f,state,join_exits(ex,fx),within_beside(f,None{},ex,fx,fine))
    case Some{Ends{Some{At{+e,+ks}},+ex}} Some{Ends{None{},+fx}}: within_beside(f,Some{At{e,ks}},ex,fx,fine)
    case Some{Ends{Some{At{+e,+ks}},+ex}} Some{Ends{Some{At{+g,+js}},+fx}}: at_left(join_sorts(ks,js),f,e,g,ks,js,ex,fx,{==},fine)

def either_right(+f: D.Flow, o: Maybe<&2,Ends>, q: Maybe<&2,Ends>, fine: Fine(f,q)) -> Fine(f,either(o,q)):
  match o q:
    case None{} _: Unit{}
    case Some{Ends{None{},_}} None{}: Unit{}
    case Some{Ends{Some{At{_,_}},_}} None{}: Unit{}
    case Some{Ends{None{},+ex}} Some{Ends{+state,+fx}}: within_exits(f,state,ex,fx,fine)
    case Some{Ends{Some{At{+e,+ks}},+ex}} Some{Ends{None{},+fx}}: without_state(f,Some{At{e,ks}},join_exits(ex,fx),within_exits(f,None{},ex,fx,fine))
    case Some{Ends{Some{At{+e,+ks}},+ex}} Some{Ends{Some{At{+g,+js}},+fx}}: at_right(join_sorts(ks,js),f,e,g,ks,js,ex,fx,{==},fine)

# Calls.
def within_resumed(f: D.Flow, +inner: Frame, +ks: Sorts, +ex: Exits, +e: Frame, +env: D.Env, fine: Within(f,Some{At{inner,ks}},ex), +framed: Framed(env,e)) ->
  Within(D.resume(f,env),Some{At{e,ks}},NoExit{}):
  match f:
    case D.Run{_,_}:
      (_,fit) = fine
      (framed,fit)
    case D.Jump{_,_}: Unit{}
    case D.Fork{_,+l,+r}:
      (one,two) = fine
      (within_resumed(l,inner,ks,ex,e,env,one,framed),within_resumed(r,inner,ks,ex,e,env,two,framed))
    case D.Trap{}: Unit{}
    case D.Other{_}: fine

def never_returns(f: D.Flow, +ex: Exits, +env: D.Env, fine: Within(f,None{},ex)) -> Within(D.resume(f,env),None{},NoExit{}):
  match f:
    case D.Run{_,_}: fine
    case D.Jump{_,_}: Unit{}
    case D.Fork{_,+l,+r}:
      (one,two) = fine
      (never_returns(l,ex,env,one),never_returns(r,ex,env,two))
    case D.Trap{}: Unit{}
    case D.Other{_}: fine

def resumed_fine(+f: D.Flow, o: Maybe<&2,Ends>, +e: Frame, +env: D.Env, fine: Fine(f,o), framed: Framed(env,e)) -> Fine(D.resume(f,env),resumed(o,e)):
  match o:
    case None{}: Unit{}
    case Some{Ends{None{},+ex}}: never_returns(f,ex,env,fine)
    case Some{Ends{Some{At{+inner,+ks}},+ex}}: within_resumed(f,inner,ks,ex,e,env,fine,framed)

def entered_fine(n: Nat, ks: Sorts, s: D.Stack, +e: Frame, +env: D.Env, +framed: Framed(env,e), fit: FitsAll(s,ks)) ->
  Fine(D.enter(n,s,env),entered(n,ks,e)):
  match n ks s:
    case 0n _ _: (framed,Unit{})
    case 1n+_ NoSorts{} _: Unit{}
    case 1n+ +n AndSort{+j,+ks} D.Empty{}: Empty.absurd(Fine(D.enter(1n+n,D.Empty{},env),entered(1n+n,AndSort{j,ks},e)),fit)
    case 1n+ +n AndSort{+j,+ks} D.Push{+v,+s}:
      (here,rest) = fit
      entered_fine(n,ks,s,bind(n,j,e),D.Bind{n,v,env},bind_fits(n,j,e,v,env,framed,here),rest)

def pending_fits(n: Nat, ks: Sorts, s: D.Stack, fit: FitsAll(s,ks)) -> FitsAll(D.pending(n,s),pending(n,ks)):
  match n ks s:
    case 0n _ _: fit
    case 1n+_ NoSorts{} D.Empty{}: Unit{}
    case 1n+ +n NoSorts{} D.Push{+v,+s}: Empty.absurd(FitsAll(D.pending(n,s),NoSorts{}),fit)
    case 1n+ +n AndSort{+j,+ks} D.Empty{}: Empty.absurd(FitsAll(D.Empty{},pending(n,ks)),fit)
    case 1n+ +n AndSort{_,+ks} D.Push{_,+s}:
      (_,rest) = fit
      pending_fits(n,ks,s,rest)

# A branch goes past the rest of the program.
def pass_on(~loop: @+bound:Maybe<&2,Nat> -> @+b:D.Code -> @+e:Frame -> Maybe<&2,Ends>, p: D.Code, o: Maybe<&2,Ends>, +d: Nat, +env: D.Env, fine: Fine(D.Jump{d,env},o)) ->
  Fine(D.Jump{d,env},check_by(~loop,p,o)):
  match p o:
    case D.End{} None{}: fine
    case D.End{} Some{Ends{None{},_}}: fine
    case D.End{} Some{Ends{Some{At{_,_}},_}}: fine
    case D.Do{+op,+p} None{}: Unit{}
    case D.Do{+op,+p} Some{Ends{None{},_}}: fine
    case D.Do{+op,+p} Some{Ends{Some{At{+e,+ks}},+ex}}: pass_on(~loop,p,after(instruction(op,ks,e),ex),d,env,leaves_after(instruction(op,ks,e),ex,d,env,fine))
    case D.Block{+b,+p} None{}: Unit{}
    case D.Block{+b,+p} Some{Ends{None{},_}}: fine
    case D.Block{+b,+p} Some{Ends{Some{At{+e,+ks}},+ex}}: pass_on(~loop,p,after(restored(left(check_by(~loop,b,leaves(e,NoSorts{}))),ks),ex),d,env,leaves_after(restored(left(check_by(~loop,b,leaves(e,NoSorts{}))),ks),ex,d,env,fine))
    case D.Loop{+n,+bound,+b,+p} None{}: Unit{}
    case D.Loop{+n,+bound,+b,+p} Some{Ends{None{},_}}: fine
    case D.Loop{+n,+bound,+b,+p} Some{Ends{Some{At{+e,NoSorts{}}},+ex}}: pass_on(~loop,p,after(loop(bound,b,e),ex),d,env,leaves_after(loop(bound,b,e),ex,d,env,fine))
    case D.Loop{+n,+bound,+b,+p} Some{Ends{Some{At{_,AndSort{_,_}}},_}}: Unit{}
    case D.If32{+y,+n,+p} None{}: Unit{}
    case D.If32{+y,+n,+p} Some{Ends{None{},_}}: fine
    case D.If32{+y,+n,+p} Some{Ends{Some{At{_,NoSorts{}}},_}}: Unit{}
    case D.If32{+y,+n,+p} Some{Ends{Some{At{+e,AndSort{+j,+ks}}},+ex}}:
      guard_fine(is_bit(j),D.Jump{d,env},check_by(~loop,p,after(rejoined(ks,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)))),ex)),_ => pass_on(~loop,p,after(rejoined(ks,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)))),ex),d,env,leaves_after(rejoined(ks,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)))),ex,d,env,fine)))
    case D.If64{+y,+n,+p} None{}: Unit{}
    case D.If64{+y,+n,+p} Some{Ends{None{},_}}: fine
    case D.If64{+y,+n,+p} Some{Ends{Some{At{_,NoSorts{}}},_}}: Unit{}
    case D.If64{+y,+n,+p} Some{Ends{Some{At{+e,AndSort{+j,+ks}}},+ex}}:
      guard_fine(is_bit(j),D.Jump{d,env},check_by(~loop,p,after(rejoined(ks,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)))),ex)),_ => pass_on(~loop,p,after(rejoined(ks,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)))),ex),d,env,leaves_after(rejoined(ks,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)))),ex,d,env,fine)))
    case D.IfElse{+y,+n,+p} None{}: Unit{}
    case D.IfElse{+y,+n,+p} Some{Ends{None{},_}}: fine
    case D.IfElse{+y,+n,+p} Some{Ends{Some{At{_,NoSorts{}}},_}}: Unit{}
    case D.IfElse{+y,+n,+p} Some{Ends{Some{At{+e,AndSort{+j,+ks}}},+ex}}:
      guard_fine(is_bit(j),D.Jump{d,env},check_by(~loop,p,after(restored(left(either(check_by(~loop,y,leaves(e,NoSorts{})),check_by(~loop,n,leaves(e,NoSorts{})))),ks),ex)),_ => pass_on(~loop,p,after(restored(left(either(check_by(~loop,y,leaves(e,NoSorts{})),check_by(~loop,n,leaves(e,NoSorts{})))),ks),ex),d,env,leaves_after(restored(left(either(check_by(~loop,y,leaves(e,NoSorts{})),check_by(~loop,n,leaves(e,NoSorts{})))),ks),ex,d,env,fine)))
    case D.IfVoid{+y,+p} None{}: Unit{}
    case D.IfVoid{+y,+p} Some{Ends{None{},_}}: fine
    case D.IfVoid{+y,+p} Some{Ends{Some{At{_,NoSorts{}}},_}}: Unit{}
    case D.IfVoid{+y,+p} Some{Ends{Some{At{+e,AndSort{+j,+ks}}},+ex}}:
      guard_fine(is_bit(j),D.Jump{d,env},check_by(~loop,p,after(restored(left(either(check_by(~loop,y,leaves(e,NoSorts{})),leaves(e,NoSorts{}))),ks),ex)),_ => pass_on(~loop,p,after(restored(left(either(check_by(~loop,y,leaves(e,NoSorts{})),leaves(e,NoSorts{}))),ks),ex),d,env,leaves_after(restored(left(either(check_by(~loop,y,leaves(e,NoSorts{})),leaves(e,NoSorts{}))),ks),ex,d,env,fine)))
    case D.Call{+i,+n,+b,+p} None{}: Unit{}
    case D.Call{+i,+n,+b,+p} Some{Ends{None{},_}}: fine
    case D.Call{+i,+n,+b,+p} Some{Ends{Some{At{+e,+ks}},+ex}}: pass_on(~loop,p,after(restored(resumed(check_by(~loop,b,entered(n,ks,NoLocals{})),e),pending(n,ks)),ex),d,env,leaves_after(restored(resumed(check_by(~loop,b,entered(n,ks,NoLocals{})),e),pending(n,ks)),ex,d,env,fine))
    case D.Resolve{+i,+p} None{}: Unit{}
    case D.Resolve{+i,+p} Some{Ends{None{},_}}: fine
    case D.Resolve{+i,+p} Some{Ends{Some{At{_,NoSorts{}}},_}}: Unit{}
    case D.Resolve{+i,+p} Some{Ends{Some{At{_,AndSort{_,NoSorts{}}}},_}}: Unit{}
    case D.Resolve{+i,+p} Some{Ends{Some{At{+e,AndSort{+j,AndSort{+l,+ks}}}},+ex}}:
      guard_fine(is_size(wide(j)),D.Jump{d,env},guarded(is_pointer(l),check_by(~loop,p,after(leaves(e,AndSort{l,ks}),ex))),_ =>
        guard_fine(is_pointer(l),D.Jump{d,env},check_by(~loop,p,after(leaves(e,AndSort{l,ks}),ex)),_ => pass_on(~loop,p,after(leaves(e,AndSort{l,ks}),ex),d,env,leaves_after(leaves(e,AndSort{l,ks}),ex,d,env,fine))))

def mode(k: D.Knobs) -> Bool:
  match k:
    case D.Knobs{_,_,_,_,deep}: deep

def bit_top(~turn: @+n:Nat -> @+bound:Maybe<&2,Nat> -> @+b:D.Code -> @+env:D.Env -> @+k:D.Knobs -> D.Flow, +v: D.V, some: +Sigma<Bool, b => {v == D.Bit{b} : D.V}>, +s: D.Stack, +env: D.Env, +c: D.Code, +k: D.Knobs, +o: Maybe<&2,Ends>,
            fine: @+q:Bool -> Fine(D.run_by(~turn,c,D.Run{env,D.Push{D.Bit{q},s}},k),o)) -> Fine(D.run_by(~turn,c,D.Run{env,D.Push{v,s}},k),o):
  (+q,known_as) = some
  %Equal.sym(D.V,v,D.Bit{q},known_as) : Fine(D.run_by(~turn,c,D.Run{env,D.Push{_,s}},k),o)
  fine(q)

def resolve_flow(~turn: @+n:Nat -> @+bound:Maybe<&2,Nat> -> @+b:D.Code -> @+env:D.Env -> @+k:D.Knobs -> D.Flow, j: Sort, l: Sort, +v: D.V, +u: D.V, +s: D.Stack, +env: D.Env, +k: D.Knobs, +p: D.Code, +i: W.Immediate,
                 big: {is_size(j) == True{} : Bool}, held: {is_pointer(l) == True{} : Bool}, one: Fits(v,j), two: Fits(u,l)) ->
  {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow}:
  match j l:
    case No{} _: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(big))
    case Yes{} _: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(big))
    case AnyBit{} No{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyBit{} Yes{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyBit{} AnyBit{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyBit{} Known{+n}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyBit{} AnyByte{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyBit{} AnyWord{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyBit{} IsBig{+n}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyBit{} AnyLong{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyBit{} InRecord{+o2,+fs2}:
      (+b1,one0) = one
      (+a2,two0) = two
      (+r2,two1) = two0
      (+is2,two2) = two1
      %Equal.sym(D.V,v,D.Bit{b1},one0) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{_,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow}
      %Equal.sym(D.V,u,D.Place{a2,o2,r2},two2) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{D.Bit{b1},D.Push{_,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{_,s}},D.Trap{}},k) : D.Flow}
      {==}
    case AnyBit{} IsPointer{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyBit{} IsUpper{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyBit{} IsHead{+cs2}:
      (+b1,one0) = one
      (+h2,two0) = two
      (+p2,two1) = two0
      (+st2,two2) = two1
      (+xs2,two3) = two2
      %Equal.sym(D.V,v,D.Bit{b1},one0) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{_,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow}
      %Equal.sym(D.V,u,D.Head{h2,p2,st2,cs2,xs2},two3) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{D.Bit{b1},D.Push{_,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{_,s}},D.Trap{}},k) : D.Flow}
      {==}
    case AnyBit{} IsTable{+cs}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyBit{} IsFloor{+cs}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyBit{} IsLow{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyBit{} IsScale{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyBit{} InRow{+o2,+cs2}:
      (+b1,one0) = one
      (+a2,two0) = two
      (+st2,two1) = two0
      (+ys2,two2) = two1
      %Equal.sym(D.V,v,D.Bit{b1},one0) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{_,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow}
      %Equal.sym(D.V,u,D.Cell{a2,o2,st2,cs2,ys2},two2) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{D.Bit{b1},D.Push{_,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{_,s}},D.Trap{}},k) : D.Flow}
      {==}
    case Known{+n} _: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(big))
    case AnyByte{} No{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyByte{} Yes{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyByte{} AnyBit{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyByte{} Known{+n}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyByte{} AnyByte{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyByte{} AnyWord{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyByte{} IsBig{+n}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyByte{} AnyLong{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyByte{} InRecord{+o2,+fs2}:
      (+x1,one0) = one
      (+a2,two0) = two
      (+r2,two1) = two0
      (+is2,two2) = two1
      %Equal.sym(D.V,v,D.Byte{x1},one0) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{_,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow}
      %Equal.sym(D.V,u,D.Place{a2,o2,r2},two2) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{D.Byte{x1},D.Push{_,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{_,s}},D.Trap{}},k) : D.Flow}
      {==}
    case AnyByte{} IsPointer{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyByte{} IsUpper{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyByte{} IsHead{+cs2}:
      (+x1,one0) = one
      (+h2,two0) = two
      (+p2,two1) = two0
      (+st2,two2) = two1
      (+xs2,two3) = two2
      %Equal.sym(D.V,v,D.Byte{x1},one0) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{_,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow}
      %Equal.sym(D.V,u,D.Head{h2,p2,st2,cs2,xs2},two3) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{D.Byte{x1},D.Push{_,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{_,s}},D.Trap{}},k) : D.Flow}
      {==}
    case AnyByte{} IsTable{+cs}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyByte{} IsFloor{+cs}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyByte{} IsLow{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyByte{} IsScale{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case AnyByte{} InRow{+o2,+cs2}:
      (+x1,one0) = one
      (+a2,two0) = two
      (+st2,two1) = two0
      (+ys2,two2) = two1
      %Equal.sym(D.V,v,D.Byte{x1},one0) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{_,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow}
      %Equal.sym(D.V,u,D.Cell{a2,o2,st2,cs2,ys2},two2) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{D.Byte{x1},D.Push{_,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{_,s}},D.Trap{}},k) : D.Flow}
      {==}
    case AnyWord{} _: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(big))
    case IsBig{+n} No{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case IsBig{+n} Yes{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case IsBig{+n} AnyBit{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case IsBig{+n} Known{+n}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case IsBig{+n} AnyByte{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case IsBig{+n} AnyWord{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case IsBig{+n} IsBig{+n}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case IsBig{+n} AnyLong{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case IsBig{+n1} InRecord{+o2,+fs2}:
      (+a2,two0) = two
      (+r2,two1) = two0
      (+is2,two2) = two1
      %Equal.sym(D.V,v,D.Big{n1},one) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{_,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow}
      %Equal.sym(D.V,u,D.Place{a2,o2,r2},two2) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{D.Big{n1},D.Push{_,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{_,s}},D.Trap{}},k) : D.Flow}
      {==}
    case IsBig{+n} IsPointer{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case IsBig{+n} IsUpper{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case IsBig{+n1} IsHead{+cs2}:
      (+h2,two0) = two
      (+p2,two1) = two0
      (+st2,two2) = two1
      (+xs2,two3) = two2
      %Equal.sym(D.V,v,D.Big{n1},one) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{_,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow}
      %Equal.sym(D.V,u,D.Head{h2,p2,st2,cs2,xs2},two3) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{D.Big{n1},D.Push{_,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{_,s}},D.Trap{}},k) : D.Flow}
      {==}
    case IsBig{+n} IsTable{+cs}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case IsBig{+n} IsFloor{+cs}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case IsBig{+n} IsLow{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case IsBig{+n} IsScale{}: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(held))
    case IsBig{+n1} InRow{+o2,+cs2}:
      (+a2,two0) = two
      (+st2,two1) = two0
      (+ys2,two2) = two1
      %Equal.sym(D.V,v,D.Big{n1},one) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{_,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow}
      %Equal.sym(D.V,u,D.Cell{a2,o2,st2,cs2,ys2},two2) : {D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{D.Big{n1},D.Push{_,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{_,s}},D.Trap{}},k) : D.Flow}
      {==}
    case AnyLong{} _: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(big))
    case InRecord{+o,+fs} _: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(big))
    case IsPointer{} _: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(big))
    case IsUpper{} _: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(big))
    case IsHead{+cs} _: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(big))
    case IsTable{+cs} _: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(big))
    case IsFloor{+cs} _: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(big))
    case IsLow{} _: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(big))
    case IsScale{} _: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(big))
    case InRow{+o,+cs} _: Empty.absurd({D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k) == D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k) : D.Flow},F.no(big))

def resolves(~turn: @+n:Nat -> @+bound:Maybe<&2,Nat> -> @+b:D.Code -> @+env:D.Env -> @+k:D.Knobs -> D.Flow, +j: Sort, +l: Sort, +v: D.V, +u: D.V, +s: D.Stack, +env: D.Env, +k: D.Knobs, +p: D.Code, +i: W.Immediate, +o: Maybe<&2,Ends>,
             big: {is_size(j) == True{} : Bool}, held: {is_pointer(l) == True{} : Bool}, one: Fits(v,j), two: Fits(u,l),
             fine: Fine(D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k),o)) ->
  Fine(D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k),o):
  %Equal.sym(D.Flow,D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k),D.run_by(~turn,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k),
      resolve_flow(~turn,j,l,v,u,s,env,k,p,i,big,held,one,two)) : Fine(_,o)
  fine

# A run ends only in the ways that the checker found.
def fine_run(~turn: @+n:Nat -> @+bound:Maybe<&2,Nat> -> @+b:D.Code -> @+env:D.Env -> @+k:D.Knobs -> D.Flow,
    ~loop: @+bound:Maybe<&2,Nat> -> @+b:D.Code -> @+e:Frame -> Maybe<&2,Ends>, ~w: Bool,
    ~ok: @+n:Nat -> @+bound:Maybe<&2,Nat> -> @+b:D.Code -> @+e:Frame -> @+env:D.Env -> @+k:D.Knobs -> @+flat:{mode(k) == w : Bool} -> @+framed:Framed(env,e) ->
        Fine(turn(n,bound,b,env,k),loop(bound,b,e)),
    p: D.Code, f: D.Flow, +k: D.Knobs, +flat: {mode(k) == w : Bool}, o: Maybe<&2,Ends>, +fine: Fine(f,o)) ->
  Fine(D.run_by(~turn,p,f,k),check_by(~loop,p,o)):
  match p f o:
    case D.End{} D.Run{_,_} None{}: fine
    case D.End{} D.Run{_,_} Some{Ends{None{},_}}: fine
    case D.End{} D.Run{_,_} Some{Ends{Some{At{_,_}},_}}: fine
    case D.End{} D.Jump{_,_} None{}: fine
    case D.End{} D.Jump{_,_} Some{Ends{None{},_}}: fine
    case D.End{} D.Jump{_,_} Some{Ends{Some{At{_,_}},_}}: fine
    case D.End{} D.Fork{_,_,_} None{}: fine
    case D.End{} D.Fork{_,_,_} Some{Ends{None{},_}}: fine
    case D.End{} D.Fork{_,_,_} Some{Ends{Some{At{_,_}},_}}: fine
    case D.End{} D.Trap{} None{}: fine
    case D.End{} D.Trap{} Some{Ends{None{},_}}: fine
    case D.End{} D.Trap{} Some{Ends{Some{At{_,_}},_}}: fine
    case D.End{} D.Other{_} None{}: fine
    case D.End{} D.Other{_} Some{Ends{None{},_}}: fine
    case D.End{} D.Other{_} Some{Ends{Some{At{_,_}},_}}: fine
    case D.Do{+op,+p} D.Fork{+q,+l,+r} +o:
      +one = left_arm(q,l,r,o,fine)
      +two = right_arm(q,l,r,o,fine)
      fork(q,D.run_by(~turn,D.Do{op,p},l,k),D.run_by(~turn,D.Do{op,p},r,k),check_by(~loop,D.Do{op,p},o),fine_run(~turn,~loop,~w,~ok,D.Do{op,p},l,k,flat,o,one),fine_run(~turn,~loop,~w,~ok,D.Do{op,p},r,k,flat,o,two))
    case D.Do{+op,+p} D.Jump{+d,+env} +o: pass_on(~loop,D.Do{op,p},o,d,env,fine)
    case D.Do{+op,+p} D.Trap{} +o: trapped(check_by(~loop,D.Do{op,p},o))
    case D.Do{+op,+p} D.Other{_} None{}: Unit{}
    case D.Do{+op,+p} D.Other{+f} Some{Ends{+state,+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.Do{op,p},D.Other{f},k),check_by(~loop,D.Do{op,p},Some{Ends{state,ex}})),fine)
    case D.Do{+op,+p} D.Run{_,_} None{}: Unit{}
    case D.Do{+op,+p} D.Run{+env,+s} Some{Ends{None{},+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.Do{op,p},D.Run{env,s},k),check_by(~loop,D.Do{op,p},Some{Ends{None{},ex}})),fine)
    case D.Do{+op,+p} D.Run{+env,+s} Some{Ends{Some{At{+e,+ks}},+ex}}:
      (+framed,+fit) = fine
      fine_run(~turn,~loop,~w,~ok,p,D.step(op,s,env,k),k,flat,after(instruction(op,ks,e),ex),after_fine(D.step(op,s,env,k),instruction(op,ks,e),ex,
          step_fine(op,ks,s,e,env,k,framed,fit)))
    case D.Block{+b,+p} D.Fork{+q,+l,+r} +o:
      +one = left_arm(q,l,r,o,fine)
      +two = right_arm(q,l,r,o,fine)
      fork(q,D.run_by(~turn,D.Block{b,p},l,k),D.run_by(~turn,D.Block{b,p},r,k),check_by(~loop,D.Block{b,p},o),fine_run(~turn,~loop,~w,~ok,D.Block{b,p},l,k,flat,o,one),fine_run(~turn,~loop,~w,~ok,D.Block{b,p},r,k,flat,o,two))
    case D.Block{+b,+p} D.Jump{+d,+env} +o: pass_on(~loop,D.Block{b,p},o,d,env,fine)
    case D.Block{+b,+p} D.Trap{} +o: trapped(check_by(~loop,D.Block{b,p},o))
    case D.Block{+b,+p} D.Other{_} None{}: Unit{}
    case D.Block{+b,+p} D.Other{+f} Some{Ends{+state,+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.Block{b,p},D.Other{f},k),check_by(~loop,D.Block{b,p},Some{Ends{state,ex}})),fine)
    case D.Block{+b,+p} D.Run{_,_} None{}: Unit{}
    case D.Block{+b,+p} D.Run{+env,+s} Some{Ends{None{},+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.Block{b,p},D.Run{env,s},k),check_by(~loop,D.Block{b,p},Some{Ends{None{},ex}})),fine)
    case D.Block{+b,+p} D.Run{+env,+s} Some{Ends{Some{At{+e,+ks}},+ex}}:
      (+framed,+fit) = fine
      fine_run(~turn,~loop,~w,~ok,p,D.restore(D.leave(D.run_by(~turn,b,D.Run{env,D.Empty{}},k)),s),k,flat,after(restored(left(check_by(~loop,b,leaves(e,NoSorts{}))),ks),ex),after_fine(D.restore(D.leave(D.run_by(~turn,b,D.Run{env,D.Empty{}},k)),s),restored(left(check_by(~loop,b,leaves(e,NoSorts{}))),ks),ex,
          restored_fine(D.leave(D.run_by(~turn,b,D.Run{env,D.Empty{}},k)),left(check_by(~loop,b,leaves(e,NoSorts{}))),s,ks,left_fine(D.run_by(~turn,b,D.Run{env,D.Empty{}},k),check_by(~loop,b,leaves(e,NoSorts{})),fine_run(~turn,~loop,~w,~ok,b,D.Run{env,D.Empty{}},k,flat,leaves(e,NoSorts{}),(framed,Unit{}))),fit)))
    case D.Loop{+n,+bound,+b,+p} D.Fork{+q,+l,+r} +o:
      +one = left_arm(q,l,r,o,fine)
      +two = right_arm(q,l,r,o,fine)
      fork(q,D.run_by(~turn,D.Loop{n,bound,b,p},l,k),D.run_by(~turn,D.Loop{n,bound,b,p},r,k),check_by(~loop,D.Loop{n,bound,b,p},o),fine_run(~turn,~loop,~w,~ok,D.Loop{n,bound,b,p},l,k,flat,o,one),fine_run(~turn,~loop,~w,~ok,D.Loop{n,bound,b,p},r,k,flat,o,two))
    case D.Loop{+n,+bound,+b,+p} D.Jump{+d,+env} +o: pass_on(~loop,D.Loop{n,bound,b,p},o,d,env,fine)
    case D.Loop{+n,+bound,+b,+p} D.Trap{} +o: trapped(check_by(~loop,D.Loop{n,bound,b,p},o))
    case D.Loop{+n,+bound,+b,+p} D.Other{_} None{}: Unit{}
    case D.Loop{+n,+bound,+b,+p} D.Other{+f} Some{Ends{+state,+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.Loop{n,bound,b,p},D.Other{f},k),check_by(~loop,D.Loop{n,bound,b,p},Some{Ends{state,ex}})),fine)
    case D.Loop{+n,+bound,+b,+p} D.Run{_,_} None{}: Unit{}
    case D.Loop{+n,+bound,+b,+p} D.Run{+env,+s} Some{Ends{None{},+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.Loop{n,bound,b,p},D.Run{env,s},k),check_by(~loop,D.Loop{n,bound,b,p},Some{Ends{None{},ex}})),fine)
    case D.Loop{+n,+bound,+b,+p} D.Run{_,_} Some{Ends{Some{At{_,AndSort{_,_}}},_}}: Unit{}
    case D.Loop{+n,+bound,+b,+p} D.Run{+env,D.Push{+v,+s}} Some{Ends{Some{At{+e,NoSorts{}}},+ex}}:
      (_,none) = fine
      Empty.absurd(Fine(D.run_by(~turn,D.Loop{n,bound,b,p},D.Run{env,D.Push{v,s}},k),check_by(~loop,D.Loop{n,bound,b,p},Some{Ends{Some{At{e,NoSorts{}}},ex}})),none)
    case D.Loop{+n,+bound,+b,+p} D.Run{+env,D.Empty{}} Some{Ends{Some{At{+e,NoSorts{}}},+ex}}:
      (+framed,_) = fine
      fine_run(~turn,~loop,~w,~ok,p,turn(n,bound,b,env,k),k,flat,after(loop(bound,b,e),ex),after_fine(turn(n,bound,b,env,k),loop(bound,b,e),ex,
          ok(n,bound,b,e,env,k,flat,framed)))
    case D.If32{+y,+n,+p} D.Fork{+q,+l,+r} +o:
      +one = left_arm(q,l,r,o,fine)
      +two = right_arm(q,l,r,o,fine)
      fork(q,D.run_by(~turn,D.If32{y,n,p},l,k),D.run_by(~turn,D.If32{y,n,p},r,k),check_by(~loop,D.If32{y,n,p},o),fine_run(~turn,~loop,~w,~ok,D.If32{y,n,p},l,k,flat,o,one),fine_run(~turn,~loop,~w,~ok,D.If32{y,n,p},r,k,flat,o,two))
    case D.If32{+y,+n,+p} D.Jump{+d,+env} +o: pass_on(~loop,D.If32{y,n,p},o,d,env,fine)
    case D.If32{+y,+n,+p} D.Trap{} +o: trapped(check_by(~loop,D.If32{y,n,p},o))
    case D.If32{+y,+n,+p} D.Other{_} None{}: Unit{}
    case D.If32{+y,+n,+p} D.Other{+f} Some{Ends{+state,+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.If32{y,n,p},D.Other{f},k),check_by(~loop,D.If32{y,n,p},Some{Ends{state,ex}})),fine)
    case D.If32{+y,+n,+p} D.Run{_,_} None{}: Unit{}
    case D.If32{+y,+n,+p} D.Run{+env,+s} Some{Ends{None{},+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.If32{y,n,p},D.Run{env,s},k),check_by(~loop,D.If32{y,n,p},Some{Ends{None{},ex}})),fine)
    case D.If32{+y,+n,+p} D.Run{_,_} Some{Ends{Some{At{_,NoSorts{}}},_}}: Unit{}
    case D.If32{+y,+n,+p} D.Run{+env,D.Empty{}} Some{Ends{Some{At{+e,AndSort{+j,+ks}}},+ex}}:
      (_,none) = fine
      Empty.absurd(Fine(D.run_by(~turn,D.If32{y,n,p},D.Run{env,D.Empty{}},k),check_by(~loop,D.If32{y,n,p},Some{Ends{Some{At{e,AndSort{j,ks}}},ex}})),none)
    case D.If32{+y,+n,+p} D.Run{+env,D.Push{+v,+s}} Some{Ends{Some{At{+e,AndSort{+j,+ks}}},+ex}}:
      (+framed,+fits) = fine
      (+here,+rest) = fits
      guard_fine(is_bit(j),D.run_by(~turn,D.If32{y,n,p},D.Run{env,D.Push{v,s}},k),check_by(~loop,p,after(rejoined(ks,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)))),ex)),+yes =>
        bit_top(~turn,v,a_bit(j,v,yes,here),s,env,D.If32{y,n,p},k,check_by(~loop,p,after(rejoined(ks,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)))),ex)),
          +q => fine_run(~turn,~loop,~w,~ok,p,D.joined(D.Fork{q,D.run_by(~turn,y,D.Run{env,s},k),D.run_by(~turn,n,D.Run{env,s},k)},s),k,flat,after(rejoined(ks,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)))),ex),after_fine(D.joined(D.Fork{q,D.run_by(~turn,y,D.Run{env,s},k),D.run_by(~turn,n,D.Run{env,s},k)},s),rejoined(ks,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)))),ex,
          rejoined_fine(D.Fork{q,D.run_by(~turn,y,D.Run{env,s},k),D.run_by(~turn,n,D.Run{env,s},k)},ks,s,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks))),fork(q,D.run_by(~turn,y,D.Run{env,s},k),D.run_by(~turn,n,D.Run{env,s},k),either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks))),either_left(D.run_by(~turn,y,D.Run{env,s},k),check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)),fine_run(~turn,~loop,~w,~ok,y,D.Run{env,s},k,flat,leaves(e,ks),(framed,rest))),either_right(D.run_by(~turn,n,D.Run{env,s},k),check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)),fine_run(~turn,~loop,~w,~ok,n,D.Run{env,s},k,flat,leaves(e,ks),(framed,rest)))),rest)))))
    case D.If64{+y,+n,+p} D.Fork{+q,+l,+r} +o:
      +one = left_arm(q,l,r,o,fine)
      +two = right_arm(q,l,r,o,fine)
      fork(q,D.run_by(~turn,D.If64{y,n,p},l,k),D.run_by(~turn,D.If64{y,n,p},r,k),check_by(~loop,D.If64{y,n,p},o),fine_run(~turn,~loop,~w,~ok,D.If64{y,n,p},l,k,flat,o,one),fine_run(~turn,~loop,~w,~ok,D.If64{y,n,p},r,k,flat,o,two))
    case D.If64{+y,+n,+p} D.Jump{+d,+env} +o: pass_on(~loop,D.If64{y,n,p},o,d,env,fine)
    case D.If64{+y,+n,+p} D.Trap{} +o: trapped(check_by(~loop,D.If64{y,n,p},o))
    case D.If64{+y,+n,+p} D.Other{_} None{}: Unit{}
    case D.If64{+y,+n,+p} D.Other{+f} Some{Ends{+state,+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.If64{y,n,p},D.Other{f},k),check_by(~loop,D.If64{y,n,p},Some{Ends{state,ex}})),fine)
    case D.If64{+y,+n,+p} D.Run{_,_} None{}: Unit{}
    case D.If64{+y,+n,+p} D.Run{+env,+s} Some{Ends{None{},+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.If64{y,n,p},D.Run{env,s},k),check_by(~loop,D.If64{y,n,p},Some{Ends{None{},ex}})),fine)
    case D.If64{+y,+n,+p} D.Run{_,_} Some{Ends{Some{At{_,NoSorts{}}},_}}: Unit{}
    case D.If64{+y,+n,+p} D.Run{+env,D.Empty{}} Some{Ends{Some{At{+e,AndSort{+j,+ks}}},+ex}}:
      (_,none) = fine
      Empty.absurd(Fine(D.run_by(~turn,D.If64{y,n,p},D.Run{env,D.Empty{}},k),check_by(~loop,D.If64{y,n,p},Some{Ends{Some{At{e,AndSort{j,ks}}},ex}})),none)
    case D.If64{+y,+n,+p} D.Run{+env,D.Push{+v,+s}} Some{Ends{Some{At{+e,AndSort{+j,+ks}}},+ex}}:
      (+framed,+fits) = fine
      (+here,+rest) = fits
      guard_fine(is_bit(j),D.run_by(~turn,D.If64{y,n,p},D.Run{env,D.Push{v,s}},k),check_by(~loop,p,after(rejoined(ks,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)))),ex)),+yes =>
        bit_top(~turn,v,a_bit(j,v,yes,here),s,env,D.If64{y,n,p},k,check_by(~loop,p,after(rejoined(ks,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)))),ex)),
          +q => fine_run(~turn,~loop,~w,~ok,p,D.joined(D.Fork{q,D.run_by(~turn,y,D.Run{env,s},k),D.run_by(~turn,n,D.Run{env,s},k)},s),k,flat,after(rejoined(ks,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)))),ex),after_fine(D.joined(D.Fork{q,D.run_by(~turn,y,D.Run{env,s},k),D.run_by(~turn,n,D.Run{env,s},k)},s),rejoined(ks,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)))),ex,
          rejoined_fine(D.Fork{q,D.run_by(~turn,y,D.Run{env,s},k),D.run_by(~turn,n,D.Run{env,s},k)},ks,s,either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks))),fork(q,D.run_by(~turn,y,D.Run{env,s},k),D.run_by(~turn,n,D.Run{env,s},k),either(check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks))),either_left(D.run_by(~turn,y,D.Run{env,s},k),check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)),fine_run(~turn,~loop,~w,~ok,y,D.Run{env,s},k,flat,leaves(e,ks),(framed,rest))),either_right(D.run_by(~turn,n,D.Run{env,s},k),check_by(~loop,y,leaves(e,ks)),check_by(~loop,n,leaves(e,ks)),fine_run(~turn,~loop,~w,~ok,n,D.Run{env,s},k,flat,leaves(e,ks),(framed,rest)))),rest)))))
    case D.IfElse{+y,+n,+p} D.Fork{+q,+l,+r} +o:
      +one = left_arm(q,l,r,o,fine)
      +two = right_arm(q,l,r,o,fine)
      fork(q,D.run_by(~turn,D.IfElse{y,n,p},l,k),D.run_by(~turn,D.IfElse{y,n,p},r,k),check_by(~loop,D.IfElse{y,n,p},o),fine_run(~turn,~loop,~w,~ok,D.IfElse{y,n,p},l,k,flat,o,one),fine_run(~turn,~loop,~w,~ok,D.IfElse{y,n,p},r,k,flat,o,two))
    case D.IfElse{+y,+n,+p} D.Jump{+d,+env} +o: pass_on(~loop,D.IfElse{y,n,p},o,d,env,fine)
    case D.IfElse{+y,+n,+p} D.Trap{} +o: trapped(check_by(~loop,D.IfElse{y,n,p},o))
    case D.IfElse{+y,+n,+p} D.Other{_} None{}: Unit{}
    case D.IfElse{+y,+n,+p} D.Other{+f} Some{Ends{+state,+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.IfElse{y,n,p},D.Other{f},k),check_by(~loop,D.IfElse{y,n,p},Some{Ends{state,ex}})),fine)
    case D.IfElse{+y,+n,+p} D.Run{_,_} None{}: Unit{}
    case D.IfElse{+y,+n,+p} D.Run{+env,+s} Some{Ends{None{},+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.IfElse{y,n,p},D.Run{env,s},k),check_by(~loop,D.IfElse{y,n,p},Some{Ends{None{},ex}})),fine)
    case D.IfElse{+y,+n,+p} D.Run{_,_} Some{Ends{Some{At{_,NoSorts{}}},_}}: Unit{}
    case D.IfElse{+y,+n,+p} D.Run{+env,D.Empty{}} Some{Ends{Some{At{+e,AndSort{+j,+ks}}},+ex}}:
      (_,none) = fine
      Empty.absurd(Fine(D.run_by(~turn,D.IfElse{y,n,p},D.Run{env,D.Empty{}},k),check_by(~loop,D.IfElse{y,n,p},Some{Ends{Some{At{e,AndSort{j,ks}}},ex}})),none)
    case D.IfElse{+y,+n,+p} D.Run{+env,D.Push{+v,+s}} Some{Ends{Some{At{+e,AndSort{+j,+ks}}},+ex}}:
      (+framed,+fits) = fine
      (+here,+rest) = fits
      guard_fine(is_bit(j),D.run_by(~turn,D.IfElse{y,n,p},D.Run{env,D.Push{v,s}},k),check_by(~loop,p,after(restored(left(either(check_by(~loop,y,leaves(e,NoSorts{})),check_by(~loop,n,leaves(e,NoSorts{})))),ks),ex)),+yes =>
        bit_top(~turn,v,a_bit(j,v,yes,here),s,env,D.IfElse{y,n,p},k,check_by(~loop,p,after(restored(left(either(check_by(~loop,y,leaves(e,NoSorts{})),check_by(~loop,n,leaves(e,NoSorts{})))),ks),ex)),
          +q => fine_run(~turn,~loop,~w,~ok,p,D.restore(D.leave(D.Fork{q,D.run_by(~turn,y,D.Run{env,D.Empty{}},k),D.run_by(~turn,n,D.Run{env,D.Empty{}},k)}),s),k,flat,after(restored(left(either(check_by(~loop,y,leaves(e,NoSorts{})),check_by(~loop,n,leaves(e,NoSorts{})))),ks),ex),after_fine(D.restore(D.leave(D.Fork{q,D.run_by(~turn,y,D.Run{env,D.Empty{}},k),D.run_by(~turn,n,D.Run{env,D.Empty{}},k)}),s),restored(left(either(check_by(~loop,y,leaves(e,NoSorts{})),check_by(~loop,n,leaves(e,NoSorts{})))),ks),ex,
          restored_fine(D.leave(D.Fork{q,D.run_by(~turn,y,D.Run{env,D.Empty{}},k),D.run_by(~turn,n,D.Run{env,D.Empty{}},k)}),left(either(check_by(~loop,y,leaves(e,NoSorts{})),check_by(~loop,n,leaves(e,NoSorts{})))),s,ks,left_fine(D.Fork{q,D.run_by(~turn,y,D.Run{env,D.Empty{}},k),D.run_by(~turn,n,D.Run{env,D.Empty{}},k)},either(check_by(~loop,y,leaves(e,NoSorts{})),check_by(~loop,n,leaves(e,NoSorts{}))),fork(q,D.run_by(~turn,y,D.Run{env,D.Empty{}},k),D.run_by(~turn,n,D.Run{env,D.Empty{}},k),either(check_by(~loop,y,leaves(e,NoSorts{})),check_by(~loop,n,leaves(e,NoSorts{}))),either_left(D.run_by(~turn,y,D.Run{env,D.Empty{}},k),check_by(~loop,y,leaves(e,NoSorts{})),check_by(~loop,n,leaves(e,NoSorts{})),fine_run(~turn,~loop,~w,~ok,y,D.Run{env,D.Empty{}},k,flat,leaves(e,NoSorts{}),(framed,Unit{}))),either_right(D.run_by(~turn,n,D.Run{env,D.Empty{}},k),check_by(~loop,y,leaves(e,NoSorts{})),check_by(~loop,n,leaves(e,NoSorts{})),fine_run(~turn,~loop,~w,~ok,n,D.Run{env,D.Empty{}},k,flat,leaves(e,NoSorts{}),(framed,Unit{}))))),rest)))))
    case D.IfVoid{+y,+p} D.Fork{+q,+l,+r} +o:
      +one = left_arm(q,l,r,o,fine)
      +two = right_arm(q,l,r,o,fine)
      fork(q,D.run_by(~turn,D.IfVoid{y,p},l,k),D.run_by(~turn,D.IfVoid{y,p},r,k),check_by(~loop,D.IfVoid{y,p},o),fine_run(~turn,~loop,~w,~ok,D.IfVoid{y,p},l,k,flat,o,one),fine_run(~turn,~loop,~w,~ok,D.IfVoid{y,p},r,k,flat,o,two))
    case D.IfVoid{+y,+p} D.Jump{+d,+env} +o: pass_on(~loop,D.IfVoid{y,p},o,d,env,fine)
    case D.IfVoid{+y,+p} D.Trap{} +o: trapped(check_by(~loop,D.IfVoid{y,p},o))
    case D.IfVoid{+y,+p} D.Other{_} None{}: Unit{}
    case D.IfVoid{+y,+p} D.Other{+f} Some{Ends{+state,+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.IfVoid{y,p},D.Other{f},k),check_by(~loop,D.IfVoid{y,p},Some{Ends{state,ex}})),fine)
    case D.IfVoid{+y,+p} D.Run{_,_} None{}: Unit{}
    case D.IfVoid{+y,+p} D.Run{+env,+s} Some{Ends{None{},+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.IfVoid{y,p},D.Run{env,s},k),check_by(~loop,D.IfVoid{y,p},Some{Ends{None{},ex}})),fine)
    case D.IfVoid{+y,+p} D.Run{_,_} Some{Ends{Some{At{_,NoSorts{}}},_}}: Unit{}
    case D.IfVoid{+y,+p} D.Run{+env,D.Empty{}} Some{Ends{Some{At{+e,AndSort{+j,+ks}}},+ex}}:
      (_,none) = fine
      Empty.absurd(Fine(D.run_by(~turn,D.IfVoid{y,p},D.Run{env,D.Empty{}},k),check_by(~loop,D.IfVoid{y,p},Some{Ends{Some{At{e,AndSort{j,ks}}},ex}})),none)
    case D.IfVoid{+y,+p} D.Run{+env,D.Push{+v,+s}} Some{Ends{Some{At{+e,AndSort{+j,+ks}}},+ex}}:
      (+framed,+fits) = fine
      (+here,+rest) = fits
      guard_fine(is_bit(j),D.run_by(~turn,D.IfVoid{y,p},D.Run{env,D.Push{v,s}},k),check_by(~loop,p,after(restored(left(either(check_by(~loop,y,leaves(e,NoSorts{})),leaves(e,NoSorts{}))),ks),ex)),+yes =>
        bit_top(~turn,v,a_bit(j,v,yes,here),s,env,D.IfVoid{y,p},k,check_by(~loop,p,after(restored(left(either(check_by(~loop,y,leaves(e,NoSorts{})),leaves(e,NoSorts{}))),ks),ex)),
          +q => fine_run(~turn,~loop,~w,~ok,p,D.restore(D.leave(D.Fork{q,D.run_by(~turn,y,D.Run{env,D.Empty{}},k),D.Run{env,D.Empty{}}}),s),k,flat,after(restored(left(either(check_by(~loop,y,leaves(e,NoSorts{})),leaves(e,NoSorts{}))),ks),ex),after_fine(D.restore(D.leave(D.Fork{q,D.run_by(~turn,y,D.Run{env,D.Empty{}},k),D.Run{env,D.Empty{}}}),s),restored(left(either(check_by(~loop,y,leaves(e,NoSorts{})),leaves(e,NoSorts{}))),ks),ex,
          restored_fine(D.leave(D.Fork{q,D.run_by(~turn,y,D.Run{env,D.Empty{}},k),D.Run{env,D.Empty{}}}),left(either(check_by(~loop,y,leaves(e,NoSorts{})),leaves(e,NoSorts{}))),s,ks,left_fine(D.Fork{q,D.run_by(~turn,y,D.Run{env,D.Empty{}},k),D.Run{env,D.Empty{}}},either(check_by(~loop,y,leaves(e,NoSorts{})),leaves(e,NoSorts{})),fork(q,D.run_by(~turn,y,D.Run{env,D.Empty{}},k),D.Run{env,D.Empty{}},either(check_by(~loop,y,leaves(e,NoSorts{})),leaves(e,NoSorts{})),either_left(D.run_by(~turn,y,D.Run{env,D.Empty{}},k),check_by(~loop,y,leaves(e,NoSorts{})),leaves(e,NoSorts{}),fine_run(~turn,~loop,~w,~ok,y,D.Run{env,D.Empty{}},k,flat,leaves(e,NoSorts{}),(framed,Unit{}))),either_right(D.Run{env,D.Empty{}},check_by(~loop,y,leaves(e,NoSorts{})),leaves(e,NoSorts{}),(framed,Unit{})))),rest)))))
    case D.Call{+i,+n,+b,+p} D.Fork{+q,+l,+r} +o:
      +one = left_arm(q,l,r,o,fine)
      +two = right_arm(q,l,r,o,fine)
      fork(q,D.run_by(~turn,D.Call{i,n,b,p},l,k),D.run_by(~turn,D.Call{i,n,b,p},r,k),check_by(~loop,D.Call{i,n,b,p},o),fine_run(~turn,~loop,~w,~ok,D.Call{i,n,b,p},l,k,flat,o,one),fine_run(~turn,~loop,~w,~ok,D.Call{i,n,b,p},r,k,flat,o,two))
    case D.Call{+i,+n,+b,+p} D.Jump{+d,+env} +o: pass_on(~loop,D.Call{i,n,b,p},o,d,env,fine)
    case D.Call{+i,+n,+b,+p} D.Trap{} +o: trapped(check_by(~loop,D.Call{i,n,b,p},o))
    case D.Call{+i,+n,+b,+p} D.Other{_} None{}: Unit{}
    case D.Call{+i,+n,+b,+p} D.Other{+f} Some{Ends{+state,+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.Call{i,n,b,p},D.Other{f},k),check_by(~loop,D.Call{i,n,b,p},Some{Ends{state,ex}})),fine)
    case D.Call{+i,+n,+b,+p} D.Run{_,_} None{}: Unit{}
    case D.Call{+i,+n,+b,+p} D.Run{+env,+s} Some{Ends{None{},+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.Call{i,n,b,p},D.Run{env,s},k),check_by(~loop,D.Call{i,n,b,p},Some{Ends{None{},ex}})),fine)
    case D.Call{+i,+n,+b,+p} D.Run{+env,+s} Some{Ends{Some{At{+e,+ks}},+ex}}:
      (+framed,+fit) = fine
      fine_run(~turn,~loop,~w,~ok,p,D.restore(D.resume(D.run_by(~turn,b,D.enter(n,s,D.Base{}),k),env),D.pending(n,s)),k,flat,after(restored(resumed(check_by(~loop,b,entered(n,ks,NoLocals{})),e),pending(n,ks)),ex),after_fine(D.restore(D.resume(D.run_by(~turn,b,D.enter(n,s,D.Base{}),k),env),D.pending(n,s)),restored(resumed(check_by(~loop,b,entered(n,ks,NoLocals{})),e),pending(n,ks)),ex,
          restored_fine(D.resume(D.run_by(~turn,b,D.enter(n,s,D.Base{}),k),env),resumed(check_by(~loop,b,entered(n,ks,NoLocals{})),e),D.pending(n,s),pending(n,ks),
            resumed_fine(D.run_by(~turn,b,D.enter(n,s,D.Base{}),k),check_by(~loop,b,entered(n,ks,NoLocals{})),e,env,fine_run(~turn,~loop,~w,~ok,b,D.enter(n,s,D.Base{}),k,flat,entered(n,ks,NoLocals{}),entered_fine(n,ks,s,NoLocals{},D.Base{},Unit{},fit)),framed),pending_fits(n,ks,s,fit))))
    case D.Resolve{+i,+p} D.Fork{+q,+l,+r} +o:
      +one = left_arm(q,l,r,o,fine)
      +two = right_arm(q,l,r,o,fine)
      fork(q,D.run_by(~turn,D.Resolve{i,p},l,k),D.run_by(~turn,D.Resolve{i,p},r,k),check_by(~loop,D.Resolve{i,p},o),fine_run(~turn,~loop,~w,~ok,D.Resolve{i,p},l,k,flat,o,one),fine_run(~turn,~loop,~w,~ok,D.Resolve{i,p},r,k,flat,o,two))
    case D.Resolve{+i,+p} D.Jump{+d,+env} +o: pass_on(~loop,D.Resolve{i,p},o,d,env,fine)
    case D.Resolve{+i,+p} D.Trap{} +o: trapped(check_by(~loop,D.Resolve{i,p},o))
    case D.Resolve{+i,+p} D.Other{_} None{}: Unit{}
    case D.Resolve{+i,+p} D.Other{+f} Some{Ends{+state,+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.Resolve{i,p},D.Other{f},k),check_by(~loop,D.Resolve{i,p},Some{Ends{state,ex}})),fine)
    case D.Resolve{+i,+p} D.Run{_,_} None{}: Unit{}
    case D.Resolve{+i,+p} D.Run{+env,+s} Some{Ends{None{},+ex}}: Empty.absurd(Fine(D.run_by(~turn,D.Resolve{i,p},D.Run{env,s},k),check_by(~loop,D.Resolve{i,p},Some{Ends{None{},ex}})),fine)
    case D.Resolve{+i,+p} D.Run{_,_} Some{Ends{Some{At{_,NoSorts{}}},_}}: Unit{}
    case D.Resolve{+i,+p} D.Run{_,_} Some{Ends{Some{At{_,AndSort{_,NoSorts{}}}},_}}: Unit{}
    case D.Resolve{+i,+p} D.Run{+env,D.Empty{}} Some{Ends{Some{At{+e,AndSort{+j,AndSort{+l,+ks}}}},+ex}}:
      (_,none) = fine
      Empty.absurd(Fine(D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Empty{}},k),check_by(~loop,D.Resolve{i,p},Some{Ends{Some{At{e,AndSort{j,AndSort{l,ks}}}},ex}})),none)
    case D.Resolve{+i,+p} D.Run{+env,D.Push{+v,D.Empty{}}} Some{Ends{Some{At{+e,AndSort{+j,AndSort{+l,+ks}}}},+ex}}:
      (_,more) = fine
      (_,none) = more
      Empty.absurd(Fine(D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Empty{}}},k),check_by(~loop,D.Resolve{i,p},Some{Ends{Some{At{e,AndSort{j,AndSort{l,ks}}}},ex}})),none)
    case D.Resolve{+i,+p} D.Run{+env,D.Push{+v,D.Push{+u,+s}}} Some{Ends{Some{At{+e,AndSort{+j,AndSort{+l,+ks}}}},+ex}}:
      (+framed,+fits) = fine
      (+one,+more) = fits
      (+two,+rest) = more
      guard_fine(is_size(wide(j)),D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k),guarded(is_pointer(l),check_by(~loop,p,after(leaves(e,AndSort{l,ks}),ex))),+big =>
        guard_fine(is_pointer(l),D.run_by(~turn,D.Resolve{i,p},D.Run{env,D.Push{v,D.Push{u,s}}},k),check_by(~loop,p,after(leaves(e,AndSort{l,ks}),ex)),+held =>
          resolves(~turn,wide(j),l,v,u,s,env,k,p,i,check_by(~loop,p,after(leaves(e,AndSort{l,ks}),ex)),big,held,wide_fits(j,v,one),two,
            fine_run(~turn,~loop,~w,~ok,p,D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},k,flat,after(leaves(e,AndSort{l,ks}),ex),after_fine(D.Fork{True{},D.Run{env,D.Push{u,s}},D.Trap{}},leaves(e,AndSort{l,ks}),ex,((framed,(two,rest)),Unit{}))))))

def no_loop_fine(+n: Nat, +bound: Maybe<&2,Nat>, +b: D.Code, +e: Frame, +env: D.Env, +k: D.Knobs, +flat: {mode(k) == True{} : Bool}, +framed: Framed(env,e)) ->
  Fine(D.never(n,bound,b,env,k),no_loop(bound,b,e)):
  Unit{}

def again_framed(e: Frame, +n: Nat, +env: D.Env, framed: Framed(env,e)) -> Framed(D.Again{n,env},e):
  match e:
    case NoLocals{}: Unit{}
    case Local{+i,+k,+rest}:
      (here,there) = framed
      (here,again_framed(rest,n,env,there))

def covers_known(v: Maybe<&2,D.V>, +k: Sort, j: Maybe<&2,Sort>, ok: {covers_local(k,j) == True{} : Bool}, known: Known_of(v,j)) -> Holds(v,k):
  match v j:
    case +v None{}: Empty.absurd(Holds(v,k),F.no(ok))
    case +v Some{+j}: covers_holds(v,k,j,ok,known)

def covers_framed(e: Frame, +f: Frame, +env: D.Env, +ok: {covers_frame(e,f) == True{} : Bool}, +framed: Framed(env,f)) -> Framed(env,e):
  match e:
    case NoLocals{}: Unit{}
    case Local{+i,+k,+rest}:
      +one = first_of(covers_local(k,look(f,i)),covers_frame(rest,f),ok)
      +two = second_of(covers_local(k,look(f,i)),covers_frame(rest,f),ok)
      (covers_known(D.look(env,i),k,look(f,i),one,looks(f,i,env,framed)),covers_framed(rest,f,env,two,framed))

def round_fine(+n: Nat, +b: D.Code, +m: Nat, +inv: Frame, +env: D.Env, framed: Framed(env,inv)) -> Fine(D.run_by(~D.never,b,D.Run{D.Again{n,env},D.Empty{}},D.round_knobs(m)),round(b,inv)):
  fine_run(~D.never,~no_loop,~True{},~no_loop_fine,b,D.Run{D.Again{n,env},D.Empty{}},D.round_knobs(m),{==},leaves(inv,NoSorts{}),(again_framed(inv,n,env,framed),Unit{}))

def exits_loop(o: Maybe<&2,Ends>, +d: Nat, +env: D.Env, fine: Fine(D.Jump{1n+d,env},o)) -> Fine(D.Jump{d,env},left_loop(o)):
  match o:
    case None{}: Unit{}
    case Some{Ends{+state,NoExit{}}}: Empty.absurd(Fine(D.Jump{d,env},Some{Ends{state,NoExit{}}}),fine)
    case Some{Ends{_,Way{None{},_}}}: fine
    case Some{Ends{_,Way{Some{_},_}}}: fine

def ends_loop(o: Maybe<&2,Ends>, +env: D.Env, +s: D.Stack, fine: Fine(D.Run{env,s},o)) -> Fine(D.Run{env,s},left_loop(o)):
  match o:
    case None{}: Unit{}
    case Some{Ends{_,NoExit{}}}: fine
    case Some{Ends{_,Way{_,_}}}: fine

# A branch to the loop has the locals that a round starts with.
def Again_or(o: Maybe<&2,Ends>, +inv: Frame, +env: D.Env) -> Data:
  match o:
    case None{}: Unit
    case Some{_}: Framed(env,inv)

def loop_frame(o: Maybe<&2,Ends>, +inv: Frame, +env: D.Env, ok: {starts_again(inv,o) == True{} : Bool}, fine: Fine(D.Jump{0n,env},o)) ->
  Again_or(o,inv,env):
  match o:
    case None{}: Unit{}
    case Some{Ends{_,NoExit{}}}: Empty.absurd(Framed(env,inv),fine)
    case Some{Ends{_,Way{None{},_}}}: Empty.absurd(Framed(env,inv),fine)
    case Some{Ends{_,Way{Some{+f},_}}}: covers_framed(inv,f,env,ok,fine)

def repeats(o: Maybe<&2,Ends>, +inv: Frame, +env: D.Env, +f: D.Flow, framed: Again_or(o,inv,env), next: @+framed:Framed(env,inv) -> Fine(f,left_loop(o))) -> Fine(f,left_loop(o)):
  match o:
    case None{}: Unit{}
    case Some{_}: next(framed)

def other_left(o: Maybe<&2,Ends>, +f: D.Flow, +x: W.Flow, fine: Fine(D.Other{x},o)) -> Fine(f,left_loop(o)):
  match o:
    case None{}: Unit{}
    case Some{Ends{+state,+ex}}: Empty.absurd(Fine(f,left_loop(Some{Ends{state,ex}})),fine)

def turns_fine(q: Nat, f: D.Flow, +n: Nat, +b: D.Code, +m: Nat, +inv: Frame, +ok: {starts_again(inv,round(b,inv)) == True{} : Bool},
               +fine: Fine(f,round(b,inv))) -> Fine(D.turns(q,f,n,b,m),left_loop(round(b,inv))):
  match q f:
    case 0n D.Fork{+d,+l,+r}:
      +one = left_arm(d,l,r,round(b,inv),fine)
      +two = right_arm(d,l,r,round(b,inv),fine)
      fork(d,D.turns(0n,l,n,b,m),D.turns(0n,r,n,b,m),left_loop(round(b,inv)),turns_fine(0n,l,n,b,m,inv,ok,one),turns_fine(0n,r,n,b,m,inv,ok,two))
    case 0n D.Jump{1n+ +d,+env}: exits_loop(round(b,inv),d,env,fine)
    case 0n D.Run{+env,+s}: ends_loop(round(b,inv),env,s,fine)
    case 0n D.Trap{}: trapped(left_loop(round(b,inv)))
    case 0n D.Other{+f}: other_left(round(b,inv),D.turns(0n,D.Other{f},n,b,m),f,fine)
    case 1n+ +q D.Fork{+d,+l,+r}:
      +one = left_arm(d,l,r,round(b,inv),fine)
      +two = right_arm(d,l,r,round(b,inv),fine)
      fork(d,D.turns(1n+q,l,n,b,m),D.turns(1n+q,r,n,b,m),left_loop(round(b,inv)),turns_fine(1n+q,l,n,b,m,inv,ok,one),turns_fine(1n+q,r,n,b,m,inv,ok,two))
    case 1n+ +q D.Jump{1n+ +d,+env}: exits_loop(round(b,inv),d,env,fine)
    case 1n+ +q D.Run{+env,+s}: ends_loop(round(b,inv),env,s,fine)
    case 1n+ +q D.Trap{}: trapped(left_loop(round(b,inv)))
    case 1n+ +q D.Other{+f}: other_left(round(b,inv),D.turns(1n+q,D.Other{f},n,b,m),f,fine)
    case 0n D.Jump{0n,_}: trapped(left_loop(round(b,inv)))
    case 1n+ +q D.Jump{0n,+env}:
      repeats(round(b,inv),inv,env,D.turns(q,D.run_by(~D.never,b,D.Run{D.Again{n,env},D.Empty{}},D.round_knobs(m)),n,b,m),loop_frame(round(b,inv),inv,env,ok,fine),
        +framed => turns_fine(q,D.run_by(~D.never,b,D.Run{D.Again{n,env},D.Empty{}},D.round_knobs(m)),n,b,m,inv,ok,round_fine(n,b,m,inv,env,framed)))

def begins(limit: Nat, +n: Nat, +b: D.Code, +m: Nat, +inv: Frame, +env: D.Env, +ok: {starts_again(inv,round(b,inv)) == True{} : Bool},
           framed: Framed(env,inv)) -> Fine(D.turns(limit,D.Jump{0n,env},n,b,m),left_loop(round(b,inv))):
  match limit:
    case 0n: trapped(left_loop(round(b,inv)))
    case 1n+ +q: turns_fine(q,D.run_by(~D.never,b,D.Run{D.Again{n,env},D.Empty{}},D.round_knobs(m)),n,b,m,inv,ok,round_fine(n,b,m,inv,env,framed))

def judge_fine(good: Bool, +o: Maybe<&2,Ends>, +inv: Frame, +e: Frame, +weaker: Maybe<&2,Ends>, +f: D.Flow, same: {good == starts_again(inv,o) : Bool},
               holds: @+ok:{starts_again(inv,o) == True{} : Bool} -> Fine(f,guarded(covers_frame(inv,e),left_loop(o))), other: Fine(f,weaker)) ->
  Fine(f,judge(good,o,inv,e,weaker)):
  match good:
    case True{}: holds(Equal.sym(Bool,True{},starts_again(inv,o),same))
    case False{}: other

def rounds_fine(fuel: Nat, +n: Nat, +b: D.Code, +m: Nat, +limit: Nat, +inv: Frame, +e: Frame, +env: D.Env, +framed: Framed(env,e)) ->
  Fine(D.turns(limit,D.Jump{0n,env},n,b,m),turning(fuel,b,inv,e)):
  match fuel:
    case 0n: Unit{}
    case 1n+ +q:
      %Equal.sym(Maybe<&2,Ends>,turning(1n+q,b,inv,e),judge(starts_again(inv,round(b,inv)),round(b,inv),inv,e,settle_frame(grown(round(b,inv),inv),+f => turning(q,b,f,e))),
          ends_same(round(b,inv),+o => judge(starts_again(inv,o),o,inv,e,settle_frame(grown(o,inv),+f => turning(q,b,f,e))))) :
        Fine(D.turns(limit,D.Jump{0n,env},n,b,m),_)
      %Equal.sym(Maybe<&2,Ends>,settle_frame(grown(round(b,inv),inv),+f => turning(q,b,f,e)),turning(q,b,grown(round(b,inv),inv),e),
          frame_same(grown(round(b,inv),inv),+f => turning(q,b,f,e))) :
        Fine(D.turns(limit,D.Jump{0n,env},n,b,m),judge(starts_again(inv,round(b,inv)),round(b,inv),inv,e,_))
      judge_fine(starts_again(inv,round(b,inv)),round(b,inv),inv,e,turning(q,b,grown(round(b,inv),inv),e),D.turns(limit,D.Jump{0n,env},n,b,m),{==},
        +ok => guard_fine(covers_frame(inv,e),D.turns(limit,D.Jump{0n,env},n,b,m),left_loop(round(b,inv)),+one =>
          begins(limit,n,b,m,inv,env,ok,covers_framed(inv,e,env,one,framed))),
        rounds_fine(q,n,b,m,limit,grown(round(b,inv),inv),e,env,framed))

def counted_fine(v: Maybe<&2,D.V>, +n: Nat, +b: D.Code, +m: Nat, +limit: Nat, +k: D.Knobs, +e: Frame, +env: D.Env, +framed: Framed(env,e),
                 long: Holds(v,AnyLong{})) -> Fine(D.counted(v,n,b,env,m,limit,k),turning(4n,b,e,e)):
  match v:
    case None{}: Empty.absurd(Fine(D.counted(None{},n,b,env,m,limit,k),turning(4n,b,e,e)),long)
    case Some{+v}:
      (+x,known_as) = long
      %Equal.sym(D.V,v,D.Long{x},known_as) : Fine(D.counted(Some{_},n,b,env,m,limit,k),turning(4n,b,e,e))
      rounds_fine(4n,n,b,m,limit,e,e,env,framed)

def starts_fine(bound: Maybe<&2,Nat>, +n: Nat, +b: D.Code, +m: Nat, +limit: Nat, +k: D.Knobs, +e: Frame, +env: D.Env, +framed: Framed(env,e)) ->
  Fine(D.starts(bound,n,b,env,m,limit,k),one_loop(bound,b,e)):
  match bound:
    case None{}: rounds_fine(4n,n,b,m,limit,e,e,env,framed)
    case Some{+j}:
      guard_fine(covers_local(AnyLong{},look(e,j)),D.counted(D.look(env,j),n,b,env,m,limit,k),turning(4n,b,e,e),+ok =>
        counted_fine(D.look(env,j),n,b,m,limit,k,e,env,framed,covers_known(D.look(env,j),AnyLong{},look(e,j),ok,looks(e,j,env,framed))))

def one_loop_fine(+n: Nat, +bound: Maybe<&2,Nat>, +b: D.Code, +e: Frame, +env: D.Env, +k: D.Knobs, +flat: {mode(k) == False{} : Bool}, +framed: Framed(env,e)) ->
  Fine(D.looped(n,bound,b,env,k),one_loop(bound,b,e)):
  match k:
    case D.Knobs{+m,+limit,+inner,+budget,False{}}: starts_fine(bound,n,b,m,limit,D.Knobs{m,limit,inner,budget,False{}},e,env,framed)
    case D.Knobs{+m,+limit,+inner,+budget,True{}}:
      Empty.absurd(Fine(D.looped(n,bound,b,env,D.Knobs{m,limit,inner,budget,True{}}),one_loop(bound,b,e)),F.no(Equal.sym(Bool,True{},False{},flat)))

# The kinds of the arguments fit them.
def sort_fits(v: D.V) -> Fits(v,sort(v)):
  match v:
    case D.Bit{+b}: (b,{==})
    case D.Byte{+n}: (n,{==})
    case D.Word{+n}: (n,{==})
    case D.Big{_}: {==}
    case D.Long{+n}: (n,{==})
    case D.Place{+a,_,+r}: (a,(r,({==},{==})))
    case D.Pointer{}: {==}
    case D.Upper{}: {==}
    case D.Head{+h,+p,+st,_,+xs}: (h,(p,(st,(xs,{==}))))
    case D.Table{+p,+st,_,+xs}: (p,(st,(xs,{==})))
    case D.Floor{+p,+st,_,+xs}: (p,(st,(xs,{==})))
    case D.Low{+n}: (n,{==})
    case D.Scale{+i,+n}: (i,(n,{==}))
    case D.Cell{+a,_,+st,_,+ys}: (a,(st,(ys,{==})))

def frame_fits(env: D.Env) -> Framed(env,frame(env)):
  match env:
    case D.Base{}: Unit{}
    case D.Bind{+i,+v,+prev}: bind_fits(i,sort(v),frame(prev),v,prev,frame_fits(prev),sort_fits(v))
    case D.Again{+n,+prev}: again_framed(frame(prev),n,prev,frame_fits(prev))

def result_whole(k: Sort, +v: D.V, wide: Bool, ok: {result(k,wide) == True{} : Bool}, fit: Fits(v,k)) -> {D.whole(v,wide) == True{} : Bool}:
  match k wide:
    case No{} True{}: Empty.absurd({D.whole(v,True{}) == True{} : Bool},F.no(ok))
    case No{} False{}:
      %Equal.sym(D.V,v,D.Bit{False{}},fit) : {D.whole(_,False{}) == True{} : Bool}
      {==}
    case Yes{} True{}: Empty.absurd({D.whole(v,True{}) == True{} : Bool},F.no(ok))
    case Yes{} False{}:
      %Equal.sym(D.V,v,D.Bit{True{}},fit) : {D.whole(_,False{}) == True{} : Bool}
      {==}
    case AnyBit{} True{}: Empty.absurd({D.whole(v,True{}) == True{} : Bool},F.no(ok))
    case AnyBit{} False{}:
      (+b1,fit0) = fit
      %Equal.sym(D.V,v,D.Bit{b1},fit0) : {D.whole(_,False{}) == True{} : Bool}
      {==}
    case Known{+n1} True{}: Empty.absurd({D.whole(v,True{}) == True{} : Bool},F.no(ok))
    case Known{+n1} False{}:
      %Equal.sym(D.V,v,D.Byte{n1},fit) : {D.whole(_,False{}) == True{} : Bool}
      {==}
    case AnyByte{} True{}: Empty.absurd({D.whole(v,True{}) == True{} : Bool},F.no(ok))
    case AnyByte{} False{}:
      (+x1,fit0) = fit
      %Equal.sym(D.V,v,D.Byte{x1},fit0) : {D.whole(_,False{}) == True{} : Bool}
      {==}
    case AnyWord{} True{}: Empty.absurd({D.whole(v,True{}) == True{} : Bool},F.no(ok))
    case AnyWord{} False{}:
      (+x1,fit0) = fit
      %Equal.sym(D.V,v,D.Word{x1},fit0) : {D.whole(_,False{}) == True{} : Bool}
      {==}
    case IsBig{+n1} True{}: Empty.absurd({D.whole(v,True{}) == True{} : Bool},F.no(ok))
    case IsBig{+n1} False{}: Empty.absurd({D.whole(v,False{}) == True{} : Bool},F.no(ok))
    case AnyLong{} True{}:
      (+x1,fit0) = fit
      %Equal.sym(D.V,v,D.Long{x1},fit0) : {D.whole(_,True{}) == True{} : Bool}
      {==}
    case AnyLong{} False{}: Empty.absurd({D.whole(v,False{}) == True{} : Bool},F.no(ok))
    case InRecord{+o1,+fs1} True{}: Empty.absurd({D.whole(v,True{}) == True{} : Bool},F.no(ok))
    case InRecord{+o1,+fs1} False{}: Empty.absurd({D.whole(v,False{}) == True{} : Bool},F.no(ok))
    case IsPointer{} True{}: Empty.absurd({D.whole(v,True{}) == True{} : Bool},F.no(ok))
    case IsPointer{} False{}: Empty.absurd({D.whole(v,False{}) == True{} : Bool},F.no(ok))
    case IsUpper{} True{}: Empty.absurd({D.whole(v,True{}) == True{} : Bool},F.no(ok))
    case IsUpper{} False{}: Empty.absurd({D.whole(v,False{}) == True{} : Bool},F.no(ok))
    case IsHead{+cs1} True{}: Empty.absurd({D.whole(v,True{}) == True{} : Bool},F.no(ok))
    case IsHead{+cs1} False{}: Empty.absurd({D.whole(v,False{}) == True{} : Bool},F.no(ok))
    case IsTable{+cs1} True{}: Empty.absurd({D.whole(v,True{}) == True{} : Bool},F.no(ok))
    case IsTable{+cs1} False{}: Empty.absurd({D.whole(v,False{}) == True{} : Bool},F.no(ok))
    case IsFloor{+cs1} True{}: Empty.absurd({D.whole(v,True{}) == True{} : Bool},F.no(ok))
    case IsFloor{+cs1} False{}: Empty.absurd({D.whole(v,False{}) == True{} : Bool},F.no(ok))
    case IsLow{} True{}: Empty.absurd({D.whole(v,True{}) == True{} : Bool},F.no(ok))
    case IsLow{} False{}: Empty.absurd({D.whole(v,False{}) == True{} : Bool},F.no(ok))
    case IsScale{} True{}: Empty.absurd({D.whole(v,True{}) == True{} : Bool},F.no(ok))
    case IsScale{} False{}: Empty.absurd({D.whole(v,False{}) == True{} : Bool},F.no(ok))
    case InRow{+o1,+cs1} True{}: Empty.absurd({D.whole(v,True{}) == True{} : Bool},F.no(ok))
    case InRow{+o1,+cs1} False{}: Empty.absurd({D.whole(v,False{}) == True{} : Bool},F.no(ok))

def closed_leaves(ex: Exits, d: Nat, +env: D.Env, ok: {closed(ex) == True{} : Bool}, here: Leaves(ex,d,env)) -> Empty:
  match ex d:
    case NoExit{} _: here
    case Way{None{},_} 0n: here
    case Way{None{},+rest} 1n+ +d: closed_leaves(rest,d,env,ok,here)
    case Way{Some{_},_} _: F.no(ok)

def returns_whole(state: Maybe<&2,State>, +env: D.Env, s: D.Stack, +wide: Bool, ok: {returns(state,wide) == True{} : Bool}, fine: Falls(state,env,s)) ->
  {D.covered(D.Run{env,s},wide) == True{} : Bool}:
  match state s:
    case None{} +s: Empty.absurd({D.covered(D.Run{env,s},wide) == True{} : Bool},fine)
    case Some{At{_,NoSorts{}}} +s: Empty.absurd({D.covered(D.Run{env,s},wide) == True{} : Bool},F.no(ok))
    case Some{At{_,AndSort{_,AndSort{_,_}}}} +s: Empty.absurd({D.covered(D.Run{env,s},wide) == True{} : Bool},F.no(ok))
    case Some{At{_,AndSort{_,NoSorts{}}}} D.Empty{}:
      (_,none) = fine
      Empty.absurd({D.covered(D.Run{env,D.Empty{}},wide) == True{} : Bool},none)
    case Some{At{_,AndSort{+k,NoSorts{}}}} D.Push{+v,D.Empty{}}:
      (_,fits) = fine
      (fit,_) = fits
      result_whole(k,v,wide,ok,fit)
    case Some{At{_,AndSort{_,NoSorts{}}}} D.Push{+v,D.Push{+u,+s}}:
      (_,fits) = fine
      (_,none) = fits
      Empty.absurd({D.covered(D.Run{env,D.Push{v,D.Push{u,s}}},wide) == True{} : Bool},none)

def join_covered(a: Bool, b: Bool, one: {a == True{} : Bool}, two: {b == True{} : Bool}) -> {Bool.and(a,b) == True{} : Bool}:
  match a:
    case True{}: two
    case False{}: one

def within_covered(f: D.Flow, +state: Maybe<&2,State>, +ex: Exits, +wide: Bool, +ok: {returns(state,wide) == True{} : Bool}, +shut: {closed(ex) == True{} : Bool},
                   fine: Within(f,state,ex)) -> {D.covered(f,wide) == True{} : Bool}:
  match f:
    case D.Run{+env,+s}: returns_whole(state,env,s,wide,ok,fine)
    case D.Jump{+d,+env}: Empty.absurd({D.covered(D.Jump{d,env},wide) == True{} : Bool},closed_leaves(ex,d,env,shut,fine))
    case D.Fork{_,+l,+r}:
      (one,two) = fine
      join_covered(D.covered(l,wide),D.covered(r,wide),within_covered(l,state,ex,wide,ok,shut,one),within_covered(r,state,ex,wide,ok,shut,two))
    case D.Trap{}: {==}
    case D.Other{+f}: Empty.absurd({D.covered(D.Other{f},wide) == True{} : Bool},fine)

def verdict_covered(o: Maybe<&2,Ends>, +f: D.Flow, +wide: Bool, +ok: {verdict(o,wide) == True{} : Bool}, fine: Fine(f,o)) -> {D.covered(f,wide) == True{} : Bool}:
  match o:
    case None{}: Empty.absurd({D.covered(f,wide) == True{} : Bool},F.no(ok))
    case Some{Ends{+state,+ex}}:
      +one = first_of(returns(state,wide),closed(ex),ok)
      +two = second_of(returns(state,wide),closed(ex),ok)
      within_covered(f,state,ex,wide,one,two,fine)

# The checker is right: no run of a program that it accepts ends in a
# state without a meaning on bytes.
def accepted(+p: D.Code, +env: D.Env, +wide: Bool, +k: D.Knobs, flat: {mode(k) == False{} : Bool}, ok: {covers_program(p,env,wide) == True{} : Bool}) ->
  {D.covered(D.run(p,D.Run{env,D.Empty{}},k),wide) == True{} : Bool}:
  verdict_covered(check(p,settled(leaves(frame(env),NoSorts{}))),D.run(p,D.Run{env,D.Empty{}},k),wide,ok,
    fine_run(~D.looped,~one_loop,~False{},~one_loop_fine,p,D.Run{env,D.Empty{}},k,flat,settled(leaves(frame(env),NoSorts{})),
      after_same(D.Run{env,D.Empty{}},leaves(frame(env),NoSorts{}),(frame_fits(env),Unit{}))))

# A receipt of a program that the checker accepts holds on bytes. The
# model starts at most 1n+rounds rounds of a loop.
def proved(+p: D.Code, +wide: Bool, +env: D.Env, +m: Nat, +rounds: Nat, +v: S.Value, +more: Nat, +memory: List<&2,Nat>, +sp: Nat,
           +room: D.Room(32n,memory), framed: D.Framed(env,memory), plain: D.Plain(env), +shaped: D.Loops(p),
           ok: {covers_program(p,env,wide) == True{} : Bool}, ran: {W.run_with(D.code(p),D.locals(env),m,1n+rounds) == v : S.Value}) ->
  D.Answer(v,wide,C.outcome(C.run(1n+Nat.add(rounds,more),D.code(p),C.Run{D.frame(env,sp),C.Empty{},memory,sp})),memory,sp):
  D.refined(p,wide,env,m,1n+rounds,v,Nat.add(rounds,more),memory,sp,room,framed,plain,shaped,D.at_least(rounds,more),
    accepted(p,env,wide,D.ordinary(p,m,1n+rounds),{==},ok),ran)
