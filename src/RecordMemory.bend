import Base
import ./Bits.bend as B
import ./Endian.bend as E
import ./FlatMemory.bend as F
import ./Guards.bend as G
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Write.bend as T

# The model keeps a record as a list of typed fields. This describes the
# same record as bytes in linear memory. Ones is the compact form that
# the model gives to a stored i64.const -1. Its word is known by its
# bits, because a proof would otherwise count to 2^64.
type Scalar is Data:
  Long{word: Nat}
  Ones{word: Nat}
  Small{byte: Nat}
  Flag{bit: Bool}

# A packed slice takes 8 bytes, its address and its length. A dynamic
# array header takes 24. It starts with the same two words, and its tag at
# offset 20 must be zero, as in an array of one segment. The elements are
# not part of the record.
type Slice is Data:
  Rows{base: Nat, stride: Nat, columns: W.Slot, rows: List<&2,List<&2,Nat>>}
  Bytes{address: Nat, length: Nat, data: List<&2,Nat>}

type Opaque is Data:
  Packed{slice: Slice}
  Inline{slice: Slice}

# The observed columns of a table: the offset in the row, the position
# among the row's values and the width.
type Columns is Data:
  Last{}
  Column{at: Nat, key: Nat, width: W.Width, rest: Columns}

def schema(cs: Columns) -> W.Slot:
  match cs:
    case Last{}: W.Unknown{}
    case Column{at,key,w,rest}: W.Column{at,key,w,schema(rest)}

# Numbers of two and four bytes, which the model loads by instructions of
# their own. A pointer to an array header is the number of its address.
# Array is such a pointer to the header of a read-only table.
type Narrow is Data:
  Word{bits: Nat}
  Signed{bits: Nat}
  Unsigned{bits: Nat}
  Header{address: Nat, slice: W.Slot}
  Array{address: Nat, base: Nat, stride: Nat, columns: Columns, rows: List<&2,List<&2,Nat>>}

type Value is Data:
  Number{scalar: Scalar}
  Part{narrow: Narrow}
  Other{kind: Opaque}

type Record is Data:
  End{}
  Field{offset: Nat, key: Nat, value: Value, rest: Record}

def scalar(v: Scalar) -> W.Slot:
  match v:
    case Long{x}: W.Long{x}
    case Ones{_}: W.Limit{True{},0n}
    case Small{x}: W.Small{x}
    case Flag{b}: W.Flag{b}

def packed(x: Slice) -> W.Slot:
  match x:
    case Rows{p,n,cols,rows}: W.Rows{p,n,cols,rows}
    case Bytes{p,n,xs}: W.Packed{p,n,xs}

def opaque(k: Opaque) -> W.Slot:
  match k:
    case Packed{x}: packed(x)
    case Inline{x}: W.Inline{packed(x)}

def narrow(v: Narrow) -> W.Slot:
  match v:
    case Word{x}: W.Full32{x}
    case Signed{x}: W.Signed16{x}
    case Unsigned{x}: W.Half{x}
    case Header{p,x}: W.Header{p,x}
    case Array{p,b,n,cs,xs}: W.Header{p,W.Rows{b,n,schema(cs),xs}}

def slot(v: Value) -> W.Slot:
  match v:
    case Number{x}: scalar(x)
    case Part{x}: narrow(x)
    case Other{k}: opaque(k)

def writable(r: Record) -> W.Slot:
  match r:
    case End{}: W.Unknown{}
    case Field{at,key,v,rest}: W.Entry{at,key,slot(v),writable(rest)}

def readonly(r: Record) -> W.Slot:
  match r:
    case End{}: W.Unknown{}
    case Field{at,_,v,rest}: W.Cell{at,slot(v),readonly(rest)}

def span(wide: Bool) -> T.Width:
  match wide:
    case True{}: T.Eight{}
    case False{}: T.One{}

# Whether the number takes eight bytes or one.
def wide(v: Scalar) -> Bool:
  match v:
    case Long{_}: True{}
    case Ones{_}: True{}
    case Small{_}: False{}
    case Flag{_}: False{}

def width(v: Scalar) -> T.Width:
  span(wide(v))

def short(v: Narrow) -> T.Width:
  match v:
    case Word{_}: T.Four{}
    case Signed{_}: T.Two{}
    case Unsigned{_}: T.Two{}
    case Header{_,_}: T.Four{}
    case Array{_,_,_,_,_}: T.Four{}

def bits(v: Narrow) -> Nat:
  match v:
    case Word{x}: x
    case Signed{x}: x
    case Unsigned{x}: x
    case Header{x,_}: x
    case Array{x,_,_,_,_}: x

def size(v: Value) -> Nat:
  match v:
    case Number{x}: T.bytes(width(x))
    case Part{x}: T.bytes(short(x))
    case Other{Packed{_}}: 8n
    case Other{Inline{_}}: 24n

def bit(b: Bool) -> Nat:
  match b:
    case True{}: 1n
    case False{}: 0n

def number(v: Scalar) -> Nat:
  match v:
    case Long{x}: x
    case Ones{x}: x
    case Small{x}: x
    case Flag{b}: bit(b)

def Full(v: Scalar) -> Data:
  match v:
    case Ones{x}: {B.digits(64n,x) == B.ones(64n) : List<&2,Bool>}
    case Long{_}: Unit
    case Small{_}: Unit
    case Flag{_}: Unit

# The number fits its width.
def Valid(+v: Scalar) -> Data:
  +Sigma<{F.low(width(v),number(v)) == number(v) : Nat}, _ => Full(v)>

def flag(b: Bool) -> Valid(Flag{b}):
  match b:
    case True{}: ({==},Unit{})
    case False{}: ({==},Unit{})

def Reads(+w: T.Width, +x: Nat, +at: Nat, +memory: List<&2,Nat>) -> Data:
  {F.load(w,at,memory) == F.Loaded{x} : F.Access}

def Inside(+n: Nat, +at: Nat, +memory: List<&2,Nat>) -> Data:
  {F.fits(at,n,memory) == True{} : Bool}

def Fits(+v: Narrow) -> Data:
  {F.low(short(v),bits(v)) == bits(v) : Nat}

def start(x: Slice) -> Nat:
  match x:
    case Rows{p,_,_,_}: p
    case Bytes{p,_,_}: p

def extent(x: Slice) -> Nat:
  match x:
    case Rows{_,_,_,rows}: S.rows(rows)
    case Bytes{_,n,_}: n

# Offsets of four-byte words and their numbers.
def words(k: Opaque) -> List<&2,Nat>:
  match k:
    case Packed{+x}: [0n,start(x),4n,extent(x)]
    case Inline{+x}: [0n,start(x),4n,extent(x),20n,0n]

def Words(ws: List<&2,Nat>, +at: Nat, +memory: List<&2,Nat>) -> Data:
  match ws:
    case d <> +x <> rest:
      +Sigma<+Sigma<{F.low(T.Four{},x) == x : Nat}, _ => Reads(T.Four{},x,Nat.add(at,d),memory)>, _ => Words(rest,at,memory)>
    case _: Unit

def Holds(v: Value, +at: Nat, +memory: List<&2,Nat>) -> Data:
  match v:
    case Number{+x}: +Sigma<Valid(x), _ => Reads(width(x),number(x),at,memory)>
    case Part{+x}: +Sigma<Fits(x), _ => Reads(short(x),bits(x),at,memory)>
    case Other{+k}: +Sigma<Inside(size(Other{k}),at,memory), _ => Words(words(k),at,memory)>

def Placed(r: Record, +base: Nat, +memory: List<&2,Nat>) -> Data:
  match r:
    case End{}: Unit
    case Field{+at,_,v,rest}: +Sigma<Holds(v,Nat.add(base,at),memory), _ => Placed(rest,base,memory)>

def equal(a: Nat, b: Nat, ok: {Nat.is_eq(a,b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+ +y: Empty.absurd({0n == 1n+y : Nat},F.no(ok))
    case 1n+ +x 0n: Empty.absurd({1n+x == 0n : Nat},F.no(ok))
    case 1n+ +x 1n+ +y:
      %equal(x,y,ok) : {1n+x == 1n+_ : Nat}
      {==}

# The field at an offset, if there is one.
def first(b: Bool, v: Value, more: Maybe<&2,Value>) -> Maybe<&2,Value>:
  match b:
    case True{}: Some{v}
    case False{}: more

def get(r: Record, +at: Nat) -> Maybe<&2,Value>:
  match r:
    case End{}: None{}
    case Field{key,_,v,rest}: first(Nat.is_eq(key,at),v,get(rest,at))

def found(out: Maybe<&2,Value>) -> W.Slot:
  match out:
    case None{}: W.Unknown{}
    case Some{v}: slot(v)

def Found(out: Maybe<&2,Value>, +at: Nat, +memory: List<&2,Nat>) -> Data:
  match out:
    case None{}: Unit
    case Some{v}: Holds(v,at,memory)

def pick(b: Bool, +key: Nat, +at: Nat, +v: Value, +more: Maybe<&2,Value>, +base: Nat, +memory: List<&2,Nat>,
         same: {b == True{} : Bool} -> {key == at : Nat}, here: Holds(v,Nat.add(base,key),memory),
         there: Found(more,Nat.add(base,at),memory)) -> Found(first(b,v,more),Nat.add(base,at),memory):
  match b:
    case True{}: %same({==}) : Holds(v,Nat.add(base,_),memory) here
    case False{}: there

# The bytes at the address of a load hold the field that the model finds.
def find(r: Record, +at: Nat, +base: Nat, +memory: List<&2,Nat>, all: Placed(r,base,memory)) ->
  Found(get(r,at),Nat.add(base,at),memory):
  match r:
    case End{}: Unit{}
    case Field{+key,_,+v,+rest}:
      (here,there) = all
      pick(Nat.is_eq(key,at),key,at,v,get(rest,at),base,memory,
        ok => equal(key,at,ok),here,find(rest,at,base,memory,there))

def step_first(b: Bool, +v: Value, +more: Maybe<&2,Value>) ->
  {Bool.pick(W.Slot,b,slot(v),found(more)) == found(first(b,v,more)) : W.Slot}:
  match b:
    case True{}: {==}
    case False{}: {==}

def looked(r: Record, +at: Nat) -> {W.field(writable(r),at) == found(get(r,at)) : W.Slot}:
  match r:
    case End{}: {==}
    case Field{+key,_,+v,+rest}:
      %Equal.sym(W.Slot,W.field(writable(rest),at),found(get(rest,at)),looked(rest,at)) :
        {Bool.pick(W.Slot,Nat.is_eq(key,at),slot(v),_) == found(first(Nat.is_eq(key,at),v,get(rest,at))) : W.Slot}
      step_first(Nat.is_eq(key,at),v,get(rest,at))

def constant(r: Record, +at: Nat) -> {W.field(readonly(r),at) == found(get(r,at)) : W.Slot}:
  match r:
    case End{}: {==}
    case Field{+key,_,+v,+rest}:
      %Equal.sym(W.Slot,W.field(readonly(rest),at),found(get(rest,at)),constant(rest,at)) :
        {Bool.pick(W.Slot,Nat.is_eq(key,at),slot(v),_) == found(first(Nat.is_eq(key,at),v,get(rest,at))) : W.Slot}
      step_first(Nat.is_eq(key,at),v,get(rest,at))

def read(wide: Bool) -> W.Instr:
  match wide:
    case True{}: W.Load64{}
    case False{}: W.Load8{}

# The result of a load. A number is pushed only by the instruction of its
# own width, and everything else in the machine stays as it was.
def taken(out: Maybe<&2,Value>, wide: Bool, +ls: W.Locals, +s: W.Stack, +state: W.State) -> W.Flow:
  match out wide:
    case Some{Number{Long{x}}} True{}: W.Run{ls,W.Push{W.Long{x},s},state}
    case Some{Number{Small{x}}} False{}: W.Run{ls,W.Push{W.Small{x},s},state}
    case Some{Number{Flag{b}}} False{}: W.Run{ls,W.Push{W.Flag{b},s},state}
    case Some{Other{k}} True{}: W.load_field(opaque(k),True{},ls,s,state)
    case _ _: W.Trap{}

def took(out: Maybe<&2,Value>, wide: Bool, +ls: W.Locals, +s: W.Stack, +state: W.State) ->
  {W.load_field(found(out),wide,ls,s,state) == taken(out,wide,ls,s,state) : W.Flow}:
  match out wide:
    case None{} True{}: {==}
    case Some{Number{Long{_}}} True{}: {==}
    case Some{Number{Ones{_}}} True{}: {==}
    case Some{Number{Small{_}}} True{}: {==}
    case Some{Number{Flag{_}}} True{}: {==}
    case Some{Other{Packed{Rows{_,_,_,_}}}} True{}: {==}
    case Some{Other{Packed{Bytes{_,_,_}}}} True{}: {==}
    case Some{Other{Inline{_}}} True{}: {==}
    case Some{Part{Word{_}}} True{}: {==}
    case Some{Part{Signed{_}}} True{}: {==}
    case Some{Part{Unsigned{_}}} True{}: {==}
    case Some{Part{Header{_,_}}} True{}: {==}
    case Some{Part{Array{_,_,_,_,_}}} True{}: {==}
    case None{} False{}: {==}
    case Some{Number{Long{_}}} False{}: {==}
    case Some{Number{Ones{_}}} False{}: {==}
    case Some{Number{Small{_}}} False{}: {==}
    case Some{Number{Flag{_}}} False{}: {==}
    case Some{Other{Packed{Rows{_,_,_,_}}}} False{}: {==}
    case Some{Other{Packed{Bytes{_,_,_}}}} False{}: {==}
    case Some{Other{Inline{_}}} False{}: {==}
    case Some{Part{Word{_}}} False{}: {==}
    case Some{Part{Signed{_}}} False{}: {==}
    case Some{Part{Unsigned{_}}} False{}: {==}
    case Some{Part{Header{_,_}}} False{}: {==}
    case Some{Part{Array{_,_,_,_,_}}} False{}: {==}

def mutable(+r: Record, +at: Nat, +wide: Bool, +ls: W.Locals, +s: W.Stack, +state: W.State) ->
  {W.load_field(W.field(writable(r),at),wide,ls,s,state) == taken(get(r,at),wide,ls,s,state) : W.Flow}:
  %Equal.sym(W.Slot,W.field(writable(r),at),found(get(r,at)),looked(r,at)) :
    {W.load_field(_,wide,ls,s,state) == taken(get(r,at),wide,ls,s,state) : W.Flow}
  took(get(r,at),wide,ls,s,state)

def immutable(+r: Record, +at: Nat, +wide: Bool, +ls: W.Locals, +s: W.Stack, +state: W.State) ->
  {W.load_field(W.field(readonly(r),at),wide,ls,s,state) == taken(get(r,at),wide,ls,s,state) : W.Flow}:
  %Equal.sym(W.Slot,W.field(readonly(r),at),found(get(r,at)),constant(r,at)) :
    {W.load_field(_,wide,ls,s,state) == taken(get(r,at),wide,ls,s,state) : W.Flow}
  took(get(r,at),wide,ls,s,state)

# The actual step of the model for a load through a pointer to the
# record in the machine state, or to a record that never changes. By find,
# memory at the pointer holds the same number.
def current(+r: Record, wide: Bool, +ptr: Nat, +at: Nat, +old: W.Slot, +ls: W.Locals, +s: W.Stack, +sp: W.Slot, +m: Nat) ->
  {W.step(read(wide),W.Push{W.Mutable{ptr,at,old},s},ls,W.Editing{sp,writable(r)},m) ==
   taken(get(r,at),wide,ls,s,W.Editing{sp,writable(r)}) : W.Flow}:
  match wide:
    case True{}: mutable(r,at,True{},ls,s,W.Editing{sp,writable(r)})
    case False{}: mutable(r,at,False{},ls,s,W.Editing{sp,writable(r)})

def fixed(+r: Record, wide: Bool, +ptr: Nat, +at: Nat, +ls: W.Locals, +s: W.Stack, +state: W.State, +m: Nat) ->
  {W.step(read(wide),W.Push{W.Record{ptr,at,readonly(r)},s},ls,state,m) == taken(get(r,at),wide,ls,s,state) : W.Flow}:
  match wide:
    case True{}: immutable(r,at,True{},ls,s,state)
    case False{}: immutable(r,at,False{},ls,s,state)

# The same loads with a static offset in the instruction. The address is
# the sum of the pointer and that offset.
def current_field(+r: Record, +wide: Bool, +off: W.Immediate, +ptr: Nat, +at: Nat, +old: W.Slot, +ls: W.Locals,
                  +s: W.Stack, +sp: W.Slot, +m: Nat) ->
  {W.step(W.LoadField{wide,off},W.Push{W.Mutable{ptr,at,old},s},ls,W.Editing{sp,writable(r)},m) ==
   taken(get(r,Nat.add(at,W.number(off))),wide,ls,s,W.Editing{sp,writable(r)}) : W.Flow}:
  mutable(r,Nat.add(at,W.number(off)),wide,ls,s,W.Editing{sp,writable(r)})

def fixed_field(+r: Record, +wide: Bool, +off: W.Immediate, +ptr: Nat, +at: Nat, +ls: W.Locals, +s: W.Stack,
                +state: W.State, +m: Nat) ->
  {W.step(W.LoadField{wide,off},W.Push{W.Record{ptr,at,readonly(r)},s},ls,state,m) ==
   taken(get(r,Nat.add(at,W.number(off))),wide,ls,s,state) : W.Flow}:
  immutable(r,Nat.add(at,W.number(off)),wide,ls,s,state)

# Loads of two and four bytes.
type Half is Data:
  Load32{}
  LoadS16{}
  LoadU16{}

def fetch(i: Half) -> W.Instr:
  match i:
    case Load32{}: W.Load32{0n}
    case LoadS16{}: W.LoadS16{}
    case LoadU16{}: W.LoadU16{}

# The tag of a pushed 16-bit number says how its bits are extended.
def got(out: Maybe<&2,Value>, i: Half, +ls: W.Locals, +s: W.Stack, +state: W.State) -> W.Flow:
  match out i:
    case Some{Part{Word{x}}} Load32{}: W.Run{ls,W.Push{W.Full32{x},s},state}
    case Some{Part{Header{p,x}}} Load32{}: W.Run{ls,W.Push{W.Header{p,x},s},state}
    case Some{Part{Array{p,b,n,cs,xs}}} Load32{}: W.Run{ls,W.Push{W.Header{p,W.Rows{b,n,schema(cs),xs}},s},state}
    case Some{Other{k}} Load32{}: W.push(W.loaded32(opaque(k)),ls,s,state)
    case Some{Part{Signed{x}}} LoadS16{}: W.Run{ls,W.Push{W.Signed16{x},s},state}
    case Some{Part{Unsigned{x}}} LoadU16{}: W.Run{ls,W.Push{W.Half{x},s},state}
    case _ _: W.Trap{}

def sent(i: Half, v: W.Slot) -> W.Slot:
  match i:
    case Load32{}: W.loaded32(v)
    case LoadS16{}: W.loaded16(v)
    case LoadU16{}: W.loadedu16(v)

def caught(out: Maybe<&2,Value>, i: Half, +ls: W.Locals, +s: W.Stack, +state: W.State) ->
  {W.push(sent(i,found(out)),ls,s,state) == got(out,i,ls,s,state) : W.Flow}:
  match out i:
    case None{} Load32{}: {==}
    case Some{Number{Long{_}}} Load32{}: {==}
    case Some{Number{Ones{_}}} Load32{}: {==}
    case Some{Number{Small{_}}} Load32{}: {==}
    case Some{Number{Flag{_}}} Load32{}: {==}
    case Some{Other{Packed{Rows{_,_,_,_}}}} Load32{}: {==}
    case Some{Other{Packed{Bytes{_,_,_}}}} Load32{}: {==}
    case Some{Other{Inline{_}}} Load32{}: {==}
    case Some{Part{Word{_}}} Load32{}: {==}
    case Some{Part{Signed{_}}} Load32{}: {==}
    case Some{Part{Unsigned{_}}} Load32{}: {==}
    case Some{Part{Header{_,_}}} Load32{}: {==}
    case Some{Part{Array{_,_,_,_,_}}} Load32{}: {==}
    case None{} LoadS16{}: {==}
    case Some{Number{Long{_}}} LoadS16{}: {==}
    case Some{Number{Ones{_}}} LoadS16{}: {==}
    case Some{Number{Small{_}}} LoadS16{}: {==}
    case Some{Number{Flag{_}}} LoadS16{}: {==}
    case Some{Other{Packed{Rows{_,_,_,_}}}} LoadS16{}: {==}
    case Some{Other{Packed{Bytes{_,_,_}}}} LoadS16{}: {==}
    case Some{Other{Inline{_}}} LoadS16{}: {==}
    case Some{Part{Word{_}}} LoadS16{}: {==}
    case Some{Part{Signed{_}}} LoadS16{}: {==}
    case Some{Part{Unsigned{_}}} LoadS16{}: {==}
    case Some{Part{Header{_,_}}} LoadS16{}: {==}
    case Some{Part{Array{_,_,_,_,_}}} LoadS16{}: {==}
    case None{} LoadU16{}: {==}
    case Some{Number{Long{_}}} LoadU16{}: {==}
    case Some{Number{Ones{_}}} LoadU16{}: {==}
    case Some{Number{Small{_}}} LoadU16{}: {==}
    case Some{Number{Flag{_}}} LoadU16{}: {==}
    case Some{Other{Packed{Rows{_,_,_,_}}}} LoadU16{}: {==}
    case Some{Other{Packed{Bytes{_,_,_}}}} LoadU16{}: {==}
    case Some{Other{Inline{_}}} LoadU16{}: {==}
    case Some{Part{Word{_}}} LoadU16{}: {==}
    case Some{Part{Signed{_}}} LoadU16{}: {==}
    case Some{Part{Unsigned{_}}} LoadU16{}: {==}
    case Some{Part{Header{_,_}}} LoadU16{}: {==}
    case Some{Part{Array{_,_,_,_,_}}} LoadU16{}: {==}

def mutable_part(+r: Record, +at: Nat, +i: Half, +ls: W.Locals, +s: W.Stack, +state: W.State) ->
  {W.push(sent(i,W.field(writable(r),at)),ls,s,state) == got(get(r,at),i,ls,s,state) : W.Flow}:
  %Equal.sym(W.Slot,W.field(writable(r),at),found(get(r,at)),looked(r,at)) :
    {W.push(sent(i,_),ls,s,state) == got(get(r,at),i,ls,s,state) : W.Flow}
  caught(get(r,at),i,ls,s,state)

def immutable_part(+r: Record, +at: Nat, +i: Half, +ls: W.Locals, +s: W.Stack, +state: W.State) ->
  {W.push(sent(i,W.field(readonly(r),at)),ls,s,state) == got(get(r,at),i,ls,s,state) : W.Flow}:
  %Equal.sym(W.Slot,W.field(readonly(r),at),found(get(r,at)),constant(r,at)) :
    {W.push(sent(i,_),ls,s,state) == got(get(r,at),i,ls,s,state) : W.Flow}
  caught(get(r,at),i,ls,s,state)

def current_part(+r: Record, i: Half, +ptr: Nat, +at: Nat, +old: W.Slot, +ls: W.Locals, +s: W.Stack, +sp: W.Slot, +m: Nat) ->
  {W.step(fetch(i),W.Push{W.Mutable{ptr,at,old},s},ls,W.Editing{sp,writable(r)},m) ==
   got(get(r,at),i,ls,s,W.Editing{sp,writable(r)}) : W.Flow}:
  match i:
    case Load32{}: mutable_part(r,at,Load32{},ls,s,W.Editing{sp,writable(r)})
    case LoadS16{}: mutable_part(r,at,LoadS16{},ls,s,W.Editing{sp,writable(r)})
    case LoadU16{}: mutable_part(r,at,LoadU16{},ls,s,W.Editing{sp,writable(r)})

def fixed_part(+r: Record, i: Half, +ptr: Nat, +at: Nat, +ls: W.Locals, +s: W.Stack, +state: W.State, +m: Nat) ->
  {W.step(fetch(i),W.Push{W.Record{ptr,at,readonly(r)},s},ls,state,m) == got(get(r,at),i,ls,s,state) : W.Flow}:
  match i:
    case Load32{}: immutable_part(r,at,Load32{},ls,s,state)
    case LoadS16{}: immutable_part(r,at,LoadS16{},ls,s,state)
    case LoadU16{}: immutable_part(r,at,LoadU16{},ls,s,state)

# The static offsets that a four-byte load of a constant record can have,
# in the two states where the model has no array under construction.
type Stride is Data:
  By4{}
  By8{}
  By12{}
  By16{}

type Calm is Data:
  Idle{frame: W.Slot}
  Busy{frame: W.Slot, fields: W.Slot}

def step_size(k: Stride) -> Nat:
  match k:
    case By4{}: 4n
    case By8{}: 8n
    case By12{}: 12n
    case By16{}: 16n

def calm(c: Calm) -> W.State:
  match c:
    case Idle{sp}: W.Plain{sp}
    case Busy{sp,fields}: W.Editing{sp,fields}

def fixed_part_field(+r: Record, k: Stride, c: Calm, +ptr: Nat, +at: Nat, +ls: W.Locals, +s: W.Stack, +m: Nat) ->
  {W.step(W.Load32{step_size(k)},W.Push{W.Record{ptr,at,readonly(r)},s},ls,calm(c),m) ==
   got(get(r,Nat.add(at,step_size(k))),Load32{},ls,s,calm(c)) : W.Flow}:
  match k c:
    case By4{} Idle{+sp}: immutable_part(r,Nat.add(at,4n),Load32{},ls,s,W.Plain{sp})
    case By4{} Busy{+sp,+fs}: immutable_part(r,Nat.add(at,4n),Load32{},ls,s,W.Editing{sp,fs})
    case By8{} Idle{+sp}: immutable_part(r,Nat.add(at,8n),Load32{},ls,s,W.Plain{sp})
    case By8{} Busy{+sp,+fs}: immutable_part(r,Nat.add(at,8n),Load32{},ls,s,W.Editing{sp,fs})
    case By12{} Idle{+sp}: immutable_part(r,Nat.add(at,12n),Load32{},ls,s,W.Plain{sp})
    case By12{} Busy{+sp,+fs}: immutable_part(r,Nat.add(at,12n),Load32{},ls,s,W.Editing{sp,fs})
    case By16{} Idle{+sp}: immutable_part(r,Nat.add(at,16n),Load32{},ls,s,W.Plain{sp})
    case By16{} Busy{+sp,+fs}: immutable_part(r,Nat.add(at,16n),Load32{},ls,s,W.Editing{sp,fs})

# The tag of an array header in the record. By Holds, memory has 0 there.
def fixed_tag(+r: Record, +x: Slice, +ptr: Nat, +at: Nat, +ls: W.Locals, +s: W.Stack, +state: W.State, +m: Nat,
              header: {get(r,at) == Some{Other{Inline{x}}} : Maybe<&2,Value>}) ->
  {W.step(W.Load32{20n},W.Push{W.Record{ptr,at,readonly(r)},s},ls,state,m) ==
   W.Run{ls,W.Push{W.Flag{False{}},s},state} : W.Flow}:
  %Equal.sym(W.Slot,W.field(readonly(r),at),found(get(r,at)),constant(r,at)) :
    {W.push(W.tag_or_field(_,W.field(readonly(r),Nat.add(at,20n))),ls,s,state) == W.Run{ls,W.Push{W.Flag{False{}},s},state} : W.Flow}
  %Equal.sym(Maybe<&2,Value>,get(r,at),Some{Other{Inline{x}}},header) :
    {W.push(W.tag_or_field(found(_),W.field(readonly(r),Nat.add(at,20n))),ls,s,state) ==
     W.Run{ls,W.Push{W.Flag{False{}},s},state} : W.Flow}
  {==}

def current_tag(+r: Record, +x: Slice, +ptr: Nat, +at: Nat, +old: W.Slot, +ls: W.Locals, +s: W.Stack, +sp: W.Slot, +m: Nat,
                header: {get(r,at) == Some{Other{Inline{x}}} : Maybe<&2,Value>}) ->
  {W.step(W.Load32{20n},W.Push{W.Mutable{ptr,at,old},s},ls,W.Editing{sp,writable(r)},m) ==
   W.Run{ls,W.Push{W.Flag{False{}},s},W.Editing{sp,writable(r)}} : W.Flow}:
  %Equal.sym(W.Slot,W.field(writable(r),at),found(get(r,at)),looked(r,at)) :
    {W.push(W.tag_or_field(_,W.field(writable(r),Nat.add(at,20n))),ls,s,W.Editing{sp,writable(r)}) ==
     W.Run{ls,W.Push{W.Flag{False{}},s},W.Editing{sp,writable(r)}} : W.Flow}
  %Equal.sym(Maybe<&2,Value>,get(r,at),Some{Other{Inline{x}}},header) :
    {W.push(W.tag_or_field(found(_),W.field(writable(r),Nat.add(at,20n))),ls,s,W.Editing{sp,writable(r)}) ==
     W.Run{ls,W.Push{W.Flag{False{}},s},W.Editing{sp,writable(r)}} : W.Flow}
  {==}

# A store has to hit the first byte of a field with a number of the same
# width. The model refuses everything else.
def accepts(old: Value, new: Scalar) -> Bool:
  match old new:
    case Number{Long{_}} Long{_}: True{}
    case Number{Long{_}} Ones{_}: True{}
    case Number{Ones{_}} Long{_}: True{}
    case Number{Ones{_}} Ones{_}: True{}
    case Number{Small{_}} Small{_}: True{}
    case Number{Flag{_}} Flag{_}: True{}
    case Number{Small{_}} Flag{_}: True{}
    case _ _: False{}

# The compiler spells the bytes 0 and 1 as flags. Stored into a byte, a flag
# becomes its number.
def flagged(old: Value, b: Bool) -> Scalar:
  match old:
    case Number{Small{_}}: Small{bit(b)}
    case _: Flag{b}

def settled(old: Value, v: Scalar) -> Scalar:
  match v:
    case Long{x}: Long{x}
    case Ones{x}: Ones{x}
    case Small{x}: Small{x}
    case Flag{b}: flagged(old,b)

def settled_width(old: Value, v: Scalar) -> {width(v) == width(settled(old,v)) : T.Width}:
  match old v:
    case _ Long{_}: {==}
    case _ Ones{_}: {==}
    case _ Small{_}: {==}
    case Number{Long{_}} Flag{_}: {==}
    case Number{Ones{_}} Flag{_}: {==}
    case Number{Small{_}} Flag{_}: {==}
    case Number{Flag{_}} Flag{_}: {==}
    case Part{_} Flag{_}: {==}
    case Other{_} Flag{_}: {==}

def held(at: Nat, key: Nat, v: Value, out: Maybe<&2,Record>) -> Maybe<&2,Record>:
  match out:
    case None{}: None{}
    case Some{End{}}: None{}
    case Some{Field{a,k,x,rest}}: Some{Field{at,key,v,Field{a,k,x,rest}}}

def put(b: Bool, ok: Bool, new: Record, out: Maybe<&2,Record>) -> Maybe<&2,Record>:
  match b ok:
    case True{} True{}: Some{new}
    case True{} False{}: None{}
    case False{} _: out

def change(r: Record, +at: Nat, +v: Scalar) -> Maybe<&2,Record>:
  match r:
    case End{}: None{}
    case Field{+key,+k,+old,+rest}:
      put(Nat.is_eq(key,at),accepts(old,v),Field{key,k,Number{settled(old,v)},rest},held(key,k,old,change(rest,at,v)))

def image(out: Maybe<&2,Record>) -> W.Slot:
  match out:
    case None{}: W.Unknown{}
    case Some{r}: writable(r)

def swap(+at: Nat, +k: Nat, old: Value, v: Scalar, +rest: Record) ->
  {W.replace_field(slot(old),scalar(v),wide(v),at,k,writable(rest)) ==
   image(put(True{},accepts(old,v),Field{at,k,Number{settled(old,v)},rest},None{})) : W.Slot}:
  match old v:
    case Number{Long{_}} Long{_}: {==}
    case Number{Long{_}} Ones{_}: {==}
    case Number{Long{_}} Small{_}: {==}
    case Number{Long{_}} Flag{_}: {==}
    case Number{Ones{_}} Long{_}: {==}
    case Number{Ones{_}} Ones{_}: {==}
    case Number{Ones{_}} Small{_}: {==}
    case Number{Ones{_}} Flag{_}: {==}
    case Number{Small{_}} Long{_}: {==}
    case Number{Small{_}} Ones{_}: {==}
    case Number{Small{_}} Small{_}: {==}
    case Number{Small{_}} Flag{True{}}: {==}
    case Number{Small{_}} Flag{False{}}: {==}
    case Number{Flag{_}} Long{_}: {==}
    case Number{Flag{_}} Ones{_}: {==}
    case Number{Flag{_}} Small{_}: {==}
    case Number{Flag{_}} Flag{_}: {==}
    case Other{Packed{Rows{_,_,_,_}}} Long{_}: {==}
    case Other{Packed{Rows{_,_,_,_}}} Ones{_}: {==}
    case Other{Packed{Rows{_,_,_,_}}} Small{_}: {==}
    case Other{Packed{Rows{_,_,_,_}}} Flag{_}: {==}
    case Other{Packed{Bytes{_,_,_}}} Long{_}: {==}
    case Other{Packed{Bytes{_,_,_}}} Ones{_}: {==}
    case Other{Packed{Bytes{_,_,_}}} Small{_}: {==}
    case Other{Packed{Bytes{_,_,_}}} Flag{_}: {==}
    case Other{Inline{_}} Long{_}: {==}
    case Other{Inline{_}} Ones{_}: {==}
    case Other{Inline{_}} Small{_}: {==}
    case Other{Inline{_}} Flag{_}: {==}
    case Part{Word{_}} Long{_}: {==}
    case Part{Word{_}} Ones{_}: {==}
    case Part{Word{_}} Small{_}: {==}
    case Part{Word{_}} Flag{_}: {==}
    case Part{Signed{_}} Long{_}: {==}
    case Part{Signed{_}} Ones{_}: {==}
    case Part{Signed{_}} Small{_}: {==}
    case Part{Signed{_}} Flag{_}: {==}
    case Part{Unsigned{_}} Long{_}: {==}
    case Part{Unsigned{_}} Ones{_}: {==}
    case Part{Unsigned{_}} Small{_}: {==}
    case Part{Unsigned{_}} Flag{_}: {==}
    case Part{Header{_,_}} Long{_}: {==}
    case Part{Array{_,_,_,_,_}} Long{_}: {==}
    case Part{Header{_,_}} Ones{_}: {==}
    case Part{Array{_,_,_,_,_}} Ones{_}: {==}
    case Part{Header{_,_}} Small{_}: {==}
    case Part{Array{_,_,_,_,_}} Small{_}: {==}
    case Part{Header{_,_}} Flag{_}: {==}
    case Part{Array{_,_,_,_,_}} Flag{_}: {==}

def hold(+at: Nat, +k: Nat, +old: Value, out: Maybe<&2,Record>) ->
  {W.keep_field(at,k,slot(old),image(out)) == image(held(at,k,old,out)) : W.Slot}:
  match out:
    case None{}: {==}
    case Some{End{}}: {==}
    case Some{Field{_,_,_,_}}: {==}

def join(b: Bool, +ok: Bool, +new: Record, +out: Maybe<&2,Record>, +kept: W.Slot, +fresh: W.Slot,
         yes: {fresh == image(put(True{},ok,new,None{})) : W.Slot}, no: {kept == image(out) : W.Slot}) ->
  {Bool.pick(W.Slot,b,fresh,kept) == image(put(b,ok,new,out)) : W.Slot}:
  match b ok:
    case True{} True{}: yes
    case True{} False{}: yes
    case False{} True{}: no
    case False{} False{}: no

# Changing the description is exactly what the model does to its fields.
def written(r: Record, +at: Nat, +v: Scalar) ->
  {W.overwrite(writable(r),at,scalar(v),wide(v)) == image(change(r,at,v)) : W.Slot}:
  match r:
    case End{}: {==}
    case Field{+key,+k,+old,+rest}:
      +more = change(rest,at,v)
      join(Nat.is_eq(key,at),accepts(old,v),Field{key,k,Number{settled(old,v)},rest},held(key,k,old,more),
        W.keep_field(key,k,slot(old),W.overwrite(writable(rest),at,scalar(v),wide(v))),
        W.replace_field(slot(old),scalar(v),wide(v),key,k,writable(rest)),
        swap(key,k,old,v,rest),
        %Equal.sym(W.Slot,W.overwrite(writable(rest),at,scalar(v),wide(v)),image(more),written(rest,at,v)) :
          {W.keep_field(key,k,slot(old),_) == image(held(key,k,old,more)) : W.Slot}
        hold(key,k,old,more))

def left(a: Bool, +b: Bool, both: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: both

def right(a: Bool, +b: Bool, both: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a b:
    case True{} _: both
    case False{} True{}: {==}
    case False{} False{}: both

# Offset and width of every field. No two fields may overlap, which a
# concrete layout decides by computation.
def layout(r: Record) -> List<&2,Nat>:
  match r:
    case End{}: []
    case Field{at,_,v,rest}: at <> size(v) <> layout(rest)

def free(xs: List<&2,Nat>, +at: Nat, +n: Nat) -> Bool:
  match xs:
    case key <> size <> rest: Bool.and(F.apart(at,n,key,size),free(rest,at,n))
    case _: True{}

def disjoint(xs: List<&2,Nat>) -> Bool:
  match xs:
    case at <> n <> +rest: Bool.and(free(rest,at,n),disjoint(rest))
    case _: True{}

def clear(r: Record, +at: Nat, +n: Nat) -> Bool:
  free(layout(r),at,n)

def separate(r: Record) -> Bool:
  disjoint(layout(r))

def bound(x: Nat, y: Nat, z: Nat, a: {Nat.is_le(x,y) == True{} : Bool}, b: {Nat.is_le(y,z) == True{} : Bool}) ->
  {Nat.is_le(x,z) == True{} : Bool}:
  match x y z:
    case 0n _ +z: Equal.sym(Bool,True{},Nat.is_le(0n,z),G.zero(z))
    case 1n+ +i 0n +z: Empty.absurd({Nat.is_le(1n+i,z) == True{} : Bool},F.no(a))
    case 1n+ +i 1n+_ 0n: Empty.absurd({False{} == True{} : Bool},F.no(b))
    case 1n+i 1n+j 1n+k: bound(i,j,k,a,b)

def cancel(base: Nat, +a: Nat, +b: Nat) -> {Nat.is_le(Nat.add(base,a),Nat.add(base,b)) == Nat.is_le(a,b) : Bool}:
  match base:
    case 0n: {==}
    case 1n+k: cancel(k,a,b)

def moved(+base: Nat, +a: Nat, +x: Nat, +b: Nat, +y: Nat) ->
  {F.apart(Nat.add(base,a),x,Nat.add(base,b),y) == F.apart(a,x,b,y) : Bool}:
  %cancel(base,Nat.add(b,y),a) :
    {F.apart(Nat.add(base,a),x,Nat.add(base,b),y) == Bool.or(_,Nat.is_le(Nat.add(a,x),b)) : Bool}
  %cancel(base,Nat.add(a,x),b) :
    {F.apart(Nat.add(base,a),x,Nat.add(base,b),y) == Bool.or(Nat.is_le(Nat.add(base,Nat.add(b,y)),Nat.add(base,a)),_) : Bool}
  %B.associate(base,b,y) :
    {F.apart(Nat.add(base,a),x,Nat.add(base,b),y) ==
     Bool.or(Nat.is_le(_,Nat.add(base,a)),Nat.is_le(Nat.add(base,Nat.add(a,x)),Nat.add(base,b))) : Bool}
  %B.associate(base,a,x) :
    {F.apart(Nat.add(base,a),x,Nat.add(base,b),y) ==
     Bool.or(Nat.is_le(Nat.add(Nat.add(base,b),y),Nat.add(base,a)),Nat.is_le(_,Nat.add(base,b))) : Bool}
  {==}

def swapped(p: Bool, q: Bool) -> {Bool.or(p,q) == Bool.or(q,p) : Bool}:
  match p q:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def turned(+a: Nat, +x: Nat, +b: Nat, +y: Nat, ok: {F.apart(a,x,b,y) == True{} : Bool}) ->
  {F.apart(b,y,a,x) == True{} : Bool}:
  %swapped(Nat.is_le(Nat.add(b,y),a),Nat.is_le(Nat.add(a,x),b)) : {_ == True{} : Bool}
  ok

# Memory after storing a number at an offset of the record.
def patched(+base: Nat, +at: Nat, +v: Scalar, +memory: List<&2,Nat>) -> List<&2,Nat>:
  F.put(Nat.add(base,at),F.digits(width(v),number(v)),memory)

def away(+v: Scalar, +key: Nat, +n: Nat, +at: Nat, +base: Nat, ok: {F.apart(at,T.bytes(width(v)),key,n) == True{} : Bool}) ->
  {F.apart(Nat.add(base,at),T.bytes(width(v)),Nat.add(base,key),n) == True{} : Bool}:
  %Equal.sym(Bool,F.apart(Nat.add(base,at),T.bytes(width(v)),Nat.add(base,key),n),F.apart(at,T.bytes(width(v)),key,n),
      moved(base,at,T.bytes(width(v)),key,n)) : {_ == True{} : Bool}
  ok

def unmoved(+w: T.Width, +y: Nat, +v: Scalar, +key: Nat, +at: Nat, +base: Nat, +memory: List<&2,Nat>,
            ok: {F.apart(at,T.bytes(width(v)),key,T.bytes(w)) == True{} : Bool}, reads: Reads(w,y,Nat.add(base,key),memory)) ->
  Reads(w,y,Nat.add(base,key),patched(base,at,v,memory)):
  +b = Nat.add(base,key)
  +next = patched(base,at,v,memory)
  %Equal.sym(F.Access,F.load(w,b,next),F.load(w,b,memory),
      F.kept(w,b,width(v),Nat.add(base,at),number(v),memory,away(v,key,T.bytes(w),at,base,ok))) :
    {_ == F.Loaded{y} : F.Access}
  reads

def word_stays(+x: Nat, +d: Nat, +v: Scalar, +key: Nat, +at: Nat, +base: Nat, +memory: List<&2,Nat>,
               ok: {F.apart(at,T.bytes(width(v)),Nat.add(key,d),4n) == True{} : Bool},
               reads: Reads(T.Four{},x,Nat.add(Nat.add(base,key),d),memory)) ->
  Reads(T.Four{},x,Nat.add(Nat.add(base,key),d),patched(base,at,v,memory)):
  %Equal.sym(Nat,Nat.add(Nat.add(base,key),d),Nat.add(base,Nat.add(key,d)),B.associate(base,key,d)) :
    Reads(T.Four{},x,_,patched(base,at,v,memory))
  unmoved(T.Four{},x,v,Nat.add(key,d),at,base,memory,ok,
    %B.associate(base,key,d) : Reads(T.Four{},x,_,memory) reads)

def beyond(b: Nat, +d: Nat) -> {Nat.is_le(b,Nat.add(b,d)) == True{} : Bool}:
  match b:
    case 0n: Equal.sym(Bool,True{},Nat.is_le(0n,d),G.zero(d))
    case 1n+k: beyond(k,d)

def bothways(p: Bool, q: Bool, +x: Bool, +y: Bool, ok: {Bool.or(p,q) == True{} : Bool},
             first: {p == True{} : Bool} -> {x == True{} : Bool}, second: {q == True{} : Bool} -> {y == True{} : Bool}) ->
  {Bool.or(x,y) == True{} : Bool}:
  match p q:
    case True{} _:
      %Equal.sym(Bool,x,True{},first({==})) : {Bool.or(_,y) == True{} : Bool}
      {==}
    case False{} True{}:
      %Equal.sym(Bool,y,True{},second({==})) : {Bool.or(x,_) == True{} : Bool}
      swapped(x,True{})
    case False{} False{}: Empty.absurd({Bool.or(x,y) == True{} : Bool},F.no(ok))

# A range apart from a field is apart from every word inside the field.
def inner(+a: Nat, +x: Nat, +b: Nat, +n: Nat, +d: Nat, +within: {Nat.is_le(Nat.add(d,4n),n) == True{} : Bool},
          ok: {F.apart(a,x,b,n) == True{} : Bool}) -> {F.apart(a,x,Nat.add(b,d),4n) == True{} : Bool}:
  bothways(Nat.is_le(Nat.add(b,n),a),Nat.is_le(Nat.add(a,x),b),
    Nat.is_le(Nat.add(Nat.add(b,d),4n),a),Nat.is_le(Nat.add(a,x),Nat.add(b,d)),ok,
    p => %Equal.sym(Nat,Nat.add(Nat.add(b,d),4n),Nat.add(b,Nat.add(d,4n)),B.associate(b,d,4n)) : {Nat.is_le(_,a) == True{} : Bool}
         bound(Nat.add(b,Nat.add(d,4n)),Nat.add(b,n),a,
           %Equal.sym(Bool,Nat.is_le(Nat.add(b,Nat.add(d,4n)),Nat.add(b,n)),Nat.is_le(Nat.add(d,4n),n),
               cancel(b,Nat.add(d,4n),n)) : {_ == True{} : Bool}
           within,p),
    q => bound(Nat.add(a,x),b,Nat.add(b,d),q,beyond(b,d)))

def Within(ws: List<&2,Nat>, +n: Nat) -> Type:
  match ws:
    case d <> _ <> rest: {Nat.is_le(Nat.add(d,4n),n) == True{} : Bool} & Within(rest,n)
    case _: Unit

def contained(k: Opaque) -> Within(words(k),size(Other{k})):
  match k:
    case Packed{_}: ({==},({==},Unit{}))
    case Inline{_}: ({==},({==},({==},Unit{})))

def words_stay(ws: List<&2,Nat>, +n: Nat, +v: Scalar, +key: Nat, +at: Nat, +base: Nat, +memory: List<&2,Nat>,
               within: Within(ws,n), +ok: {F.apart(at,T.bytes(width(v)),key,n) == True{} : Bool},
               all: Words(ws,Nat.add(base,key),memory)) -> Words(ws,Nat.add(base,key),patched(base,at,v,memory)):
  match ws:
    case Nil{}: Unit{}
    case _ <> Nil{}: Unit{}
    case +d <> +x <> +rest:
      (here,next) = within
      (word,more) = all
      (fits,reads) = word
      ((fits,word_stays(x,d,v,key,at,base,memory,inner(at,T.bytes(width(v)),key,n,d,here,ok),reads)),
       words_stay(rest,n,v,key,at,base,memory,next,ok,more))

def stays(old: Value, +v: Scalar, +key: Nat, +at: Nat, +base: Nat, +memory: List<&2,Nat>,
          ok: {F.apart(at,T.bytes(width(v)),key,size(old)) == True{} : Bool}, here: Holds(old,Nat.add(base,key),memory)) ->
  Holds(old,Nat.add(base,key),patched(base,at,v,memory)):
  match old:
    case Number{+y}:
      (valid,reads) = here
      (valid,unmoved(width(y),number(y),v,key,at,base,memory,ok,reads))
    case Part{+y}:
      (valid,reads) = here
      (valid,unmoved(short(y),bits(y),v,key,at,base,memory,ok,reads))
    case Other{+k}:
      (inside,all) = here
      (%Equal.sym(Nat,S.count(patched(base,at,v,memory)),S.count(memory),
          F.size(Nat.add(base,at),F.digits(width(v),number(v)),memory)) :
        {Nat.is_le(Nat.add(Nat.add(base,key),size(Other{k})),_) == True{} : Bool}
       inside,
       words_stay(words(k),size(Other{k}),v,key,at,base,memory,contained(k),ok,all))

def others(r: Record, +v: Scalar, +at: Nat, +base: Nat, +memory: List<&2,Nat>,
           +ok: {clear(r,at,T.bytes(width(v))) == True{} : Bool}, all: Placed(r,base,memory)) ->
  Placed(r,base,patched(base,at,v,memory)):
  match r:
    case End{}: Unit{}
    case Field{+key,_,+old,+rest}:
      (here,there) = all
      +p = F.apart(at,T.bytes(width(v)),key,size(old))
      +q = clear(rest,at,T.bytes(width(v)))
      (stays(old,v,key,at,base,memory,left(p,q,ok),here),others(rest,v,at,base,memory,right(p,q,ok),there))

def widths(old: Value, v: Scalar, ok: {accepts(old,v) == True{} : Bool}) -> {size(old) == T.bytes(width(v)) : Nat}:
  match old v:
    case Number{Long{_}} Long{_}: {==}
    case Number{Long{_}} Ones{_}: {==}
    case Number{Long{_}} Small{_}: Empty.absurd({8n == 1n : Nat},F.no(ok))
    case Number{Long{_}} Flag{_}: Empty.absurd({8n == 1n : Nat},F.no(ok))
    case Number{Ones{_}} Long{_}: {==}
    case Number{Ones{_}} Ones{_}: {==}
    case Number{Ones{_}} Small{_}: Empty.absurd({8n == 1n : Nat},F.no(ok))
    case Number{Ones{_}} Flag{_}: Empty.absurd({8n == 1n : Nat},F.no(ok))
    case Number{Small{_}} Long{_}: Empty.absurd({1n == 8n : Nat},F.no(ok))
    case Number{Small{_}} Ones{_}: Empty.absurd({1n == 8n : Nat},F.no(ok))
    case Number{Small{_}} Small{_}: {==}
    case Number{Small{_}} Flag{_}: {==}
    case Number{Flag{_}} Long{_}: Empty.absurd({1n == 8n : Nat},F.no(ok))
    case Number{Flag{_}} Ones{_}: Empty.absurd({1n == 8n : Nat},F.no(ok))
    case Number{Flag{_}} Small{_}: {==}
    case Number{Flag{_}} Flag{_}: {==}
    case Other{Packed{Rows{_,_,_,_}}} Long{_}: {==}
    case Other{Packed{Rows{_,_,_,_}}} Ones{_}: {==}
    case Other{Packed{Rows{_,_,_,_}}} Small{_}: Empty.absurd({8n == 1n : Nat},F.no(ok))
    case Other{Packed{Rows{_,_,_,_}}} Flag{_}: Empty.absurd({8n == 1n : Nat},F.no(ok))
    case Other{Packed{Bytes{_,_,_}}} Long{_}: {==}
    case Other{Packed{Bytes{_,_,_}}} Ones{_}: {==}
    case Other{Packed{Bytes{_,_,_}}} Small{_}: Empty.absurd({8n == 1n : Nat},F.no(ok))
    case Other{Packed{Bytes{_,_,_}}} Flag{_}: Empty.absurd({8n == 1n : Nat},F.no(ok))
    case Other{Inline{_}} Long{_}: Empty.absurd({24n == 8n : Nat},F.no(ok))
    case Other{Inline{_}} Ones{_}: Empty.absurd({24n == 8n : Nat},F.no(ok))
    case Other{Inline{_}} Small{_}: Empty.absurd({24n == 1n : Nat},F.no(ok))
    case Other{Inline{_}} Flag{_}: Empty.absurd({24n == 1n : Nat},F.no(ok))
    case Part{Word{_}} Long{_}: Empty.absurd({4n == 8n : Nat},F.no(ok))
    case Part{Word{_}} Ones{_}: Empty.absurd({4n == 8n : Nat},F.no(ok))
    case Part{Word{_}} Small{_}: Empty.absurd({4n == 1n : Nat},F.no(ok))
    case Part{Word{_}} Flag{_}: Empty.absurd({4n == 1n : Nat},F.no(ok))
    case Part{Signed{_}} Long{_}: Empty.absurd({2n == 8n : Nat},F.no(ok))
    case Part{Signed{_}} Ones{_}: Empty.absurd({2n == 8n : Nat},F.no(ok))
    case Part{Signed{_}} Small{_}: Empty.absurd({2n == 1n : Nat},F.no(ok))
    case Part{Signed{_}} Flag{_}: Empty.absurd({2n == 1n : Nat},F.no(ok))
    case Part{Unsigned{_}} Long{_}: Empty.absurd({2n == 8n : Nat},F.no(ok))
    case Part{Unsigned{_}} Ones{_}: Empty.absurd({2n == 8n : Nat},F.no(ok))
    case Part{Unsigned{_}} Small{_}: Empty.absurd({2n == 1n : Nat},F.no(ok))
    case Part{Unsigned{_}} Flag{_}: Empty.absurd({2n == 1n : Nat},F.no(ok))
    case Part{Header{_,_}} Long{_}: Empty.absurd({4n == 8n : Nat},F.no(ok))
    case Part{Array{_,_,_,_,_}} Long{_}: Empty.absurd({4n == 8n : Nat},F.no(ok))
    case Part{Header{_,_}} Ones{_}: Empty.absurd({4n == 8n : Nat},F.no(ok))
    case Part{Array{_,_,_,_,_}} Ones{_}: Empty.absurd({4n == 8n : Nat},F.no(ok))
    case Part{Header{_,_}} Small{_}: Empty.absurd({4n == 1n : Nat},F.no(ok))
    case Part{Array{_,_,_,_,_}} Small{_}: Empty.absurd({4n == 1n : Nat},F.no(ok))
    case Part{Header{_,_}} Flag{_}: Empty.absurd({4n == 1n : Nat},F.no(ok))
    case Part{Array{_,_,_,_,_}} Flag{_}: Empty.absurd({4n == 1n : Nat},F.no(ok))

def trapped(a: F.Access) -> Type:
  match a:
    case F.Loaded{_}: Empty
    case F.Stored{_}: Empty
    case F.Trapped{}: Unit

# A successful load shows that the bytes are inside memory.
def inside(b: Bool, +x: Nat, +y: Nat, ok: {Bool.pick(F.Access,b,F.Loaded{x},F.Trapped{}) == F.Loaded{y} : F.Access}) ->
  {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool},%ok : trapped(_) Unit{})

def loads(+w: T.Width, +x: Nat, +a: Nat, +memory: List<&2,Nat>, ok: Reads(w,x,a,memory)) ->
  {F.fits(a,T.bytes(w),memory) == True{} : Bool}:
  inside(F.fits(a,T.bytes(w),memory),E.decode(F.bytes(a,T.bytes(w),memory)),x,ok)

def room(v: Value, +at: Nat, +memory: List<&2,Nat>, here: Holds(v,at,memory)) -> Inside(size(v),at,memory):
  match v:
    case Number{+x}:
      (valid,reads) = here
      loads(width(x),number(x),at,memory,reads)
    case Part{+x}:
      (valid,reads) = here
      loads(short(x),bits(x),at,memory,reads)
    case Other{_}:
      (inside,all) = here
      inside

# What a store must establish. None means that the model traps.
def Outcome(out: Maybe<&2,Record>, +v: Scalar, +at: Nat, +base: Nat, +memory: List<&2,Nat>) -> Type:
  match out:
    case None{}: Unit
    case Some{r}:
      {F.store(width(v),Nat.add(base,at),number(v),memory) == F.Stored{patched(base,at,v,memory)} : F.Access} &
      Placed(r,base,patched(base,at,v,memory))

def Far(out: Maybe<&2,Record>, +v: Scalar, +at: Nat, +key: Nat, +n: Nat) -> Type:
  match out:
    case None{}: Unit
    case Some{_}: {F.apart(at,T.bytes(width(v)),key,n) == True{} : Bool}

def far_put(b: Bool, ok: Bool, +new: Record, +out: Maybe<&2,Record>, +v: Scalar, +at: Nat, +key: Nat, +n: Nat,
            yes: {b == True{} : Bool} -> {ok == True{} : Bool} -> {F.apart(at,T.bytes(width(v)),key,n) == True{} : Bool},
            no: Far(out,v,at,key,n)) -> Far(put(b,ok,new,out),v,at,key,n):
  match b ok:
    case True{} True{}: yes({==},{==})
    case True{} False{}: Unit{}
    case False{} True{}: no
    case False{} False{}: no

def far_held(+k2: Nat, +o: Nat, +old: Value, out: Maybe<&2,Record>, +v: Scalar, +at: Nat, +key: Nat, +n: Nat,
             ok: Far(out,v,at,key,n)) -> Far(held(k2,o,old,out),v,at,key,n):
  match out:
    case None{}: Unit{}
    case Some{End{}}: Unit{}
    case Some{Field{_,_,_,_}}: ok

def met(+k2: Nat, +at: Nat, +old: Value, +v: Scalar, +key: Nat, +n: Nat, same: {k2 == at : Nat},
        sized: {size(old) == T.bytes(width(v)) : Nat},
        ok: {F.apart(key,n,k2,size(old)) == True{} : Bool}) ->
  {F.apart(at,T.bytes(width(v)),key,n) == True{} : Bool}:
  %same : {F.apart(_,T.bytes(width(v)),key,n) == True{} : Bool}
  %sized : {F.apart(k2,_,key,n) == True{} : Bool}
  turned(key,n,k2,size(old),ok)

# A field that a store can reach is disjoint from the ones before it.
def far(r: Record, +v: Scalar, +at: Nat, +key: Nat, +n: Nat, +ok: {clear(r,key,n) == True{} : Bool}) ->
  Far(change(r,at,v),v,at,key,n):
  match r:
    case End{}: Unit{}
    case Field{+k2,+o,+old,+rest}:
      +p = F.apart(key,n,k2,size(old))
      +q = clear(rest,key,n)
      far_put(Nat.is_eq(k2,at),accepts(old,v),Field{k2,o,Number{settled(old,v)},rest},held(k2,o,old,change(rest,at,v)),v,at,key,n,
        same => fine => met(k2,at,old,v,key,n,equal(k2,at,same),widths(old,v,fine),left(p,q,ok)),
        far_held(k2,o,old,change(rest,at,v),v,at,key,n,far(rest,v,at,key,n,right(p,q,ok))))

def store_held(+key: Nat, +k: Nat, +old: Value, out: Maybe<&2,Record>, +v: Scalar, +at: Nat, +base: Nat, +memory: List<&2,Nat>,
               here: Holds(old,Nat.add(base,key),memory), away: Far(out,v,at,key,size(old)),
               ok: Outcome(out,v,at,base,memory)) -> Outcome(held(key,k,old,out),v,at,base,memory):
  match out:
    case None{}: Unit{}
    case Some{End{}}: Unit{}
    case Some{Field{_,_,_,_}}:
      (fit,rest) = ok
      (fit,(stays(old,v,key,at,base,memory,away,here),rest))

def fresh(+v: Scalar, +at: Nat, +base: Nat, +memory: List<&2,Nat>, valid: Valid(v),
          fit: Inside(T.bytes(width(v)),Nat.add(base,at),memory)) ->
  Holds(Number{v},Nat.add(base,at),patched(base,at,v,memory)):
  (+exact,full) = valid
  ((exact,full),
    %exact : {F.load(width(v),Nat.add(base,at),patched(base,at,v,memory)) == F.Loaded{_} : F.Access}
    F.back(width(v),Nat.add(base,at),number(v),memory,fit))

# The bytes of a flag are the bytes of its number.
def settle(old: Value, v: Scalar, +at: Nat, +memory: List<&2,Nat>, here: Holds(Number{v},at,memory)) ->
  Holds(Number{settled(old,v)},at,memory):
  match old v:
    case _ Long{_}: here
    case _ Ones{_}: here
    case _ Small{_}: here
    case Number{Long{_}} Flag{_}: here
    case Number{Ones{_}} Flag{_}: here
    case Number{Small{_}} Flag{_}: here
    case Number{Flag{_}} Flag{_}: here
    case Part{_} Flag{_}: here
    case Other{_} Flag{_}: here

def hit(+key: Nat, +k: Nat, +old: Value, +v: Scalar, +rest: Record, +at: Nat, +base: Nat, +memory: List<&2,Nat>,
        same: {key == at : Nat}, +fine: {accepts(old,v) == True{} : Bool}, valid: Valid(v),
        apart: {clear(rest,key,size(old)) == True{} : Bool},
        here: Holds(old,Nat.add(base,key),memory), there: Placed(rest,base,memory)) ->
  Outcome(Some{Field{key,k,Number{settled(old,v)},rest}},v,at,base,memory):
  %same : Outcome(Some{Field{key,k,Number{settled(old,v)},rest}},v,_,base,memory)
  +a = Nat.add(base,key)
  +fit : {F.fits(a,T.bytes(width(v)),memory) == True{} : Bool} =
    %widths(old,v,fine) : {F.fits(a,_,memory) == True{} : Bool}
    room(old,a,memory,here)
  (F.choose(F.Stored{patched(base,key,v,memory)},F.fits(a,T.bytes(width(v)),memory),fit),
    (settle(old,v,Nat.add(base,key),patched(base,key,v,memory),fresh(v,key,base,memory,valid,fit)),
     others(rest,v,key,base,memory,%widths(old,v,fine) : {clear(rest,key,_) == True{} : Bool} apart,there)))

def chosen(b: Bool, ok: Bool, +key: Nat, +k: Nat, +old: Value, +v: Scalar, +rest: Record, +at: Nat, +base: Nat,
           +memory: List<&2,Nat>, +out: Maybe<&2,Record>, same: {b == True{} : Bool} -> {key == at : Nat},
           fine: {accepts(old,v) == ok : Bool}, valid: Valid(v),
           apart: {clear(rest,key,size(old)) == True{} : Bool}, away: Far(out,v,at,key,size(old)),
           here: Holds(old,Nat.add(base,key),memory), there: Placed(rest,base,memory),
           next: Valid(v) -> Placed(rest,base,memory) -> Outcome(out,v,at,base,memory)) ->
  Outcome(put(b,ok,Field{key,k,Number{settled(old,v)},rest},held(key,k,old,out)),v,at,base,memory):
  match b ok:
    case True{} True{}: hit(key,k,old,v,rest,at,base,memory,same({==}),fine,valid,apart,here,there)
    case True{} False{}: Unit{}
    case False{} True{}: store_held(key,k,old,out,v,at,base,memory,here,away,next(valid,there))
    case False{} False{}: store_held(key,k,old,out,v,at,base,memory,here,away,next(valid,there))

# If the model accepts a store, the bytes are inside memory, and storing
# them gives the bytes of the model's new record.
def store(r: Record, +v: Scalar, +at: Nat, +base: Nat, +memory: List<&2,Nat>, valid: Valid(v),
          +ok: {separate(r) == True{} : Bool}, all: Placed(r,base,memory)) -> Outcome(change(r,at,v),v,at,base,memory):
  match r:
    case End{}: Unit{}
    case Field{+key,+k,+old,+rest}:
      (here,there) = all
      +p = clear(rest,key,size(old))
      +q = separate(rest)
      chosen(Nat.is_eq(key,at),accepts(old,v),key,k,old,v,rest,at,base,memory,change(rest,at,v),
        same => equal(key,at,same),{==},valid,left(p,q,ok),
        far(rest,v,at,key,size(old),left(p,q,ok)),here,there,
        good => more => store(rest,v,at,base,memory,good,right(p,q,ok),more))

# The next record is laid out like the old one, so the laws apply again.
# A stored -1 is the exception: the model can't load or replace it.
def Alike(out: Maybe<&2,Record>, +xs: List<&2,Nat>) -> Type:
  match out:
    case None{}: Unit
    case Some{r}: {layout(r) == xs : List<&2,Nat>}

def alike_put(b: Bool, ok: Bool, +at: Nat, +k: Nat, +old: Value, +v: Scalar, +rest: Record, out: Maybe<&2,Record>,
              fine: {accepts(old,v) == ok : Bool}, next: Alike(out,layout(rest))) ->
  Alike(put(b,ok,Field{at,k,Number{settled(old,v)},rest},held(at,k,old,out)),at <> size(old) <> layout(rest)):
  match b ok out:
    case True{} True{} _:
      %settled_width(old,v) : {at <> T.bytes(_) <> layout(rest) == at <> size(old) <> layout(rest) : List<&2,Nat>}
      %widths(old,v,fine) : {at <> _ <> layout(rest) == at <> size(old) <> layout(rest) : List<&2,Nat>}
      {==}
    case True{} False{} _: Unit{}
    case False{} _ None{}: Unit{}
    case False{} _ Some{End{}}: Unit{}
    case False{} _ Some{Field{+a,+c,+x,+more}}:
      %next : {at <> size(old) <> layout(Field{a,c,x,more}) == at <> size(old) <> _ : List<&2,Nat>}
      {==}

def alike(r: Record, +at: Nat, +v: Scalar) -> Alike(change(r,at,v),layout(r)):
  match r:
    case End{}: Unit{}
    case Field{+key,+k,+old,+rest}:
      alike_put(Nat.is_eq(key,at),accepts(old,v),key,k,old,v,rest,change(rest,at,v),{==},alike(rest,at,v))

def extended(+w: T.Width, +x: Nat, +at: Nat, +memory: List<&2,Nat>, +more: List<&2,Nat>,
             +reads: {F.load(w,at,memory) == F.Loaded{x} : F.Access}) -> Reads(w,x,at,S.concat(memory,more)):
  %Equal.sym(F.Access,F.load(w,at,S.concat(memory,more)),F.load(w,at,memory),
      F.grown(w,at,memory,more,loads(w,x,at,memory,reads))) : {_ == F.Loaded{x} : F.Access}
  reads

def words_longer(ws: List<&2,Nat>, +at: Nat, +memory: List<&2,Nat>, +more: List<&2,Nat>, all: Words(ws,at,memory)) ->
  Words(ws,at,S.concat(memory,more)):
  match ws:
    case Nil{}: Unit{}
    case _ <> Nil{}: Unit{}
    case +d <> +x <> +rest:
      (word,next) = all
      (fits,reads) = word
      ((fits,extended(T.Four{},x,Nat.add(at,d),memory,more,reads)),words_longer(rest,at,memory,more,next))

def longer(v: Value, +at: Nat, +memory: List<&2,Nat>, +more: List<&2,Nat>, here: Holds(v,at,memory)) ->
  Holds(v,at,S.concat(memory,more)):
  match v:
    case Number{+x}:
      (valid,reads) = here
      (valid,extended(width(x),number(x),at,memory,more,reads))
    case Part{+x}:
      (valid,reads) = here
      (valid,extended(short(x),bits(x),at,memory,more,reads))
    case Other{+k}:
      (inside,all) = here
      (F.longer(Nat.add(at,size(Other{k})),memory,more,inside),words_longer(words(k),at,memory,more,all))

# A record is still there after memory grows.
def grow(r: Record, +base: Nat, +memory: List<&2,Nat>, +more: List<&2,Nat>, all: Placed(r,base,memory)) ->
  Placed(r,base,S.concat(memory,more)):
  match r:
    case End{}: Unit{}
    case Field{+at,_,+v,+rest}:
      (here,there) = all
      (longer(v,Nat.add(base,at),memory,more,here),grow(rest,base,memory,more,there))

def flow(out: Maybe<&2,Record>, ls: W.Locals, s: W.Stack, sp: W.Slot) -> W.Flow:
  match out:
    case None{}: W.Trap{}
    case Some{End{}}: W.Trap{}
    case Some{Field{at,k,v,rest}}: W.Run{ls,s,W.Editing{sp,writable(Field{at,k,v,rest})}}

def finish(out: Maybe<&2,Record>, +ls: W.Locals, +s: W.Stack, +sp: W.Slot) ->
  {W.stored(image(out),sp,ls,s) == flow(out,ls,s,sp) : W.Flow}:
  match out:
    case None{}: {==}
    case Some{End{}}: {==}
    case Some{Field{_,_,_,_}}: {==}

def save(wide: Bool) -> W.Instr:
  match wide:
    case True{}: W.Store64{}
    case False{}: W.StoreByte{}

def wrote(+r: Record, +v: Scalar, +at: Nat, +ls: W.Locals, +s: W.Stack, +sp: W.Slot) ->
  {W.stored(W.overwrite(writable(r),at,scalar(v),wide(v)),sp,ls,s) == flow(change(r,at,v),ls,s,sp) : W.Flow}:
  %Equal.sym(W.Slot,W.overwrite(writable(r),at,scalar(v),wide(v)),image(change(r,at,v)),written(r,at,v)) :
    {W.stored(_,sp,ls,s) == flow(change(r,at,v),ls,s,sp) : W.Flow}
  finish(change(r,at,v),ls,s,sp)

# The actual step of the model for a store through a pointer to the
# record. store says what this does to the bytes.
def Write(+r: Record, +v: Scalar, +at: Nat, +ptr: Nat, +old: W.Slot, +ls: W.Locals, +s: W.Stack, +sp: W.Slot, +m: Nat) -> Type:
  {W.step(save(wide(v)),W.Push{scalar(v),W.Push{W.Mutable{ptr,at,old},s}},ls,W.Editing{sp,writable(r)},m) ==
   flow(change(r,at,v),ls,s,sp) : W.Flow}

def write(+r: Record, v: Scalar, +at: Nat, +ptr: Nat, +old: W.Slot, +ls: W.Locals, +s: W.Stack, +sp: W.Slot, +m: Nat) ->
  Write(r,v,at,ptr,old,ls,s,sp,m):
  match v:
    case Long{+x}: wrote(r,Long{x},at,ls,s,sp)
    case Ones{+x}: wrote(r,Ones{x},at,ls,s,sp)
    case Small{+x}: wrote(r,Small{x},at,ls,s,sp)
    case Flag{+b}: wrote(r,Flag{b},at,ls,s,sp)

# The same stores with a static offset. An offset of eight has its own
# instruction for words.
def WriteField(+r: Record, +v: Scalar, +off: W.Immediate, +at: Nat, +ptr: Nat, +old: W.Slot, +ls: W.Locals, +s: W.Stack,
               +sp: W.Slot, +m: Nat) -> Type:
  {W.step(W.StoreField{wide(v),off},W.Push{scalar(v),W.Push{W.Mutable{ptr,at,old},s}},ls,W.Editing{sp,writable(r)},m) ==
   flow(change(r,Nat.add(at,W.number(off)),v),ls,s,sp) : W.Flow}

def write_field(+r: Record, v: Scalar, +off: W.Immediate, +at: Nat, +ptr: Nat, +old: W.Slot, +ls: W.Locals, +s: W.Stack,
                +sp: W.Slot, +m: Nat) -> WriteField(r,v,off,at,ptr,old,ls,s,sp,m):
  match v:
    case Long{+x}: wrote(r,Long{x},Nat.add(at,W.number(off)),ls,s,sp)
    case Ones{+x}: wrote(r,Ones{x},Nat.add(at,W.number(off)),ls,s,sp)
    case Small{+x}: wrote(r,Small{x},Nat.add(at,W.number(off)),ls,s,sp)
    case Flag{+b}: wrote(r,Flag{b},Nat.add(at,W.number(off)),ls,s,sp)

def WriteNext(+r: Record, +v: Scalar, +at: Nat, +ptr: Nat, +old: W.Slot, +ls: W.Locals, +s: W.Stack, +sp: W.Slot,
              +m: Nat) -> Type:
  {W.step(W.StoreNext64{},W.Push{scalar(v),W.Push{W.Mutable{ptr,at,old},s}},ls,W.Editing{sp,writable(r)},m) ==
   flow(change(r,Nat.add(at,8n),v),ls,s,sp) : W.Flow}

def write_next(+r: Record, v: Scalar, +word: {wide(v) == True{} : Bool}, +at: Nat, +ptr: Nat, +old: W.Slot, +ls: W.Locals,
               +s: W.Stack, +sp: W.Slot, +m: Nat) -> WriteNext(r,v,at,ptr,old,ls,s,sp,m):
  match v:
    case Long{+x}: wrote(r,Long{x},Nat.add(at,8n),ls,s,sp)
    case Ones{+x}: wrote(r,Ones{x},Nat.add(at,8n),ls,s,sp)
    case Small{+x}: Empty.absurd(WriteNext(r,Small{x},at,ptr,old,ls,s,sp,m),F.no(word))
    case Flag{+b}: Empty.absurd(WriteNext(r,Flag{b},at,ptr,old,ls,s,sp,m),F.no(word))
