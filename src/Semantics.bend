import Base
import ./Signed.bend as Z
import ./Bits.bend as B

# Keep masks and powers of two compact during construction. A checked field
# conversion can still fault before any change to the table.
type Cell is Data:
  Scalar{value: Nat}
  Ones{width: Nat}
  PowerCell{bits: Nat}
  NegativePower{bits: Nat}

# Loaded words are unsigned magnitudes. A borrowed view keeps the original
# buffer, an offset relative to its start, and a count of accessible bytes.
type Atom is Data:
  Bit{value: Bool}
  Word{value: Nat}
  # Compact i64 bit pattern for a constant of the form -2^n or 2^n - 1.
  Limit{negative: Bool, bits: Nat}
  Power{bits: Nat}
  Flags{bits: List<&2,Bool>}
  Int{width: Nat, bits: Nat}
  Float{width: Nat, bits: Nat}
  View{offset: Nat, size: Nat, buffer: List<&2, Nat>}
  Pair{first: Atom, second: Atom}
  Buffer{prefix: List<&2, Nat>, appended: List<&2, Nat>}
  # A finite row maps declaration ordinals to scalar bit patterns.
  # Trailing zero fields may be omitted. An absent row always faults.
  Table{rows: List<&2, List<&2, Nat>>}
  # A local read-only row holds the scalar fields at the binding site.
  Row{cells: List<&2,Nat>}
  PendingRow{cells: List<&2,Cell>}
  EmptyRecord{}
  Field{ordinal: Nat, value: Atom, rest: Atom}

type Value is Data:
  Fault{}
  Good{value: Atom}

def word(n: Nat) -> Value:
  Good{Word{n}}

# Turn an arbitrary natural parameter into the 64-bit pattern supplied
# at a word-valued ABI boundary.
def bits64(x: Nat) -> Nat:
  B.low(64n,x)

def word64(x: Nat) -> Value:
  word(bits64(x))

def bits32(x: Nat) -> Nat:
  B.low(32n,x)

def word32(x: Nat) -> Value:
  word(bits32(x))

def boundary(negative: Bool, bits: Nat) -> Value:
  Good{Limit{negative, bits}}

# Retain a large unsigned 32-bit literal as seven-bit payloads.
def literal32(groups: List<&2,Nat>) -> Value:
  Good{Flags{B.expand(groups,32n)}}

def widen_unsigned(v: Value) -> Value:
  match v:
    case Good{Flags{bits}}:
      word(B.value(bits))
    case Good{Word{x}}:
      word(x)
    case _:
      Fault{}

def magnitude(groups: List<&2,Nat>) -> Value:
  Good{Flags{B.expand(groups,64n)}}

def power(bits: Nat) -> Value:
  Good{Power{bits}}

# Decode the compact literal without changing a dynamic value. Keeping
# it symbolic until this point avoids a unary expansion of 2^64 - 1.
def decoded(value: Value) -> Value:
  match value:
    case Good{Limit{sign, bits}}:
      word(B.boundary(sign, bits))
    case Good{Power{bits}}:
      word(Z.weight(bits))
    case Good{Flags{bits}}:
      word(B.value(bits))
    case other:
      other

def bit(b: Bool) -> Value:
  Good{Bit{b}}

def count(data: List<&2, Nat>) -> Nat:
  match data:
    case Nil{}:
      0n
    case h <> t:
      1n+count(t)

def view(+data: List<&2, Nat>) -> Value:
  Good{View{0n, count(data), data}}

# Length-only signatures supply a size but no readable backing store.
def extent(size: Nat) -> Value:
  Good{View{0n, size, Nil{}}}

# Strict primitives inspect both operands before returning a result.
def apply(~op: Atom -> Atom -> Value, first: Value, second: Value) -> Value:
  match first second:
    case Good{a} Good{b}:
      op(a, b)
    case _ _:
      Fault{}

# Only fields used by the body or a callee need a value. The keys
# here are declaration ordinals, independent of byte layout.
def blank() -> Value:
  Good{EmptyRecord{}}

def put(ordinal: Nat, value: Value, record: Value) -> Value:
  match value record:
    case Good{v} Good{r}:
      Good{Field{ordinal, v, r}}
    case _ _:
      Fault{}

# Split the post-state at the initial length. The prefix is retained
# verbatim and appended bytes are in increasing address order.
def buffer(data: List<&2, Nat>) -> Value:
  Good{Buffer{data, Nil{}}}

# The growth profile observes Buffer entries in scalar elements. A negative
# signed request leaves the original prefix untouched.
def requested(+t: Nat) -> Nat:
  Bool.pick(Nat,Z.high(63n,t),0n,t)

def shortfall(n: Nat, target: Nat) -> Nat:
  match n target:
    case _ 0n: 0n
    case 0n 1n+t: 1n+t
    case 1n+m 1n+t: shortfall(m,t)

def zero_rows(n: Nat) -> List<&2,Nat>:
  match n:
    case 0n: Nil{}
    case 1n+k: 0n <> zero_rows(k)

def grow_scalar(array: Value, target: Value) -> Value:
  match array target:
    case Good{Buffer{+xs,Nil{}}} Good{Word{t}}:
      Good{Buffer{xs,zero_rows(shortfall(count(xs),requested(t)))}}
    case _ _: Fault{}

def append(xs: List<&2, Nat>, x: Nat) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      x <> Nil{}
    case a <> tail:
      a <> append(tail, x)

def push(out: Atom, value: Atom) -> Value:
  match out value:
    case Buffer{prefix, xs} Word{x}:
      Good{Buffer{prefix, append(xs, x)}}
    case _ _:
      Fault{}

# Fresh fixed byte arrays have no incoming prefix. Appending one
# copies its contents by value, retaining the caller's prefix.
def concat(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      ys
    case a <> tail:
      a <> concat(tail, ys)

# The whole buffer. Nothing written leaves the prefix as it was.
def joined(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  match ys:
    case Nil{}:
      xs
    case y <> more:
      concat(xs, y <> more)

# Close a buffer for writing. A later length or append sees one list.
def settle(out: Value) -> Value:
  match out:
    case Good{Buffer{xs, ys}}:
      Good{Buffer{joined(xs, ys), Nil{}}}
    case _:
      Fault{}

def within(ok: Bool, result: Value) -> Value:
  match ok:
    case True{}:
      result
    case False{}:
      Fault{}

def splice(out: Atom, bytes: Atom) -> Value:
  match out bytes:
    case Buffer{prefix, xs} Buffer{Nil{}, ys}:
      Good{Buffer{prefix, concat(xs, ys)}}
    case Buffer{prefix, xs} View{0n, size, +ys}:
      # Only a whole input slice can be appended in this fragment.
      within(Nat.is_eq(size,count(ys)), Good{Buffer{prefix, concat(xs,ys)}})
    case _ _:
      Fault{}

def unsigned(v: Value) -> Value:
  match v:
    case Good{Int{width, x}}:
      word(x)
    case _:
      Fault{}

def scalar(value: Atom) -> Maybe<&2,Nat>:
  match value:
    case Word{x}: Some{x}
    case _: None{}

def narrowed(unchecked: Bool, width: Atom, value: Maybe<&2,Nat>) -> Value:
  match unchecked width value:
    case True{} Word{n} Some{x}:
      word(B.low(n,x))
    case False{} Word{n} Some{+x}:
      within(Bool.not(Z.high(n,x)),word(x))
    case _ _ _:
      Fault{}

def truncate32(bits: List<&2,Bool>) -> Value:
  Good{Flags{B.truncate(32n,bits)}}

# Byte-sized results use the same scalar representation as a byte cast.
# A larger halfword stays compact, zero-extended to the Wasm slot width.
def half_result(small: Bool,low: List<&2,Bool>) -> Value:
  match small:
    case True{}: word(B.value(low))
    case False{}: truncate32(low)

def half_pattern(bits: List<&2,Bool>) -> Value:
  +low = B.truncate(16n,bits)
  half_result(B.matches(B.skip(8n,low),0n),low)

def compact_narrow(value: Atom, width: Atom) -> Value:
  match value width:
    case Limit{sign,k} Word{32n}: truncate32(B.endpoint(sign,k))
    case Power{k} Word{32n}: truncate32(B.unit64(k))
    case Flags{bits} Word{32n}: truncate32(bits)
    # Shift counts keep just the low three, five or six bits. Decode
    # after truncation, even for a sign-extended negative constant.
    case Flags{bits} Word{3n}: word(B.value(B.truncate(3n,bits)))
    case Flags{bits} Word{5n}: word(B.value(B.truncate(5n,bits)))
    case Flags{bits} Word{6n}: word(B.value(B.truncate(6n,bits)))
    case Flags{bits} Word{8n}: word(B.value(B.truncate(8n,bits)))
    case Flags{bits} Word{16n}: half_pattern(bits)
    case _ _: Fault{}

def narrow_or(a: Maybe<&2,Nat>,width: Atom,value: Atom) -> Value:
  match a:
    case Some{x}: narrowed(True{},width,Some{x})
    case None{}: compact_narrow(value,width)

def narrow(width: Atom, value: Atom) -> Value:
  +value = value
  narrow_or(scalar(value),width,value)

def shr(value: Atom, count: Atom) -> Value:
  match value count:
    case Word{x} Word{n}:
      word(B.high(n, x))
    case _ _:
      Fault{}

# Arithmetic i64 shift by an in-range constant. Replicate the sign bit
# in the vacated high positions and keep the remaining low positions.
def signed_shift(+x: Nat, +n: Nat) -> Nat:
  B.fill(Z.high(63n,x),Nat.sub(64n,n),n,B.high(n,x))

def shifted_flags(+bits: List<&2,Bool>,+n: Nat) -> Value:
  within(Nat.is_lt(n,64n),Good{Flags{B.pad(64n,B.at(63n,bits),B.skip(n,bits))}})

def shr_signed(value: Atom, count: Atom) -> Value:
  match value count:
    case Word{x} Word{n}:
      word(signed_shift(x,n))
    # Shifting 2^k - 1 right by n leaves 2^(k - n) - 1, or zero. The
    # pattern for k = 64 is -1, which an arithmetic shift preserves.
    case Limit{False{},k} Word{n}:
      +n = n
      +k = k
      within(Bool.and(Nat.is_lt(n,64n),Nat.is_lt(k,64n)),Good{Limit{False{},Nat.sub(k,n)}})
    case Limit{sign,k} Word{n}: shifted_flags(B.endpoint(sign,k),n)
    case Power{k} Word{n}: shifted_flags(B.unit64(k),n)
    case Flags{bits} Word{n}: shifted_flags(bits,n)
    case _ _:
      Fault{}

def table(rows: List<&2, List<&2, Nat>>) -> Value:
  Good{Table{rows}}

# Logical effect of appending one initialized row. This describes the
# successful path only. Physical storage and exhaustion belong to Wasm.
def extend_rows(xs: List<&2,List<&2,Nat>>, row: List<&2,Nat>) -> List<&2,List<&2,Nat>>:
  match xs:
    case Nil{}: row <> Nil{}
    case head <> tail: head <> extend_rows(tail,row)

def materialize(cells: List<&2,Cell>) -> List<&2,Nat>:
  match cells:
    case Nil{}: Nil{}
    case Scalar{x} <> t: x <> materialize(t)
    case Ones{width} <> t: Z.mask(width) <> materialize(t)
    case PowerCell{bits} <> t: Z.weight(bits) <> materialize(t)
    case NegativePower{bits} <> t: B.boundary(True{},bits) <> materialize(t)

# Delay normalization of large constants until the insertion point.
# RowPush.materialized proves this equals extending with the decoded row.
def extend_cells(xs: List<&2,List<&2,Nat>>, cells: List<&2,Cell>) -> List<&2,List<&2,Nat>>:
  match xs:
    case Nil{}: materialize(cells) <> Nil{}
    case head <> tail: head <> extend_cells(tail,cells)

def push_row(out: Atom, item: Atom) -> Value:
  match out item:
    case Table{xs} Row{row}: table(extend_rows(xs,row))
    case Table{xs} PendingRow{cells}: table(extend_cells(xs,cells))
    case _ _: Fault{}

# Every row but the last one of a list that has at least one.
def front(tail: List<&2,List<&2,Nat>>, head: List<&2,Nat>) -> List<&2,List<&2,Nat>>:
  match tail:
    case Nil{}: Nil{}
    case next <> rest: head <> front(rest,next)

# Remove the last row. The compiled code stops when there is none.
def drop_row(out: Value) -> Value:
  match out:
    case Good{Table{head <> tail}}: table(front(tail,head))
    case _: Fault{}

# The compact form of -1 as a 32-bit word. Other words that are only known
# bit by bit are not stored.
def all_set(n: Nat, bits: List<&2,Bool>) -> Bool:
  match n bits:
    case 0n Nil{}: True{}
    case 1n+k True{} <> rest: all_set(k,rest)
    case _ _: False{}

def row_cell(value: Atom, rest: Atom) -> Value:
  match value rest:
    case Word{x} PendingRow{xs}: Good{PendingRow{Scalar{x} <> xs}}
    case Limit{False{},width} PendingRow{xs}: Good{PendingRow{Ones{width} <> xs}}
    # Minus one is all ones.
    case Limit{True{},0n} PendingRow{xs}: Good{PendingRow{Ones{64n} <> xs}}
    # Keep other negative powers of two compact until the row is needed.
    case Limit{True{},bits} PendingRow{xs}: Good{PendingRow{NegativePower{bits} <> xs}}
    case Flags{bits} PendingRow{xs}: within(all_set(32n,bits),Good{PendingRow{Ones{32n} <> xs}})
    case _ _: Fault{}

# Columns are declaration ordinals checked by the projection. A short
# logical row omits trailing zeros, so fill those before setting a cell.
def set_cell(xs: List<&2,Nat>, column: Nat, value: Nat) -> List<&2,Nat>:
  match xs column:
    case Nil{} 0n: value <> Nil{}
    case Nil{} 1n+n: 0n <> set_cell(Nil{},n,value)
    case h <> t 0n: value <> t
    case h <> t 1n+n: h <> set_cell(t,n,value)

def prepend_row(head: List<&2,Nat>, rest: Value) -> Value:
  match rest:
    case Good{Table{xs}}: table(head <> xs)
    case _: Fault{}

# A cell write at an address whose bounds have already been checked.
# ListLinks.edit relates this total operation to a checked assignment.
def replaced(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat, v: Nat) -> List<&2,List<&2,Nat>>:
  match xs i:
    case Nil{} _: Nil{}
    case h <> t 0n: set_cell(h,k,v) <> t
    case h <> t 1n+n: h <> replaced(t,n,k,v)

# The number that a compact constant stands for.
def compact_word(v: Atom) -> Nat:
  match v:
    case Word{x}: x
    case Limit{sign,bits}: B.boundary(sign,bits)
    case Power{bits}: Z.weight(bits)
    case Flags{bits}: B.value(bits)
    case _: 0n

# The same write for a constant such as -1. A comparison of two tables
# then compares the constants in their compact form.
def replaced_by(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat, v: Atom) -> List<&2,List<&2,Nat>>:
  match xs i:
    case Nil{} _: Nil{}
    case h <> t 0n: set_cell(h,k,compact_word(v)) <> t
    case h <> t 1n+n: h <> replaced_by(t,n,k,v)

# Revising an absent row faults. The saved index may refer to a row
# before the most recent append when the RHS calls another constructor.
def set_row(xs: List<&2,List<&2,Nat>>, index: Nat, column: Nat, value: Nat) -> Value:
  match xs index:
    case Nil{} _: Fault{}
    case h <> t 0n: table(set_cell(h,column,value) <> t)
    case h <> t 1n+n: prepend_row(h,set_row(t,n,column,value))

# An absent row faults here as well.
def set_constant(xs: List<&2,List<&2,Nat>>, index: Nat, column: Nat, value: Atom) -> Value:
  match xs index:
    case Nil{} _: Fault{}
    case h <> t 0n: table(set_cell(h,column,compact_word(value)) <> t)
    case h <> t 1n+n: prepend_row(h,set_constant(t,n,column,value))

def set_word(xs: List<&2,List<&2,Nat>>, index: Nat, column: Nat, value: Value) -> Value:
  match value:
    case Good{Word{x}}: set_row(xs,index,column,x)
    # A pair with zero marks a constant that keeps its compact form.
    case Good{Pair{Flags{bits},Word{0n}}}: set_constant(xs,index,column,Flags{bits})
    case Good{Pair{Limit{sign,bits},Word{0n}}}: set_constant(xs,index,column,Limit{sign,bits})
    case _: Fault{}

# Replace a whole row, one column at a time. As with a single column, an
# absent row faults.
def put_cell(table: Value, index: Nat, column: Nat, value: Nat) -> Value:
  match table:
    case Good{Table{xs}}: set_row(xs,index,column,value)
    case _: Fault{}

def put_cells(row: List<&2,Nat>, table: Value, +index: Nat, +column: Nat) -> Value:
  match row:
    case Nil{}: table
    case x <> rest: put_cells(rest,put_cell(table,index,column,x),index,1n+column)

def put_row(xs: List<&2,List<&2,Nat>>, +index: Nat, row: List<&2,Nat>) -> Value:
  put_cells(row,table(xs),index,0n)

# The number stored for a word of all ones. No store into an empty table
# succeeds, so that case is arbitrary. Taking the table as an argument
# stops a symbolic store from ever expanding 2^64 - 1 in unary.
def ones_in(xs: List<&2,List<&2,Nat>>, width: Nat) -> Nat:
  match xs:
    case Nil{}: 0n
    case row <> rest: Z.mask(width)

def all_ones(xs: List<&2,List<&2,Nat>>) -> Nat:
  ones_in(xs,64n)

def revise(out: Atom, change: Atom) -> Value:
  match out change:
    case Table{xs} Pair{Word{+i},PendingRow{cells}}: put_row(xs,i,materialize(cells))
    case Table{+xs} Pair{Word{i},Pair{Word{c},Limit{True{},0n}}}: set_row(xs,i,c,all_ones(xs))
    case Table{xs} Pair{Word{i},Pair{Word{c},v}}: set_word(xs,i,c,decoded(Good{v}))
    case _ _: Fault{}

def rows(data: List<&2, List<&2, Nat>>) -> Nat:
  match data:
    case Nil{}:
      0n
    case h <> t:
      1n+rows(t)

# A packed record array is a list of byte vectors. Keep the old rows
# separate from the suffix so the result exposes prefix preservation.
def repeated_rows(n: Nat, +row: List<&2,Nat>) -> List<&2,List<&2,Nat>>:
  match n:
    case 0n: Nil{}
    case 1n+k: row <> repeated_rows(k,row)

# Build equal rows from delayed cells. The cells stay unevaluated while
# the count is symbolic, so a -1 fill never expands to a unary literal.
def repeated_cells(n: Nat, +cells: List<&2,Cell>) -> List<&2,List<&2,Nat>>:
  match n:
    case 0n: Nil{}
    case 1n+k: materialize(cells) <> repeated_cells(k,cells)

# Rows added by an enlargement follow every existing row. They stay a
# separate suffix until published so no old cell needs to be inspected.
def join_rows(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  match xs:
    case Nil{}: ys
    case h <> t: h <> join_rows(t,ys)

# An array length is a u32. Both a longer request and one that does not
# enlarge the array are outside this effect. The latter would discard
# rows or do nothing, and the callers test the old length beforehand.
def enlarges(+n: Nat, +target: Nat) -> Bool:
  Bool.and(Bool.not(Z.high(32n,target)),Nat.is_lt(n,target))

# A negative i64 target has its high bits set and is rejected as well.
def resize_rows(+xs: List<&2,List<&2,Nat>>, +target: Nat, +cells: List<&2,Cell>) -> Value:
  +n = rows(xs)
  within(enlarges(n,target),
    table(join_rows(xs,repeated_cells(shortfall(n,target),cells))))

# Removing every row keeps the array, so a later resize starts at zero.
def clear(array: Value) -> Value:
  match array:
    case Good{Table{xs}}: table(Nil{})
    case _: Fault{}

def resize(array: Atom, change: Atom) -> Value:
  match array change:
    case Table{xs} Pair{Word{target},PendingRow{cells}}: resize_rows(xs,target,cells)
    case _ _: Fault{}

# The rows that a shorter array keeps.
def kept_rows(n: Nat, xs: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  match n xs:
    case 0n _: Nil{}
    case 1n+k Nil{}: Nil{}
    case 1n+k h <> t: h <> kept_rows(k,t)

# Without a fill value an array can only become shorter.
def longer_rows(xs: List<&2,List<&2,Nat>>, +missing: Nat, +cells: List<&2,Cell>) -> Value:
  match cells:
    case Nil{}: Fault{}
    case c <> rest: table(join_rows(xs,repeated_cells(missing,c <> rest)))

def grow_record(array: Value, target: Value, row: List<&2,Nat>) -> Value:
  match array target:
    case Good{Table{+xs}} Good{Word{t}}:
      Good{Pair{Table{xs},Table{repeated_rows(shortfall(rows(xs),requested(t)),row)}}}
    case _ _: Fault{}

# For len <= last, the required length is one beyond the signed
# index. Count the rows in Nat, even for the largest positive i64.
def through(+last: Nat) -> Nat:
  Bool.pick(Nat,Z.high(63n,last),0n,1n+last)

def grow_through(array: Value, last: Value, row: List<&2,Nat>) -> Value:
  match array last:
    case Good{Table{+xs}} Good{Word{i}}:
      Good{Pair{Table{xs},Table{repeated_rows(shortfall(rows(xs),through(i)),row)}}}
    case _ _: Fault{}

def row_at(data: List<&2, List<&2, Nat>>, index: Nat) -> List<&2, Nat>:
  match data index:
    case Nil{} _:
      []
    case h <> t 0n:
      h
    case h <> t 1n+n:
      row_at(t, n)

def cell(row: List<&2, Nat>, ordinal: Nat) -> Nat:
  match row ordinal:
    case Nil{} _:
      0n
    case h <> t 0n:
      h
    case h <> t 1n+n:
      cell(t, n)

# A by-value packed record supplies one scalar bit pattern per declared
# field. As for an existing table row, only declared ordinals are read.
def argument_fields(n: Nat, +i: Nat, +row: List<&2,Nat>) -> List<&2,Cell>:
  match n:
    case 0n: Nil{}
    case 1n+k: Scalar{cell(row,i)} <> argument_fields(k,1n+i,row)

def by_value(n: Nat, row: List<&2,Nat>) -> Value:
  Good{PendingRow{argument_fields(n,0n,row)}}

def span(value: Value) -> Nat:
  match value:
    case Good{View{off,n,data}}:
      n
    case _:
      0n

# A checked indexed write replaces an initialized byte without growing
# the array. Only the original allocation is available in this profile.
def replace_byte(xs: List<&2,Nat>, i: Nat, b: Nat) -> List<&2,Nat>:
  match xs i:
    case Nil{} _:
      Nil{}
    case h <> tail 0n:
      b <> tail
    case h <> tail 1n+j:
      h <> replace_byte(tail,j,b)

# A negative word is -1-magnitude. After shifting right by seven
# the sign is unchanged and the magnitude loses seven low bits.
def leb_word(n: Nat, +negative: Bool, +x: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+i:
      +b = B.odd(x)
      B.push(Bool.pick(Bool,negative,Bool.not(b),b),leb_word(i,negative,B.half(x)))

# In a signed loop -64 <= remaining < 64 is exactly magnitude < 64.
# For unsigned words the terminal range is 0 through 127.
def group_byte(lo: Nat, high: Nat, tail: List<&2,Nat>) -> List<&2,Nat>:
  match high:
    case 0n: [lo]
    case 1n+q: (128n+lo) <> tail

def group_tail(room: Nat,+width: Nat,+negative: Bool,+x: Nat) -> List<&2,Nat>:
  match room:
    case 0n: Nil{}
    case 1n+n:
      group_byte(leb_word(7n,negative,x),B.high(width,x),group_tail(n,width,negative,B.high(7n,x)))

def immediate(signed: Bool,+x: Nat) -> List<&2,Nat>:
  match signed:
    case True{}:
      +negative = B.test(63n,x)
      group_tail(10n,6n,negative,leb_word(64n,negative,x))
    case False{}:
      group_tail(10n,7n,False{},bits64(x))

# Each store replaces exactly one byte at the current cursor and the
# offset advances once, including after the last group.
def write_groups(bytes: List<&2,Nat>, xs: List<&2,Nat>, +at: Nat) -> Value:
  match bytes:
    case Nil{}:
      +xs = xs
      Good{Pair{View{0n,count(xs),xs},Word{at}}}
    case b <> rest: write_groups(rest,replace_byte(xs,at,b),1n+at)

def compact_groups(signed: Bool, xs: List<&2,Nat>, n: Nat, +at: Nat, bits: List<&2,Bool>) -> Value:
  match signed:
    case True{}:
      within(Nat.is_lt(9n+at,n),write_groups(B.signed_groups(bits),xs,at))
    case False{}: Fault{}

def slice_groups(signed: Bool, out: Value, offset: Value, value: Value) -> Value:
  match out offset value:
    case Good{View{0n,n,xs}} Good{Word{+at}} Good{Word{x}}:
      within(Nat.is_lt(9n+at,n),write_groups(immediate(signed,x),xs,at))
    case Good{View{0n,n,xs}} Good{Word{at}} Good{Limit{sign,k}}:
      compact_groups(signed,xs,n,at,B.endpoint(sign,k))
    case Good{View{0n,n,xs}} Good{Word{at}} Good{Power{k}}:
      compact_groups(signed,xs,n,at,B.unit64(k))
    case Good{View{0n,n,xs}} Good{Word{at}} Good{Flags{bits}}:
      compact_groups(signed,xs,n,at,bits)
    case _ _ _: Fault{}

# A fixed local initialized by [0; n+1], then assigned at index zero.
def scratch_byte(byte: Value, padding: Nat) -> Value:
  match byte:
    case Good{Word{op}}: view(op <> zero_rows(padding))
    case _: Fault{}

def take_bytes(n: Nat, bytes: List<&2,Nat>) -> List<&2,Nat>:
  match n bytes:
    case 0n _: Nil{}
    case 1n+i Nil{}: Nil{}
    case 1n+i b <> rest: b <> take_bytes(i,rest)

# Skip bytes, stopping at the end of the list.
def drop_bytes(n: Nat, bytes: List<&2,Nat>) -> List<&2,Nat>:
  match n bytes:
    case 0n xs: xs
    case 1n+i Nil{}: Nil{}
    case 1n+i b <> rest: drop_bytes(i,rest)

# A fixed local array from a dynamic start to its end. The start is
# signed in Goose, so its negative patterns also fail this bound.
def suffix(data: Atom, start: Atom) -> Value:
  match data start:
    case Buffer{+xs,Nil{}} Word{+lo}:
      within(Nat.is_le(lo,count(xs)),Good{Buffer{Nil{},drop_bytes(lo,xs)}})
    case _ _: Fault{}

# The bytes of a slice, copied out of the text that it looks into.
def part(slice: Value) -> Value:
  match slice:
    case Good{View{+offset,+size,+xs}}:
      within(Nat.is_le(Nat.add(offset,size),count(xs)),
        Good{Buffer{Nil{},take_bytes(size,drop_bytes(offset,xs))}})
    case _: Fault{}

# The offset returned by the in-place writer is the exclusive slice end.
def cursor_prefix(result: Value) -> Value:
  match result:
    case Good{Pair{View{0n,size,xs},Word{+end}}}:
      within(Nat.is_le(end,size),Good{Buffer{Nil{},take_bytes(end,xs)}})
    case _: Fault{}

def store_byte(out: Atom, change: Atom) -> Value:
  match out change:
    case Buffer{+xs, Nil{}} Pair{Word{+i}, Word{b}}:
      within(Nat.is_lt(i,count(xs)),buffer(replace_byte(xs,i,b)))
    case _ _:
      Fault{}

def length(value: Value) -> Value:
  match value:
    case Good{Buffer{xs, Nil{}}}:
      word(count(xs))
    case Good{View{offset, size, buffer}}:
      word(size)
    case Good{Table{data}}:
      word(rows(data))
    case _:
      Fault{}

def pair(first: Atom, second: Atom) -> Value:
  Good{Pair{first, second}}

def first(v: Value) -> Value:
  match v:
    case Good{Pair{a, b}}:
      Good{a}
    case _:
      Fault{}

def second(v: Value) -> Value:
  match v:
    case Good{Pair{a, b}}:
      Good{b}
    case _:
      Fault{}

# Same-width as! preserves all eight bits. Retain the signed type so
# a Wasm result must pass through the signed extension instruction.
def i8(n: Nat) -> Value:
  Good{Int{8n, n}}

def wrap_i8(v: Value) -> Value:
  match v:
    case Good{Word{n}}:
      i8(n)
    case _:
      Fault{}

def i16(n: Nat) -> Value:
  Good{Int{16n, n}}

def wrap_i16(v: Value) -> Value:
  match v:
    case Good{Word{n}}:
      i16(n)
    case _:
      Fault{}

# Widening an i16 first produces the signed i32 representation
# used by the Wasm comparison instructions.
def widen16(v: Value) -> Value:
  match v:
    case Good{Int{16n, n}}:
      word(B.extend(15n, 16n, n))
    case _:
      Fault{}

# An i8 is widened to i32 in the same way.
def widen8(v: Value) -> Value:
  match v:
    case Good{Int{8n, n}}:
      word(B.extend(7n, 24n, n))
    case _:
      Fault{}

# I32 fields carry their unsigned representation until a signed
# operation interprets the sign bit. Widening preserves the signed value.
def widen32(v: Value) -> Value:
  match v:
    case Good{Word{n}}:
      word(B.extend(31n, 32n, n))
    case Good{Flags{bits}}:
      Good{Flags{B.signed32(bits)}}
    case _:
      Fault{}

def fetch(data: List<&2, Nat>, i: Nat) -> Value:
  match data i:
    case Nil{} _:
      Fault{}
    case h <> t 0n:
      word(h)
    case h <> t 1n+j:
      fetch(t, j)

def unsigned_fits(k: Nat, v: Value) -> Bool:
  match v:
    case Good{Word{x}}:
      Bool.not(Z.high(k,x))
    case Good{Flags{bits}}:
      # A compact pattern fits exactly when every bit at or above k is zero.
      B.matches(B.skip(k,bits),0n)
    case _:
      False{}

# A compact i32 can be a wrapped i64 constant. Check the original
# bits before truncation. A negative input has set bits above the target.
def subword_fits(width: Atom, v: Atom) -> Bool:
  match width:
    case Word{8n}: unsigned_fits(8n,Good{v})
    case Word{16n}: unsigned_fits(16n,Good{v})
    case _: False{}

def checked_or(a: Maybe<&2,Nat>, +width: Atom, +v: Atom) -> Value:
  match a:
    case Some{x}: narrowed(False{},width,Some{x})
    case None{}: within(subword_fits(width,v),compact_narrow(v,width))

# A checked conversion to an unsigned width requires its input bit
# pattern to fit. This also excludes negative i64 inputs when narrowing.
def checked_narrow(width: Atom, value: Atom) -> Value:
  +value = value
  checked_or(scalar(value),width,value)

def column(tab: Atom, address: Atom) -> Value:
  match tab address:
    case Table{+data} Pair{Word{+i}, Word{k}}:
      within(Nat.is_lt(i, rows(data)), word(cell(row_at(data, i), k)))
    case _ _:
      Fault{}

def index(view: Atom, at: Atom) -> Value:
  match view at:
    case Table{+xs} Word{+i}:
      within(Nat.is_lt(i,rows(xs)),Good{Row{row_at(xs,i)}})
    case View{offset, size, buffer} Word{+i}:
      within(Nat.is_lt(i, size), fetch(buffer, Nat.add(offset, i)))
    case _ _:
      Fault{}

# A mathematical sum in a program is checked against a slice length,
# either here or by the subslice operation. In a precondition it is exact.
def endpoint(a: Atom, b: Atom) -> Value:
  match a b:
    case Word{x} Word{y}:
      word(Nat.add(x, y))
    case _ _:
      Fault{}

def capped(view: Atom, position: Atom) -> Value:
  match view position:
    case View{off, size, data} Word{+i}:
      within(Nat.is_le(i, size), word(i))
    case _ _:
      Fault{}

def subview(view: Atom, bounds: Atom) -> Value:
  match view bounds:
    case View{offset, size, data} Pair{Word{+lo}, Word{+hi}}:
      within(Nat.is_le(hi, size), within(Nat.is_le(lo, hi),
        Good{View{Nat.add(offset, lo), Nat.sub(hi, lo), data}}))
    # A part of a byte array that the same function also appends to.
    case Buffer{+data, Nil{}} Pair{Word{+lo}, Word{+hi}}:
      within(Nat.is_le(hi, count(data)), within(Nat.is_le(lo, hi),
        Good{View{lo, Nat.sub(hi, lo), data}}))
    case _ _:
      Fault{}

type Policy is Data:
  Exact{}
  Modulo{modulus: Nat}

# A checked u32 cast becomes i32.wrap_i64. Subword conversions have
# their own masks and keep the range check in both evaluations.
def convert_unsigned(wrap: Bool, p: Policy, w: Nat, v: Value) -> Value:
  match wrap p:
    case True{} Modulo{m}:
      apply(~narrow,word(w),v)
    case _ _:
      apply(~checked_narrow,word(w),v)

# A same-width unsigned-to-signed conversion needs a clear sign
# bit under checked evaluation. Wrapping leaves the pattern alone.
def checked_signed(policy: Policy, k: Nat, +v: Value) -> Value:
  match policy:
    case Exact{}:
      within(unsigned_fits(k,v),v)
    case Modulo{m}:
      v

# Signed narrowing preserves either a nonnegative magnitude or a
# negative word whose low 32 bits sign-extend back to the input.
# The compact limits are -2^k and 2^k - 1.
def fits32(v: Value) -> Bool:
  match v:
    case Good{Limit{sign,k}}: Nat.is_lt(k,32n)
    case Good{Word{+x}}:
      Bool.or(Bool.not(Z.high(31n,x)),Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x))
    case _:
      False{}

# An i64 fits a signed integer of 1+k bits when it is a nonnegative
# number below 2^k, or when sign extension of its low bits restores it.
def fits_int(+k: Nat, v: Value) -> Bool:
  match v:
    case Good{Word{+x}}:
      Bool.or(Bool.not(Z.high(k,x)),Nat.is_eq(B.extend(k,Nat.sub(63n,k),B.low(1n+k,x)),x))
    case _:
      False{}

def int_low(width: Atom, value: Atom) -> Value:
  match width value:
    case Word{+w} Word{x}: Good{Int{w,B.low(w,x)}}
    case _ _: Fault{}

def cast_int(policy: Policy, +k: Nat, +v: Value) -> Value:
  match policy:
    case Exact{}:
      within(fits_int(k,v),apply(~int_low,word(1n+k),v))
    case Modulo{m}:
      apply(~int_low,word(1n+k),v)

def cast32(policy: Policy, +v: Value) -> Value:
  match policy:
    case Exact{}:
      within(fits32(v),apply(~narrow,word(32n),v))
    case Modulo{m}:
      apply(~narrow,word(32n),v)

type Op is Data:
  BitXor{width: Nat}
  Multiply{width: Nat}
  WrapAdd{width: Nat}
  WrapSub{width: Nat}
  # The projected count has already been narrowed to log2(width) bits.
  ShiftLeft{width: Nat}
  BitAnd{width: Nat}
  AndNot64{}
  BitOr{width: Nat}
  And{}
  Or{}
  Eq{}
  Ne{}
  Lt{}
  Gt{}
  Le{}
  Ge{}
  SignedLt{}
  SignedGt{}
  SignedLe{}
  SignedGe{}
  SignedLt32{}
  SignedGt32{}
  SignedLe32{}
  SignedGe32{}
  # Widen two n-bit unsigned operands and shift one of them by n bits.
  Join{width: Nat, low_first: Bool}
  Sub{}
  SignedSub{}
  SignedMul{check: Bool}
  SignedMul32{}
  SignedDiv{check: Bool}
  SignedRem{}
  UnsignedDiv{residue: Bool}

def predicate(x: Value) -> Maybe<&2, Bool>:
  match x:
    case Good{Bit{v}}:
      Some{v}
    case _:
      None{}

def invert(x: Value) -> Value:
  match x:
    case Good{Bit{v}}:
      Good{Bit{Bool.not(v)}}
    case _:
      Fault{}

# A skipped operand cannot affect the result, even if it would fault.
def choose(c: Value, yes: Value, no: Value) -> Value:
  match c:
    case Good{Bit{True{}}}:
      yes
    case Good{Bit{False{}}}:
      no
    case _:
      Fault{}

# Give an array any length. A negative one and one that is no u32 fault.
def fit_rows(+xs: List<&2,List<&2,Nat>>, +target: Nat, +cells: List<&2,Cell>) -> Value:
  +n = rows(xs)
  +size = B.low(32n,target)
  within(Bool.not(Z.high(63n,target)),within(Bool.not(Z.high(32n,target)),
    choose(bit(Nat.is_gt(size,n)),longer_rows(xs,shortfall(n,size),cells),table(kept_rows(size,xs)))))

def fit(array: Atom, change: Atom) -> Value:
  match array change:
    case Table{xs} Pair{Word{target},PendingRow{cells}}: fit_rows(xs,target,cells)
    case _ _: Fault{}

# A let initializer always runs, including unused bindings.
def seq(initial: Value, rest: Value) -> Value:
  match initial:
    case Fault{}:
      Fault{}
    case _:
      rest

# For an exclusive two-field reference, pass the old record by value and
# return the new record alongside the result. The immutable bytes stay put.
def cursor(+xs: List<&2, Nat>, position: Nat) -> Value:
  Good{Pair{View{0n, count(xs), xs}, Word{position}}}

# Require a mathematical sum no greater than the slice length. On a
# valid i64 slice this also excludes signed overflow and negative operands.
def advance(cell: Atom, by: Atom) -> Value:
  match cell by:
    case Pair{View{offset, +len, data}, Word{pos}} Word{amount}:
      +next = Nat.add(amount, pos)
      within(Nat.is_le(next, len), Good{Pair{View{offset, len, data}, Word{next}}})
    case _ _:
      Fault{}

# Combine a pure first return value with an effectful last call. The
# call returns a pair consisting of its result and the final record.
def finish(first_result: Value, +outcome: Value) -> Value:
  seq(outcome, apply(~pair, apply(~pair, first_result, first(outcome)), second(outcome)))

def find_field(record: Atom, +ordinal: Nat) -> Value:
  match record:
    case Row{cells}:
      word(cell(cells,ordinal))
    case Field{key, value, rest}:
      choose(bit(Nat.is_eq(key, ordinal)), Good{value}, find_field(rest, ordinal))
    case _:
      Fault{}

# A walk can visit each row once and still test a final sentinel.
# Exhaustion is a fault, never an implicit successful return.
# Give each recursive child a fresh traversal of the same bounded
# link table. Both re-entry and the backedge consume a strict subtree.
type Schedule is Data:
  Exhausted{}
  NoChild{}
  Query{fields: Schedule}
  Visit{child: Schedule, rest: Schedule}

def passes(n: Nat, +child: Schedule) -> Schedule:
  match n:
    case 0n: Exhausted{}
    case 1n+i: Visit{child,passes(i,child)}

# A literal limit, read past the rows of a table. The answer is the limit.
# A proof over any table then keeps a large limit closed.
def paced(links: Nat, limit: Nat) -> Nat:
  match links:
    case 0n: limit
    case 1n+k: paced(k,limit)

# The same for a loop over integers: the limit is read past one of the
# values it starts from. A loop with two ways on would otherwise double
# in size with each round a proof opens.
def past(n: Nat, limit: Nat) -> Nat:
  match n:
    case 0n: limit
    case 1n+k: limit

def amount(v: Value) -> Nat:
  match v:
    case Good{Word{n}}: n
    case _: 0n

def held(v: Value, limit: Nat) -> Nat:
  past(amount(v),limit)

def schedule(depth: Nat, +links: Nat) -> Schedule:
  match depth:
    case 0n: NoChild{}
    case 1n+i: Query{passes(links,schedule(i,links))}

def visits(table: Value) -> Nat:
  match table:
    case Good{Table{xs}}:
      1n+rows(xs)
    case Good{View{off,n,data}}:
      1n+n
    case _:
      0n

def link(narrow: Bool, n: Nat) -> Nat:
  match narrow:
    case True{}:
      B.extend(31n,32n,n)
    case False{}:
      n

# Column ordinals for a pair of projected tables. Only the two
# container tags have a declaration with a signed i32 field chain.
type Layout is Data:
  Columns{kind: Nat, record: Nat, variant: Nat, decl: Nat, first: Nat,
          next: Nat, child: Nat, flags: Nat, padding: Nat}

def field_head(+xs: List<&2,List<&2,Nat>>, +k: Nat,a: Nat,b: Nat,+d: Nat,first: Nat) -> Value:
  +open = Bool.and(Bool.or(Nat.is_eq(k,a),Nat.is_eq(k,b)),Cmp.is_ge(Z.compare(d,0n)))
  Bool.pick(Value,open,
    Bool.pick(Value,Nat.is_lt(d,rows(xs)),word(link(True{},cell(row_at(xs,d),first))),Fault{}),
    boundary(True{},0n))

def layout_head(shape: Layout,xs: List<&2,List<&2,Nat>>, +t: List<&2,Nat>) -> Value:
  match shape:
    case Columns{k,a,b,d,first,_,_,_,_}: field_head(xs,cell(t,k),a,b,cell(t,d),first)

def layout_key(+i: Nat,n: Nat,valid: Bool) -> Bool:
  Bool.or(Cmp.is_lt(Z.compare(i,0n)),
    Bool.and(Bool.and(Nat.is_lt(i,n),Bool.not(Z.high(31n,i))),valid))

def layout_links(shape: Layout,+xs: List<&2,List<&2,Nat>>,+i: Nat,
                 child: @+v: Value -> Bool,rest: @+v: Value -> Bool) -> Bool:
  match shape:
    case Columns{_,_,_,_,_,next,key,flags,pad}:
      +row = row_at(xs,i)
      +active = Nat.is_eq(B.single(pad,cell(row,flags)),0n)
      +sub = Bool.pick(Bool,active,child(word(link(True{},cell(row,key)))),True{})
      +tail = rest(word(link(True{},cell(row,next))))
      Bool.pick(Bool,Cmp.is_ge(Z.compare(i,0n)),
        Bool.and(Nat.is_lt(i,rows(xs)),Bool.and(sub,tail)),True{})

# Walk all reachable non-padding children even on a memo hit. A shared
# child gets a fresh path budget. Repeating a link or type on the same
# path eventually consumes the schedule and fails the check.
def layout(plan: Schedule,+shape: Layout,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           start: Value) -> Bool:
  match plan start:
    case Query{fields} Good{Word{+i}}:
      layout_key(i,rows(ys),layout(fields,shape,xs,ys,layout_head(shape,xs,row_at(ys,i))))
    case Visit{sub,rest} Good{Word{+i}}:
      layout_links(shape,xs,i,+k => layout(sub,shape,xs,ys,k),+j => layout(rest,shape,xs,ys,j))
    case Visit{_,_} Good{Limit{True{},0n}}: True{}
    case _ _: False{}

def ranked_layout(shape: Layout,nodes: Value,types: Value,start: Value) -> Value:
  match nodes types:
    case Good{Table{+xs}} Good{Table{+ys}}:
      bit(layout(schedule(1n+rows(ys),1n+rows(xs)),shape,xs,ys,start))
    case _ _: Fault{}

# In an image search, a fixed array can lead to another type directly.
# A variable or open limited array needs no element read. The field
# graph is conservative even for a query that returns on its first hit.
type Arrays is Data:
  Elements{kind: Nat, tag: Nat, mode: Nat, variable: Nat, limited: Nat, count: Nat, element: Nat}

def image_row(arrays: Arrays,+row: List<&2,Nat>,child: @+v: Value -> Bool,fields: Bool) -> Bool:
  match arrays:
    case Elements{k,tag,m,a,b,n,key}:
      +mode = cell(row,m)
      skip = Bool.or(Nat.is_eq(mode,a),Bool.and(Nat.is_eq(mode,b),Cmp.is_lt(Z.compare(cell(row,n),0n))))
      Bool.pick(Bool,Nat.is_eq(cell(row,k),tag),
        Bool.or(skip,child(word(cell(row,key)))),fields)

def image(plan: Schedule,+shape: Layout,+arrays: Arrays,
          +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,start: Value) -> Bool:
  match plan start:
    case Query{Visit{sub,fields}} Good{Word{+i}}:
      +row = row_at(ys,i)
      Bool.and(Nat.is_lt(i,rows(ys)),image_row(arrays,row,
        +key => image(sub,shape,arrays,xs,ys,key),
        image(fields,shape,arrays,xs,ys,layout_head(shape,xs,row))))
    case Visit{sub,rest} Good{Word{+i}}:
      layout_links(shape,xs,i,+k => image(sub,shape,arrays,xs,ys,k),+j => image(rest,shape,arrays,xs,ys,j))
    case Visit{_,_} Good{Limit{True{},0n}}: True{}
    case _ _: False{}

def ranked_image(shape: Layout,arrays: Arrays,nodes: Value,types: Value,start: Value) -> Value:
  match nodes types:
    case Good{Table{+xs}} Good{Table{+ys}}:
      bit(image(schedule(1n+rows(ys),1n+(1n+rows(xs))),shape,arrays,xs,ys,start))
    case _ _: Fault{}

def prior(+parent: Nat, index: Nat) -> Bool:
  Bool.or(Cmp.is_lt(Z.compare(parent,0n)),Nat.is_lt(parent,index))

# The first column holds one-based signed i32 indices. Zero is the
# vacant marker. There must be a vacant slot within one revolution.
def power_of_two(depth: Nat, +n: Nat) -> Bool:
  match depth:
    case 0n:
      False{}
    case 1n+d:
      Bool.or(Nat.is_eq(n,1n),Bool.and(Bool.not(B.odd(n)),power_of_two(d,B.half(n))))

def vacancy(xs: List<&2,List<&2,Nat>>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case row <> more:
      Bool.or(Nat.is_eq(cell(row,0n),0n),vacancy(more))

def references(xs: List<&2,List<&2,Nat>>, +count: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case row <> more:
      +entry = cell(row,0n)
      Bool.and(Bool.not(Z.high(31n,entry)),Bool.and(Nat.is_le(entry,count),references(more,count)))

def ready(+xs: List<&2,List<&2,Nat>>, count: Nat) -> Bool:
  Bool.and(power_of_two(63n,rows(xs)),Bool.and(vacancy(xs),references(xs,count)))

def open_table(slots: Value, target: Value) -> Value:
  match slots target:
    case Good{Table{xs}} Good{Table{ys}}:
      bit(ready(xs,rows(ys)))
    case _ _:
      Fault{}

# Each link is a negative sentinel or an index in the strict
# prefix of the table. The index passed here is the row number.
def descending(xs: List<&2,List<&2,Nat>>, +index: Nat, +key: Nat, +narrow: Bool) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case row <> more:
      Bool.and(prior(link(narrow,cell(row,key)),index),descending(more,1n+index,key,narrow))

def earlier(table: Value, key: Nat, narrow: Bool) -> Value:
  match table:
    case Good{Table{xs}}:
      bit(descending(xs,0n,key,narrow))
    case _:
      Fault{}

# The same test of every row with one limit for the whole table.
def beneath(xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat, +narrow: Bool) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case row <> more:
      Bool.and(prior(link(narrow,cell(row,key)),limit),beneath(more,limit,key,narrow))

def below(limit: Value, table: Value, key: Nat, narrow: Bool) -> Value:
  match limit table:
    case Good{Word{n}} Good{Table{xs}}:
      bit(beneath(xs,n,key,narrow))
    case _ _:
      Fault{}

# Every cell of an i32 column is a 32-bit pattern. This holds for each
# table in memory, but a list of naturals can also hold larger cells.
def short_column(xs: List<&2,List<&2,Nat>>, +key: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case row <> more:
      +x = link(True{},cell(row,key))
      Bool.and(Nat.is_eq(link(True{},B.low(32n,x)),x),short_column(more,key))

def short_cells(table: Value, key: Nat) -> Value:
  match table:
    case Good{Table{xs}}:
      bit(short_column(xs,key))
    case _:
      Fault{}

# Every row holds one cell. This holds for each array of numbers in memory,
# but a list of rows can also hold other rows.
def one_cell(row: List<&2,Nat>) -> Bool:
  match row:
    case Nil{}:
      False{}
    case x <> Nil{}:
      True{}
    case x <> y <> more:
      False{}

def single_rows(xs: List<&2,List<&2,Nat>>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case row <> more:
      Bool.and(one_cell(row),single_rows(more))

def single_cells(table: Value) -> Value:
  match table:
    case Good{Table{xs}}:
      bit(single_rows(xs))
    case _:
      Fault{}

# The rows whose i32 cell has its sign bit set.
def negative_rows(xs: List<&2,List<&2,Nat>>, +key: Nat) -> Nat:
  match xs:
    case Nil{}:
      0n
    case row <> more:
      Nat.add(Bool.pick(Nat,Z.high(31n,cell(row,key)),1n,0n),negative_rows(more,key))

def negatives(table: Value, key: Nat) -> Value:
  match table:
    case Good{Table{xs}}:
      word(negative_rows(xs,key))
    case _:
      Fault{}

# A link may name any row of the target, in either direction. Only a
# negative link has no row.
def targets(xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +limit: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case row <> more:
      +i = link(narrow,cell(row,key))
      Bool.and(Bool.or(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,limit)),targets(more,key,narrow,limit))

def rows_within(table: Value, key: Nat, narrow: Bool, target: Value) -> Value:
  match table target:
    case Good{Table{xs}} Good{Table{ys}}: bit(targets(xs,key,narrow,rows(ys)))
    case _ _: Fault{}

# A signed i32 slice of the projected byte view must be ordered
# and within the view. Widening matches the actual slice operands.
def intervals(xs: List<&2,List<&2,Nat>>, +lo: Nat, +hi: Nat, +size: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case +row <> more:
      +start = link(True{},cell(row,lo))
      +stop = link(True{},cell(row,hi))
      Bool.and(Bool.and(Nat.is_le(start,stop),Nat.is_le(stop,size)),intervals(more,lo,hi,size))

def valid_views(table: Value, lo: Nat, hi: Nat, data: Value) -> Value:
  match table data:
    case Good{Table{xs}} Good{View{_,size,_}}: bit(intervals(xs,lo,hi,size))
    case _ _: Fault{}

# Each row names a run of another table by its first row and a count,
# both signed i32. A run without rows can have any first row.
def runs(xs: List<&2,List<&2,Nat>>, +first: Nat, +count: Nat, +size: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case +row <> more:
      +a = cell(row,first)
      +c = cell(row,count)
      Bool.and(Bool.or(Nat.is_eq(link(True{},c),0n),Bool.and(Bool.and(Bool.not(Cmp.is_lt(Z.compare32(a,0n))),Bool.not(Cmp.is_lt(Z.compare32(c,0n)))),
        Nat.is_le(Nat.add(link(True{},a),link(True{},c)),size))),runs(more,first,count,size))

def valid_runs(table: Value, first: Nat, count: Nat, target: Value) -> Value:
  match table target:
    case Good{Table{xs}} Good{Table{ys}}: bit(runs(xs,first,count,rows(ys)))
    case _ _: Fault{}

# A row selector uses only the observed columns of the current row.
# An inactive edge imposes no requirement on its destination.
type Gate is Data:
  Always{}
  TagIs{key: Nat, narrow: Bool, tag: Nat}
  BitSet{key: Nat, index: Nat}
  BitClear{key: Nat, index: Nat}
  Nonnegative{key: Nat, narrow: Bool}
  WhileLink32{key: Nat}
  Different{key: Nat, narrow: Bool}
  NotEqual{key: Nat, narrow: Bool, value: Nat}
  AboveZero{}
  Both{left: Gate, right: Gate}
  Either{left: Gate, right: Gate}

def follows(g: Gate, +i: Nat, +row: List<&2,Nat>) -> Bool:
  match g:
    case Always{}:
      True{}
    case TagIs{key,narrow,tag}:
      Nat.is_eq(link(narrow,cell(row,key)),tag)
    case BitSet{key,index}:
      Nat.is_ne(B.single(index,cell(row,key)),0n)
    case BitClear{key,index}:
      Nat.is_eq(B.single(index,cell(row,key)),0n)
    case Nonnegative{key,narrow}:
      Cmp.is_ge(Z.compare(link(narrow,cell(row,key)),0n))
    case WhileLink32{key}:
      Cmp.is_ge(Z.compare32(cell(row,key),0n))
    case Different{key,narrow}:
      Nat.is_ne(link(narrow,cell(row,key)),i)
    case NotEqual{key,narrow,value}:
      Nat.is_ne(link(narrow,cell(row,key)),value)
    case AboveZero{}:
      Cmp.is_gt(Z.compare(i,0n))
    case Both{a,b}:
      Bool.and(follows(a,i,row),follows(b,i,row))
    case Either{a,b}:
      Bool.or(follows(a,i,row),follows(b,i,row))

# When a positive-index test comes first, zero is a sentinel too.
# It takes no row to decide this guard, including for an empty table.
def stops(g: Gate, sign: Cmp) -> Bool:
  match g:
    # This loop reads the initial row unconditionally. Only a
    # negative value in the successor column ends the walk.
    case WhileLink32{key}:
      False{}
    case AboveZero{}:
      Cmp.is_le(sign)
    case Both{first,other}:
      stops(first,sign)
    case _:
      Cmp.is_lt(sign)

# Factor the leading signed comparison out of a conjunction. The
# remaining test is evaluated only if the cursor needs a valid row.
def row_gate(g: Gate) -> Gate:
  match g:
    case Both{AboveZero{},rest}:
      rest
    case test:
      test

def seen(ids: List<&2,Nat>, +i: Nat) -> Bool:
  match ids:
    case Nil{}:
      False{}
    case x <> tail:
      Bool.or(Nat.is_eq(x,i),seen(tail,i))

# Check a simple path in a finite table. Reject a repeated vertex
# or missing row. A negative sentinel needs no row. A terminal row
# may hold any link, including a self-reference.
def acyclic(n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool,
            +gate: Gate, +ids: List<&2,Nat>, +i: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+k:
      +row = row_at(xs,i)
      Bool.or(stops(gate,Z.compare(i,0n)),
        Bool.and(Nat.is_lt(i,rows(xs)),Bool.and(Bool.not(seen(ids,i)),
          Bool.or(Bool.not(follows(row_gate(gate),i,row)),
            acyclic(k,xs,key,narrow,gate,i <> ids,link(narrow,cell(row,key)))))))

# Bound a contract query by one visit per row and a final sentinel
# check. A missing row or an active cycle has no result. The successor
# column of a terminal row is never required to be a valid index.
def follow(n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool,
           +gate: Gate, +i: Nat) -> Value:
  match n:
    case 0n: Fault{}
    case 1n+k:
      +row = row_at(xs,i)
      Bool.pick(Value,stops(gate,Z.compare(i,0n)),word(i),
        within(Nat.is_lt(i,rows(xs)),Bool.pick(Value,follows(row_gate(gate),i,row),
          follow(k,xs,key,narrow,gate,link(narrow,cell(row,key))),word(i))))

# Whether an ordered search has yet to reach its limit. The other form
# looks for the limit itself.
def ahead(below: Bool, +limit: Nat, +i: Nat) -> Bool:
  Bool.and(Cmp.is_ge(Z.compare(i,0n)),
    Bool.pick(Bool,below,Cmp.is_lt(Z.compare(i,limit)),Nat.is_ne(i,limit)))

# Search a linked list with one index trailing behind. The answer is the
# row before the stop and the stop itself, either of which can be
# negative. A cycle or a missing row has no result.
def trail_from(n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +below: Bool, +limit: Nat,
               +previous: Atom, +i: Nat) -> Value:
  match n:
    case 0n: Fault{}
    case 1n+k:
      Bool.pick(Value,ahead(below,limit,i),
        within(Nat.is_lt(i,rows(xs)),trail_from(k,xs,key,below,limit,Word{i},cell(row_at(xs,i),key))),
        Good{Pair{previous,Word{i}}})

def trail(table: Value, key: Nat, below: Bool, limit: Value, previous: Value, start: Value) -> Value:
  match table limit previous start:
    case Good{Table{+xs}} Good{Word{x}} Good{p} Good{Word{i}}:
      trail_from(1n+rows(xs),xs,key,below,x,p,i)
    case _ _ _ _: Fault{}

def path_end(start: Value, table: Value, key: Nat, narrow: Bool, gate: Gate) -> Value:
  match start table:
    case Good{Word{i}} Good{Table{+xs}}:
      follow(1n+rows(xs),xs,key,narrow,gate,i)
    case _ _: Fault{}

def check_path(start: Value, table: Value, key: Nat, narrow: Bool, gate: Gate) -> Value:
  match start table:
    case Good{Word{i}} Good{Table{+xs}}:
      bit(acyclic(1n+rows(xs),xs,key,narrow,gate,Nil{},i))
    case _ _:
      Fault{}

def optional_link(+i: Nat, limit: Nat) -> Bool:
  Bool.or(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,limit))

# Every row owns a list of child rows and may name more children. Each
# list must end at a negative link and each child must be a row. All the
# links are i32 columns. Children of different rows may coincide.
def named_children(others: List<&2,Nat>, +row: List<&2,Nat>, +limit: Nat) -> Bool:
  match others:
    case Nil{}: True{}
    case key <> more:
      Bool.and(optional_link(link(True{},cell(row,key)),limit),named_children(more,row,limit))

def child_rows(left: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +first: Nat, +next: Nat,
               +others: List<&2,Nat>) -> Bool:
  match left:
    case Nil{}: True{}
    case +row <> more:
      Bool.and(Bool.and(acyclic(1n+rows(xs),xs,next,True{},Always{},Nil{},link(True{},cell(row,first))),
        named_children(others,row,rows(xs))),child_rows(more,xs,first,next,others))

def child_lists(table: Value, first: Nat, next: Nat, others: List<&2,Nat>) -> Value:
  match table:
    case Good{Table{+xs}}: bit(child_rows(xs,xs,first,next,others))
    case _: Fault{}

# Follow a single chain to a negative sentinel. Each visited row
# must also address an existing row in the second table. The budget
# includes the terminal test. A cycle cannot reach it in any budget.
def linked(n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool,
           +column: Nat, +small: Bool, +limit: Nat, +i: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+k:
      +row = row_at(xs,i)
      Bool.or(Cmp.is_lt(Z.compare(i,0n)),
        Bool.and(Nat.is_lt(i,rows(xs)),Bool.and(Nat.is_lt(link(small,cell(row,column)),limit),
          linked(k,xs,key,narrow,column,small,limit,link(narrow,cell(row,key))))))

# A negative signed child means the source skips that lookup. A
# nonnegative child must fit its target table. A row test can require
# a second signed lookup in the same target table.
type CheckChild is Data:
  DirectChild{}
  ViaChild{gate: Gate, column: Nat, narrow: Bool}

# A caller of a query with a depth limit knows its number of calls as a
# plain constant, and comparing two terms could unroll them all. This
# returns the same number for every input, but waits until it is known.
def after_known(input: Nat, +calls: Nat) -> Nat:
  match input:
    case 0n: calls
    case 1n+_: calls

# Calls for a query that stops once its depth exceeds the last one: one
# per depth from zero on, and the call past the last depth, which still
# runs in order to return early. An entry at a larger depth needs fewer.
# One at a negative depth may need more, and then has no result.
def allowed(+last: Nat, start: Value) -> Nat:
  match start:
    case Good{Word{n}}: after_known(n,2n+last)
    case _: 2n+last

def indirect(test: CheckChild, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  match test:
    case DirectChild{}: True{}
    case ViaChild{gate,column,narrow}:
      +row = row_at(xs,i)
      Bool.or(Bool.not(follows(gate,i,row)),optional_link(link(narrow,cell(row,column)),rows(xs)))

def child_valid(test: CheckChild, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  Bool.or(Cmp.is_lt(Z.compare(i,0n)),Bool.and(Nat.is_lt(i,rows(xs)),indirect(test,xs,i)))

def guarded(n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool,
            +column: Nat, +small: Bool, +ys: List<&2,List<&2,Nat>>, +test: CheckChild, +i: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+k:
      +row = row_at(xs,i)
      Bool.or(Cmp.is_lt(Z.compare(i,0n)),
        Bool.and(Nat.is_lt(i,rows(xs)),Bool.and(child_valid(test,ys,link(small,cell(row,column))),
          guarded(k,xs,key,narrow,column,small,ys,test,link(narrow,cell(row,key))))))

def check_guarded(start: Value, table: Value, key: Nat, narrow: Bool,
                  column: Nat, small: Bool, target: Value, test: CheckChild) -> Value:
  match start table target:
    case Good{Word{i}} Good{Table{+xs}} Good{Table{ys}}:
      bit(guarded(1n+rows(xs),xs,key,narrow,column,small,ys,test,i))
    case _ _ _: Fault{}

def check_rows(start: Value, table: Value, key: Nat, narrow: Bool,
               column: Nat, small: Bool, target: Value) -> Value:
  match start table target:
    case Good{Word{i}} Good{Table{+xs}} Good{Table{ys}}:
      bit(linked(1n+rows(xs),xs,key,narrow,column,small,rows(ys),i))
    case _ _ _: Fault{}

# Follow a signed link into a second table, then return to the
# first via its successor column. A matched successor is a result,
# never a request to read that row. The terminal test has its own
# unit of fuel, just as in a ranked walk of the first table.
def crossing(n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool,
             +ys: List<&2,List<&2,Nat>>, +column: Nat, +small: Bool, +wanted: Nat, +i: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+k:
      +j = link(narrow,cell(row_at(xs,i),key))
      +parent = link(small,cell(row_at(ys,j),column))
      Bool.or(Cmp.is_lt(Z.compare(i,0n)),Bool.and(Nat.is_lt(i,rows(xs)),
        Bool.or(Cmp.is_lt(Z.compare(j,0n)),Bool.and(Nat.is_lt(j,rows(ys)),
          Bool.or(Nat.is_eq(parent,wanted),crossing(k,xs,key,narrow,ys,column,small,wanted,parent))))))

def search_via(start: Value, wanted: Value, table: Value, key: Nat, narrow: Bool,
               target: Value, column: Nat, small: Bool) -> Value:
  match start wanted table target:
    case Good{Word{i}} Good{Word{x}} Good{Table{+xs}} Good{Table{ys}}:
      bit(crossing(1n+rows(xs),xs,key,narrow,ys,column,small,x,i))
    case _ _ _ _: Fault{}

def search(start: Value, wanted: Value, table: Value, key: Nat, narrow: Bool,
           column: Nat, small: Bool) -> Value:
  match start wanted:
    case Good{Word{i}} Good{Word{x}}:
      check_path(word(i),table,key,narrow,NotEqual{column,small,x})
    case _ _:
      Fault{}

# Conjunction of equalities between columns of one row and fixed i32
# values. Every value is a normalized 32-bit pattern, like the cells.
def selects(+row: List<&2,Nat>, test: Atom) -> Bool:
  match test:
    case Pair{Pair{Word{column},Word{value}},rest}:
      Bool.and(Nat.is_eq(cell(row,column),value),selects(row,rest))
    case _: True{}

def selector(test: Atom) -> Bool:
  match test:
    case Pair{Pair{Word{column},Word{value}},rest}: selector(rest)
    case Bit{True{}}: True{}
    case _: False{}

# Follow signed i32 links from an i64 cursor. A negative cursor ends the
# list. A cursor past the table and a list longer than the table fault.
def in_list(fuel: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +test: Atom, +at: Nat) -> Value:
  match fuel:
    case 0n: Fault{}
    case 1n+n:
      +row = row_at(xs,at)
      choose(bit(Cmp.is_lt(Z.compare(at,0n))),bit(False{}),
        choose(bit(Nat.is_lt(at,rows(xs))),
          choose(bit(selects(row,test)),bit(True{}),in_list(n,xs,key,test,B.extend(31n,32n,cell(row,key)))),
          Fault{}))

def listed(table: Atom, probe: Atom) -> Value:
  match table probe:
    case Table{+xs} Pair{Pair{Word{key},Word{at}},+test}:
      within(selector(test),in_list(1n+rows(xs),xs,key,test,at))
    case Table{xs} Pair{Pair{Word{key},Limit{True{},k}},test}:
      within(selector(test),bit(False{}))
    case _ _: Fault{}

def member(record: Value, ordinal: Nat) -> Value:
  match record:
    case Good{r}:
      find_field(r, ordinal)
    case Fault{}:
      Fault{}

# A path goes from row to row. Each step enters a table of the record at
# the index in a signed column of the current row, or ends at a negative
# index. A route starts at the rows its gate selects and takes its steps
# in order. Its last row belongs to the first table again when it returns.
type Step is Data:
  Step{field: Nat, column: Nat, narrow: Bool}
  # The query reads the row without a test for a negative link.
  Need{field: Nat, column: Nat, narrow: Bool}

type Route is Data:
  Route{gate: Gate, steps: List<&2,Step>, returns: Bool}

type Place is Data:
  Ended{}
  Missing{}
  Found{index: Nat, cells: List<&2,Nat>}

def landing(+ended: Bool, +inside: Bool, +i: Nat, +row: List<&2,Nat>) -> Place:
  Bool.pick(Place,ended,Ended{},Bool.pick(Place,inside,Found{i,row},Missing{}))

def enter(table: Value, +i: Nat) -> Place:
  match table:
    case Good{Table{+xs}}: landing(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,rows(xs)),i,row_at(xs,i))
    case _: Missing{}

def needed(at: Place) -> Place:
  match at:
    case Ended{}: Missing{}
    case Missing{}: Missing{}
    case Found{i,row}: Found{i,row}

def travel(steps: List<&2,Step>, +r: Value, +returns: Bool, at: Place) -> Place:
  match steps at:
    case _ Ended{}: Ended{}
    case _ Missing{}: Missing{}
    case Nil{} Found{i,row}: Bool.pick(Place,returns,Found{i,row},Ended{})
    case Step{field,column,narrow} <> more Found{_,row}:
      travel(more,r,returns,enter(member(r,field),link(narrow,cell(row,column))))
    case Need{field,column,narrow} <> more Found{_,row}:
      travel(more,r,returns,needed(enter(member(r,field),link(narrow,cell(row,column)))))

def depart(on: Bool, steps: List<&2,Step>, +r: Value, +returns: Bool, at: Place) -> Place:
  Bool.pick(Place,on,travel(steps,r,returns,at),Ended{})

# Every row within n routes of a place has only routes that end or find a
# row. The place itself must exist, whatever the number. The first
# argument says whether a path may still be at a row after n routes.
def walked(+open: Bool, n: Nat, todo: List<&2,Route>, +routes: List<&2,Route>, +r: Value, at: Place) -> Bool:
  match n todo at:
    case _ _ Ended{}: True{}
    case _ _ Missing{}: False{}
    case 0n _ Found{_,_}: open
    case 1n+_ Nil{} Found{_,_}: True{}
    case 1n+ +m Route{gate,steps,returns} <> more Found{+i,+row}:
      Bool.and(walked(open,m,routes,routes,r,depart(follows(gate,i,row),steps,r,returns,Found{i,row})),
        walked(open,1n+m,more,routes,r,Found{i,row}))

# The rows that a query visits from a row at the given depth.
def reaches(+r: Value, +field: Nat, +routes: List<&2,Route>, +last: Nat, start: Value, depth: Value) -> Value:
  match start depth:
    case Good{Word{i}} Good{Word{d}}:
      bit(walked(True{},Nat.sub(1n+last,d),routes,routes,r,enter(member(r,field),i)))
    case _ _: Fault{}

def row_count(table: Value) -> Nat:
  match table:
    case Good{Table{xs}}: rows(xs)
    case _: 0n

# Every path from a row ends before it has visited more rows than the
# table holds. A path that comes back to a row never ends.
def ends(+r: Value, +field: Nat, +routes: List<&2,Route>, start: Value) -> Value:
  match start:
    case Good{Word{i}}:
      +table = member(r,field)
      bit(walked(False{},row_count(table),routes,routes,r,enter(table,i)))
    case _: Fault{}

# A path can also go through a second table, such as the fields of a type.
# A hop starts at a row of one of the two tables, and its last step
# finds a row of either one when its route returns.
type Hop is Data:
  Hop{second: Bool, into: Bool, route: Route}

# A path is at a row of the first table in stage one and of the second in
# stage zero. The first number counts the rows of the first table. The
# third counts the places in the second table since the last of these
# rows, also the end of a list, as a loop over the list does.
# Only an open path in the first table may reach its depth cutoff at
# a row. A list in the second table must always end within its visits.
def toured(n: Nat, stage: Nat, f: Nat, todo: List<&2,Hop>, +hops: List<&2,Hop>, +full: Nat, +r: Value, at: Place, +open: Bool) -> Bool:
  match n stage f todo at:
    case _ 0n 0n _ _: False{}
    case _ _ _ _ Ended{}: True{}
    case _ _ _ _ Missing{}: False{}
    case 0n 1n _ _ Found{_,_}: open
    case 0n _ _ _ Found{_,_}: False{}
    case 1n+_ 0n 1n+_ Nil{} Found{_,_}: True{}
    case 1n+ +m 0n 1n+ +g Hop{second,+into,Route{gate,steps,returns}} <> more Found{+i,+row}:
      +next = depart(Bool.and(second,follows(gate,i,row)),steps,r,returns,Found{i,row})
      Bool.and(Bool.pick(Bool,into,toured(1n+m,0n,g,hops,hops,full,r,next,open),toured(m,1n,0n,hops,hops,full,r,next,open)),
        toured(1n+m,0n,1n+g,more,hops,full,r,Found{i,row},open))
    case 1n+_ 1n _ Nil{} Found{_,_}: True{}
    case 1n+ +m 1n +f Hop{second,+into,Route{gate,steps,returns}} <> more Found{+i,+row}:
      +next = depart(Bool.and(Bool.not(second),follows(gate,i,row)),steps,r,returns,Found{i,row})
      Bool.and(Bool.pick(Bool,into,toured(1n+m,0n,full,hops,hops,full,r,next,open),toured(m,1n,0n,hops,hops,full,r,next,open)),
        toured(1n+m,1n,f,more,hops,full,r,Found{i,row},open))
    case 1n+_ 2n+_ _ _ Found{_,_}: False{}

# Every path from a row ends before it has visited more rows of the first
# table than that holds, and between two of them more of the second one.
def tours(+r: Value, +field: Nat, +other: Nat, +hops: List<&2,Hop>, start: Value) -> Value:
  match start:
    case Good{Word{i}}:
      +table = member(r,field)
      bit(toured(row_count(table),1n,0n,hops,hops,visits(member(r,other)),r,enter(table,i),False{}))
    case _: Fault{}

# As for reaches, the last depth is the last one that can recurse.
def visits_two(+r: Value, +field: Nat, +other: Nat, +hops: List<&2,Hop>, +last: Nat, start: Value, depth: Value) -> Value:
  match start depth:
    case Good{Word{i}} Good{Word{d}}:
      bit(toured(Nat.sub(1n+last,d),1n,0n,hops,hops,visits(member(r,other)),r,enter(member(r,field),i),True{}))
    case _ _: Fault{}

# Update an existing field. Keep the order and all other fields. A
# missing key or a failed right-hand side makes the whole update fail.
def replace(record: Atom, +ordinal: Nat, +value: Atom) -> Value:
  match record:
    case Field{+key, old, +rest}:
      choose(bit(Nat.is_eq(key, ordinal)),
        Good{Field{key, value, rest}}, put(key, Good{old}, replace(rest, ordinal, value)))
    case _:
      Fault{}

def update(value: Value, record: Value, ordinal: Nat) -> Value:
  match value record:
    case Good{v} Good{r}:
      replace(r, ordinal, v)
    case _ _:
      Fault{}

# Equality evaluates the right operand even when the left bit is false.
def compare_bits(same: Bool, +a: Bool, b: Value) -> Value:
  match b:
    case Good{Bit{+v}}:
      bit(Bool.pick(Bool,same,Bool.pick(Bool,a,v,Bool.not(v)),Bool.pick(Bool,a,Bool.not(v),v)))
    case _: Fault{}

def logic(op: Op, a: Bool, b: Value) -> Value:
  match op:
    case And{}:
      choose(Good{Bit{a}}, b, Good{Bit{False{}}})
    case Or{}:
      choose(Good{Bit{a}}, Good{Bit{True{}}}, b)
    case Eq{}:
      compare_bits(True{},a,b)
    case Ne{}:
      compare_bits(False{},a,b)
    case _:
      Fault{}

# Goose unsigned subtraction wraps, including in debug builds (spec 6.2).
# For 0 <= a < b < modulus the wrapped result is modulus + a - b.
def checked(ok: Bool, difference: Nat) -> Value:
  match ok:
    case True{}:
      Good{Word{difference}}
    case False{}:
      Fault{}

# Cancel a common prefix. If only the subtrahend has bytes left,
# subtract that remainder from the word modulus.
def difference(width: Nat, a: Nat, b: Nat) -> Nat:
  match a b:
    case 0n 0n:
      0n
    case 0n 1n+y:
      Nat.sub(Z.weight(width), 1n+y)
    case 1n+x 0n:
      1n+x
    case 1n+x 1n+y:
      difference(width, x, y)

# Decimal text of a natural number, least significant digit first, in
# front of an already written suffix. At most k digits are produced.
def decimal(k: Nat,x: Nat,zs: List<&2,Nat>) -> List<&2,Nat>:
  match k x:
    case _ 0n: zs
    case 0n 1n+y: zs
    case 1n+j 1n++y:
      decimal(j,Nat.div(1n+y,10n),Nat.add(48n,Nat.mod(1n+y,10n)) <> zs)

# Zero still has one digit.
def digits_of(+k: Nat,x: Nat) -> List<&2,Nat>:
  match x:
    case 0n: [48n]
    case 1n+y: decimal(k,1n+y,[])

# The magnitude of a negative i64 is at most 2^63, so twenty digits
# suffice for every pattern, including the minimum.
def signed_digits(+x: Nat) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,Z.high(63n,x),45n <> digits_of(20n,difference(64n,0n,x)),digits_of(20n,x))

def buffer_tail(data: List<&2,Nat>) -> Value:
  Good{Buffer{Nil{},data}}

# The meaning of the builtin buffer.format on an i64.
def signed_text(value: Value) -> Value:
  match value:
    case Good{Word{x}}: buffer_tail(signed_digits(x))
    case _: Fault{}

# The interpreter receives a compatibility parameter with the wrapping
# policy. The i64 instruction itself fixes the modulus, including for
# signed subtraction whose exact answer can have a negative sign.
def subtract(policy: Policy, +a: Nat, +b: Nat) -> Value:
  match policy:
    case Exact{}:
      checked(Nat.is_le(b, a), Nat.sub(a, b))
    case Modulo{m}:
      word(difference(64n, a, b))

# In rank order, zero has rank 2^k and the most negative word has
# rank zero. A signed value x is represented by rank(x) minus 2^k.
def offset(negative: Bool, half: Nat, x: Nat) -> Nat:
  match negative:
    case True{}:
      Nat.sub(x,half)
    case False{}:
      Nat.add(half,x)

def rank(+k: Nat, +x: Nat) -> Nat:
  offset(Z.high(k,x),Z.weight(k),x)

# The true result has rank a-b. Check both ends of the signed
# interval without performing a possibly overflowing operation.
def representable(k: Nat, +a: Nat, +b: Nat) -> Bool:
  Bool.and(Nat.is_le(b,a),Nat.is_lt(a,Nat.add(b,Z.weight(1n+k))))

type Math is Data:
  Plus{}
  Minus{}

def test(op: Math, +k: Nat, x: Nat, y: Nat) -> Bool:
  match op:
    case Plus{}:
      representable(k,Nat.add(x,y),Z.weight(k))
    case Minus{}:
      representable(k,Nat.add(x,Z.weight(k)),y)

# For operands in [0,H), the sum fits exactly when it is below H
# and the difference always fits. Avoid materializing the sign weight.
# SignedMath.quick proves equivalence to the signed rank test.
def nonzero(op: Math, +k: Nat, +x: Nat, +y: Nat) -> Bool:
  match op:
    case Plus{}:
      Bool.pick(Bool,Bool.or(Z.high(k,x),Z.high(k,y)),
        test(Plus{},k,rank(k,x),rank(k,y)),Bool.not(Z.high(k,Nat.add(x,y))))
    case Minus{}:
      Bool.or(Bool.not(Bool.or(Z.high(k,x),Z.high(k,y))),
              test(Minus{},k,rank(k,x),rank(k,y)))

# Checking a zero second operand needs no arithmetic. This also
# keeps the sign weight symbolic in proofs on open operands.
def guard(op: Math, +k: Nat, y: Nat, x: Nat) -> Bool:
  match y x:
    case 0n _:
      True{}
    case 1n+j 0n:
      nonzero(op,k,0n,1n+j)
    case 1n+j 1n+i:
      nonzero(op,k,1n+i,1n+j)

def safe(op: Math, +k: Nat, x: Nat, y: Nat) -> Bool:
  guard(op,k,y,x)

# Defer division by the word modulus until both heads are known.
# Arithmetic.addition proves this computes the residue of a+b.
def sum(n: Nat, a: Nat, b: Nat) -> Nat:
  match a b:
    case 0n 0n:
      0n
    case 0n 1n+j:
      Nat.mod(1n+j,Z.weight(n))
    case 1n+i 0n:
      Nat.mod(1n+i,Z.weight(n))
    case 1n+i 1n+j:
      Nat.mod(Nat.add(1n+i,1n+j),Z.weight(n))

def result(op: Math, n: Nat, a: Nat, b: Nat) -> Nat:
  match op:
    case Plus{}:
      sum(n,a,b)
    case Minus{}:
      difference(n,a,b)

def decide(check: Bool, policy: Policy, ok: Bool, value: Nat) -> Value:
  match check policy:
    case True{} _:
      bit(ok)
    case False{} Exact{}:
      checked(ok,value)
    case False{} Modulo{m}:
      word(value)

# Keep a large left literal in its compact representation until the
# right operand is known. SignedMath proves both conversions.
def bound_result(op: Math, n: Nat, sign: Bool, bits: Nat, b: Nat) -> Nat:
  match b:
    case 0n:
      result(op,n,B.boundary(sign,bits),0n)
    case 1n+j:
      result(op,n,B.boundary(sign,bits),1n+j)

def bound_safe(op: Math, k: Nat, sign: Bool, bits: Nat, b: Nat) -> Bool:
  match b:
    case 0n:
      True{}
    case 1n+j:
      safe(op,k,B.boundary(sign,bits),1n+j)

# Preserve the compact bit pattern until the right operand is known.
def packed_result(op: Math, n: Nat, bits: List<&2,Bool>, y: Nat) -> Nat:
  match y:
    case 0n: result(op,n,B.value(bits),0n)
    case 1n+j: result(op,n,B.value(bits),1n+j)

def packed_safe(op: Math, k: Nat, bits: List<&2,Bool>, y: Nat) -> Bool:
  match y:
    case 0n: True{}
    case 1n+j: safe(op,k,B.value(bits),1n+j)

type Operand is Data:
  Plain{value: Nat}
  Edge{negative: Bool, bits: Nat}
  Packed{bits: List<&2,Bool>}

def operands(+k: Nat, +op: Math, check: Bool, policy: Policy, x: Maybe<&2,Operand>, y: Maybe<&2,Nat>) -> Value:
  match x y:
    case Some{Plain{+a}} Some{+b}:
      decide(check,policy,safe(op,k,a,b),result(op,1n+k,a,b))
    case Some{Packed{+bits}} Some{+b}:
      decide(check,policy,packed_safe(op,k,bits,b),packed_result(op,1n+k,bits,b))
    case Some{Edge{+s,+i}} Some{+b}:
      decide(check,policy,bound_safe(op,k,s,i,b),bound_result(op,1n+k,s,i,b))
    case _ _:
      Fault{}

def pattern(v: Atom) -> Maybe<&2,Nat>:
  match v:
    case Word{n}:
      Some{n}
    case Limit{sign,n}:
      Some{B.boundary(sign,n)}
    case Power{n}:
      Some{Z.weight(n)}
    case Flags{xs}:
      Some{B.value(xs)}
    case _:
      None{}

def literal(v: Atom) -> Maybe<&2,Operand>:
  match v:
    case Word{n}:
      Some{Plain{n}}
    case Limit{sign,n}:
      Some{Edge{sign,n}}
    case Power{n}:
      Some{Plain{Z.weight(n)}}
    case Flags{xs}:
      Some{Packed{xs}}
    case _:
      None{}

def calculate_at(k: Nat, op: Math, check: Bool, policy: Policy, x: Value, y: Value) -> Value:
  match x y:
    case Good{a} Good{b}:
      operands(k,op,check,policy,literal(a),pattern(b))
    case _ _:
      Fault{}

def calculate(op: Math, check: Bool, policy: Policy, x: Value, y: Value) -> Value:
  calculate_at(63n,op,check,policy,x,y)

# The exact counter fragment admits 0 <= b <= a < 2^63. No subtraction
# in this range can underflow or overflow signed i64. After lowering,
# i64.sub acts directly on the bit patterns.
def debit(policy: Policy, negative: Bool, a: Nat, b: Nat) -> Value:
  match policy negative:
    case Exact{} True{}:
      Fault{}
    case p _:
      subtract(p, a, b)

def multiply(width: Nat, a: Nat, b: Nat) -> Nat:
  match a b:
    case 0n _:
      0n
    case 1n+i 0n:
      0n
    case 1n+i 1n+j:
      Nat.mod(Nat.mul(1n+i,1n+j),Z.weight(width))

# Keep an immediate as a short bit vector until the variable operand
# is available. Hash.literal_product proves the same modular product.
def by_literal(width: Nat, a: Nat, bits: List<&2,Bool>) -> Nat:
  match a:
    case 0n:
      0n
    case 1n+i:
      multiply(width,1n+i,B.value(bits))

# For signed (k+1)-bit inputs compare the exact magnitude with 2^k.
# Only a negative product can equal the endpoint in magnitude.
def absolute_at(k: Nat,negative: Bool,x: Nat) -> Nat:
  match negative:
    case True{}: Nat.sub(Z.weight(1n+k),x)
    case False{}: x

def absolute(negative: Bool,x: Nat) -> Nat:
  absolute_at(63n,negative,x)

def product_limit(bits: Nat,negative: Bool,n: Nat) -> Bool:
  match negative:
    case True{}: Bool.not(Z.high(bits,Nat.sub(n,1n)))
    case False{}: Bool.not(Z.high(bits,n))

def product_bound(negative: Bool,n: Nat) -> Bool:
  product_limit(63n,negative,n)

def product_fits_at(+k: Nat,a: Nat,b: Nat) -> Bool:
  match a:
    case 0n: True{}
    case 1n++x:
      match b:
        case 0n: True{}
        case 1n++y:
          +left = Z.high(k,1n+x)
          +right = Z.high(k,1n+y)
          product_limit(k,Bool.xor(left,right),Nat.mul(absolute_at(k,left,1n+x),absolute_at(k,right,1n+y)))

def product_fits(a: Nat,b: Nat) -> Bool:
  product_fits_at(63n,a,b)

# The all-ones value lies immediately before 2^64. Detect it with
# two adjacent threshold tests so comparison never builds that numeral.
def negative_equal(k: Nat, +x: Nat) -> Bool:
  match k:
    case 0n:
      Bool.and(Z.high(64n,1n+x),Bool.not(Z.high(64n,x)))
    case 1n+i:
      # Delay decoding a compact negative constant until the word
      # being compared is known. In particular MIN has 63 zero bits.
      match x:
        case 0n: Nat.is_eq(0n,B.boundary(True{},1n+i))
        case 1n+j: Nat.is_eq(1n+j,B.boundary(True{},1n+i))

# Signed division truncates toward zero. Unlike addition, subtraction
# and multiplication, both traps survive the wrapping policy.
def div_overflow(x: Nat,y: Nat) -> Bool:
  Bool.and(negative_equal(63n,x),negative_equal(0n,y))

def div_safe(x: Nat,+y: Nat) -> Bool:
  Bool.not(Bool.or(Nat.is_eq(y,0n),div_overflow(x,y)))

def signed_bits(width: Nat,negative: Bool,q: Nat) -> Nat:
  match negative q:
    case True{} 1n+i: Nat.sub(Z.weight(width),1n+i)
    case _ n: n

def quotient(x: Nat,y: Nat) -> Nat:
  match x y:
    case 0n _: 0n
    case _ 0n: 0n
    case 1n++i 1n++j:
      +left = Z.high(63n,1n+i)
      +right = Z.high(63n,1n+j)
      signed_bits(64n,Bool.xor(left,right),Nat.div(absolute(left,1n+i),absolute(right,1n+j)))

def divide(test: Bool,+x: Nat,+y: Nat) -> Value:
  match test:
    case True{}: bit(div_safe(x,y))
    case False{}: checked(div_safe(x,y),quotient(x,y))

# rem_s gives the dividend's sign to a nonzero residue. The emitted
# correction uses a wrapping subtraction even for a MIN divisor.
def rem_at(+k: Nat,x: Nat,y: Nat) -> Nat:
  match x y:
    case 0n _: 0n
    case _ 0n: 0n
    case 1n++i 1n++j:
      +left = Z.high(k,1n+i)
      right = Z.high(k,1n+j)
      signed_bits(1n+k,left,Nat.mod(absolute_at(k,left,1n+i),absolute_at(k,right,1n+j)))

def rem_signed(x: Nat,y: Nat) -> Nat:
  rem_at(63n,x,y)

def abs_divisor(+y: Nat) -> Nat:
  Bool.pick(Nat,Cmp.is_lt(Z.compare(y,0n)),difference(64n,0n,y),y)

def adjust(+raw: Nat,y: Nat) -> Nat:
  Bool.pick(Nat,Cmp.is_lt(Z.compare(raw,0n)),sum(64n,raw,abs_divisor(y)),raw)

def remainder(x: Nat,+y: Nat) -> Value:
  checked(Bool.not(Nat.is_eq(y,0n)),adjust(rem_signed(x,y),y))

def unsigned_result(residue: Bool,x: Nat,y: Nat) -> Nat:
  match residue:
    case True{}: Nat.mod(x,y)
    case False{}: Nat.div(x,y)

def unsigned_divide(residue: Bool,x: Nat,+y: Nat) -> Value:
  checked(Bool.not(Nat.is_eq(y,0n)),unsigned_result(residue,x,y))

def arithmetic(op: Op, policy: Policy, +a: Nat, +b: Nat) -> Value:
  match op:
    case Eq{}:
      Good{Bit{Nat.is_eq(a, b)}}
    case Ne{}:
      Good{Bit{Nat.is_ne(a, b)}}
    case Lt{}:
      Good{Bit{Nat.is_lt(a, b)}}
    case Gt{}:
      Good{Bit{Nat.is_gt(a, b)}}
    case Le{}:
      Good{Bit{Nat.is_le(a, b)}}
    case Ge{}:
      Good{Bit{Nat.is_ge(a, b)}}
    case BitXor{width}:
      word(B.exclusive(width,a,b))
    case Multiply{width}:
      word(multiply(width,a,b))
    case UnsignedDiv{residue}:
      unsigned_divide(residue,a,b)
    case SignedRem{}:
      remainder(a,b)
    case SignedDiv{check}:
      divide(check,a,b)
    case SignedMul32{}:
      decide(False{},policy,product_fits_at(31n,a,b),multiply(32n,a,b))
    case SignedMul{check}:
      decide(check,policy,product_fits(a,b),multiply(64n,a,b))
    case WrapAdd{width}:
      word(sum(width,a,b))
    case WrapSub{width}:
      word(difference(width,a,b))
    case ShiftLeft{width}:
      word(B.low(width,B.shift(b,a)))
    case BitOr{width}:
      word(B.disjoin(width,a,b))
    case BitAnd{width}:
      word(B.masked(width,a,b))
    case AndNot64{}:
      word(B.and_not(64n,a,b))
    case SignedLt{}:
      bit(Cmp.is_lt(Z.compare(a, b)))
    case SignedGt{}:
      bit(Cmp.is_gt(Z.compare(a, b)))
    case SignedLe{}:
      bit(Cmp.is_le(Z.compare(a, b)))
    case SignedGe{}:
      bit(Cmp.is_ge(Z.compare(a, b)))
    case SignedLt32{}:
      bit(Cmp.is_lt(Z.compare32(a, b)))
    case SignedGt32{}:
      bit(Cmp.is_gt(Z.compare32(a, b)))
    case SignedLe32{}:
      bit(Cmp.is_le(Z.compare32(a, b)))
    case SignedGe32{}:
      bit(Cmp.is_ge(Z.compare32(a, b)))
    case Join{n, True{}}:
      word(B.join(n, a, b))
    case Join{n, False{}}:
      word(B.join(n, b, a))
    case Sub{}:
      subtract(policy, a, b)
    case SignedSub{}:
      debit(policy, Z.high(63n, a), a, b)
    case _:
      Fault{}

# The right operand is a nonnegative i64 constant. Keep the two
# comparison forms separate in the syntax and only combine them here.
def threshold(op: Op, inclusive: Bool, bits: Nat, x: Nat) -> Value:
  match op inclusive:
    case BitAnd{32n} False{}:
      Good{Flags{B.intersect(B.digits(32n,x),B.truncate(32n,B.unit64(bits)))}}
    case BitOr{32n} False{}:
      Good{Flags{B.union(B.digits(32n,x),B.truncate(32n,B.unit64(bits)))}}
    case BitOr{64n} False{}:
      Good{Flags{B.union(B.digits(64n,x),B.unit64(bits))}}
    case BitAnd{64n} False{}:
      word(B.single(bits,x))
    # A compact 2^32-1 mask keeps the low 32 bits (Mask.low_mask).
    case BitAnd{64n} True{}:
      word(B.low(bits,x))
    case Lt{} False{}:
      bit(Bool.not(Z.high(bits,x)))
    case Le{} True{}:
      bit(Bool.not(Z.high(bits,x)))
    case SignedLt{} False{}:
      bit(Z.fits(bits, x))
    case SignedLe{} True{}:
      bit(Z.fits(bits, x))
    case SignedGe{} False{}:
      bit(Bool.not(Z.fits(bits, x)))
    case SignedGt{} True{}:
      bit(Bool.not(Z.fits(bits, x)))
    case _ _:
      Fault{}

# For a negative word x, the unsigned comparison with -2^k is a
# threshold on the quotient after removing the low k positions.
# SignedGroups.lower_bound proves this evaluation with 64-bit operands.
def lower_bound(+k: Nat, +x: Nat) -> Bool:
  Bool.or(Bool.not(Z.high(63n,x)),Z.high(Nat.sub(64n,k),1n+B.high(k,x)))

# The order of x and the constant -2^k. For k above zero this waits for
# x, so that comparing two programs does not write out the constant.
def beside(+k: Nat, x: Nat) -> Cmp:
  match x:
    case 0n:
      Z.compare(0n,B.boundary(True{},k))
    case 1n+y:
      Z.compare(1n+y,B.boundary(True{},k))

def against(k: Nat, x: Nat) -> Cmp:
  match k:
    case 0n:
      Z.compare(x,B.boundary(True{},0n))
    case 1n+j:
      beside(1n+j,x)

# Compare the actual 64-bit pattern of a compact negative constant.
# Equality works on bits, while ordered comparisons must inspect signs.
def negative(op: Op, bits: Nat, x: Nat) -> Value:
  match op:
    case BitXor{64n}:
      word(B.xor_negative(x,bits))
    case Eq{}:
      bit(negative_equal(bits,x))
    case Ne{}:
      bit(Bool.not(negative_equal(bits,x)))
    case SignedLt{}:
      bit(Bool.not(lower_bound(bits,x)))
    case SignedGe{}:
      bit(lower_bound(bits,x))
    case SignedGt{}:
      bit(Cmp.is_gt(against(bits,x)))
    case SignedLe{}:
      bit(Cmp.is_le(against(bits,x)))
    case _:
      Fault{}

# XOR a compact literal a bit at a time. Never materialize the entire
# seed as a unary number before the variable operand is known. Missing
# high bits are zero. Hash.seeded proves equivalence for any width.
def pattern_xor(width: Nat, bits: List<&2,Bool>, +x: Nat) -> Nat:
  match width bits:
    case 0n _:
      0n
    case 1n+n Nil{}:
      B.exclusive_bits(1n+n,0n,x)
    case 1n+n b <> tail:
      B.push(Bool.xor(B.odd(x),b),pattern_xor(n,tail,B.half(x)))

def seeded(width: Nat, bits: List<&2,Bool>, x: Nat) -> Nat:
  match x:
    case 0n:
      pattern_xor(width,bits,0n)
    case 1n+y:
      pattern_xor(width,bits,1n+y)

def with_flags(op: Op, a: Nat, xs: List<&2,Bool>) -> Value:
  match op:
    case BitXor{64n}:
      word(seeded(64n,xs,a))
    case BitXor{32n}:
      Good{Flags{B.xor(B.digits(32n,a),B.truncate(32n,xs))}}
    case BitAnd{32n}:
      Good{Flags{B.intersect(B.digits(32n,a),B.truncate(32n,xs))}}
    case BitOr{32n}:
      Good{Flags{B.union(B.digits(32n,a),B.truncate(32n,xs))}}
    case BitXor{8n}:
      word(B.value(B.xor(B.digits(8n,a),B.truncate(8n,xs))))
    case BitXor{16n}:
      word(B.value(B.xor(B.digits(16n,a),B.truncate(16n,xs))))
    case SignedLt32{}:
      bit(B.signed_below(B.digits(32n,a),B.truncate(32n,xs),False{}))
    case SignedLe32{}:
      bit(B.signed_below(B.digits(32n,a),B.truncate(32n,xs),True{}))
    case SignedGt32{}:
      bit(Bool.not(B.signed_below(B.digits(32n,a),B.truncate(32n,xs),True{})))
    case SignedGe32{}:
      bit(Bool.not(B.signed_below(B.digits(32n,a),B.truncate(32n,xs),False{})))
    case Lt{}:
      bit(B.unsigned_below(B.digits(64n,a),B.truncate(64n,xs),False{}))
    case Multiply{32n}:
      Good{Flags{B.digits(32n,by_literal(32n,a,xs))}}
    case Multiply{64n}:
      word(by_literal(64n,a,xs))
    case BitAnd{64n}:
      word(B.value(B.intersect(B.digits(64n,a),xs)))
    case Eq{}:
      bit(B.matches(xs,a))
    case Ne{}:
      bit(Bool.not(B.matches(xs,a)))
    case _:
      Fault{}

# Preserve compact constants for masks and comparisons. A checked
# product needs the actual i64 word for both policies.
def product(op: Op) -> Bool:
  match op:
    case SignedMul{_}: True{}
    case _: False{}

# Delay the large numeral until the other operand is nonzero.
# Product.factor proves the zero shortcut for both policies.
def factor(x: Nat,bits: Nat) -> Nat:
  match x:
    case 0n: 0n
    case 1n+i: Z.weight(bits)

def by_power(mul: Bool,op: Op,policy: Policy,x: Nat,bits: Nat) -> Value:
  match mul:
    case True{}:
      +x = x
      arithmetic(op,policy,x,factor(x,bits))
    case False{}: threshold(op,False{},bits,x)

# Keep the immediate compact until the multiplicand is known. The zero
# case follows the first branch of product_fits_at for every multiplier.
def literal_fits(x: Nat, bits: List<&2,Bool>) -> Bool:
  match x:
    case 0n: True{}
    case 1n+i: product_fits(1n+i,B.value(bits))

def checked_product(op: Op) -> Maybe<&2,Bool>:
  match op:
    case SignedMul{check}: Some{check}
    case _: None{}

def by_bits(test: Maybe<&2,Bool>, op: Op, policy: Policy, +x: Nat, +bits: List<&2,Bool>) -> Value:
  match test:
    case Some{check}:
      decide(check,policy,literal_fits(x,bits),by_literal(64n,x,bits))
    case None{}:
      with_flags(op,x,bits)

def right(op: Op, policy: Policy, a: Nat, b: Value) -> Value:
  match b:
    case Good{Word{y}}:
      arithmetic(op, policy, a, y)
    case Good{Flags{bits}}:
      +op = op
      by_bits(checked_product(op),op,policy,a,bits)
    case Good{Power{bits}}:
      +op = op
      by_power(product(op),op,policy,a,bits)
    case Good{Limit{False{}, bits}}:
      threshold(op, True{}, bits, a)
    case Good{Limit{True{}, bits}}:
      negative(op, bits, a)
    case _:
      Fault{}

def below64(top: Nat, width: Nat, bound: Nat, bits: List<&2,Bool>) -> Value:
  match bound:
    case 64n: bit(B.fits_below(top,6n,B.truncate(width,bits)))
    case _: Fault{}

# A call such as node_origin can return a compact i32 -1.
# Testing that result against zero only needs its sign bit.
def below32(bound: Nat, bits: List<&2,Bool>) -> Value:
  match bound:
    case 0n: bit(B.at(31n,bits))
    case k: below64(31n,32n,k,bits)

# Preserve a union of named flags in bit form. Converting intermediate
# masks to unary naturals can exhaust the kernel before the next OR.
def combine(b: Value, op: Op, xs: List<&2,Bool>) -> Value:
  match b op:
    case Good{Limit{True{},k}} SignedGe{}:
      bit(B.fits_above(k,B.truncate(64n,xs)))
    case Good{Power{k}} SignedLt{}:
      bit(B.fits_below(63n,k,B.truncate(64n,xs)))
    case Good{Word{n}} BitAnd{+width}:
      word(B.value(B.intersect(B.truncate(width,xs),B.digits(width,n))))
    case Good{Word{n}} Eq{}:
      bit(B.matches(xs,n))
    case Good{Word{n}} Ne{}:
      bit(Bool.not(B.matches(xs,n)))
    # A compact i64 literal AND (2^k - 1) keeps its low k bits.
    # Pad the result back to a full word without expanding the literal.
    case Good{Limit{False{},k}} BitAnd{64n}:
      Good{Flags{B.truncate(64n,B.truncate(k,xs))}}
    case Good{Word{n}} BitOr{32n}:
      Good{Flags{B.union(B.truncate(32n,xs),B.digits(32n,n))}}
    case Good{Flags{ys}} BitOr{32n}:
      Good{Flags{B.union(B.truncate(32n,xs),B.truncate(32n,ys))}}
    case Good{Word{n}} BitXor{width}:
      word(seeded(width,xs,n))
    case Good{Word{n}} BitOr{64n}:
      Good{Flags{B.union(xs,B.digits(64n,n))}}
    case Good{Power{n}} BitOr{64n}:
      Good{Flags{B.union(xs,B.unit64(n))}}
    case Good{Flags{ys}} BitOr{64n}:
      Good{Flags{B.union(xs,ys)}}
    case Good{Word{n}} SignedGe32{}: within(Nat.is_eq(n,0n),bit(Bool.not(B.at(31n,xs))))
    case Good{Word{n}} SignedLt{}: below64(63n,64n,n,xs)
    case Good{Word{n}} SignedLt32{}: below32(n,xs)
    case _ _:
      Fault{}

# Only subtraction and signed multiplication need the arithmetic policy.
# Select it before inspecting either operand, so even a conditional
# or faulting expression can be passed intact to a bitwise writer.
def effective(policy: Policy, op: Op) -> Policy:
  match policy op:
    case Exact{} _:
      Exact{}
    case Modulo{m} Sub{}:
      Modulo{m}
    case Modulo{m} SignedSub{}:
      Modulo{m}
    case Modulo{m} SignedMul32{}:
      Modulo{m}
    case Modulo{m} SignedMul{_}:
      Modulo{m}
    case _ _:
      Exact{}

# Endpoints are carried as compact immediates. Do not construct the
# magnitude of MIN or MAX before the divisor is available.
def endpoint_magnitude(low: Bool,k: Nat) -> Nat:
  match low:
    case True{}: Z.weight(k)
    case False{}: Z.mask(k)

def endpoint_safe(low: Bool,+y: Nat) -> Bool:
  Bool.not(Bool.or(Nat.is_eq(y,0n),Bool.and(low,negative_equal(0n,y))))

def endpoint_quotient(+k: Nat,+low: Bool,y: Nat) -> Nat:
  match y:
    case 0n: 0n
    case 1n++i:
      +neg = Z.high(k,1n+i)
      d = absolute_at(k,neg,1n+i)
      signed_bits(1n+k,Bool.xor(low,neg),Nat.div(endpoint_magnitude(low,k),d))

def endpoint_divide(+low: Bool,check: Bool,k: Nat,+y: Nat) -> Value:
  match check k:
    case True{} 63n: bit(endpoint_safe(low,y))
    case False{} 63n: checked(endpoint_safe(low,y),endpoint_quotient(63n,low,y))
    case _ _: Fault{}

# A helper can return a compact -2^k sentinel. Its signed bit is
# set exactly for k < 64. A cast to u64 retains that bit pattern.
def against_zero(b: Value, op: Op, k: Nat) -> Value:
  match b op:
    case Good{Flags{xs}} Multiply{64n}:
      word(by_literal(64n,B.boundary(True{},k),xs))
    case Good{Word{0n}} SignedLt{}:
      bit(Nat.is_lt(k,64n))
    case Good{Word{0n}} SignedGe{}:
      bit(Nat.is_ge(k,64n))
    case _ _:
      Fault{}

# A zero inverted in place is the all-ones word. Keep the compact
# representation until the variable shift selects its suffix.
def flip_mask(low: Bool,k: Nat,v: Atom) -> Value:
  match low k v:
    case True{} 0n Word{0n}: boundary(True{},0n)
    case True{} 0n Word{1n+x}: word(B.xor_negative(1n+x,0n))
    case _ _ _: Fault{}

def high_mask(low: Bool,k: Nat,v: Atom) -> Value:
  match low k v:
    case True{} 0n Word{n}: word(B.boundary(True{},n))
    case _ _ _: Fault{}

def boundary_action(op: Op,low: Bool,k: Nat,v: Atom) -> Value:
  match op:
    case BitXor{64n}: flip_mask(low,k,v)
    case ShiftLeft{64n}: high_mask(low,k,v)
    case SignedDiv{check}:
      match v:
        case Word{y}: endpoint_divide(low,check,k,y)
        case _: Fault{}
    case SignedGe{}:
      match v:
        case Limit{True{},n}: bit(B.fits_above(n,B.endpoint(low,k)))
        case value: Bool.pick(Value,low,against_zero(Good{value},SignedGe{},k),Fault{})
    case SignedLt{}:
      match v:
        case Power{n}: bit(B.fits_below(63n,n,B.endpoint(low,k)))
        case Word{64n}: bit(B.fits_below(63n,6n,B.endpoint(low,k)))
        case value: Bool.pick(Value,low,against_zero(Good{value},SignedLt{},k),Fault{})
    case BitAnd{width}: combine(Good{v},BitAnd{width},B.endpoint(low,k))
    # The literal can also be the value that a call returned.
    case Eq{}:
      match v:
        case Word{x}: Bool.pick(Value,low,bit(negative_equal(k,x)),Fault{})
        case _: Fault{}
    case other:
      match low:
        case True{}: against_zero(Good{v},other,k)
        case False{}: Fault{}

def from_boundary(b: Value,low: Bool,op: Op,k: Nat) -> Value:
  match b:
    case Fault{}: Fault{}
    case Good{v}: boundary_action(op,low,k,v)

def left_product(op: Op,policy: Policy,bits: Nat,b: Maybe<&2,Nat>) -> Value:
  match b:
    case Some{+x}: arithmetic(op,policy,factor(x,bits),x)
    case None{}: Fault{}

def from_power(mul: Bool,op: Op,policy: Policy,bits: Nat,b: Value) -> Value:
  match mul:
    case True{}:
      match b:
        case Good{v}: left_product(op,policy,bits,pattern(v))
        case Fault{}: Fault{}
    case False{}: combine(b,op,B.unit64(bits))

def any_bit(bits: List<&2,Bool>) -> Bool:
  match bits:
    case Nil{}: False{}
    case True{} <> _: True{}
    case False{} <> xs: any_bit(xs)

def nan_bits(+frac: Nat,+exp: Nat,+bits: List<&2,Bool>) -> Bool:
  Bool.and(B.uniform(True{},B.truncate(exp,B.skip(frac,bits))),any_bit(B.truncate(frac,bits)))

def ordered64(+x: Nat) -> Bool:
  Bool.not(nan_bits(52n,11n,B.digits(64n,x)))

def ordered32(+x: Nat) -> Bool:
  Bool.not(nan_bits(23n,8n,B.digits(32n,x)))

# For ordered binary32 and binary64 numbers, the biased exponent
# followed by the fraction orders the magnitudes, including subnormal
# values and infinity. Reverse this order for two negative values.
def magnitude_order(+a: List<&2,Bool>, +b: List<&2,Bool>) -> Cmp:
  Bool.pick(Cmp,B.unsigned_below(a,b,False{}),LT{},
    Bool.pick(Cmp,B.unsigned_below(b,a,False{}),GT{},EQ{}))

def float_magnitudes(left: Bool, right: Bool, a: List<&2,Bool>, b: List<&2,Bool>) -> Cmp:
  match left right:
    case True{} True{}: magnitude_order(b,a)
    case False{} False{}: magnitude_order(a,b)
    case True{} False{}: Bool.pick(Cmp,Bool.or(any_bit(a),any_bit(b)),LT{},EQ{})
    case False{} True{}: Bool.pick(Cmp,Bool.or(any_bit(a),any_bit(b)),GT{},EQ{})

def float_order(+top: Nat, +a: List<&2,Bool>, +b: List<&2,Bool>) -> Cmp:
  float_magnitudes(B.at(top,a),B.at(top,b),B.truncate(top,a),B.truncate(top,b))

# A NaN on either side makes only != true, even for identical payloads.
def float_test(op: Op, valid: Bool, c: Cmp) -> Value:
  match op:
    case Eq{}: bit(Bool.and(valid,Cmp.is_eq(c)))
    case Ne{}: bit(Bool.not(Bool.and(valid,Cmp.is_eq(c))))
    case Lt{}: bit(Bool.and(valid,Cmp.is_lt(c)))
    case Gt{}: bit(Bool.and(valid,Cmp.is_gt(c)))
    case Le{}: bit(Bool.and(valid,Cmp.is_le(c)))
    case Ge{}: bit(Bool.and(valid,Cmp.is_ge(c)))
    case _: Fault{}

def compare_float_bits(op: Op, +frac: Nat, +exp: Nat, +a: List<&2,Bool>, +b: List<&2,Bool>) -> Value:
  valid = Bool.and(Bool.not(nan_bits(frac,exp,a)),Bool.not(nan_bits(frac,exp,b)))
  float_test(op,valid,float_order(Nat.add(frac,exp),a,b))

# Only comparisons inspect the other operand of a floating value.
# In particular, logical and/or fault even if its width or right
# operand is not yet known in a proof of a short-circuit expression.
def float_relation(op: Op) -> Bool:
  match op:
    case Eq{}: True{}
    case Ne{}: True{}
    case Lt{}: True{}
    case Gt{}: True{}
    case Le{}: True{}
    case Ge{}: True{}
    case _: False{}

def float_compare(enabled: Bool, other: Value, op: Op, width: Nat, x: Nat) -> Value:
  match enabled other width:
    case True{} Good{Float{32n,y}} 32n:
      compare_float_bits(op,23n,8n,B.digits(32n,x),B.digits(32n,y))
    case True{} Good{Float{64n,y}} 64n:
      compare_float_bits(op,52n,11n,B.digits(64n,x),B.digits(64n,y))
    case _ _ _: Fault{}

def binary_with(op: Op, policy: Policy, a: Value, b: Value) -> Value:
  match a:
    case Fault{}:
      Fault{}
    case Good{Bit{x}}:
      logic(op, x, b)
    case Good{Word{x}}:
      right(op, policy, x, b)
    case Good{Float{width,x}}:
      +op = op
      float_compare(float_relation(op),b,op,width,x)
    case Good{Limit{low,k}}:
      from_boundary(b,low,op,k)
    case Good{Power{n}}:
      +op = op
      from_power(product(op),op,policy,n,b)
    case Good{Flags{xs}}:
      combine(b, op, xs)
    case _:
      Fault{}

def binary(+op: Op, policy: Policy, a: Value, b: Value) -> Value:
  binary_with(op,effective(policy,op),a,b)

# var i = 0; while i < limit && data[i] op byte { i++; }
# The comparison short-circuits the load. At zero remaining iterations
# the guard must be false. Exhaustion with a true guard is a fault.
def scan_test(+limit: Nat, data: Atom, op: Op, byte: Nat, +i: Nat) -> Value:
  choose(bit(Nat.is_lt(i, limit)), binary(op, Exact{}, index(data, Word{i}), word(byte)), bit(False{}))

def scan_steps(remaining: Nat, +limit: Nat, +data: Atom, +op: Op, +byte: Nat, +i: Nat) -> Value:
  match remaining:
    case 0n:
      choose(scan_test(limit, data, op, byte, i), Fault{}, word(i))
    case 1n+n:
      choose(scan_test(limit, data, op, byte, i), scan_steps(n, limit, data, op, byte, 1n+i), word(i))

def scan_value(op: Op, byte: Nat, limit: Atom, data: Atom) -> Value:
  match limit:
    case Word{+n}:
      scan_steps(n, n, data, op, byte, 0n)
    case _:
      Fault{}

def scan(op: Op, byte: Nat, limit: Value, data: Value) -> Value:
  match limit data:
    case Good{size} Good{view}:
      scan_value(op, byte, size, view)
    case _ _:
      Fault{}

# A continuing loop supplies both live locals. Its answer (a buffer
# or a counter) and any fault propagate without another step.
def resume(result: Value, step: @+a:Value -> @+b:Value -> Value) -> Value:
  match result:
    case Good{Pair{x,y}}:
      step(Good{x},Good{y})
    case other:
      other

# A strict binding inside an expression, for example after an early return.
def bind(+value: Value, body: @+v:Value -> Value) -> Value:
  seq(value, body(value))

# After a call mutates a reference, pattern-match its result once.
# Passing the fresh atom to the continuation avoids substituting the
# entire call at every later use. Both forms have identical strictness.
def chain(value: Value, body: @+v:Value -> Value) -> Value:
  match value:
    case Fault{}:
      Fault{}
    case Good{a}:
      body(Good{a})

def stage(refresh: Bool, value: Value, body: @+v:Value -> Value) -> Value:
  match refresh:
    case True{}:
      chain(value,body)
    case False{}:
      bind(value,body)

# IEEE interchange bits, with no arithmetic or host conversion.
def f32(bits: Nat) -> Value:
  Good{Float{32n, bits}}

def from32(v: Value) -> Value:
  match v:
    case Good{Word{bits}}:
      f32(bits)
    case _:
      Fault{}

def to32(v: Value) -> Value:
  match v:
    case Good{Float{32n, bits}}:
      word(bits)
    case _:
      Fault{}

law roundtrip32:
  for bits: Nat
  {to32(from32(word(bits))) == word(bits) : Value}

def roundtrip32(bits):
  {==}

def f64(bits: Nat) -> Value:
  Good{Float{64n, bits}}

# Conversions between binary64 and binary32 act on their bits, lowest
# first. The magnitude excludes the sign. A NaN has no single result in
# Wasm, which may choose its sign and payload, so converting one faults.
def glue(lo: List<&2,Bool>,hi: List<&2,Bool>) -> List<&2,Bool>:
  match lo:
    case Nil{}: hi
    case b <> xs: b <> glue(xs,hi)

def carry(up: Bool,bits: List<&2,Bool>) -> List<&2,Bool>:
  match up bits:
    case _ Nil{}: Nil{}
    case False{} b <> xs: b <> xs
    case True{} False{} <> xs: True{} <> xs
    case True{} True{} <> xs: False{} <> carry(True{},xs)

# Drop 1+n low bits and keep the next 31, the magnitude of a binary32.
# Round to nearest, with ties to an even result.
def round_bits(+n: Nat,+bits: List<&2,Bool>) -> List<&2,Bool>:
  +rest = B.truncate(31n,B.skip(1n+n,bits))
  odd = Bool.or(any_bit(B.truncate(n,bits)),B.at(0n,rest))
  carry(Bool.and(B.at(n,bits),odd),rest)

# A carry out of the fraction increments the exponent. It gives the
# smallest normal value after a subnormal and infinity after the largest.
# The exponent offset between the two formats is 1023 - 127 = 896.
def demoted(+exp: Nat,+frac: List<&2,Bool>) -> List<&2,Bool>:
  Bool.pick(List<&2,Bool>,Nat.is_lt(exp,897n),
    round_bits(Nat.add(28n,Nat.sub(897n,exp)),glue(frac,True{} <> Nil{})),
    Bool.pick(List<&2,Bool>,Nat.is_lt(exp,1151n),
      round_bits(28n,glue(frac,B.digits(8n,Nat.sub(exp,896n)))),
      B.zeros(23n,B.ones(8n))))

def demote_bits(+bits: List<&2,Bool>) -> List<&2,Bool>:
  glue(demoted(B.value(B.truncate(11n,B.skip(52n,bits))),B.truncate(52n,bits)),B.at(63n,bits) <> Nil{})

# Find the leading one of a subnormal fraction. Bit i has weight
# 2^(i - 149), so the binary64 exponent is 1023 - 149 + i.
def normalize(n: Nat,+frac: List<&2,Bool>) -> List<&2,Bool>:
  match n:
    case 0n: B.zeros(63n,Nil{})
    case 1n+ +i:
      Bool.pick(List<&2,Bool>,B.at(i,frac),
        B.zeros(Nat.sub(52n,i),glue(B.truncate(i,frac),B.digits(11n,Nat.add(874n,i)))),
        normalize(i,frac))

def promoted(+exp: Nat,+frac: List<&2,Bool>) -> List<&2,Bool>:
  Bool.pick(List<&2,Bool>,Nat.is_eq(exp,0n),normalize(23n,frac),
    Bool.pick(List<&2,Bool>,Nat.is_lt(exp,255n),
      B.zeros(29n,glue(frac,B.digits(11n,Nat.add(exp,896n)))),
      B.zeros(52n,B.ones(11n))))

def promote_bits(+bits: List<&2,Bool>) -> List<&2,Bool>:
  glue(promoted(B.value(B.truncate(8n,B.skip(23n,bits))),B.truncate(23n,bits)),B.at(31n,bits) <> Nil{})

def demoted64(+x: Nat) -> Nat:
  B.value(demote_bits(B.digits(64n,x)))

def promoted32(+x: Nat) -> Nat:
  B.value(promote_bits(B.digits(32n,x)))

def demote(v: Value) -> Value:
  match v:
    case Good{Float{64n, +x}}: choose(bit(ordered64(x)),f32(demoted64(x)),Fault{})
    case _: Fault{}

def promote(v: Value) -> Value:
  match v:
    case Good{Float{32n, +x}}: choose(bit(ordered32(x)),f64(promoted32(x)),Fault{})
    case _: Fault{}

def ordered(v: Value) -> Value:
  match v:
    case Good{Float{64n, x}}: bit(ordered64(x))
    case _: Fault{}

# Scan the low n bits from least to most significant. A zero word
# returns the entire width. Trailing.bend relates this to the bit list.
def trailing(n: Nat, x: Nat) -> Nat:
  match n x:
    case 0n _: 0n
    case 1n+k 0n: 1n+k
    case 1n+k 1n++y:
      Bool.pick(Nat,B.odd(1n+y),0n,1n+trailing(k,B.half(1n+y)))

def ctz64(v: Value) -> Value:
  match v:
    case Good{Word{x}}: word(trailing(64n,x))
    case _: Fault{}

def from64(v: Value) -> Value:
  match v:
    case Good{Word{bits}}:
      f64(bits)
    case _:
      Fault{}

def to64(v: Value) -> Value:
  match v:
    case Good{Float{64n, bits}}:
      word(bits)
    case _:
      Fault{}

law roundtrip64:
  for bits: Nat
  {to64(from64(word(bits))) == word(bits) : Value}

def roundtrip64(bits):
  {==}

# The bytes of a floating-point value in memory, lowest first. A view of
# them reads the stored bits, so a NaN keeps its sign and payload. The
# match delays the expansion of a byte whose value is not known.
def octet(x: Nat, k: Nat) -> Nat:
  match x:
    case 0n: B.low(8n,B.high(k,0n))
    case 1n+n: B.low(8n,B.high(k,1n+n))

def octets(n: Nat, +k: Nat, +x: Nat) -> List<&2,Nat>:
  match n:
    case 0n: Nil{}
    case 1n+m: octet(x,k) <> octets(m,Nat.add(8n,k),x)

def byte_image(n: Nat, +x: Nat) -> List<&2,Nat>:
  octets(n,0n,x)

def float_bytes(v: Value) -> Value:
  match v:
    case Good{Float{32n, bits}}: view(byte_image(4n,bits))
    case Good{Float{64n, bits}}: view(byte_image(8n,bits))
    case _: Fault{}

# The summary describes the entire data table. Out-of-range positions in
# its last group are clear, including when the last real word is empty.
def bitmap_flags(n: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat) -> List<&2,Bool>:
  match n:
    case 0n: []
    case 1n+k:
      Bool.and(Nat.is_lt(i,rows(xs)),Nat.is_ne(cell(row_at(xs,i),0n),0n)) <> bitmap_flags(k,xs,1n+i)

def bitmap_groups(+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,+g: Nat) -> Bool:
  match ys:
    case Nil{}: Bool.not(Nat.is_lt(B.shift(6n,g),rows(xs)))
    case y <> rest:
      Bool.and(Nat.is_lt(B.shift(6n,g),rows(xs)),
        Bool.and(Nat.is_eq(cell(y,0n),B.value(bitmap_flags(64n,xs,B.shift(6n,g)))),
          bitmap_groups(xs,rest,1n+g)))

def bitmap_words(xs: List<&2,List<&2,Nat>>) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> rest:
      Bool.and(Bool.not(Z.high(64n,cell(x,0n))),bitmap_words(rest))

def bitmap_valid(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+after: Nat) -> Bool:
  Bool.and(Bool.or(negative_equal(0n,after),Bool.not(Z.high(63n,1n+after))),
    Bool.and(Bool.not(Z.high(32n,rows(xs))),Bool.and(Bool.not(Z.high(32n,rows(ys))),
      Bool.and(bitmap_words(xs),bitmap_groups(xs,ys,0n)))))

def bitmap(data: Value, summary: Value, after: Value) -> Value:
  match data summary after:
    case Good{Table{xs}} Good{Table{ys}} Good{Word{i}}: bit(bitmap_valid(xs,ys,i))
    case _ _ _: Fault{}

# Region widths also visit tuples (an i64 head on the type itself).
# Only struct traversal skips padding. Enum variants and tuple elements
# all contribute, even when an image search would skip that child.
def region_head(+shape: Layout,tuple: Nat,first: Nat,xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> Value:
  match shape:
    case Columns{k,a,b,d,f,_,_,_,_}:
      Bool.pick(Value,Nat.is_eq(cell(row,k),tuple),word(cell(row,first)),field_head(xs,cell(row,k),a,b,cell(row,d),f))

def region_record(shape: Layout,row: List<&2,Nat>) -> Bool:
  match shape:
    case Columns{k,a,_,_,_,_,_,_,_}: Nat.is_eq(cell(row,k),a)

def region_links(shape: Layout,skip: Bool,+xs: List<&2,List<&2,Nat>>,+i: Nat,
                 child: @+v: Value -> Bool,rest: @+v: Value -> Bool) -> Bool:
  match shape:
    case Columns{_,_,_,_,_,next,key,flags,pad}:
      +row = row_at(xs,i)
      +active = Bool.or(Bool.not(skip),Nat.is_eq(B.single(pad,cell(row,flags)),0n))
      +sub = Bool.pick(Bool,active,child(word(link(True{},cell(row,key)))),True{})
      +tail = rest(word(link(True{},cell(row,next))))
      Bool.pick(Bool,Cmp.is_ge(Z.compare(i,0n)),
        Bool.and(Nat.is_lt(i,rows(xs)),Bool.and(sub,tail)),True{})

# Each in-range query must also meet both ranks of cc_image_type.
# Its internal calls have full budgets, independent of the remaining
# width path. A direct out-of-range return reads no type row.
def region(plan: Schedule,+shape: Layout,+arrays: Arrays,+tuple: Nat,+first: Nat,+skip: Bool,
           +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,start: Value) -> Bool:
  match plan start:
    case Query{fields} Good{Word{+i}}:
      +row = row_at(ys,i)
      +outside = Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,rows(ys))))
      +layout_ok = layout(schedule(1n+rows(ys),1n+rows(xs)),shape,xs,ys,word(i))
      +image_ok = image(schedule(1n+rows(ys),2n+rows(xs)),shape,arrays,xs,ys,word(i))
      Bool.or(outside,Bool.and(Bool.and(layout_ok,image_ok),
        region(fields,shape,arrays,tuple,first,region_record(shape,row),xs,ys,region_head(shape,tuple,first,xs,row))))
    case Visit{sub,rest} Good{Word{+i}}:
      region_links(shape,skip,xs,i,
        +k => region(sub,shape,arrays,tuple,first,False{},xs,ys,k),
        +j => region(rest,shape,arrays,tuple,first,skip,xs,ys,j))
    case Visit{_,_} Good{Limit{True{},0n}}: True{}
    case _ _: False{}

def ranked_region(shape: Layout,arrays: Arrays,tuple: Nat,first: Nat,nodes: Value,types: Value,start: Value) -> Value:
  match nodes types:
    case Good{Table{+xs}} Good{Table{+ys}}:
      bit(region(schedule(1n+rows(ys),1n+rows(xs)),shape,arrays,tuple,first,False{},xs,ys,start))
    case _ _: Fault{}

# A separate magnitude calculation ignores shortcuts through the image
# and width caches. Count a shared child once per occurrence. A previous
# hit may be stale, so charge at least its actual signed magnitude too.
type WidthMemo is Data:
  WidthColumns{tag: Nat,flags: Nat,bit: Nat,width: Nat}

def region_hit(memo: WidthMemo,+row: List<&2,Nat>,i: Nat) -> Bool:
  match memo:
    case WidthColumns{tag,flags,bit,_}:
      Bool.and(Nat.is_eq(cell(row,tag),B.low(32n,i)),B.test(bit,cell(row,flags)))

def region_raw(memo: WidthMemo,row: List<&2,Nat>) -> Nat:
  match memo:
    case WidthColumns{_,_,_,width}: cell(row,width)

def region_abs(+x: Nat) -> Nat:
  absolute(Z.high(63n,x),x)

def region_charge(+raw: Nat) -> Nat:
  Bool.pick(Nat,Z.high(32n,raw),raw,region_abs(link(True{},raw)))

def region_cached(+memo: WidthMemo,+row: List<&2,Nat>,i: Nat) -> Nat:
  Bool.pick(Nat,region_hit(memo,row,i),region_charge(region_raw(memo,row)),0n)

def region_max(+a: Nat,+b: Nat) -> Nat:
  Bool.pick(Nat,Nat.is_lt(a,b),b,a)

def region_join(largest: Bool,+a: Nat,+b: Nat) -> Nat:
  Bool.pick(Nat,largest,region_max(a,b),Nat.add(a,b))

def region_enum(shape: Layout,row: List<&2,Nat>) -> Bool:
  match shape:
    case Columns{k,_,b,_,_,_,_,_,_}: Nat.is_eq(cell(row,k),b)

def region_cost(shape: Layout,skip: Bool,largest: Bool,+xs: List<&2,List<&2,Nat>>,+i: Nat,
                child: @+v: Value -> Nat,rest: @+v: Value -> Nat) -> Nat:
  match shape:
    case Columns{_,_,_,_,_,next,key,flags,pad}:
      +row = row_at(xs,i)
      +active = Bool.or(Bool.not(skip),Nat.is_eq(B.single(pad,cell(row,flags)),0n))
      +sub = Bool.pick(Nat,active,child(word(link(True{},cell(row,key)))),0n)
      +tail = rest(word(link(True{},cell(row,next))))
      Bool.pick(Nat,Cmp.is_ge(Z.compare(i,0n)),region_join(largest,sub,tail),0n)

def region_weight(plan: Schedule,+shape: Layout,+tuple: Nat,+first: Nat,+memo: WidthMemo,+skip: Bool,+largest: Bool,
                  +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,start: Value) -> Nat:
  match plan start:
    case Query{fields} Good{Word{+i}}:
      +row = row_at(ys,i)
      +outside = Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,rows(ys))))
      +weight = region_weight(fields,shape,tuple,first,memo,region_record(shape,row),region_enum(shape,row),
        xs,ys,region_head(shape,tuple,first,xs,row))
      Bool.pick(Nat,outside,0n,region_max(region_cached(memo,row,i),region_max(1n,weight)))
    case Visit{sub,rest} Good{Word{+i}}:
      region_cost(shape,skip,largest,xs,i,
        +k => region_weight(sub,shape,tuple,first,memo,False{},False{},xs,ys,k),
        +j => region_weight(rest,shape,tuple,first,memo,skip,largest,xs,ys,j))
    case _ _: 0n

# The budget is used only together with successful rank checking.
# Every miss must fit the signed i32 cache even after adding stale
# children. A direct hit just reads its existing signed i32, including
# INT32_MIN, with no sum or narrowing.
def region_budget(shape: Layout,tuple: Nat,first: Nat,+memo: WidthMemo,+xs: List<&2,List<&2,Nat>>,
                  +ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  +row = row_at(ys,i)
  +hit = Bool.and(region_hit(memo,row,i),Bool.not(Z.high(32n,region_raw(memo,row))))
  +cost = region_weight(schedule(1n+rows(ys),1n+rows(xs)),shape,tuple,first,memo,False{},False{},xs,ys,word(i))
  Bool.or(hit,Bool.not(Z.high(31n,cost)))

def region_allowed(+shape: Layout,arrays: Arrays,+tuple: Nat,+first: Nat,memo: WidthMemo,
                   +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.and(region(schedule(1n+rows(ys),1n+rows(xs)),shape,arrays,tuple,first,False{},xs,ys,word(i)),
    region_budget(shape,tuple,first,memo,xs,ys,i))

def region_entry(shape: Layout,arrays: Arrays,tuple: Nat,first: Nat,memo: WidthMemo,
                 nodes: Value,types: Value,start: Value) -> Value:
  match nodes types start:
    case Good{Table{xs}} Good{Table{ys}} Good{Word{i}}:
      bit(region_allowed(shape,arrays,tuple,first,memo,xs,ys,i))
    case _ _ _: Fault{}

# A call at depth 64 may still descend, and the call at 65 must
# perform its lookup and image test. Additional rank admits paths
# starting at negative depths without interpreting them as unsigned.
def clone_budget(k: Nat) -> Nat:
  Nat.add(k,66n)

def clone_head(+shape: Layout,tuple: Nat,first: Nat,xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> Value:
  match shape:
    case Columns{k,a,b,d,f,_,_,_,_}:
      Bool.pick(Value,Nat.is_eq(cell(row,k),tuple),word(cell(row,first)),field_head(xs,cell(row,k),a,b,cell(row,d),f))

def clone_record(shape: Layout,row: List<&2,Nat>) -> Bool:
  match shape:
    case Columns{k,a,_,_,_,_,_,_,_}: Nat.is_eq(cell(row,k),a)

def clone_links(shape: Layout,skip: Bool,+xs: List<&2,List<&2,Nat>>,+i: Nat,
                child: @+v: Value -> Bool,rest: @+v: Value -> Bool) -> Bool:
  match shape:
    case Columns{_,_,_,_,_,next,key,flags,pad}:
      +row = row_at(xs,i)
      +active = Bool.or(Bool.not(skip),Nat.is_eq(B.single(pad,cell(row,flags)),0n))
      +sub = Bool.pick(Bool,active,child(word(link(True{},cell(row,key)))),True{})
      +tail = rest(word(link(True{},cell(row,next))))
      Bool.pick(Bool,Cmp.is_ge(Z.compare(i,0n)),
        Bool.and(Nat.is_lt(i,rows(xs)),Bool.and(sub,tail)),True{})

def clone_edges(arrays: Arrays,owner: Nat,growing: Nat,+row: List<&2,Nat>,
                child: @+v: Value -> Bool,fields: Bool) -> Bool:
  match arrays:
    case Elements{k,tag,m,_,_,_,key}:
      +mode = cell(row,m)
      owned = Bool.or(Nat.is_eq(mode,owner),Nat.is_eq(mode,growing))
      Bool.pick(Bool,Nat.is_eq(cell(row,k),tag),Bool.or(owned,child(word(cell(row,key)))),fields)

# A cache-independent rank. Each in-range call validates the nested
# image and layout budgets on its own receiver. Siblings keep the
# parent's depth. A signed cutoff skips only the clone descendants.
def clone(plan: Schedule,+shape: Layout,+arrays: Arrays,+tuple: Nat,+first: Nat,+owner: Nat,+growing: Nat,+skip: Bool,
          +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,start: Value,+d: Nat) -> Bool:
  match plan start:
    case Query{Visit{+sub,+tail}} Good{Word{+i}}:
      +row = row_at(ys,i)
      +outside = Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,rows(ys))))
      +layout_ok = layout(schedule(1n+rows(ys),1n+rows(xs)),shape,xs,ys,word(i))
      +image_ok = image(schedule(1n+rows(ys),2n+rows(xs)),shape,arrays,xs,ys,word(i))
      +scan = clone(Visit{sub,tail},shape,arrays,tuple,first,owner,growing,clone_record(shape,row),xs,ys,
        clone_head(shape,tuple,first,xs,row),d)
      +edges = clone_edges(arrays,owner,growing,row,
        +key => clone(sub,shape,arrays,tuple,first,owner,growing,False{},xs,ys,key,sum(64n,d,1n)),scan)
      Bool.or(outside,Bool.and(Bool.and(layout_ok,image_ok),Bool.or(Cmp.is_gt(Z.compare(d,64n)),edges)))
    case Visit{sub,rest} Good{Word{+i}}:
      clone_links(shape,skip,xs,i,
        +key => clone(sub,shape,arrays,tuple,first,owner,growing,False{},xs,ys,key,sum(64n,d,1n)),
        +j => clone(rest,shape,arrays,tuple,first,owner,growing,skip,xs,ys,j,d))
    case Visit{_,_} Good{Limit{True{},0n}}: True{}
    case _ _: False{}

def clone_entry(shape: Layout,arrays: Arrays,tuple: Nat,first: Nat,owner: Nat,growing: Nat,
                nodes: Value,types: Value,start: Value,depth: Value) -> Value:
  match nodes types depth:
    case Good{Table{+xs}} Good{Table{+ys}} Good{Word{d}}:
      bit(clone(schedule(clone_budget(rows(ys)),1n+rows(xs)),shape,arrays,tuple,first,owner,growing,
        False{},xs,ys,start,d))
    case _ _ _: Fault{}

# A storage query follows the element of a closed array: a fixed array,
# or a limited one with a count. An open array ends the path, so a record
# may own a growing array of its own type.
def storage_edge(arrays: Arrays,fixed: Nat,+row: List<&2,Nat>,child: @+v: Value -> Bool,fields: Bool) -> Bool:
  match arrays:
    case Elements{k,tag,m,_,b,n,key}:
      +mode = cell(row,m)
      open = Bool.not(Bool.or(Nat.is_eq(mode,fixed),
        Bool.and(Nat.is_eq(mode,b),Cmp.is_ge(Z.compare(cell(row,n),0n)))))
      Bool.pick(Bool,Nat.is_eq(cell(row,k),tag),Bool.or(open,child(word(cell(row,key)))),fields)

# Every reachable child is out of range or a rankable row with an i32 key.
# Records, variants and tuples all skip padding. A direct child and the
# field scan share one budget, as in the query itself. The rank ignores
# the cache, so it is conservative for a query that starts with a hit.
def storage(plan: Schedule,+shape: Layout,+arrays: Arrays,+tuple: Nat,+first: Nat,+fixed: Nat,
            +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,start: Value) -> Bool:
  match plan start:
    case Query{Visit{+sub,+tail}} Good{Word{+i}}:
      +row = row_at(ys,i)
      +outside = Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,rows(ys))))
      Bool.or(outside,Bool.and(Bool.not(Z.high(31n,i)),storage_edge(arrays,fixed,row,
        +key => storage(sub,shape,arrays,tuple,first,fixed,xs,ys,key),
        storage(Visit{sub,tail},shape,arrays,tuple,first,fixed,xs,ys,region_head(shape,tuple,first,xs,row)))))
    case Visit{sub,rest} Good{Word{+i}}:
      layout_links(shape,xs,i,
        +key => storage(sub,shape,arrays,tuple,first,fixed,xs,ys,key),
        +j => storage(rest,shape,arrays,tuple,first,fixed,xs,ys,j))
    case Visit{_,_} Good{Limit{True{},0n}}: True{}
    case _ _: False{}

def ranked_storage(shape: Layout,arrays: Arrays,tuple: Nat,first: Nat,fixed: Nat,
                   nodes: Value,types: Value,start: Value) -> Value:
  match nodes types:
    case Good{Table{+xs}} Good{Table{+ys}}:
      bit(storage(schedule(1n+rows(ys),1n+rows(xs)),shape,arrays,tuple,first,fixed,xs,ys,start))
    case _ _: Fault{}

# A frame prefix query calls the size and image queries on every member,
# and reads the declaration of any record or variant with a cached size
# of two. A cached size can be stale, so require that declaration even
# when no miss could produce it. A key past the table is only valid at
# the root, because the size query does not accept it.
def declared(shape: Layout,+row: List<&2,Nat>) -> Bool:
  match shape:
    case Columns{k,a,b,d,_,_,_,_,_}:
      +kind = cell(row,k)
      Bool.or(Bool.not(Bool.or(Nat.is_eq(kind,a),Nat.is_eq(kind,b))),Cmp.is_ge(Z.compare(cell(row,d),0n)))

def prefix(plan: Schedule,+shape: Layout,+arrays: Arrays,
           +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,start: Value) -> Bool:
  match plan start:
    case Query{fields} Good{Word{+i}}:
      +row = row_at(ys,i)
      +layout_ok = layout(schedule(1n+rows(ys),1n+rows(xs)),shape,xs,ys,word(i))
      +image_ok = image(schedule(1n+rows(ys),2n+rows(xs)),shape,arrays,xs,ys,word(i))
      Bool.and(layout_ok,Bool.or(Cmp.is_lt(Z.compare(i,0n)),Bool.and(image_ok,
        Bool.and(declared(shape,row),prefix(fields,shape,arrays,xs,ys,layout_head(shape,xs,row))))))
    case Visit{sub,rest} Good{Word{+i}}:
      layout_links(shape,xs,i,+k => prefix(sub,shape,arrays,xs,ys,k),+j => prefix(rest,shape,arrays,xs,ys,j))
    case Visit{_,_} Good{Limit{True{},0n}}: True{}
    case _ _: False{}

def prefix_allowed(+shape: Layout,+arrays: Arrays,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.or(Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,rows(ys)))),
    prefix(schedule(1n+rows(ys),1n+rows(xs)),shape,arrays,xs,ys,word(i)))

def prefix_entry(shape: Layout,arrays: Arrays,nodes: Value,types: Value,start: Value) -> Value:
  match nodes types start:
    case Good{Table{xs}} Good{Table{ys}} Good{Word{i}}: bit(prefix_allowed(shape,arrays,xs,ys,i))
    case _ _ _: Fault{}

# A record may end in a growing tail. Its chain follows the type of each
# tail field, so every level repeats the conditions of all nested queries.
type Tails is Data:
  TailColumns{tail: Nat, grow: Nat, shrink: Nat}

def tail_layout(shape: Layout,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> Bool:
  layout(schedule(1n+rows(ys),1n+rows(xs)),shape,xs,ys,word(i))

def tail_storage(shape: Layout,arrays: Arrays,tuple: Nat,first: Nat,fixed: Nat,
                 +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> Bool:
  storage(schedule(1n+rows(ys),1n+rows(xs)),shape,arrays,tuple,first,fixed,xs,ys,word(i))

# Every width must fit without relying on a cache hit. The scan asks for
# several widths, and an earlier answer may be stored before a later one.
def tail_width(+shape: Layout,arrays: Arrays,+tuple: Nat,+first: Nat,memo: WidthMemo,
               +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  +plan = schedule(1n+rows(ys),1n+rows(xs))
  Bool.and(region(plan,shape,arrays,tuple,first,False{},xs,ys,word(i)),
    Bool.not(Z.high(31n,region_weight(plan,shape,tuple,first,memo,False{},False{},xs,ys,word(i)))))

# The prefix ends before the tail field. Padding still consumes a link.
def tail_prefix(links: Nat,+shape: Layout,+arrays: Arrays,+tuple: Nat,+first: Nat,+fixed: Nat,+memo: WidthMemo,
                +stop: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,start: Value) -> Bool:
  match links shape start:
    case 1n+n Columns{k,a,b,d,f,+next,+key,+flags,+pad} Good{Word{+j}}:
      +row = row_at(xs,j)
      +i = link(True{},cell(row,key))
      +here : Layout = Columns{k,a,b,d,f,next,key,flags,pad}
      +item = Bool.and(tail_storage(here,arrays,tuple,first,fixed,xs,ys,i),
        tail_width(here,arrays,tuple,first,memo,xs,ys,i))
      Bool.pick(Bool,Bool.and(Cmp.is_ge(Z.compare(j,0n)),Nat.is_ne(j,stop)),
        Bool.and(Nat.is_lt(j,rows(xs)),
          Bool.and(Bool.pick(Bool,Nat.is_eq(B.single(pad,cell(row,flags)),0n),item,True{}),
            tail_prefix(n,here,arrays,tuple,first,fixed,memo,stop,xs,ys,word(link(True{},cell(row,next)))))),True{})
    case _ _ _: False{}

# The element of a growing array is also searched for an image that refers
# to itself. Out of range it is no image and needs no row.
def tail_image(shape: Layout,arrays: Arrays,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  match shape:
    case Columns{+k,+a,b,+d,f,n,c,g,p}:
      +here : Layout = Columns{k,a,b,d,f,n,c,g,p}
      +row = row_at(ys,i)
      +outside = Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,rows(ys))))
      +decl = cell(row,d)
      +owned = Bool.and(Bool.and(Cmp.is_ge(Z.compare(decl,0n)),Nat.is_lt(decl,rows(xs))),
        image(schedule(1n+rows(ys),2n+rows(xs)),here,arrays,xs,ys,word(i)))
      Bool.or(outside,Bool.and(tail_layout(here,xs,ys,i),Bool.or(Nat.is_ne(cell(row,k),a),owned)))

def tail_array(+shape: Layout,+arrays: Arrays,tuple: Nat,first: Nat,fixed: Nat,tails: Tails,
               +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  match arrays tails:
    case Elements{k,tag,m,_,_,_,key} TailColumns{_,+grow,shrink}:
      +row = row_at(ys,i)
      +mode = cell(row,m)
      +element = cell(row,key)
      +open = Bool.or(Nat.is_eq(mode,grow),Nat.is_eq(mode,shrink))
      Bool.pick(Bool,Bool.and(Nat.is_eq(cell(row,k),tag),open),
        Bool.and(Bool.or(Nat.is_ne(mode,grow),tail_image(shape,arrays,xs,ys,element)),
          tail_storage(shape,arrays,tuple,first,fixed,xs,ys,element)),True{})

def tail_record(+shape: Layout,+arrays: Arrays,+tuple: Nat,+first: Nat,+fixed: Nat,+memo: WidthMemo,tails: Tails,
                +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+decl: Nat,+stop: Nat,
                rest: @+k: Nat -> Bool) -> Bool:
  match shape:
    case Columns{k,a,b,d,+f,n,+c,g,p}:
      +here : Layout = Columns{k,a,b,d,f,n,c,g,p}
      +key = link(True{},cell(row_at(xs,stop),c))
      +start = word(link(True{},cell(row_at(xs,decl),f)))
      +inside = Bool.or(Cmp.is_lt(Z.compare(key,0n)),Nat.is_lt(key,rows(ys)))
      Bool.and(Bool.and(Nat.is_lt(stop,rows(xs)),inside),
        Bool.and(Bool.and(tail_layout(here,xs,ys,i),tail_storage(here,arrays,tuple,first,fixed,xs,ys,i)),
          Bool.and(tail_prefix(1n+rows(xs),here,arrays,tuple,first,fixed,memo,stop,xs,ys,start),
            Bool.and(Bool.or(Cmp.is_lt(Z.compare(key,0n)),tail_array(here,arrays,tuple,first,fixed,tails,xs,ys,key)),
              rest(key)))))

def tail_level(+shape: Layout,arrays: Arrays,tuple: Nat,first: Nat,fixed: Nat,memo: WidthMemo,+tails: Tails,
               +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,rest: @+k: Nat -> Bool) -> Bool:
  match shape tails:
    case Columns{+k,+a,b,+d,f,n,c,g,p} TailColumns{+t,_,_}:
      +here : Layout = Columns{k,a,b,d,f,n,c,g,p}
      +row = row_at(ys,i)
      +decl = cell(row,d)
      +stop = cell(row,t)
      +outside = Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,rows(ys))))
      +record = Bool.and(Nat.is_eq(cell(row,k),a),Cmp.is_ge(Z.compare(decl,0n)))
      Bool.or(outside,Bool.and(Bool.not(Z.high(31n,i)),Bool.pick(Bool,record,
        Bool.and(Nat.is_lt(decl,rows(xs)),Bool.pick(Bool,Cmp.is_ge(Z.compare(stop,0n)),
          tail_record(here,arrays,tuple,first,fixed,memo,tails,xs,ys,i,decl,stop,rest),True{})),True{})))

def tail(depth: Nat,+shape: Layout,+arrays: Arrays,+tuple: Nat,+first: Nat,+fixed: Nat,+memo: WidthMemo,+tails: Tails,
         +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,start: Value) -> Bool:
  match depth start:
    case 1n+n Good{Word{+i}}:
      tail_level(shape,arrays,tuple,first,fixed,memo,tails,xs,ys,i,
        +k => tail(n,shape,arrays,tuple,first,fixed,memo,tails,xs,ys,word(k)))
    case _ _: False{}

def ranked_tail(shape: Layout,arrays: Arrays,tuple: Nat,first: Nat,fixed: Nat,memo: WidthMemo,tails: Tails,
                nodes: Value,types: Value,start: Value) -> Value:
  match nodes types:
    case Good{Table{xs}} Good{Table{+ys}}:
      bit(tail(1n+rows(ys),shape,arrays,tuple,first,fixed,memo,tails,xs,ys,start))
    case _ _: Fault{}

# A frame adds the frames of all fields, or of the last field when the
# record ends in a growing tail. The magnitude below counts every branch,
# so it bounds each partial sum. An old cached frame may be stale and is
# charged at its actual size. An old tail answer must fit its record.
type Frames is Data:
  FrameColumns{size: Nat, tag: Nat, width: Nat, bit: Nat, answer: Nat, sort: Nat, owner: Nat, mark: Nat}

# A table can hold a number that is no signed 64-bit word. It then counts
# as itself, which is more than any sum may reach.
def frame_size(+x: Nat) -> Nat:
  Bool.pick(Nat,Z.high(64n,x),x,region_abs(x))

def frame_hit(memo: WidthMemo,bit: Nat,+row: List<&2,Nat>,i: Nat) -> Bool:
  match memo:
    case WidthColumns{tag,flags,_,_}:
      Bool.and(Nat.is_eq(cell(row,tag),B.low(32n,i)),B.test(bit,cell(row,flags)))

def frame_cached(memo: WidthMemo,frames: Frames,+row: List<&2,Nat>,i: Nat) -> Nat:
  match frames:
    case FrameColumns{_,_,width,bit,_,_,_,_}:
      Bool.pick(Nat,frame_hit(memo,bit,row,i),frame_size(cell(row,width)),0n)

def frame_record(shape: Layout,+row: List<&2,Nat>) -> Bool:
  match shape:
    case Columns{k,a,_,d,_,_,_,_,_}: Bool.and(Nat.is_eq(cell(row,k),a),Cmp.is_ge(Z.compare(cell(row,d),0n)))

def frame_decl(shape: Layout,row: List<&2,Nat>) -> Nat:
  match shape:
    case Columns{_,_,_,d,_,_,_,_,_}: cell(row,d)

# A root owns its fields: it is a record whose declaration is marked.
def frame_root(+shape: Layout,frames: Frames,+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> Bool:
  match shape frames:
    case Columns{k,a,b,d,f,n,c,+flags,p} FrameColumns{_,_,_,_,_,sort,owner,mark}:
      +decl = row_at(xs,cell(row,d))
      Bool.and(frame_record(Columns{k,a,b,d,f,n,c,flags,p},row),
        Bool.and(Nat.is_eq(link(True{},cell(decl,sort)),owner),Nat.is_ne(B.single(mark,cell(decl,flags)),0n)))

def frame_stop(tails: Tails,row: List<&2,Nat>) -> Nat:
  match tails:
    case TailColumns{t,_,_}: cell(row,t)

def frame_ends(+shape: Layout,+tails: Tails,+frames: Frames,+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> Bool:
  Bool.and(Bool.and(frame_record(shape,row),Bool.not(frame_root(shape,frames,xs,row))),
    Cmp.is_ge(Z.compare(frame_stop(tails,row),0n)))

def frame_last(shape: Layout,tails: Tails,xs: List<&2,List<&2,Nat>>,row: List<&2,Nat>) -> Nat:
  match shape:
    case Columns{_,_,_,_,_,_,c,_,_}: link(True{},cell(row_at(xs,frame_stop(tails,row)),c))

# The queries for an image and for an array that refers to itself.
def frame_image(+shape: Layout,+arrays: Arrays,tails: Tails,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  match arrays tails:
    case Elements{+k,+tag,+m,a,b,c,+key} TailColumns{_,grow,_}:
      +here : Arrays = Elements{k,tag,m,a,b,c,key}
      +row = row_at(ys,i)
      Bool.and(Bool.and(tail_layout(shape,xs,ys,i),image(schedule(1n+rows(ys),2n+rows(xs)),shape,here,xs,ys,word(i))),
        Bool.or(Nat.is_ne(cell(row,k),tag),Bool.or(Nat.is_ne(cell(row,m),grow),tail_image(shape,here,xs,ys,cell(row,key)))))

# A root reads no tail answer. Any other type may read an old one.
def frame_tail(+shape: Layout,+arrays: Arrays,+tuple: Nat,+first: Nat,+fixed: Nat,+memo: WidthMemo,+tails: Tails,+frames: Frames,
               +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,last: Bool) -> Bool:
  match frames:
    case FrameColumns{s,t,w,b,+answer,o,p,q}:
      +here : Frames = FrameColumns{s,t,w,b,answer,o,p,q}
      +row = row_at(ys,i)
      +ends = frame_ends(shape,tails,here,xs,row)
      Bool.and(Bool.or(Bool.not(frame_hit(memo,answer,row,i)),ends),
        Bool.and(Bool.or(frame_root(shape,here,xs,row),
            tail(1n+rows(ys),shape,arrays,tuple,first,fixed,memo,tails,xs,ys,word(i))),
          Bool.pick(Bool,ends,Bool.and(Nat.is_lt(frame_stop(tails,row),rows(xs)),last),True{})))

def frame_enum(shape: Layout,+row: List<&2,Nat>) -> Bool:
  match shape:
    case Columns{k,_,b,d,_,_,_,_,_}: Bool.and(Nat.is_eq(cell(row,k),b),Cmp.is_ge(Z.compare(cell(row,d),0n)))

# The fields of a root and the payloads of an enum may have no type.
def frame_loose(+shape: Layout,+frames: Frames,+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> Bool:
  Bool.or(frame_root(shape,frames,xs,row),frame_enum(shape,row))

def frame_links(shape: Layout,skip: Bool,loose: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
                child: @+k: Nat -> Bool,rest: @+v: Value -> Bool) -> Bool:
  match shape:
    case Columns{_,_,_,_,_,next,key,flags,pad}:
      +row = row_at(xs,j)
      +k = link(True{},cell(row,key))
      +active = Bool.or(Bool.not(skip),Nat.is_eq(B.single(pad,cell(row,flags)),0n))
      +inside = Bool.or(Bool.and(loose,Cmp.is_lt(Z.compare(k,0n))),Nat.is_lt(k,rows(ys)))
      Bool.pick(Bool,Cmp.is_ge(Z.compare(j,0n)),
        Bool.and(Nat.is_lt(j,rows(xs)),
          Bool.and(Bool.pick(Bool,active,Bool.and(inside,child(k)),True{}),rest(word(link(True{},cell(row,next)))))),True{})

def frame(plan: Schedule,+shape: Layout,+arrays: Arrays,+tuple: Nat,+first: Nat,+fixed: Nat,+memo: WidthMemo,+tails: Tails,
          +frames: Frames,+skip: Bool,+loose: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,start: Value) -> Bool:
  match plan start:
    case Query{Visit{+sub,+rest}} Good{Word{+i}}:
      +row = row_at(ys,i)
      +outside = Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,rows(ys))))
      +last = frame(sub,shape,arrays,tuple,first,fixed,memo,tails,frames,False{},False{},xs,ys,word(frame_last(shape,tails,xs,row)))
      +fields = frame(Visit{sub,rest},shape,arrays,tuple,first,fixed,memo,tails,frames,region_record(shape,row),
        frame_loose(shape,frames,xs,row),xs,ys,region_head(shape,tuple,first,xs,row))
      +width = Bool.or(Bool.not(frame_enum(shape,row)),tail_width(shape,arrays,tuple,first,memo,xs,ys,i))
      Bool.or(outside,Bool.and(Bool.not(Z.high(31n,i)),Bool.and(frame_image(shape,arrays,tails,xs,ys,i),
        Bool.and(Bool.or(Bool.not(frame_record(shape,row)),Nat.is_lt(frame_decl(shape,row),rows(xs))),
          Bool.and(frame_tail(shape,arrays,tuple,first,fixed,memo,tails,frames,xs,ys,i,last),Bool.and(width,fields))))))
    case Visit{sub,rest} Good{Word{+j}}:
      frame_links(shape,skip,loose,xs,ys,j,
        +k => frame(sub,shape,arrays,tuple,first,fixed,memo,tails,frames,False{},False{},xs,ys,word(k)),
        +v => frame(rest,shape,arrays,tuple,first,fixed,memo,tails,frames,skip,loose,xs,ys,v))
    case Visit{_,_} Good{Limit{True{},0n}}: True{}
    case _ _: False{}

# An image takes 24 bytes and a self-relative run 32. An encoded integer
# in a root takes 10 bytes, and a pointer or a tail length takes 8.
def frame_own(frames: Frames,+row: List<&2,Nat>) -> Nat:
  match frames:
    case FrameColumns{size,tag,_,_,_,_,_,_}: Nat.add(32n,Nat.add(frame_size(cell(row,size)),frame_size(cell(row,tag))))

def frame_item(shape: Layout,skip: Bool,frames: Frames,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
               child: @+k: Nat -> Nat,rest: @+v: Value -> Nat) -> Nat:
  match shape frames:
    case Columns{_,_,_,_,_,next,key,flags,pad} FrameColumns{size,_,_,_,_,_,_,_}:
      +row = row_at(xs,j)
      +k = link(True{},cell(row,key))
      +active = Bool.or(Bool.not(skip),Nat.is_eq(B.single(pad,cell(row,flags)),0n))
      +here = Nat.add(10n,Nat.add(frame_size(cell(row_at(ys,k),size)),child(k)))
      Bool.pick(Nat,Cmp.is_ge(Z.compare(j,0n)),
        Nat.add(Bool.pick(Nat,active,here,0n),rest(word(link(True{},cell(row,next))))),0n)

def frame_weight(plan: Schedule,+shape: Layout,+tuple: Nat,+first: Nat,+memo: WidthMemo,+tails: Tails,+frames: Frames,+skip: Bool,
                 +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,start: Value) -> Nat:
  match plan start:
    case Query{Visit{+sub,+rest}} Good{Word{+i}}:
      +row = row_at(ys,i)
      +outside = Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,rows(ys))))
      +last = Bool.pick(Nat,frame_ends(shape,tails,frames,xs,row),
        frame_weight(sub,shape,tuple,first,memo,tails,frames,False{},xs,ys,word(frame_last(shape,tails,xs,row))),0n)
      +fields = frame_weight(Visit{sub,rest},shape,tuple,first,memo,tails,frames,region_record(shape,row),xs,ys,
        region_head(shape,tuple,first,xs,row))
      Bool.pick(Nat,outside,0n,region_max(frame_cached(memo,frames,row,i),
        Nat.add(frame_own(frames,row),Nat.add(last,fields))))
    case Visit{sub,rest} Good{Word{+j}}:
      frame_item(shape,skip,frames,xs,ys,j,
        +k => frame_weight(sub,shape,tuple,first,memo,tails,frames,False{},xs,ys,word(k)),
        +v => frame_weight(rest,shape,tuple,first,memo,tails,frames,skip,xs,ys,v))
    case _ _: 0n

# Every sum is signed and has 64 bits.
def frame_allowed(+shape: Layout,arrays: Arrays,+tuple: Nat,+first: Nat,fixed: Nat,+memo: WidthMemo,+tails: Tails,+frames: Frames,
                  +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+start: Value) -> Bool:
  +plan = schedule(1n+rows(ys),1n+rows(xs))
  Bool.and(frame(plan,shape,arrays,tuple,first,fixed,memo,tails,frames,False{},False{},xs,ys,start),
    Bool.not(Z.high(63n,frame_weight(plan,shape,tuple,first,memo,tails,frames,False{},xs,ys,start))))

def ranked_frame(shape: Layout,arrays: Arrays,tuple: Nat,first: Nat,fixed: Nat,memo: WidthMemo,tails: Tails,frames: Frames,
                 nodes: Value,types: Value,start: Value) -> Value:
  match nodes types:
    case Good{Table{xs}} Good{Table{ys}}:
      bit(frame_allowed(shape,arrays,tuple,first,fixed,memo,tails,frames,xs,ys,start))
    case _ _: Fault{}

# A call of a function that has its own proof. Nothing here says what the
# function does. Its answers are an arbitrary list of pairs, one for each
# tuple of arguments, and the theorem holds for every list. The check of the
# whole module puts the answers of the called function there.
def same_numbers(xs: List<&2,Nat>, ys: List<&2,Nat>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case x <> more y <> rest: Bool.and(Nat.is_eq(x,y),same_numbers(more,rest))
    case _ _: False{}

def same_rows(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case x <> more y <> rest: Bool.and(same_numbers(x,y),same_rows(more,rest))
    case _ _: False{}

def same_bit(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}: True{}
    case False{} False{}: True{}
    case _ _: False{}

# Only the atoms that `argument` lets through can be the same.
def same_atom(a: Atom, b: Atom) -> Bool:
  match a b:
    case Word{x} Word{y}: Nat.is_eq(x,y)
    case Bit{x} Bit{y}: same_bit(x,y)
    case Int{v,x} Int{w,y}: Bool.and(Nat.is_eq(v,w),Nat.is_eq(x,y))
    case Limit{s,x} Limit{t,y}: Bool.and(same_bit(s,t),Nat.is_eq(x,y))
    case Table{x} Table{y}: same_rows(x,y)
    case View{i,m,x} View{j,n,y}: Bool.and(Nat.is_eq(i,j),Bool.and(Nat.is_eq(m,n),same_numbers(x,y)))
    case Buffer{x,u} Buffer{y,v}: Bool.and(same_numbers(x,y),same_numbers(u,v))
    case EmptyRecord{} EmptyRecord{}: True{}
    case Pair{x,u} Pair{y,v}: Bool.and(same_atom(x,y),same_atom(u,v))
    case Field{i,x,u} Field{j,y,v}: Bool.and(Nat.is_eq(i,j),Bool.and(same_atom(x,y),same_atom(u,v)))
    case _ _: False{}

def recall(answers: Atom, +given: Atom) -> Atom:
  match answers:
    case Pair{Pair{key,result},rest}: Bool.pick(Atom,same_atom(key,given),result,recall(rest,given))
    case _: EmptyRecord{}

# One argument or field. A buffer counts as its bytes, wherever its last
# part came from.
def argument(v: Value) -> Value:
  match v:
    case Good{Word{x}}: Good{Word{x}}
    case Good{Int{w,x}}: Good{Int{w,x}}
    case Good{Bit{b}}: Good{Bit{b}}
    case Good{Limit{s,x}}: Good{Limit{s,x}}
    case Good{Table{rows}}: Good{Table{rows}}
    case Good{Buffer{xs,ys}}: view(joined(xs,ys))
    case Good{View{i,n,xs}}: Good{View{i,n,xs}}
    case _: Fault{}

# A row of an input byte-slice table contains its address followed by
# the payload. Only the machine reads the address. The empty list is
# also a representation of an empty view, at address zero.
def view_bytes(row: List<&2,Nat>) -> List<&2,Nat>:
  match row:
    case addr <> bytes: bytes
    case Nil{}: Nil{}

def as_slice(v: Value) -> Value:
  match v:
    case Good{Row{row}}: view(view_bytes(row))
    case other: argument(other)

# The buffer that a writer with its own proof appends to. The question names
# its bytes only once: after a list of calls each one holds all before it.
def contents(v: Value) -> Value:
  match v:
    case Good{Buffer{xs,ys}}: Good{Buffer{joined(xs,ys),Nil{}}}
    case _: Fault{}

# The type of an answer. It has only those fields of a record that the
# function can change. The caller keeps the others.
type Shape is Data:
  Numeral{}
  Truth{}
  Listing{}
  Octets{}
  Nothing{}
  Joint{first: Shape, second: Shape}
  Part{key: Nat, value: Shape, rest: Shape}

def answer_number(a: Atom) -> Nat:
  match a:
    case Word{x}: x
    case _: 0n

def answer_bit(a: Atom) -> Bool:
  match a:
    case Bit{b}: b
    case _: False{}

def answer_rows(a: Atom) -> List<&2,List<&2,Nat>>:
  match a:
    case Table{rows}: rows
    case _: Nil{}

def answer_bytes(a: Atom) -> List<&2,Nat>:
  match a:
    case Buffer{xs,ys}: joined(xs,ys)
    case _: Nil{}

def left_part(a: Atom) -> Atom:
  match a:
    case Pair{x,y}: x
    case _: EmptyRecord{}

def right_part(a: Atom) -> Atom:
  match a:
    case Pair{x,y}: y
    case _: EmptyRecord{}

def part_at(record: Atom, +key: Nat) -> Atom:
  match record:
    case Field{k,value,rest}: Bool.pick(Atom,Nat.is_eq(k,key),value,part_at(rest,key))
    case _: EmptyRecord{}

# Each part of an answer is read with a default. So the answer has a known
# form while its parts stay unknown.
def shaped(shape: Shape, +a: Atom) -> Atom:
  match shape:
    case Numeral{}: Word{answer_number(a)}
    case Truth{}: Bit{answer_bit(a)}
    case Listing{}: Table{answer_rows(a)}
    case Octets{}: Buffer{answer_bytes(a),Nil{}}
    case Nothing{}: EmptyRecord{}
    case Joint{x,y}: Pair{shaped(x,left_part(a)),shaped(y,right_part(a))}
    case Part{+key,value,rest}: Field{key,shaped(value,part_at(a,key)),shaped(rest,a)}

def answered(+shape: Shape, answers: Value, given: Value) -> Value:
  match answers given:
    case Good{+known} Good{+a}: Good{shaped(shape,recall(known,a))}
    case _ _: Fault{}
