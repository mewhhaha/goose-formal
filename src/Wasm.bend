import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B

# Two base-128 digits, least significant first. Two groups suffice
# for direct calls to the compiler and for its two-byte immediates.
type Immediate is Data:
  Groups{low: Nat, high: Nat}

def number(i: Immediate) -> Nat:
  match i:
    case Groups{low, high}:
      Nat.add(low, Nat.mul(high, 128n))

# A small, structured fragment of the direct Wasm32 backend.

# How a function with its own proof takes an argument in a local: as a bool, as
# an i8, as another number, or as a slice or a buffer.
type Taken is Data:
  AsFlag{}
  AsByte{}
  AsNumber{}
  AsPlain{}

# Where a function with its own proof finds its arguments: a local, or some
# fields of the record behind one. A field has an offset and a key. A module
# flag that the function reads is an argument too.
type Passed is Data:
  Given{as: Taken, index: Nat, rest: Passed}
  Drawn{index: Nat, offsets: List<&2,Nat>, keys: List<&2,Nat>, rest: Passed}
  Flagged{low: Nat, mid: Nat, high: Nat, rest: Passed}
  Complete{}

# What the proof of such a function assumes: some fields of the record that
# it writes, with free rows in each, free bytes behind the code and stack.
type Needs is Data:
  Needed{offsets: List<&2,Nat>, keys: List<&2,Nat>, rows: List<&2,Nat>, room: Nat, stack: Nat}

type Instr is Data:
  Get{index: Nat}
  Set{index: Nat}
  Tee{index: Nat}
  Ones64{index: Nat}
  ReadSP{}
  WriteSP{}
  ReadFrame{}
  WriteFrame{}
  ReadLimit{}
  # Global 3 counts the channels of the data stack that are in use.
  ReadChannels{}
  WriteChannels{}
  # The fixed code that takes a channel, clears a header in the frame and
  # sets the length to the number of literal elements, and the end of that
  # setup. The fields are the locals that it uses, the source line as
  # seven-bit groups and the three failure handlers.
  OpenList{copy: Nat, header: Nat, block: Nat, low: Nat, size: Nat, none: Nat, count: Nat,
           line: List<&2,Nat>, channels: Immediate, memory: Immediate, full: Immediate}
  ListReady{header: Nat, size: Nat, block: Nat}
  AppendText{source: Nat, view: Nat, header: Nat, length: Nat, word: Nat, size: Nat, block: Nat,
             low: Nat, after: Nat, line: List<&2,Nat>, segment: Immediate, memory: Immediate, full: Immediate}
  ReadAliases{}
  RestoreAliases{}
  ReadBuckets{}
  ReadPageEnd{}
  ReadPageStart{}
  ReadMark{}
  ResetBuckets{}
  ResetPageEnd{}
  ResetPageStart{}
  RestoreMark{}
  ReturnOne{}
  Load32{offset: Nat}
  Store32{offset: Nat}
  StoreByte{}
  DeadCall{index: Immediate}
  # An unaligned load without a rule below. Running it is a fault.
  Unread{offset: Nat}
  WriteBytes{index: Immediate}
  Pages{}
  Grow{}
  Copy{}
  # An unaligned load and store of eight bytes.
  CopyEight{}
  Fill{}
  LoadPair{}
  StorePair{}
  StoreHalf{}
  LoadBytes64{}
  StoreBytes64{}
  LoadBytes32{}
  StoreBytes32{}
  StoreF32{}
  StoreF64{}
  Static32{lo: Nat, mid: Nat, hi: Nat}
  Variable32{lo: Nat, mid: Nat, hi: Nat}
  Mul64{}
  Product64{}
  Double64{}
  StoreNext64{}
  # The whole body of a function with its own proof. It stands for no bytes.
  Known{places: Passed, shape: S.Shape, slot: Nat, needs: Needs}
  Mul32{}
  LoadField{wide: Bool, offset: Immediate}
  StoreField{wide: Bool, offset: Immediate}
  Shr32{}
  Sub32{}
  MinusOne{}
  Br{depth: Nat}
  BrIf{depth: Nat}
  False32{}
  True32{}
  Small32{value: Nat}
  Literal32{groups: List<&2,Nat>}
  Negative32{low: List<&2,Nat>, top: Nat}
  Xor32{}
  Large32{value: Immediate}
  FrameAdd{size: Immediate}
  Mask32{}
  Mask16{}
  Shl32{}
  Extend16{}
  From32{}
  From64{}
  To32{}
  To64{}
  Demote{}
  Promote{}
  FEq32{}
  FNe32{}
  FLt32{}
  FGt32{}
  FLe32{}
  FGe32{}
  FEq64{}
  FNe64{}
  FLt64{}
  FGt64{}
  FLe64{}
  FGe64{}
  Count64{}
  Const64{value: Nat}
  Extended64{value: Immediate}
  Magnitude64{groups: List<&2,Nat>}
  EmptyView{low: Nat, mid: Nat, high: Nat}
  StaticView{low: Nat, mid: Nat, high: Nat, width: Nat}
  Boundary64{negative: Bool, bits: Nat}
  Power64{bits: Nat}
  Wrap64{}
  ExtendS32{}
  Extend32{}
  Shl64{}
  Or64{}
  Xor64{}
  AndNot64{}
  Or32{}
  ByteOr{}
  Add32{}
  Load8{}
  # i32.load8_s.
  LoadS8{}
  LoadS16{}
  LoadU16{}
  Load64{}
  Store64{}
  Add64{}
  Drop{}
  Extend8{}
  Abort{index: Immediate}
  # The raw rest of a loop body that a proof must never enter.
  Unentered{bytes: List<&2,Nat>}
  And32{}
  And64{}
  Eqz32{}
  Ctz64{}
  Eqz64{}
  DivS64{}
  RemS64{}
  DivU64{}
  RemU64{}
  Select{}
  Shr64{}
  ShrS64{}
  ShrS32{}
  Unreachable{}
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
  LtS32{}
  GtS32{}
  LeS32{}
  GeS32{}
  LtS64{}
  GtS64{}
  LeS64{}
  GeS64{}

type Code is Data:
  End{}
  Step{instr: Instr, next: Code}
  Block{body: Code, next: Code}
  Loop{body: Code, next: Code}
  If32{yes: Code, no: Code, next: Code}
  If64{yes: Code, no: Code, next: Code}
  IfVoid{yes: Code, next: Code}
  IfElse{yes: Code, no: Code, next: Code}
  Call{index: Immediate, arity: Nat, body: Code, next: Code}

# Tagged subsets of the machine integers. Flag holds a canonical i32
# boolean. Packed holds a direct Wasm32 slice, pointer low, length high.
# Saved is the incoming value of global 1, never used in arithmetic.
# The byte width is explicit even for two fields with the same
# logical magnitude. Booleans have a canonical one-byte encoding.
type Width is Data:
  Boolean{}
  Byte{}
  Halfword{}
  Unsigned16{}
  Dword{}
  Word{}

# An embedded array of integers with one free row ends its column list
# with Spare, and with Placed between the element and length stores of a
# push. The free row is found from the header, or in an arena from its
# control block, whose cursor must move before the length. The other
# parts are the words a push reads from the header at key, from that
# block, and the address of the free row.
type PushPart is Data:
  Spare{arena: Bool}
  Placed{arena: Bool, value: Nat}
  Tail{key: Nat, next: Bool}
  SpaceLeft{key: Nat}
  TailScaled{key: Nat, stride: Nat}
  PushBase{key: Nat, stride: Nat, width: Width}
  Control{key: Nat}
  LowEnd{key: Nat}
  FreeRow{key: Nat, width: Width}
  NextFree{key: Nat}
  Filling{value: Nat}
  Moved{}
  Grown{}

# A growing local array of i64 elements. The first group describes where a
# run stands: before the array is opened, while it is set up, between two
# pushes with a number of literal elements still to come, after the store of
# an element, after the cursor has moved past it, and after the array is
# closed. The second group is what the code can hold in a local: global 3 on
# entry, the two temporaries of the setup, the control block and the words
# read from it or from the header. A word that a push changes carries the
# number of pushes that ran before the read in the current round.
type ListPart is Data:
  # A list of read-only byte views has a single packed descriptor per row.
  TextColumn{}
  ListBefore{}
  ListSetUp{count: Nat}
  ListOpen{owed: Nat}
  ListStored{owed: Nat, value: Nat}
  ListCounted{value: Nat}
  ListClosed{}
  ListChannels{}
  ListInitial{}
  ListStart{}
  ListBlock{}
  ListLowEdge{}
  ListCursor{pushes: Nat}
  ListBeyond{pushes: Nat}
  ListSpace{pushes: Nat}
  ListTotal{pushes: Nat}
  ListLonger{pushes: Nat}
  TextOpen{buffer: S.Value}
  TextView{version: Nat}
  TextLength{version: Nat}
  TextLive{}
  Rebuild{part: RebuildPart}

# Symbolic quantities in one enlargement of an embedded array. The array
# owns its pool, so the pool cursor is the end of its last element. The
# positions of a fill loop are relative to the element being visited.
type Part is Data:
  # The number of missing elements as i32, as i64, and in bytes.
  Missing{count: Nat}
  Missing64{count: Nat}
  MissingBytes{count: Nat, stride: Nat}
  MissingSize{count: Nat, stride: Nat}
  # The control block, its cursor, the cursor after the new elements and
  # the free space behind the old cursor. A cursor remembers the length it
  # was read at, because a later enlargement moves it.
  Arena{key: Nat}
  Edge{key: Nat, stride: Nat, length: Nat}
  NewEdge{key: Nat, length: Nat, count: Nat}
  Space{key: Nat, stride: Nat, length: Nat}
  Space64{key: Nat, stride: Nat, length: Nat}
  # The start of the pool.
  Bottom{key: Nat}
  # The free space at this length was compared with this many elements.
  # The flag says that a later check of the mapped memory agreed.
  Room{agreed: Bool, length: Nat, count: Nat}
  # The loop bound and base address, which exist only during a visit, and
  # the counter with the number of elements left.
  FillBound{}
  FillBase{key: Nat, stride: Nat}
  Here{left: Nat}
  Next{left: Nat}
  HereOffset{stride: Nat}
  HereCell{key: Nat, stride: Nat}
  # The element stored during this visit, then all of them. The first
  # flag says that the space check and the loop used the current cursor
  # and the same number of elements.
  Filled{key: Nat, stride: Nat, cells: List<&2,S.Cell>}
  Added{current: Bool, rows: List<&2,List<&2,Nat>>, published: Bool}
  # The start of the row data, a cleared array whose cursor still has to
  # move there, and a length plus one before it wraps to 32 bits.
  Start{key: Nat}
  Cleared{}
  Longer{length: Nat}
  # One row copied as a whole. Its cells stay in their compact form.
  Copied{current: Bool, cells: List<&2,S.Cell>, published: Bool}
  # The frame in use, its size and the leading cells of a row stored in
  # it. The other part is the length after one more row.
  Draft{size: Nat, cells: List<&2,S.Cell>}
  # An eight-byte copy of a packed pair of i32s. The first half of a
  # sixteen-byte frame holds a visited row and the second a pending push.
  PackedPair{first: S.Cell, second: S.Cell}
  PairDraft{cells: List<&2,S.Cell>}
  Count{length: Nat}
  # A resize to any length, see fit_step. The present length, as it was
  # read from the header.
  Extent{length: Nat}
  # The distance between the lengths
  # as i32, as i64, and in bytes. The array gets longer if `more` is set.
  Gap{more: Bool, length: Nat, size: Nat}
  Gap64{more: Bool, length: Nat, size: Nat}
  GapBytes{more: Bool, length: Nat, size: Nat, stride: Nat}
  GapSize{more: Bool, length: Nat, size: Nat, stride: Nat}
  # The cursor as i64, the start of the row data, also as i64, and the end
  # of as many rows as a shorter array loses.
  Edge64{key: Nat, stride: Nat, length: Nat}
  Start64{key: Nat}
  Shed{key: Nat, stride: Nat, length: Nat, size: Nat}
  # The cursor behind the rows of the new length.
  NewCursor{key: Nat, length: Nat, size: Nat}
  # The free space was checked for the new rows and is mapped, a loop
  # stored them, and the cursor moved behind the rows of the new length.
  Checked{length: Nat, size: Nat, mapped: Bool}
  Refilled{length: Nat, size: Nat, cells: List<&2,S.Cell>}
  Resized{size: Nat, rows: List<&2,List<&2,Nat>>}

# Addresses in an array of eight-byte elements: its start, the start of
# its second element, its end and its last element. The last two are its
# length before and after that element is removed.
type Mark is Data:
  Origin{}
  SecondPlace{}
  Finished{}
  Element{}
  Intact{}
  Shorter{}

# A private copy of an embedded table in one fresh stack channel. The
# header occupies the first 24 bytes of the frame. A row read from it and
# the draft for the resize occupy disjoint 16-byte slots above the header.
type RebuildPart is Data:
  # Phases. Only one append into the initially empty channel is allowed.
  Opening{phase: ListPart}
  Transferred{}
  Advanced{}
  PublishedCopy{}
  Emptied{}
  RefilledTable{}
  Scanning{held: Slot}
  Released{}
  Restored{}
  # Words derived from the exact header of the chosen array, including
  # its count in elements and the corresponding count in bytes.
  OriginalHeader{}
  OriginalBase{}
  OriginalSize{}
  OriginalSize32{}
  EmptyLength{}
  CopySize{}
  CopySize32{}
  CopyBytes{}
  CopyBytes32{}
  CopyEnd{}
  # Frame addresses saved across the draft and the new channel depth.
  OuterFrame{offset: Nat}
  LiveChannels{}

# A zero-filled span owns every byte of its aligned i64s. Writes use
# relative byte offsets so a whole-span copy can share the snapshot.
type WordWrites is Data:
  AllZero{}
  WordAt{offset: Nat, value: Nat, older: WordWrites}

type WordSpans is Data:
  NoSpans{}
  WordSpan{base: Nat, size: Nat, cells: WordWrites, other: WordSpans}

type Slot is Data:
  Flag{bit: Bool}
  Small{byte: Nat}
  Large{value: Nat}
  Signed8{bits: Nat}
  Signed16{bits: Nat}
  Half{bits: Nat}
  Full32{bits: Nat}
  Float32{bits: Nat}
  Float64{bits: Nat}
  Extended{bits: Nat}
  Raised{width: Nat, bits: Nat}
  # Bytes gathered into a u32. The payload starts at bit low and the
  # whole value is below 2^high, so an OR at bit high has no carry.
  Limb{low: Nat, high: Nat, bits: Nat}
  LowMask{}
  AllOnes32{}
  Long{word: Nat}
  Limit{negative: Bool, bits: Nat}
  Power{bits: Nat}
  Pattern{bits: List<&2,Bool>}
  Length{word: Nat}
  Index{word: Nat, limit: Nat}
  Packed{address: Nat, length: Nat, data: List<&2, Nat>}
  # Same packed ABI. Ordinary i64 additions before a signed range
  # must not be restricted to offsets into the first parameter.
  DirectSlice{address: Nat, length: Nat, data: List<&2, Nat>}
  EmptySlice{low: Nat, mid: Nat, high: Nat}
  Region{base: Nat, offset: Nat, length: Nat, data: List<&2, Nat>}
  Low{base: Nat, offset: Nat, data: List<&2, Nat>}
  # Delay a left shift until its consumer distinguishes a packed
  # slice length from an integer. Retain the original shift count.
  Shifted64{value: Nat, count: Nat}
  Pointer{address: Nat, data: List<&2, Nat>}
  Offset{value: Nat}
  Address{base: Nat, offset: Nat, data: List<&2, Nat>}
  Ref{location: Nat, address: Nat, data: List<&2, Nat>, position: Nat}
  Position{}
  # The end of a growing array that loses its last element.
  Ending{mark: Mark}
  # Distinguish the existing byte prefix from the append frontier.
  # Length and address increments are relative to the incoming values.
  Output{header: Nat, prefix: List<&2, Nat>, spare: Nat, image: Slot}
  # In place of an image: no table of a record overlaps the output.
  Apart{}
  OutputView{length: Nat}
  GrowthHeader{length: Nat}
  # For a packed constructor, retain only the initialized prefix of
  # scratch. Literals are bound to active segments by the layout audit.
  Packing{images: Slot, bytes: List<&2,Nat>}
  Literals{lo: Nat, mid: Nat, hi: Nat, data: List<&2,Nat>, rest: Slot}
  OutputBase{}
  OutputIndex{index: Nat}
  OutputCell{index: Nat}
  # A call that still has to append its text, after these earlier bytes.
  # Only the writers that end with field_result_of create and resolve one.
  DeferredCall{body: Code, value: Nat, header: Nat, before: List<&2,Nat>, earlier: Slot}
  # Three positive signed LEB groups identify initialized module data.
  Image{lo: Nat, mid: Nat, hi: Nat, bytes: List<&2, Nat>}
  Static{lo: Nat, mid: Nat, hi: Nat}
  Parcel{bytes: List<&2, Nat>}
  SliceBase{offset: Nat}
  FrameView{offset: Nat, length: Nat}
  # Relative to the pre-call buffer length, with an explicit u32 bound.
  Used64{added: Nat, spare: Nat}
  Used{added: Nat, spare: Nat}
  Pool{}
  Floor{}
  Frontier{added: Nat, spare: Nat}
  Available{added: Nat, spare: Nat}
  Available64{added: Nat, spare: Nat}
  Wide{bits: Nat}
  # The i64 low eight bits after i64.and with 255.
  Octet{value: Nat}
  # Read-only fields keyed by actual byte offsets. Missing offsets
  # and reads with the wrong width always fault.
  Record{address: Nat, offset: Nat, fields: Slot}
  Cell{offset: Nat, value: Slot, rest: Slot}
  # A non-segmented array descriptor or a packed slice. A column
  # binds the logical key to its offset in the physical row.
  Inline{slice: Slot}
  Header{address: Nat, slice: Slot}
  Rows{base: Nat, stride: Nat, columns: Slot, rows: List<&2, List<&2, Nat>>}
  # The exclusive arena cursor points to a fresh, reserved row.
  Reserved{columns: Slot}
  # The code may give this array other lengths. Only the receipt of a function
  # that resizes the array says that its pool holds the rows.
  Elastic{columns: Slot}
  ReadOnly{columns: Slot}
  # What a procedure copied to its frame, which nothing writes any more.
  Held{fields: Slot}
  SliceAt{offset: Nat, columns: Slot}
  # An embedded array of the receiver that this call can enlarge.
  Growable{offset: Nat, columns: Slot}
  Enlarge{part: Part}
  # Batch is present for multiple appends to the same exclusive table.
  Batch{count: Nat, columns: Slot}
  # A snapshot carries both the absolute index returned to Goose and the
  # ordinal in the new suffix. Never infer an address from a plain number.
  SavedLength{value: Nat, ordinal: Nat}
  Published{stride: Nat, columns: Slot, count: Nat, length: Nat}
  PublishedBase{stride: Nat, columns: Slot}
  SavedOffset{value: Nat, ordinal: Nat}
  SavedScale{stride: Nat, ordinal: Nat}
  NewCell{offset: Nat, columns: Slot, ordinal: Nat}
  # The immutable prefix and the published suffix are separate. Pending
  # cells are reversed until the length store publishes one complete row.
  Building{stride: Nat, limit: Nat, layout: Slot, columns: Slot, rows: List<&2,List<&2,Nat>>, cells: List<&2,S.Cell>, copied: Bool, added: List<&2,List<&2,S.Cell>>}
  RefWord{address: Nat, key: Nat, value: Nat}
  Existing{index: Nat, columns: Slot, offset: Nat}
  # The address of such a row while its table is not open. A part that is
  # Borrowing gives it back once it has checked the index again.
  Lasting{address: Slot}
  # Part of a growing local array.
  Listed{list: ListPart}
  # Part of a push into an embedded array of integers.
  Append{part: PushPart}
  Changed{index: Nat, ordinal: Nat, value: Nat}
  Column{offset: Nat, ordinal: Nat, width: Width, rest: Slot}
  RowBase{base: Nat, stride: Nat, columns: Slot, rows: List<&2, List<&2, Nat>>}
  Scaled{index: Nat, stride: Nat}
  # Only an address of a complete checked row carries this size.
  RowData{stride: Nat, fields: Slot}
  # Pointer to the complete, disjoint ABI copy of a by-value argument.
  RowArgument{stride: Nat, values: List<&2,Nat>}
  # All aliases of a writable record share the current field map in
  # State. The initial fields travel in the pointer only for entry.
  Mutable{address: Nat, offset: Nat, initial: Slot}
  Entry{offset: Nat, ordinal: Nat, value: Slot, rest: Slot}
  # Host writes made beside a record update, in execution order below
  # the last field. No load or store of a field can reach them, and
  # only run_traced accepts a final record which contains one.
  Written{index: Immediate, bytes: Slot, rest: Slot}
  Dest{address: Nat, offset: Nat}
  Frame{offset: Nat}
  Ceiling{}
  # An upper bound of zero suffices even with no information about
  # the lower bound. An opaque comparison can only be masked away.
  PageEnd{}
  PageStart{}
  OpaqueBit{}
  PageCount{}
  Capacity{}
  Saved{}
  Mask{}
  Unknown{}
  # An address inside one of several disjoint writable records, or a
  # reference loaded through it. The number selects its state in Stores.
  Owned{owner: Nat, address: Slot}

# Where the module variables of a function lie: the digits of an address and
# the offset of the variable in the record that holds them all.
type Places is Data:
  NoPlace{}
  Place{low: Nat, mid: Nat, high: Nat, at: Nat, rest: Places}

type Locals is Data:
  BaseLocals{}
  # The page resolver has no spans and its saved mark is zero.
  # The layout check binds this profile to globals 6 and 8.
  EmptyPages{}
  # Immutable module inputs below the ordinary local bindings. The
  # three address digits are in little-endian base 128.
  # The execution theorem quantifies over each view's base address.
  # Instantiate ptr with the address encoded by the three groups.
  GlobalView{low: Nat, mid: Nat, high: Nat, bytes: List<&2,Nat>, prev: Locals}
  ImageAt{low: Nat, mid: Nat, high: Nat, ptr: Nat, bytes: List<&2,Nat>, prev: Locals}
  FlagAt{low: Nat, mid: Nat, high: Nat, bit: Bool, prev: Locals}
  VariablesAt{places: Places, record: Slot, prev: Locals}
  # The answers of a function with its own proof. No instruction of the
  # compiled code can read them.
  AnswersAt{slot: Nat, answers: S.Atom, prev: Locals}
  SetAt{index: Nat, value: Slot, prev: Locals}

type Stack is Data:
  EmptyStack{}
  Push{top: Slot, rest: Stack}

# Stack-pointer state and the optional exclusive cursor cell are carried
# through nested calls. Ref denotes the sole incoming record address,
# Position that address plus 8. The first field is immutable.
type Workspace is Data:
  Area{top: Nat, bytes: Locals, image: Slot}

type State is Data:
  Revising{global: Slot, rows: List<&2,List<&2,Nat>>, top: Nat, snapshot: Slot}
  Linking{base: State, fields: Slot, rows: List<&2,List<&2,Nat>>, edit: Slot}
  Plain{global: Slot}
  FinalAppend{global: Slot, top: Nat, result: S.Value}
  Copying{global: Slot, top: Nat, fields: Slot}
  # A scratch frame owns zeroed spans. Copied records keep their own
  # load rule for arbitrary field lists, including an unknown tail.
  WordFrame{global: Slot, top: Nat, rows: WordSpans}
  Editing{global: Slot, fields: Slot}
  Writing{global: Slot, prefix: List<&2, Nat>, suffix: List<&2, Nat>, length: Nat, cursor: Nat, spare: Nat, area: Workspace}
  Borrowed{global: Slot, data: List<&2, Nat>, position: Nat}
  Returning{base: State, output: Locals, scratch: Locals, top: Nat}
  # One state for each writable record, in parameter order. The last
  # state carries only the stack pointer shared by the whole call.
  Stores{record: State, others: State}

def start_rows(+stride: Nat, +limit: Nat, +columns: Slot, rows: List<&2,List<&2,Nat>>) -> State:
  area : Workspace = Area{0n,BaseLocals{},Building{stride,limit,columns,columns,rows,Nil{},False{},Nil{}}}
  Writing{Saved{},Nil{},Nil{},0n,0n,Nat.mul(limit,stride),area}

def row_writer(stride: Nat, columns: Slot, rows: List<&2,List<&2,Nat>>) -> State:
  match columns:
    case Batch{limit,layout}: start_rows(stride,limit,layout,rows)
    case layout: start_rows(stride,1n,layout,rows)

def initial(arg: Slot) -> State:
  match arg:
    case Record{addr,0n,Cell{off,Header{h,Rows{p,stride,Reserved{columns},rows}},rest}}:
      row_writer(stride,columns,rows)
    case Record{addr,0n,Cell{off,Inline{Rows{p,stride,Reserved{columns},rows}},rest}}:
      row_writer(stride,columns,rows)
    case Mutable{addr, 0n, fields}:
      Editing{Saved{}, fields}
    case Output{addr, prefix, spare, image}:
      Writing{Saved{}, prefix, Nil{}, 0n, 0n, spare, Area{0n, BaseLocals{}, image}}
    case Ref{location, ptr, data, pos}:
      Borrowed{Saved{}, data, pos}
    case _:
      Plain{Saved{}}

# An indirect result starts with two uninitialized fields. A separate
# address space encodes the ABI's disjointness and lifetime requirement.
def prepare(ls: Locals, base: State) -> State:
  match ls:
    case SetAt{i, Dest{addr, 0n}, rest}:
      Returning{base, BaseLocals{}, BaseLocals{}, 0n}
    # Exactly one writable record can occur among the read-only
    # arguments. Its Wasm parameter index follows declaration order.
    case SetAt{i, Mutable{ptr, 0n, fields}, rest}:
      Editing{Saved{}, fields}
    # Bindings are pushed in parameter order. Below parameter zero
    # a nested call may retain its caller's environment.
    case SetAt{0n, value, rest}:
      base
    case SetAt{i, value, rest}:
      prepare(rest,base)
    case _:
      base

def read_sp(state: State) -> Slot:
  match state:
    case Revising{sp,rows,top,snapshot}: sp
    case Linking{base,fields,rows,edit}: read_sp(base)
    case Returning{base, out, scratch, top}:
      read_sp(base)
    case Writing{sp, prefix, suffix, length, cursor, spare, area}:
      sp
    case Editing{sp, fields}:
      sp
    case Copying{sp, top, fields}:
      sp
    case WordFrame{sp, top, rows}: sp
    case FinalAppend{sp,top,value}: sp
    case Plain{sp}:
      sp
    case Borrowed{sp, data, pos}:
      sp
    case Stores{record, others}: read_sp(others)

def write_sp(state: State, value: Slot) -> State:
  match state:
    case Revising{sp,rows,top,snapshot}: Revising{value,rows,top,snapshot}
    case Linking{base,fields,rows,edit}: Linking{write_sp(base,value),fields,rows,edit}
    case Returning{base, out, scratch, top}:
      Returning{write_sp(base, value), out, scratch, top}
    case Writing{sp, prefix, suffix, length, cursor, spare, area}:
      Writing{value, prefix, suffix, length, cursor, spare, area}
    case Editing{sp, fields}:
      Editing{value, fields}
    case Copying{sp, top, fields}:
      Copying{value, top, fields}
    case WordFrame{sp, top, rows}: WordFrame{value, top, rows}
    case FinalAppend{sp,top,result}: FinalAppend{value,top,result}
    case Plain{sp}:
      Plain{value}
    case Borrowed{sp, data, pos}:
      Borrowed{value, data, pos}
    case Stores{record, others}: Stores{record,write_sp(others,value)}

# Fork records both continuations until the return is observed. Its
# condition chooses one, so a trap on a skipped path has no effect.
type Flow is Data:
  Run{locals: Locals, stack: Stack, state: State}
  Jump{depth: Nat, locals: Locals, state: State}
  Fork{condition: Bool, yes: Flow, no: Flow}
  Trap{}
  Exited{value: Slot, state: State}

def get(locals: Locals, +index: Nat) -> Slot:
  match locals:
    case BaseLocals{}:
      Unknown{}
    case EmptyPages{}:
      Unknown{}
    case GlobalView{a, b, c, xs, prev}:
      Unknown{}
    case ImageAt{a, b, c, ptr, xs, prev}:
      Unknown{}
    case FlagAt{a, b, c, bit, prev}:
      Unknown{}
    case VariablesAt{places, record, prev}:
      Unknown{}
    case AnswersAt{slot, answers, prev}:
      Unknown{}
    case SetAt{i, v, prev}:
      Bool.pick(Slot, Nat.is_eq(index, i), v, get(prev, index))

def shared(ls: Locals) -> Locals:
  match ls:
    case SetAt{i, v, prev}:
      shared(prev)
    case rest:
      rest

def read_flag(ls: Locals, +a: Nat, +b: Nat, +c: Nat) -> Slot:
  match ls:
    case BaseLocals{}:
      Unknown{}
    case EmptyPages{}:
      Unknown{}
    case SetAt{i, v, prev}:
      read_flag(prev, a, b, c)
    case GlobalView{x, y, z, xs, prev}:
      read_flag(prev,a,b,c)
    case ImageAt{x, y, z, ptr, xs, prev}:
      read_flag(prev,a,b,c)
    case FlagAt{x, y, z, bit, prev}:
      same = Bool.and(Nat.is_eq(a,x), Bool.and(Nat.is_eq(b,y), Nat.is_eq(c,z)))
      Bool.pick(Slot, same, Flag{bit}, read_flag(prev, a, b, c))
    case VariablesAt{places, record, prev}:
      read_flag(prev, a, b, c)
    case AnswersAt{slot, answers, prev}:
      read_flag(prev, a, b, c)

# The address of a module variable. Any other address has no value here, so
# a number that only looks like one ends the run.
def place(places: Places, +a: Nat, +b: Nat, +c: Nat, +written: Bool, +ptr: Nat, +fields: Slot) -> Slot:
  match places:
    case NoPlace{}:
      Unknown{}
    case Place{x, y, z, +at, rest}:
      same = Bool.and(Nat.is_eq(a,x), Bool.and(Nat.is_eq(b,y), Nat.is_eq(c,z)))
      found = Bool.pick(Slot, written, Mutable{ptr, at, fields}, Record{ptr, at, fields})
      Bool.pick(Slot, same, found, place(rest, a, b, c, written, ptr, fields))

def variable(ls: Locals, +a: Nat, +b: Nat, +c: Nat) -> Slot:
  match ls:
    case SetAt{i, v, prev}:
      variable(prev, a, b, c)
    case VariablesAt{places, Record{ptr,0n,fields}, prev}:
      place(places, a, b, c, False{}, ptr, fields)
    case VariablesAt{places, Mutable{ptr,0n,fields}, prev}:
      place(places, a, b, c, True{}, ptr, fields)
    case _:
      Unknown{}

# The distance between two module variables is not the one in the list of
# fields. Only an address at its start may be moved beside them.
def moved_place(at: Nat, ls: Locals, moved: Flow) -> Flow:
  match at ls:
    case 0n _: moved
    case 1n+n SetAt{i, v, prev}: moved_place(1n+n, prev, moved)
    case 1n+n ImageAt{a, b, c, ptr, xs, prev}: moved_place(1n+n, prev, moved)
    case 1n+n AnswersAt{i, answers, prev}: moved_place(1n+n, prev, moved)
    case 1n+n BaseLocals{}: moved
    case _ _: Trap{}

# Match the entire initialized interval. The body supplies the packed
# address and length. Only the module's active segments supply the bytes.
def read_view(ls: Locals, +a: Nat, +b: Nat, +c: Nat, +n: Nat) -> Slot:
  match ls:
    case SetAt{i, v, prev}:
      read_view(prev,a,b,c,n)
    case FlagAt{x, y, z, bit, prev}:
      read_view(prev,a,b,c,n)
    case VariablesAt{places, record, prev}:
      read_view(prev,a,b,c,n)
    case AnswersAt{slot, answers, prev}:
      read_view(prev,a,b,c,n)
    case GlobalView{x, y, z, xs, prev}:
      read_view(prev,a,b,c,n)
    case ImageAt{x, y, z, ptr, +xs, prev}:
      same = Bool.and(Nat.is_eq(a,x),Bool.and(Nat.is_eq(b,y),Nat.is_eq(c,z)))
      hit = Bool.and(same,Nat.is_eq(n,S.count(xs)))
      Bool.pick(Slot,hit,Packed{ptr,n,xs},read_view(prev,a,b,c,n))
    case _:
      Unknown{}

# i32.shr_s takes the count modulo 32 and copies the sign into the
# vacated bits. Shift the sign-extended word and keep its low half.
def shift_signed32(+x: Nat, n: Nat) -> Nat:
  B.low(32n,S.signed_shift(B.extend(31n,32n,x),B.low(5n,n)))

def compare32(instr: Instr, a: Nat, b: Nat) -> Slot:
  match instr:
    case Eq32{}:
      Flag{Nat.is_eq(a, b)}
    case Ne32{}:
      Flag{Nat.is_ne(a, b)}
    case LtS32{}:
      Flag{Cmp.is_lt(Z.compare32(a, b))}
    case GtS32{}:
      Flag{Cmp.is_gt(Z.compare32(a, b))}
    case LeS32{}:
      Flag{Cmp.is_le(Z.compare32(a, b))}
    case GeS32{}:
      Flag{Cmp.is_ge(Z.compare32(a, b))}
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

# The unoptimized backend checks whether an empty prefix fits. Expose
# the zero case directly so this test reduces for a symbolic length.
def greater(a: Nat, b: Nat) -> Bool:
  match a:
    case 0n:
      False{}
    case 1n+n:
      Nat.is_gt(1n+n, b)

def compare(instr: Instr, +a: Nat, +b: Nat, modulus: Nat) -> Slot:
  match instr:
    case ShrS64{}:
      Long{S.signed_shift(a,B.low(6n,b))}
    case And64{}:
      Long{B.masked(64n,a,b)}
    case AndNot64{}:
      Long{B.and_not(64n,a,b)}
    case Or64{}:
      Long{B.word_or(64n,a,b)}
    case Xor64{}:
      Long{B.exclusive(64n,a,b)}
    case Eq64{}:
      Flag{Nat.is_eq(a, b)}
    case Ne64{}:
      Flag{Nat.is_ne(a, b)}
    case Lt64{}:
      Flag{Nat.is_lt(a, b)}
    case Gt64{}:
      Flag{greater(a, b)}
    case Le64{}:
      Flag{Nat.is_le(a, b)}
    case Ge64{}:
      Flag{Nat.is_ge(a, b)}
    case LtS64{}:
      Flag{Cmp.is_lt(Z.compare(a, b))}
    case GtS64{}:
      Flag{Cmp.is_gt(Z.compare(a, b))}
    case LeS64{}:
      Flag{Cmp.is_le(Z.compare(a, b))}
    case GeS64{}:
      Flag{Cmp.is_ge(Z.compare(a, b))}
    case Sub64{}:
      Long{S.difference(64n, a, b)}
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
def push(value: Slot, ls: Locals, stack: Stack, state: State) -> Flow:
  match value:
    case Unknown{}:
      Trap{}
    case x:
      Run{ls, Push{x, stack}, state}

# Keep the exponent compact when testing a returned negative power.
def limit_order(x: Nat, k: Nat, less: Bool) -> Slot:
  match x less:
    case 0n True{}:
      Flag{Nat.is_lt(k,64n)}
    case 0n False{}:
      Flag{Nat.is_ge(k,64n)}
    case _ _:
      Unknown{}

# The record behind a reference of a read-only record is read-only too.
# Without the mark a change of the part would take it for the written one.
def kept_apart(value: Slot) -> Slot:
  match value:
    case Record{r,at,ReadOnly{fields}}: Record{r,at,ReadOnly{fields}}
    case Record{r,at,fields}: Record{r,at,ReadOnly{fields}}
    case other: other

def field(cells: Slot, +offset: Nat) -> Slot:
  match cells:
    case RowData{stride, fields}:
      field(fields,offset)
    # A record that a procedure reads beside the one it writes.
    case ReadOnly{fields}:
      kept_apart(field(fields,offset))
    case Held{fields}:
      field(fields,offset)
    case Entry{key, ordinal, value, rest}:
      Bool.pick(Slot, Nat.is_eq(key, offset), value, field(rest, offset))
    case Cell{key, value, rest}:
      Bool.pick(Slot, Nat.is_eq(key, offset), value, field(rest, offset))
    case _:
      Unknown{}

def materialized_rows(added: List<&2,List<&2,S.Cell>>, xs: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  match added:
    case Nil{}: xs
    case h <> t: materialized_rows(t,S.extend_cells(xs,h))

# A reloaded descriptor observes exactly the rows published so far.
# Locals holding an earlier snapshot retain its original length.
def packed_load(value: Slot, ls: Locals, stack: Stack, state: State) -> Flow:
  match value state:
    case Rows{base,width,Reserved{columns},old} Writing{sp,Nil{},Nil{},1n++n,+pos,+cap,Area{top,mem,Building{+stride,limit,+layout,cols,+xs,Nil{},False{},added}}}:
      area : Workspace = Area{top,mem,Building{stride,limit,layout,cols,xs,Nil{},False{},added}}
      st : State = Writing{sp,Nil{},Nil{},1n+n,pos,cap,area}
      view : Slot = Published{stride,layout,1n+n,Nat.add(1n+n,S.rows(xs))}
      Fork{Bool.and(Nat.is_eq(width,stride),Nat.is_eq(pos,Nat.mul(1n+n,stride))),
        Run{ls,Push{view,stack},st},Trap{}}
    # The output may be the array that is read, unless the function's
    # inputs say that it lies apart from all records.
    case _ Writing{sp,buf,ys,1n+n,pos,cap,Area{top,mem,Apart{}}}: push(value,ls,stack,state)
    case Rows{base,width,Reserved{columns},old} Writing{sp,buf,ys,1n+n,pos,cap,area}: Trap{}
    # Bytes appended to a separate buffer leave this table as it was. A
    # table with rows under construction keeps another image in its area.
    case Rows{base,width,columns,rows} Writing{sp,buf,ys,1n+n,pos,cap,Area{top,mem,Unknown{}}}:
      Run{ls,Push{Rows{base,width,columns,rows},stack},Writing{sp,buf,ys,1n+n,pos,cap,Area{top,mem,Unknown{}}}}
    # Nor does a call that is set aside. It only gets the same buffer.
    case Rows{base,width,columns,rows} Writing{sp,buf,ys,1n+n,pos,cap,Area{top,mem,DeferredCall{body,x,ptr,before,earlier}}}:
      Run{ls,Push{Rows{base,width,columns,rows},stack},
        Writing{sp,buf,ys,1n+n,pos,cap,Area{top,mem,DeferredCall{body,x,ptr,before,earlier}}}}
    case _ Writing{sp,buf,ys,1n+n,pos,cap,area}: Trap{}
    case x st: push(x,ls,stack,st)

def load_field(value: Slot, wide: Bool, ls: Locals, stack: Stack, state: State) -> Flow:
  match value wide:
    case Inline{rows} True{}:
      packed_load(rows, ls, stack, state)
    case Packed{ptr, len, data} True{}:
      packed_load(Packed{ptr, len, data}, ls, stack, state)
    case Rows{addr, stride, columns, rows} True{}:
      Run{ls, Push{Rows{addr, stride, columns, rows}, stack}, state}
    case Flag{x} False{}:
      Run{ls, Push{Flag{x}, stack}, state}
    case Small{x} False{}:
      Run{ls, Push{Small{x}, stack}, state}
    case Long{x} True{}:
      Run{ls, Push{Long{x}, stack}, state}
    case _ _:
      Trap{}

# A signed load reads the same byte as an unsigned one, under another tag.
def loaded8s(value: Slot) -> Slot:
  match value:
    case Small{v}:
      Signed8{v}
    case _:
      Unknown{}

def loaded16(value: Slot) -> Slot:
  match value:
    case Signed16{v}:
      Signed16{v}
    case _:
      Unknown{}

# An unsigned column holds a different tag from a signed one, so a load
# with the wrong sign extension never succeeds.
def loadedu16(value: Slot) -> Slot:
  match value:
    case Half{v}:
      Half{v}
    case _:
      Unknown{}

def loaded32(value: Slot) -> Slot:
  match value:
    case Output{h, xs, n, image}:
      Output{h, xs, n, image}
    case Header{ptr, packed}:
      Header{ptr, packed}
    # A stored reference holds the address of a read-only record.
    case Record{ptr, at, fields}:
      Record{ptr, at, fields}
    case Full32{v}:
      Full32{v}
    case Inline{Rows{ptr,stride,SliceAt{key,Column{0n,0n,width,Append{Spare{False{}}}}},xs}}:
      Append{PushBase{key,stride,width}}
    case _:
      Unknown{}

def read_field(value: Slot, width: Width, ls: Locals, stack: Stack, state: State) -> Flow:
  match width:
    case Halfword{}:
      push(loaded16(value),ls,stack,state)
    case Unsigned16{}:
      push(loadedu16(value),ls,stack,state)
    case Dword{}:
      push(loaded32(value),ls,stack,state)
    case Word{}:
      load_field(value,True{},ls,stack,state)
    case _:
      load_field(value,False{},ls,stack,state)

def column_value(width: Width, v: Nat) -> Slot:
  match width:
    case Boolean{}:
      Flag{Nat.is_ne(v,0n)}
    case Byte{}:
      Small{v}
    case Halfword{}:
      Signed16{v}
    case Unsigned16{}:
      Half{v}
    case Dword{}:
      Full32{v}
    case Word{}:
      Long{v}

def text_descriptor(+row: List<&2, Nat>) -> Slot:
  +bytes = S.view_bytes(row)
  Packed{S.cell(row,0n),S.count(bytes),bytes}

def project(columns: Slot, +row: List<&2, Nat>) -> Slot:
  match columns:
    case Listed{TextColumn{}}:
      Cell{0n,text_descriptor(row),Unknown{}}
    case Column{at, key, width, more}:
      Cell{at, column_value(width,S.cell(row,key)), project(more, row)}
    case _:
      Unknown{}

# Delay narrowing the i64 index through i32.wrap and i32.mul. The
# offset must use the actual stride, and the original index must be
# in range even if the backend omitted a redundant bounds check.
# Keep the signed, widened index while computing a scaled row address.
# Tables.wrapped_index proves the original low bits survive narrowing.
def signed_index(top: Nat, extra: Nat, x: Nat) -> Nat:
  B.extend(top, extra, x)

def row_pointer(base: Nat, +stride: Nat, columns: Slot, rows: List<&2,List<&2,Nat>>, +index: Nat) -> Slot:
  at = Nat.add(base,Nat.mul(index,stride))
  Record{at,0n,RowData{stride,project(columns,S.row_at(rows,index))}}

def match_address(state: State, base: Nat, stride: Nat, columns: Slot, rows: List<&2,List<&2,Nat>>,
                  index: Nat) -> Slot:
  match state:
    case Writing{sp,prefix,suffix,n,pos,cap,area}:
      # This descriptor still denotes the original, immutable prefix.
      # A descriptor reloaded after publication uses PublishedBase.
      match columns:
        case Reserved{Batch{count,layout}}: row_pointer(base,stride,layout,rows,index)
        case Reserved{layout}: row_pointer(base,stride,layout,rows,index)
        case ReadOnly{cols}: kept_apart(row_pointer(base,stride,cols,rows,index))
        case cols: row_pointer(base,stride,cols,rows,index)
    case Revising{sp,xs,top,snapshot}:
      # Only the writable table may yield an Existing pointer. The
      # others read their own input rows even at the same numeric index.
      match columns:
        case ReadOnly{cols}: row_pointer(base,stride,cols,rows,index)
        case cols: Existing{index,RowData{stride,cols},0n}
    case Editing{sp,fields}:
      match columns:
        case SliceAt{key,cols}: Existing{index,RowData{stride,SliceAt{key,cols}},0n}
        # Disjoint immutable slice rows keep their data when a later
        # part edits another field. Never renew a mutable slice this way.
        case ReadOnly{cols}: kept_apart(row_pointer(base,stride,cols,rows,index))
        case cols: row_pointer(base,stride,cols,rows,index)
    case _:
      match columns:
        case ReadOnly{cols}: kept_apart(row_pointer(base,stride,cols,rows,index))
        case cols: row_pointer(base,stride,cols,rows,index)

def row_address(base: Nat, +stride: Nat, columns: Slot, +rows: List<&2, List<&2, Nat>>,
                +index: Nat, factor: Nat, ls: Locals, s: Stack, state: State) -> Flow:
  +state = state
  addr : Slot = match_address(state,base,stride,columns,rows,index)
  Fork{Nat.is_eq(stride, factor),
       Fork{Nat.is_lt(index, S.rows(rows)), Run{ls, Push{addr, s}, state}, Trap{}},
       Trap{}}

def read_current(at: Nat, wide: Bool, ls: Locals, stack: Stack, state: State) -> Flow:
  match state:
    case Editing{sp, +fields}:
      load_field(field(fields, at), wide, ls, stack, Editing{sp, fields})
    case _:
      Trap{}

# A field of a new record holds its layout until the first store. The
# layout is no value, so neither a load nor a result accepts it.
def first_value(width: Width, value: Slot, wide: Bool) -> Slot:
  match width value wide:
    case Word{} Long{n} True{}: Long{n}
    case Word{} Limit{True{}, k} True{}: Limit{True{}, k}
    case Byte{} Small{n} False{}: Small{n}
    case Boolean{} Flag{b} False{}: Flag{b}
    case _ _ _: Unknown{}

def fill_field(value: Slot, at: Nat, ordinal: Nat, rest: Slot) -> Slot:
  match value:
    case Unknown{}: Unknown{}
    case known: Entry{at, ordinal, known, rest}

# A store of four bytes. A narrow store above writes one byte, so it must
# never reach a field of this width.
def dword_value(value: Slot) -> Slot:
  match value:
    case Offset{x}: Full32{B.low(32n,x)}
    case Full32{x}: Full32{x}
    case Small{x}: Full32{B.low(32n,x)}
    case Flag{b}: Full32{Bool.pick(Nat,b,1n,0n)}
    case AllOnes32{}: AllOnes32{}
    case _: Unknown{}

def fill_dword(old: Slot, value: Slot, at: Nat, ordinal: Nat, rest: Slot) -> Slot:
  match old:
    case Column{0n, 0n, Dword{}, Unknown{}}: fill_field(dword_value(value), at, ordinal, rest)
    case Full32{x}: fill_field(dword_value(value), at, ordinal, rest)
    case AllOnes32{}: fill_field(dword_value(value), at, ordinal, rest)
    case _: Unknown{}

# A typed store must hit the first byte of a known field. The operation
# fails on a missing address, partial overwrite or incompatible value.
def replace_field(old: Slot, new: Slot, wide: Bool, at: Nat, ordinal: Nat, rest: Slot) -> Slot:
  match old new wide:
    case Column{0n, 0n, width, Unknown{}} value wide:
      fill_field(first_value(width, value, wide), at, ordinal, rest)
    case Long{x} Long{n} True{}:
      Entry{at, ordinal, Long{n}, rest}
    # Preserve i64.const -1 and -2 in compact form when resetting a word.
    case Long{x} Limit{True{}, k} True{}:
      Entry{at, ordinal, Limit{True{}, k}, rest}
    case Limit{True{}, j} Long{n} True{}:
      Entry{at, ordinal, Long{n}, rest}
    case Limit{True{}, j} Limit{True{}, k} True{}:
      Entry{at, ordinal, Limit{True{}, k}, rest}
    case Small{x} Small{n} False{}:
      Entry{at, ordinal, Small{n}, rest}
    # The compiler spells the bytes 0 and 1 as flags.
    case Small{x} Flag{b} False{}:
      Entry{at, ordinal, Small{Bool.pick(Nat, b, 1n, 0n)}, rest}
    case Flag{x} Flag{b} False{}:
      Entry{at, ordinal, Flag{b}, rest}
    case _ _ _:
      Unknown{}

def keep_field(at: Nat, ordinal: Nat, old: Slot, tail: Slot) -> Slot:
  match tail:
    case Unknown{}:
      Unknown{}
    case rest:
      Entry{at, ordinal, old, rest}

def overwrite(fields: Slot, +at: Nat, +value: Slot, +wide: Bool) -> Slot:
  match fields:
    case Entry{+offset, +ordinal, +old, +rest}:
      Bool.pick(Slot, Nat.is_eq(offset, at),
        replace_field(old, value, wide, offset, ordinal, rest),
        keep_field(offset, ordinal, old, overwrite(rest, at, value, wide)))
    case _:
      Unknown{}

def overwrite32(fields: Slot, +at: Nat, +value: Slot) -> Slot:
  match fields:
    case Entry{+offset, +ordinal, +old, +rest}:
      Bool.pick(Slot, Nat.is_eq(offset, at),
        fill_dword(old, value, offset, ordinal, rest),
        keep_field(offset, ordinal, old, overwrite32(rest, at, value)))
    case _:
      Unknown{}

def stored(fields: Slot, sp: Slot, ls: Locals, stack: Stack) -> Flow:
  match fields:
    case Unknown{}:
      Trap{}
    case cells:
      Run{ls, stack, Editing{sp, cells}}

def written(fields: Slot, index: Immediate, bytes: Slot) -> Slot:
  match fields:
    case Entry{at, ordinal, value, rest}:
      Entry{at, ordinal, value, written(rest, index, bytes)}
    case Written{first, data, rest}:
      Written{first, data, written(rest, index, bytes)}
    case Unknown{}:
      Written{index, bytes, Unknown{}}
    # The unknown bytes make the final trace fault.
    case other:
      Written{index, Unknown{}, other}

def host_write(index: Immediate, bytes: Slot, ls: Locals, stack: Stack, state: State) -> Flow:
  match state:
    case Editing{sp, fields}:
      Run{ls, stack, Editing{sp, written(fields, index, bytes)}}
    case _:
      Trap{}

def write_current(at: Nat, value: Slot, wide: Bool, ls: Locals, stack: Stack, state: State) -> Flow:
  match state:
    case Editing{sp, fields}:
      stored(overwrite(fields, at, value, wide), sp, ls, stack)
    case _:
      Trap{}

# A push that never stores the length has already written the free row
# and may have moved the arena cursor. That is not an unchanged array.
def complete(columns: Slot, rows: S.Value) -> S.Value:
  match columns:
    case SliceAt{key,Column{0n,0n,width,Append{Placed{arena,value}}}}: S.Fault{}
    case _: rows

def scalar(v: Slot) -> S.Value:
  match v:
    case Rows{ptr,stride,SliceAt{offset,cols},xs}:
      S.table(xs)
    # The run keeps an embedded header fixed. Only its rows can change.
    case Inline{Rows{ptr,stride,cols,xs}}:
      complete(cols,S.table(xs))
    # A borrowed table in the record has no store. Neither has its address.
    case Header{h,Rows{ptr,stride,cols,xs}}:
      S.table(xs)
    case Limit{negative, k}:
      S.boundary(negative, k)
    case Long{n}:
      S.word(n)
    case Small{n}:
      S.word(n)
    case Full32{n}:
      S.word(n)
    case AllOnes32{}:
      S.Good{S.Flags{B.expand([127n,127n,127n,127n,15n],32n)}}
    case Flag{b}:
      S.bit(b)
    case _:
      S.Fault{}

def snapshot(fields: Slot) -> S.Value:
  match fields:
    case Entry{off, ordinal, v, tail}:
      S.put(ordinal, scalar(v), snapshot(tail))
    case Unknown{}:
      S.blank()
    case _:
      S.Fault{}

def load64(stack: Stack, ls: Locals, state: State) -> Flow:
  match stack state:
    # A growing writer may execute in a segment with a virtual empty
    # prefix. Only expose the packed length in the no-growth profile.
    case Push{Output{h, xs, 0n, image}, s} Writing{sp, +prefix, Nil{}, 0n, 0n, 0n, area}:
      Run{ls,Push{OutputView{S.count(prefix)},s},Writing{sp,prefix,Nil{},0n,0n,0n,area}}
    case Push{Output{h,xs,_,GrowthHeader{+n}},s} Writing{Saved{},Nil{},Nil{},0n,0n,width,area}:
      Run{ls,Push{GrowthHeader{n},s},Writing{Saved{},Nil{},Nil{},0n,0n,width,area}}
    case Push{Ref{location, ptr, data, old}, s} Returning{Borrowed{sp, +xs, pos}, out, scratch, top}:
      Run{ls, Push{Packed{ptr, S.count(xs), xs}, s}, Returning{Borrowed{sp, xs, pos}, out, scratch, top}}
    case Push{Position{}, s} Returning{Borrowed{sp, xs, +pos}, out, scratch, top}:
      Run{ls, Push{Long{pos}, s}, Returning{Borrowed{sp, xs, pos}, out, scratch, top}}
    case Push{Ref{location, ptr, data, old}, s} Borrowed{sp, +xs, pos}:
      Run{ls, Push{Packed{ptr, S.count(xs), xs}, s}, Borrowed{sp, xs, pos}}
    case Push{Position{}, s} Borrowed{sp, xs, +pos}:
      Run{ls, Push{Long{pos}, s}, Borrowed{sp, xs, pos}}
    case _ _:
      Trap{}

# Specialize the slice and counter profiles to the bounds they prove.
# An ordinary scalar sum returns the low 64 bits, including on overflow.
def add64(a: Nat, b: Nat, buffer: Slot, ls: Locals, stack: Stack, state: State) -> Flow:
  match buffer:
    # Keep an integer counter exact. A sum in the negative half or
    # beyond the i64 range is outside this nonnegative profile.
    case Wide{source}:
      +next = Nat.add(b,a)
      Fork{Bool.not(Z.high(63n,next)), Run{ls, Push{Long{next}, stack}, state}, Trap{}}
    case EmptySlice{low, mid, high}:
      +next = Nat.add(a, b)
      Fork{Nat.is_le(next, 0n), Run{ls, Push{Long{next}, stack}, state}, Trap{}}
    case Packed{ptr, len, data}:
      +next = Nat.add(a, b)
      Fork{Nat.is_le(next, S.count(data)), Run{ls, Push{Long{next}, stack}, state}, Trap{}}
    case Ref{location, ptr, data, pos}:
      +next = Nat.add(a, b)
      Fork{Nat.is_le(next, S.count(data)), Run{ls, Push{Long{next}, stack}, state}, Trap{}}
    case _:
      Run{ls, Push{Long{S.sum(64n,a,b)}, stack}, state}

# Frame offsets are relative to the incoming global 0. The ABI reserves
# contiguous bytes below global 10 and the allocated page boundary.
# Only stores and copies inside the *currently* allocated frame succeed.
def room(+at: Nat, size: Nat, top: Nat) -> Bool:
  Bool.and(Nat.is_eq(Nat.mod(at, 8n), 0n), Nat.is_le(Nat.add(at, size), top))

def frame(state: State) -> Slot:
  match state:
    case Revising{sp,xs,top,snapshot}:
      Frame{top}
    case Plain{sp}:
      Frame{0n}
    case Copying{sp, top, fields}:
      Frame{top}
    case WordFrame{sp, top, rows}: Frame{top}
    case Writing{sp, prefix, suffix, length, cursor, spare, Area{top, bytes, image}}:
      Frame{top}
    case Returning{base, out, scratch, top}:
      Frame{top}
    case _:
      Unknown{}

# An address in the current frame, or one past its last byte.
def allocated(end: Nat, frame: Slot) -> Bool:
  match frame:
    case Frame{top}: Nat.is_le(end,top)
    case _: False{}

# The frame size determines the scratch slot for the current row.
# Keep it fixed from the first column store through the copy.
def can_resize(image: Slot) -> Bool:
  match image:
    case Building{stride,limit,layout,cols,xs,h <> t,done,added}: False{}
    case _: True{}

def resize(+offset: Nat, budget: Nat, ls: Locals, s: Stack, state: State) -> Flow:
  match state:
    case Revising{sp,xs,top,snapshot}:
      # One active row frame. Restoring it invalidates every copied field.
      next : State = Revising{sp,xs,offset,Unknown{}}
      ok = Bool.and(Nat.is_le(offset,budget),Bool.or(Nat.is_eq(top,0n),Nat.is_eq(offset,0n)))
      Fork{ok,Run{ls,s,next},Trap{}}
    case Plain{sp}:
      next : State = Copying{sp, offset, Unknown{}}
      Fork{Nat.is_le(offset, budget), Run{ls, s, next}, Trap{}}
    case Copying{sp, top, fields}:
      Fork{Nat.is_eq(offset, 0n), Run{ls, s, Plain{sp}}, Trap{}}
    case WordFrame{sp, top, rows}:
      Fork{Nat.is_eq(offset, 0n), Run{ls, s, Plain{sp}}, Trap{}}
    case Writing{sp, prefix, suffix, length, cursor, spare, Area{old, bytes, +image}}:
      next : State = Writing{sp, prefix, suffix, length, cursor, spare, Area{offset, bytes, image}}
      Fork{Bool.and(can_resize(image),Nat.is_le(offset, budget)), Run{ls, s, next}, Trap{}}
    case Returning{base, out, scratch, old}:
      Fork{Nat.is_le(offset, budget), Run{ls, s, Returning{base, out, scratch, offset}}, Trap{}}
    case _:
      Trap{}

# Read both source words before updating either word. This also implements
# the overlapping case of memory.copy. Never read uninitialized bytes.
def copy_words(a: Slot, b: Slot, dst: Slot, ls: Locals, s: Stack, state: State) -> Flow:
  match a b dst state:
    case Unknown{} _ _ _:
      Trap{}
    case _ Unknown{} _ _:
      Trap{}
    case x y Frame{+d} Returning{base, out, mem, +top}:
      next : Locals = SetAt{Nat.add(d, 8n), y, SetAt{d, x, mem}}
      Fork{room(d, 16n, top), Run{ls, s, Returning{base, out, next, top}}, Trap{}}
    case x y Dest{addr, 0n} Returning{base, out, mem, top}:
      Run{ls, s, Returning{base, SetAt{8n, y, SetAt{0n, x, out}}, mem, top}}
    case _ _ _ _:
      Trap{}

def copy_record(+src: Nat, dst: Slot, ls: Locals, s: Stack, state: State) -> Flow:
  match state:
    case Returning{base, out, +mem, +top}:
      next = copy_words(get(mem, src), get(mem, Nat.add(src, 8n)), dst, ls, s, Returning{base, out, mem, top})
      Fork{room(src, 16n, top), next, Trap{}}
    case _:
      Trap{}

def column_size(width: Width) -> Nat:
  match width:
    case Word{}: 8n
    case Dword{}: 4n
    case Halfword{}: 2n
    case Unsigned16{}: 2n
    case _: 1n

# A single inlined constructor can follow other temporaries. Remember
# where its first column landed. The other stores and the eventual copy
# must use exactly that base. A batch uses one slot per row or reuses 0.
def row_slot(mem: Locals, top: Nat, stride: Nat, limit: Nat, pos: Nat) -> Nat:
  match mem:
    case SetAt{0n,Frame{at},BaseLocals{}}: at
    case _: Bool.pick(Nat,Nat.is_eq(top,Nat.mul(limit,stride)),pos,0n)

def row_start(mem: Locals, limit: Nat, offset: Nat, at: Nat) -> Locals:
  match mem limit offset:
    case BaseLocals{} 1n 0n: SetAt{0n,Frame{at},BaseLocals{}}
    case old _ _: old

# Store a whole column in the private frame. Match both the physical
# offset and the store width. The schema covers every byte in the row.
def stage(at: Nat, n: Nat, value: S.Cell, ls: Locals, stack: Stack, state: State) -> Flow:
  match state:
    case Writing{sp,Nil{},Nil{},+used,+pos,cap,Area{+top,mem,Building{+stride,+limit,layout,Column{offset,i,width,rest},xs,cells,False{},added}}}:
      +at = at
      +n = n
      +offset = offset
      +mem = row_start(mem,limit,offset,at)
      expected = Nat.add(row_slot(mem,top,stride,limit,pos),offset)
      good = Bool.and(Nat.is_eq(at,expected),Bool.and(Nat.is_eq(n,column_size(width)),Nat.is_le(Nat.add(at,n),top)))
      area : Workspace = Area{top,mem,Building{stride,limit,layout,rest,xs,value <> cells,False{},added}}
      ready = Bool.and(Nat.is_lt(used,limit),Nat.is_eq(pos,Nat.mul(used,stride)))
      Fork{Bool.and(ready,good),Run{ls,stack,Writing{sp,Nil{},Nil{},used,pos,cap,area}},Trap{}}
    case _:
      Trap{}

def ordered(cells: List<&2,S.Cell>, tail: List<&2,S.Cell>) -> List<&2,S.Cell>:
  match cells:
    case Nil{}: tail
    case h <> t: ordered(t,h <> tail)

# Walk the physical schema and the cells in declaration order.
# Reject partial, misaligned and out-of-row writes.
def patch(columns: Slot, cells: List<&2,S.Cell>, +before: List<&2,S.Cell>,
          +at: Nat, +size: Nat, +value: S.Cell) -> Maybe<&2,List<&2,S.Cell>>:
  match columns cells:
    case Column{+off,key,width,more} old <> +tail:
      Bool.pick(Maybe<&2,List<&2,S.Cell>>,Nat.is_eq(at,off),
        Bool.pick(Maybe<&2,List<&2,S.Cell>>,Nat.is_eq(size,column_size(width)),
          Some{ordered(before,value <> tail)},None{}),
        patch(more,tail,old <> before,at,size,value))
    case _ _: None{}

def published(added: List<&2,List<&2,S.Cell>>, row: List<&2,S.Cell>) -> List<&2,List<&2,S.Cell>>:
  match added:
    case Nil{}: row <> Nil{}
    case h <> t: h <> published(t,row)

def restore_rows(before: List<&2,List<&2,S.Cell>>, row: Maybe<&2,List<&2,S.Cell>>,
                 tail: List<&2,List<&2,S.Cell>>) -> Maybe<&2,List<&2,List<&2,S.Cell>>>:
  match before row:
    case _ None{}: None{}
    case Nil{} Some{cells}: Some{cells <> tail}
    case h <> t Some{cells}: restore_rows(t,Some{h},cells <> tail)

# Saved addresses can outlive a call that appends another row. Resolve
# them against the current suffix, keeping every other row unchanged.
def patch_row(added: List<&2,List<&2,S.Cell>>, before: List<&2,List<&2,S.Cell>>, index: Nat,
              layout: Slot, at: Nat, size: Nat, value: S.Cell) -> Maybe<&2,List<&2,List<&2,S.Cell>>>:
  match added index:
    case Nil{} _: None{}
    case h <> t 0n: restore_rows(before,patch(layout,h,Nil{},at,size,value),t)
    case h <> t 1n+n: patch_row(t,h <> before,n,layout,at,size,value)

def patched(rows: Maybe<&2,List<&2,List<&2,S.Cell>>>, state: State, ls: Locals, s: Stack) -> Flow:
  match rows state:
    case Some{items} Writing{sp,Nil{},Nil{},+n,+pos,cap,Area{top,mem,Building{+stride,limit,layout,cols,xs,Nil{},False{},old}}}:
      area : Workspace = Area{top,mem,Building{stride,limit,layout,cols,xs,Nil{},False{},items}}
      Fork{Nat.is_eq(pos,Nat.mul(n,stride)),Run{ls,s,Writing{sp,Nil{},Nil{},n,pos,cap,area}},Trap{}}
    case _ _: Trap{}

def write_cell(index: Nat, at: Nat, layout: Slot, size: Nat, value: S.Cell, ls: Locals, s: Stack, +state: State) -> Flow:
  match state:
    case Writing{sp,buf,ys,n,pos,cap,Area{top,mem,Building{stride,limit,schema,cols,xs,cells,done,added}}}:
      patched(patch_row(added,Nil{},index,layout,at,size,value),state,ls,s)
    case _: Trap{}

def put_bytes(data: List<&2,Nat>, +at: Nat, mem: Locals) -> Locals:
  match data:
    case Nil{}:
      mem
    case x <> xs:
      put_bytes(xs, 1n+at, SetAt{at, Small{x}, mem})

def zeros(n: Nat) -> List<&2,Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+k:
      0n <> zeros(k)

def lone_word(fields: Slot) -> Bool:
  match fields:
    case Unknown{}: True{}
    case Cell{0n, Long{old}, Unknown{}}: True{}
    case _: False{}

# A constructor in a push can store its columns straight into the space that
# the push reserved. They come in the order of the row and fill it to its end.
# From the first one on, the columns that are left stand behind a mark, so
# that no column of the same row can go to the frame, and no copy can follow.
def left_columns(cols: Slot, cells: List<&2,S.Cell>) -> Slot:
  match cols cells:
    case Column{offset,i,width,rest} Nil{}: Column{offset,i,width,rest}
    case Reserved{rest} _: rest
    case _ _: Unknown{}

def is_column(cols: Slot) -> Bool:
  match cols:
    case Column{offset,i,width,rest}: True{}
    case _: False{}

def fresh_columns(+rest: Slot) -> Slot:
  match rest:
    case Unknown{}: Unknown{}
    case _: Reserved{rest}

def fresh_cell(width: Nat, value: Slot) -> List<&2,S.Cell>:
  match width value:
    case 8n Long{x}: [S.Scalar{x}]
    case 8n Limit{True{},0n}: [S.Ones{64n}]
    case 8n Limit{True{},1n+k}: [S.NegativePower{1n+k}]
    case 4n Offset{x}: [S.Scalar{B.low(32n,x)}]
    case 4n Full32{x}: [S.Scalar{x}]
    case 4n Small{x}: [S.Scalar{B.low(32n,x)}]
    case 4n AllOnes32{}: [S.Ones{32n}]
    case 4n Flag{False{}}: [S.Scalar{0n}]
    case 1n Flag{b}: [S.Scalar{Bool.pick(Nat,b,1n,0n)}]
    case _ _: Nil{}

# A flag is read as zero or one, so a column of flags takes no other byte.
def holds_flag(cols: Slot) -> Bool:
  match cols:
    case Column{_,_,Boolean{},_}: True{}
    case _: False{}

# A store keeps the low byte, which is what a signed byte holds.
def column_cell(flag: Bool, width: Nat, value: Slot) -> List<&2,S.Cell>:
  match flag width value:
    case False{} 1n Signed8{x}: [S.Scalar{x}]
    case _ n v: fresh_cell(n,v)

def next_column(cols: Slot, +at: Nat, +n: Nat, new: List<&2,S.Cell>, sp: Slot, +cap: Nat, top: Nat, mem: Locals,
                +stride: Nat, layout: Slot, xs: List<&2,List<&2,Nat>>, cells: List<&2,S.Cell>, ls: Locals, s: Stack) -> Flow:
  match cols new:
    case Column{offset,i,width,+rest} value <> Nil{}:
      +last = Bool.not(is_column(rest))
      ends = Bool.pick(Bool,last,Nat.is_eq(Nat.add(at,n),stride),True{})
      good = Bool.and(Nat.is_eq(at,offset),Bool.and(Nat.is_eq(n,column_size(width)),Nat.is_le(stride,cap)))
      area : Workspace = Area{top,mem,Building{stride,1n,layout,fresh_columns(rest),xs,value <> cells,last,Nil{}}}
      Fork{Bool.and(good,ends),Run{ls,s,Writing{sp,Nil{},Nil{},0n,0n,cap,area}},Trap{}}
    case _ _: Trap{}

def fresh_column(at: Nat, +n: Nat, value: Slot, ls: Locals, s: Stack, state: State) -> Flow:
  match state:
    case Writing{sp,Nil{},Nil{},0n,0n,cap,Area{top,mem,Building{stride,1n,layout,cols,xs,+cells,False{},Nil{}}}}:
      +left = left_columns(cols,cells)
      next_column(left,at,n,column_cell(holds_flag(left),n,value),sp,cap,top,mem,stride,layout,xs,cells,ls,s)
    case _: Trap{}

# A fill or copy introduces a complete new region. Never put an i64
# overlay on an existing row, a previous scratch region, or a gap that
# is too short. Scratch spans and ordinary copied record fields are
# distinct, so a byte or partial-word load cannot use a zero default.
def fresh_span(+start: Nat,+end: Nat,rows: WordSpans) -> Bool:
  match rows:
    case NoSpans{}: True{}
    case WordSpan{+base,size,cells,other}:
      apart = Bool.or(Nat.is_le(end,base),Nat.is_le(Nat.add(base,size),start))
      Bool.and(apart,fresh_span(start,end,other))

def put_span(+base: Nat,+size: Nat,cells: WordWrites,+rows: WordSpans,
             sp: Slot,+top: Nat,ls: Locals,s: Stack) -> Flow:
  aligned = Bool.and(Nat.is_gt(size,0n),Nat.is_eq(Nat.mod(size,8n),0n))
  valid = Bool.and(aligned,Bool.and(room(base,size,top),fresh_span(base,Nat.add(base,size),rows)))
  data : WordSpans = WordSpan{base,size,cells,rows}
  Fork{valid,Run{ls,s,WordFrame{sp,top,data}},Trap{}}

def clear_span(base: Nat,size: Nat,state: State,ls: Locals,s: Stack) -> Flow:
  match state:
    case Copying{sp,top,Unknown{}}:
      put_span(base,size,AllZero{},NoSpans{},sp,top,ls,s)
    case WordFrame{sp,top,rows}:
      put_span(base,size,AllZero{},rows,sp,top,ls,s)
    case _: Trap{}

def snapshot_span(+source: Nat,+size: Nat,rows: WordSpans) -> Maybe<&2,WordWrites>:
  match rows:
    case NoSpans{}: None{}
    case WordSpan{base,n,cells,other}:
      ok = Bool.and(Nat.is_eq(source,base),Nat.is_eq(size,n))
      Bool.pick(Maybe<&2,WordWrites>,ok,Some{cells},snapshot_span(source,size,other))

def install_span(data: Maybe<&2,WordWrites>,source: Nat,dest: Nat,+size: Nat,rows: WordSpans,
                 sp: Slot,+top: Nat,ls: Locals,s: Stack) -> Flow:
  match data:
    case Some{cells}:
      Fork{room(source,size,top),put_span(dest,size,cells,rows,sp,top,ls,s),Trap{}}
    case None{}: Trap{}

def clone_span(+source: Nat,dest: Nat,+size: Nat,state: State,ls: Locals,s: Stack) -> Flow:
  match state:
    case WordFrame{sp,top,+rows}:
      install_span(snapshot_span(source,size,rows),source,dest,size,rows,sp,top,ls,s)
    case _: Trap{}

def within_span(+base: Nat,size: Nat,+at: Nat) -> Bool:
  Bool.and(Nat.is_le(base,at),Nat.is_le(Nat.add(at,8n),Nat.add(base,size)))

def word_value(+at: Nat,cells: WordWrites) -> Nat:
  match cells:
    case AllZero{}: 0n
    case WordAt{offset,value,older}:
      Bool.pick(Nat,Nat.is_eq(at,offset),value,word_value(at,older))

def span_read(+at: Nat,rows: WordSpans) -> Slot:
  match rows:
    case NoSpans{}: Unknown{}
    case WordSpan{+base,size,cells,other}:
      value : Slot = Long{word_value(Nat.sub(at,base),cells)}
      Bool.pick(Slot,within_span(base,size,at),value,span_read(at,other))

def span_write(+at: Nat,+x: Nat,rows: WordSpans) -> WordSpans:
  match rows:
    case NoSpans{}: NoSpans{}
    case WordSpan{+base,+size,+cells,+other}:
      updated : WordWrites = WordAt{Nat.sub(at,base),x,cells}
      Bool.pick(WordSpans,within_span(base,size,at),
        WordSpan{base,size,updated,other},WordSpan{base,size,cells,span_write(at,x,other)})

def write_slot(old: Slot,+at: Nat,x: Nat,rows: WordSpans,sp: Slot,+top: Nat,ls: Locals,s: Stack) -> Flow:
  match old:
    case Long{value}:
      data : WordSpans = span_write(at,x,rows)
      Fork{room(at,8n,top),Run{ls,s,WordFrame{sp,top,data}},Trap{}}
    case _: Trap{}

def store_span(+at: Nat,x: Nat,+rows: WordSpans,sp: Slot,top: Nat,ls: Locals,s: Stack) -> Flow:
  write_slot(span_read(at,rows),at,x,rows,sp,top,ls,s)

# A scaled address starts at a live span's base. Even when the next
# span is initialized, a subscript one past this one is inadmissible.
def span_size(+at: Nat,rows: WordSpans) -> Nat:
  match rows:
    case NoSpans{}: 0n
    case WordSpan{base,size,cells,other}:
      Bool.pick(Nat,Nat.is_eq(at,base),size,span_size(at,other))

def indexed_span(+base: Nat,i: Nat,+state: State,ls: Locals,s: Stack) -> Flow:
  match state:
    case WordFrame{sp,top,rows}:
      +delta = Nat.mul(i,8n)
      +at = Nat.add(base,delta)
      ok = Bool.and(Nat.is_le(Nat.add(delta,8n),span_size(base,rows)),room(at,8n,top))
      Fork{ok,Run{ls,Push{Frame{at},s},state},Trap{}}
    case _: Trap{}

def next_span_index(+i: Nat,state: State,ls: Locals,s: Stack) -> Flow:
  match state:
    case WordFrame{sp,+top,rows}:
      updated : Flow = Run{ls,Push{Offset{1n+i},s},WordFrame{sp,top,rows}}
      Fork{Nat.is_le(Nat.mul(1n+i,8n),top),updated,Trap{}}
    case _: Trap{}

def store64(stack: Stack, ls: Locals, state: State) -> Flow:
  match stack state:
    case Push{Power{bits},Push{NewCell{at,cols,index},s}} st:
      write_cell(index,at,cols,8n,S.PowerCell{bits},ls,s,st)
    case Push{Long{x},Push{NewCell{at,cols,index},s}} st:
      write_cell(index,at,cols,8n,S.Scalar{x},ls,s,st)
    case Push{Long{x},Push{Frame{at},s}} Writing{sp,buf,ys,n,pos,cap,area}:
      stage(at,8n,S.Scalar{x},ls,s,Writing{sp,buf,ys,n,pos,cap,area})
    case Push{Limit{True{},0n},Push{Frame{at},s}} Writing{sp,buf,ys,n,pos,cap,area}:
      stage(at,8n,S.Ones{64n},ls,s,Writing{sp,buf,ys,n,pos,cap,area})
    case Push{Long{x},Push{Frontier{0n,8n},s}} Writing{sp,Nil{},Nil{},0n,0n,8n,Area{top,mem,Building{8n,1n,layout,Column{0n,0n,Word{},Unknown{}},xs,Nil{},False{},Nil{}}}}:
      area : Workspace = Area{top,mem,Building{8n,1n,layout,Unknown{},xs,[S.Scalar{x}],True{},Nil{}}}
      Run{ls,s,Writing{sp,Nil{},Nil{},0n,0n,8n,area}}
    case Push{v,Push{Frontier{0n,n},s}} st: fresh_column(0n,8n,v,ls,s,st)
    case Push{v, Push{Dest{addr, 0n}, s}} Returning{base, out, scratch, top}:
      Run{ls, s, Returning{base, SetAt{0n, v, out}, scratch, top}}
    case Push{v, Push{Dest{addr, 8n}, s}} Returning{base, out, scratch, top}:
      Run{ls, s, Returning{base, SetAt{8n, v, out}, scratch, top}}
    case Push{v, Push{Frame{+at}, s}} Returning{base, out, mem, +top}:
      Fork{room(at, 8n, top), Run{ls, s, Returning{base, out, SetAt{at, v, mem}, top}}, Trap{}}
    case Push{Long{x}, Push{Frame{at}, s}} WordFrame{sp,top,rows}:
      store_span(at,x,rows,sp,top,ls,s)
    # A frame that holds one i64 local lent to a callee. The word must
    # fill the frame, so no other field can overlap it.
    case Push{Long{x}, Push{Frame{at}, s}} Copying{sp, +top, fields}:
      only = Bool.and(Nat.is_eq(at,0n),Bool.and(Nat.is_eq(top,8n),lone_word(fields)))
      Fork{only, Run{ls, s, Copying{sp, top, Cell{0n, Long{x}, Unknown{}}}}, Trap{}}
    case Push{Long{next}, Push{Position{}, s}} Returning{Borrowed{sp, xs, old}, out, mem, top}:
      Run{ls, s, Returning{Borrowed{sp, xs, next}, out, mem, top}}
    case Push{Long{next}, Push{Position{}, s}} Borrowed{sp, xs, old}:
      Run{ls, s, Borrowed{sp, xs, next}}
    case _ _:
      Trap{}

# An embedded header owns 24 bytes. Its tag is a separate four-byte
# read at offset 20. Other records may have an ordinary field there.
def tag_or_field(at: Slot, normal: Slot) -> Slot:
  match at:
    case Inline{rows}:
      Flag{False{}}
    case _:
      loaded32(normal)

# Ordinary u8[>..] header. At entry the arena cursor is at the end of
# this buffer. A zero length tag selects the inline length at offset 4.
# The forwarding list (global 11) is empty for this exclusive profile.
def reserved_header(slot: Slot) -> Bool:
  match slot:
    case Header{h,Rows{ptr,stride,Reserved{layout},xs}}: True{}
    case Record{addr,at,Cell{offset,Inline{Rows{ptr,stride,Reserved{layout},xs}},rest}}: Nat.is_eq(at,offset)
    case _: False{}

def header_word(offset: Nat, +length: Nat, normal: Slot) -> Slot:
  match offset:
    case 4n: Used{length,1n+length}
    case 8n: Pool{}
    case _: loaded32(normal)

def inline_word(+i: Nat, addr: Slot, +normal: Slot, state: State) -> Slot:
  match state:
    case Writing{sp,buf,ys,n,pos,cap,area}:
      Bool.pick(Slot,reserved_header(addr),header_word(i,n,normal),loaded32(normal))
    case _: loaded32(normal)

# Only an address obtained by row_address from a mutable packed slice
# carries SliceAt. Read the current rows even if the pointer was computed
# before a previous store. A slice descriptor cannot itself be replaced.
def current_cell(descriptor: Slot, i: Nat, at: Nat) -> Slot:
  match descriptor:
    case Rows{ptr,stride,SliceAt{offset,cols},xs}:
      field(project(cols,S.row_at(xs,i)),at)
    case Inline{Rows{ptr,stride,SliceAt{offset,cols},xs}}:
      field(project(cols,S.row_at(xs,i)),at)
    case Header{h,Rows{ptr,stride,SliceAt{offset,cols},xs}}:
      field(project(cols,S.row_at(xs,i)),at)
    case _: Unknown{}

# The length, arena and capacity of an array with a free row. The
# length is below the capacity. loaded32 gives the payload. No other
# table gives these words a meaning.
def room_word(descriptor: Slot, offset: Nat) -> Slot:
  match descriptor offset:
    case Inline{Rows{ptr,stride,SliceAt{key,Column{0n,0n,width,Append{Spare{arena}}}},xs}} 4n: Append{Tail{key,False{}}}
    case Inline{Rows{ptr,stride,SliceAt{key,Column{0n,0n,width,Append{Spare{True{}}}}},xs}} 8n: Append{Control{key}}
    case Inline{Rows{ptr,stride,SliceAt{key,Column{0n,0n,width,Append{Spare{False{}}}}},xs}} 12n: Append{SpaceLeft{key}}
    case _ _: Unknown{}

# An embedded header owns the words behind it. Any other address of the
# record names the field that starts at the offset.
def room_or_field(at: Slot, offset: Nat, normal: Slot) -> Slot:
  match at:
    case Inline{rows}: room_word(Inline{rows},offset)
    case _: loaded32(normal)

# The arena cursor is the end of the payload, where the free row starts.
def free_row(descriptor: Slot, +key: Nat) -> Slot:
  match descriptor:
    case Inline{Rows{ptr,stride,SliceAt{pos,Column{0n,0n,width,Append{Spare{True{}}}}},xs}}:
      Append{FreeRow{key,width}}
    case _: Unknown{}

def free_bytes(width: Width) -> Nat:
  match width:
    case Dword{}: 4n
    case Word{}: 8n
    case _: 0n

def slice_cell(fields: Slot, columns: Slot, i: Nat, at: Nat) -> Slot:
  match columns:
    case SliceAt{key,cols}: current_cell(field(fields,key),i,at)
    case _: Unknown{}

def load32(offset: Nat, address: Slot, state: State) -> Slot:
  match offset address state:
    case n Frame{at} Revising{sp,xs,top,data}:
      loaded32(field(data,Nat.add(n,at)))
    case n Existing{i,RowData{stride,cols},at} Editing{sp,fields}:
      loaded32(slice_cell(fields,cols,i,Nat.add(at,n)))
    case n Existing{i,RowData{stride,cols},at} Revising{sp,xs,top,data}:
      loaded32(field(project(cols,S.row_at(xs,i)),Nat.add(at,n)))
    case n Frame{at} Copying{sp, top, fields}:
      loaded32(field(fields, Nat.add(n, at)))
    case 20n Header{ptr, packed} _:
      Flag{False{}}
    case 4n Header{h,Rows{p,stride,Reserved{layout},xs}} Writing{sp,buf,ys,+n,pos,cap,area}:
      Used{n,1n+n}
    case 8n Header{h,Rows{p,stride,Reserved{layout},xs}} Writing{sp,buf,ys,n,pos,cap,area}:
      Pool{}
    case 0n Record{ptr, at, fields} _:
      loaded32(field(fields,at))
    case 0n Mutable{ptr, at, initial} Editing{sp, fields}:
      loaded32(field(fields,at))
    case 0n Append{Control{+key}} Editing{sp, fields}:
      free_row(field(fields,key),key)
    case 8n Append{Control{key}} Editing{sp, fields}:
      Append{LowEnd{key}}
    case 20n Mutable{ptr, +at, initial} Editing{sp, +fields}:
      tag_or_field(field(fields, at), field(fields, Nat.add(at, 20n)))
    case +n Mutable{ptr, +at, initial} Editing{sp, +fields}:
      room_or_field(field(fields, at), n, field(fields, Nat.add(at, n)))
    case 20n Record{ptr, +at, +fields} _:
      tag_or_field(field(fields, at), field(fields, Nat.add(at, 20n)))
    case +i Record{ptr,+at,+fields} st:
      inline_word(i,Record{ptr,at,fields},field(fields,Nat.add(at,i)),st)
    case 20n Output{h, xs, n, image} Writing{sp, prefix, suffix, length, cursor, spare, area}:
      Flag{False{}}
    case 4n Output{h, xs, n, image} Writing{sp, prefix, suffix, length, cursor, spare, area}:
      Used{length, spare}
    case 8n Output{h, xs, n, image} Writing{sp, prefix, suffix, length, cursor, spare, area}:
      Pool{}
    case 0n Pool{} Writing{sp, prefix, suffix, length, cursor, spare, area}:
      Frontier{cursor, spare}
    case 8n Pool{} Writing{sp, prefix, suffix, length, cursor, spare, area}:
      Floor{}
    case _ _ _:
      Unknown{}

def commit_length(+next: Nat, bound: Nat, addr: Slot, ls: Locals, s: Stack, state: State) -> Flow:
  match state:
    case Writing{sp,Nil{},Nil{},n,+cursor,+cap,Area{top,mem,Building{+stride,+limit,+layout,Unknown{},xs,cells,True{},added}}}:
      items = published(added,ordered(cells,Nil{}))
      area : Workspace = Area{top,mem,Building{stride,limit,layout,layout,xs,Nil{},False{},items}}
      advance = Bool.and(Nat.is_eq(next,1n+n),Bool.and(Nat.is_eq(next,bound),Nat.is_le(next,limit)))
      room = Bool.and(Nat.is_eq(cursor,Nat.mul(next,stride)),Nat.is_le(cursor,cap))
      Fork{Bool.and(reserved_header(addr),Bool.and(advance,room)),Run{ls,s,Writing{sp,Nil{},Nil{},next,cursor,cap,area}},Trap{}}
    case _: Trap{}

def store_length(addr: Slot, next: Nat, n: Nat, ls: Locals, s: Stack, sp: Slot,
                 prefix: List<&2,Nat>, suffix: List<&2,Nat>, length: Nat, cursor: Nat,
                 spare: Nat, area: Workspace) -> Flow:
  match addr:
    case Output{h, xs, k, image}:
      Run{ls,s,Writing{sp,prefix,suffix,next,cursor,spare,area}}
    case other:
      commit_length(next,n,other,ls,s,Writing{sp,prefix,suffix,length,cursor,spare,area})

# One iteration uses offsets from its incoming length and cursor.
# One iteration must store one full element at the old cursor, publish
# the byte advance, then increment the element count in the header.
def growth_store(width: Nat, offset: Nat, stack: Stack, ls: Locals, n: Nat,
                 tail: List<&2,Nat>, used: Nat, cursor: Nat, cap: Nat) -> Flow:
  match width offset stack tail used cursor cap:
    case 1n 0n Push{Flag{b},Push{Frontier{0n,1n},s}} Nil{} 0n 0n 1n:
      data : List<&2,Nat> = Bool.pick(Nat,b,1n,0n) <> Nil{}
      Run{ls,s,Writing{Saved{},Nil{},data,0n,0n,1n,Area{0n,BaseLocals{},GrowthHeader{n}}}}
    case 4n 0n Push{Flag{b},Push{Frontier{0n,4n},s}} Nil{} 0n 0n 4n:
      data : List<&2,Nat> = Bool.pick(Nat,b,1n,0n) <> Nil{}
      Run{ls,s,Writing{Saved{},Nil{},data,0n,0n,4n,Area{0n,BaseLocals{},GrowthHeader{n}}}}
    case 8n 0n Push{Long{x},Push{Frontier{0n,8n},s}} Nil{} 0n 0n 8n:
      Run{ls,s,Writing{Saved{},Nil{},[x],0n,0n,8n,Area{0n,BaseLocals{},GrowthHeader{n}}}}
    case 4n 0n Push{Frontier{+next,_},Push{Pool{},s}} x <> Nil{} 0n 0n +size:
      out : State = Writing{Saved{},Nil{},[x],0n,next,size,Area{0n,BaseLocals{},GrowthHeader{n}}}
      Fork{Nat.is_eq(next,size),Run{ls,s,out},Trap{}}
    case 4n 4n Push{Used{1n,_},Push{Output{_,Nil{},_,GrowthHeader{_}},s}} x <> Nil{} 0n +pos +size:
      out : State = Writing{Saved{},Nil{},[x],1n,pos,size,Area{0n,BaseLocals{},GrowthHeader{n}}}
      Fork{Nat.is_eq(pos,size),Run{ls,s,out},Trap{}}
    case _ _ _ _ _ _ _: Trap{}

# A four-byte element goes directly to the reserved arena slot. The
# length store publishes it, as for one i64 element or a copied record.
def store_element(x: Nat, ls: Locals, s: Stack, state: State) -> Flow:
  match state:
    case Writing{sp,Nil{},Nil{},0n,0n,4n,Area{top,mem,Building{4n,1n,layout,Column{0n,0n,Dword{},Unknown{}},xs,Nil{},False{},Nil{}}}}:
      area : Workspace = Area{top,mem,Building{4n,1n,layout,Unknown{},xs,[S.Scalar{x}],True{},Nil{}}}
      Run{ls,s,Writing{sp,Nil{},Nil{},0n,0n,4n,area}}
    case _: Trap{}

def store32(offset: Nat, stack: Stack, ls: Locals, state: State) -> Flow:
  match offset stack state:
    case off Push{SavedOffset{x,i},Push{NewCell{at,cols,index},s}} st:
      write_cell(index,Nat.add(at,off),cols,4n,S.Scalar{B.low(32n,x)},ls,s,st)
    case off Push{Offset{x},Push{NewCell{at,cols,index},s}} st:
      write_cell(index,Nat.add(at,off),cols,4n,S.Scalar{B.low(32n,x)},ls,s,st)
    case off Push{Flag{b},Push{NewCell{at,cols,index},s}} st:
      write_cell(index,Nat.add(at,off),cols,4n,S.Scalar{Bool.pick(Nat,b,1n,0n)},ls,s,st)
    case off Push{Offset{x},Push{Frame{at},s}} st:
      stage(Nat.add(at,off),4n,S.Scalar{B.low(32n,x)},ls,s,st)
    # An i32 argument already has at most 32 bits.
    case off Push{Full32{x},Push{Frame{at},s}} st:
      stage(Nat.add(at,off),4n,S.Scalar{x},ls,s,st)
    # Inlining can fold a narrowed constructor argument into i32.const.
    case off Push{Small{x},Push{Frame{at},s}} st:
      stage(Nat.add(at,off),4n,S.Scalar{B.low(32n,x)},ls,s,st)
    case off Push{Flag{False{}},Push{Frame{at},s}} st:
      stage(Nat.add(at,off),4n,S.Scalar{0n},ls,s,st)
    case off Push{AllOnes32{},Push{Frame{at},s}} st:
      stage(Nat.add(at,off),4n,S.Ones{32n},ls,s,st)
    case 0n Push{Offset{x},Push{Frontier{0n,4n},s}} st: store_element(B.low(32n,x),ls,s,st)
    case 0n Push{Full32{x},Push{Frontier{0n,4n},s}} st: store_element(x,ls,s,st)
    case 0n Push{Small{x},Push{Frontier{0n,4n},s}} st: store_element(B.low(32n,x),ls,s,st)
    case off Push{v,Push{Frontier{0n,n},s}} st: fresh_column(off,4n,v,ls,s,st)
    case 0n Push{Frontier{next, n}, Push{Pool{}, s}} Writing{sp, prefix, suffix, length, cursor, spare, area}:
      Run{ls, s, Writing{sp, prefix, suffix, length, next, spare, area}}
    case 4n Push{Used{next,n},Push{addr,s}} Writing{sp,prefix,suffix,length,cursor,spare,area}:
      store_length(addr,next,n,ls,s,sp,prefix,suffix,length,cursor,spare,area)
    case _ _ _:
      Trap{}

# The address belongs to the exclusive output. Keep the untruncated
# index until the store proves it is below the packed u32 length.
def replace_byte(+i: Nat, b: Nat, ls: Locals, s: Stack, state: State) -> Flow:
  match state:
    case Writing{sp, +xs, Nil{}, 0n, 0n, spare, area}:
      Fork{Nat.is_lt(i,S.count(xs)),
        Run{ls,s,Writing{sp,S.replace_byte(xs,i,b),Nil{},0n,0n,spare,area}},Trap{}}
    case _:
      Trap{}

# The only writable append address is the next fresh byte. Storing
# through a stale cursor, or one past the reservation, is a fault.
def store_byte(+at: Nat, b: Nat, ls: Locals, s: Stack, state: State) -> Flow:
  match state:
    case Writing{sp, prefix, +suffix, length, cursor, +spare, area}:
      ok = Bool.and(Nat.is_eq(at, S.count(suffix)), Nat.is_lt(at, spare))
      Fork{ok, Run{ls, s, Writing{sp, prefix, S.append(suffix, b), length, cursor, spare, area}}, Trap{}}
    case _:
      Trap{}

def ordinary_store(width: Nat, offset: Nat, stack: Stack, ls: Locals, state: State) -> Flow:
  match width stack:
    case 1n Push{Small{byte},Push{Frontier{at,_},s}}: store_byte(at,byte,ls,s,state)
    case 1n Push{Flag{b},Push{Frontier{at,_},s}}: store_byte(at,Bool.pick(Nat,b,1n,0n),ls,s,state)
    case 4n stk: store32(offset,stk,ls,state)
    case 8n stk: store64(stk,ls,state)
    case _ _: Trap{}

def checked_growth_store(sp: Slot, buf: List<&2,Nat>, top: Nat, mem: Locals,
                         width: Nat, off: Nat, stk: Stack, ls: Locals, n: Nat,
                         data: List<&2,Nat>, used: Nat, pos: Nat, cap: Nat) -> Flow:
  match sp buf top mem:
    case Saved{} Nil{} 0n BaseLocals{}: growth_store(width,off,stk,ls,n,data,used,pos,cap)
    case _ _ _ _: Trap{}

# Snapshot all source bytes before changing the destination. Scratch
# addresses must be inside the allocated frame. An uninitialized byte
# invalidates the entire read, even when the ranges overlap.
def cons_byte(head: Slot, tail: Slot) -> Slot:
  match head tail:
    case Small{x} Parcel{xs}:
      Parcel{x <> xs}
    case _ _:
      Unknown{}

def fetch(size: Nat, +at: Nat, +mem: Locals) -> Slot:
  match size:
    case 0n:
      Parcel{Nil{}}
    case 1n+n:
      cons_byte(get(mem, at), fetch(n, 1n+at, mem))

def literal_bytes(+a: Nat, +b: Nat, +c: Nat, +size: Nat, images: Slot) -> Slot:
  match images:
    case Literals{x,y,z,+data,rest}:
      same = Bool.and(Nat.is_eq(a,x),Bool.and(Nat.is_eq(b,y),Nat.is_eq(c,z)))
      hit = Bool.and(same,Nat.is_eq(size,S.count(data)))
      Bool.pick(Slot,hit,Parcel{data},literal_bytes(a,b,c,size,rest))
    case _: Unknown{}

def snapshot_bytes(+size: Nat, src: Slot, area: Workspace) -> Slot:
  match src area:
    case Static{a,b,c} Area{_,_,Packing{images,_}}:
      literal_bytes(a,b,c,size,images)
    case Frame{0n} Area{top,_,Packing{_,+data}}:
      ok = Bool.and(Nat.is_eq(size,S.count(data)),Nat.is_le(size,top))
      Bool.pick(Slot,ok,Parcel{data},Unknown{})
    case Frame{+at} Area{top, bytes, image}:
      Bool.pick(Slot, Nat.is_le(Nat.add(at, size), top), fetch(size, at, bytes), Unknown{})
    case Static{a, b, c} Area{top, bytes, Image{x, y, z, +payload}}:
      address = Bool.and(Nat.is_eq(a,x), Bool.and(Nat.is_eq(b,y), Nat.is_eq(c,z)))
      valid = Bool.and(address, Nat.is_eq(size,S.count(payload)))
      Bool.pick(Slot, valid, Parcel{payload}, Unknown{})
    case _ _:
      Unknown{}

# A packed initializer writes in increasing address order. Reject
# gaps, overlapping writes and writes outside the allocated frame.
def pack_bytes(at: Nat, +xs: List<&2,Nat>, ls: Locals, s: Stack, +top: Nat, images: Slot,
               +old: List<&2,Nat>, +cap: Nat) -> Flow:
  +size = S.count(old)
  +end = Nat.add(size,S.count(xs))
  ok = Bool.and(Nat.is_eq(at,size),Bool.and(Nat.is_le(end,top),Nat.is_le(end,cap)))
  area : Workspace = Area{top,BaseLocals{},Packing{images,S.concat(old,xs)}}
  Fork{ok,Run{ls,s,Writing{Saved{},Nil{},Nil{},0n,0n,cap,area}},Trap{}}

def pack_frame(sp: Slot, buf: List<&2,Nat>, ys: List<&2,Nat>, n: Nat, pos: Nat, mem: Locals,
               at: Nat, xs: List<&2,Nat>, ls: Locals, s: Stack, top: Nat, images: Slot,
               old: List<&2,Nat>, cap: Nat) -> Flow:
  match sp buf ys n pos mem:
    case Saved{} Nil{} Nil{} 0n 0n BaseLocals{}: pack_bytes(at,xs,ls,s,top,images,old,cap)
    case _ _ _ _ _ _: Trap{}

def write_frame(state: State, data: List<&2,Nat>, at: Nat, ls: Locals, s: Stack) -> Flow:
  match state data:
    case Writing{sp,buf,ys,n,pos,cap,Area{top,mem,Packing{images,old}}} xs:
      pack_frame(sp,buf,ys,n,pos,mem,at,xs,ls,s,top,images,old,cap)
    case Writing{sp,buf,ys,n,pos,cap,Area{top,mem,Building{stride,limit,layout,cols,xs,cells,done,added}}} b <> Nil{}:
      area : Workspace = Area{top,mem,Building{stride,limit,layout,cols,xs,cells,done,added}}
      stage(at,1n,S.Scalar{b},ls,s,Writing{sp,buf,ys,n,pos,cap,area})
    case Writing{sp,buf,ys,n,pos,cap,Area{top,mem,Building{stride,limit,layout,cols,xs,cells,done,added}}} _:
      Trap{}
    case Writing{sp, prefix, suffix, len, cursor, spare, Area{+top, bytes, image}} +xs:
      +at = at
      ok = Nat.is_le(Nat.add(at, S.count(xs)), top)
      area : Workspace = Area{top, put_bytes(xs, at, bytes), image}
      Fork{ok, Run{ls, s, Writing{sp, prefix, suffix, len, cursor, spare, area}}, Trap{}}
    case _ _: Trap{}

def write_bytes(data: Slot, dst: Slot, ls: Locals, s: Stack, state: State) -> Flow:
  match data dst state:
    case Parcel{xs} Frame{at} st:
      write_frame(st,xs,at,ls,s)
    case Parcel{+xs} Frontier{+at, n} Writing{sp, prefix, +suffix, len, cursor, +spare, area}:
      ok = Bool.and(Nat.is_eq(at, S.count(suffix)), Nat.is_le(Nat.add(at, S.count(xs)), spare))
      next : State = Writing{sp, prefix, S.concat(suffix, xs), len, cursor, spare, area}
      Fork{ok, Run{ls, s, next}, Trap{}}
    case _ _ _:
      Trap{}

# The next column of a row in the frame is a flag.
def awaits_flag(state: State) -> Bool:
  match state:
    case Writing{_,_,_,_,_,_,Area{_,_,Building{_,_,_,cols,_,_,_,_}}}: holds_flag(cols)
    case _: False{}

# Store a byte that can be any number.
def write_byte(x: Nat, at: Nat, ls: Locals, s: Stack, +state: State) -> Flow:
  Bool.pick(Flow,awaits_flag(state),Trap{},write_bytes(Parcel{[x]},Frame{at},ls,s,state))

# The cursor and length are published only after the complete payload.
def packed_cursor(+next: Nat, ls: Locals, s: Stack, state: State) -> Flow:
  match state:
    case Writing{Saved{},Nil{},+xs,0n,0n,+cap,area}:
      ok = Bool.and(Nat.is_eq(S.count(xs),cap),Nat.is_eq(next,cap))
      Fork{ok,Run{ls,s,Writing{Saved{},Nil{},xs,0n,next,cap,area}},Trap{}}
    case _: Trap{}

def packed_length(ls: Locals, s: Stack, state: State) -> Flow:
  match state:
    case Writing{Saved{},Nil{},xs,0n,+pos,+cap,area}:
      Fork{Nat.is_eq(pos,cap),Run{ls,s,Writing{Saved{},Nil{},xs,1n,pos,cap,area}},Trap{}}
    case _: Trap{}

# Keep the operand width of each constant store. A wrapped -1 fills
# four bytes, whereas an i64 -1 fills eight.
def packed_store(width: Nat, offset: Nat, stack: Stack, ls: Locals, +state: State) -> Flow:
  match width offset stack:
    case 4n 0n Push{Flag{b},Push{Frame{at},s}}:
      write_frame(state,[Bool.pick(Nat,b,1n,0n),0n,0n,0n],at,ls,s)
    case 4n 0n Push{AllOnes32{},Push{Frame{at},s}}:
      write_frame(state,[255n,255n,255n,255n],at,ls,s)
    case 8n 0n Push{Long{0n},Push{Frame{at},s}}:
      write_frame(state,zeros(8n),at,ls,s)
    case 8n 0n Push{Limit{True{},0n},Push{Frame{at},s}}:
      write_frame(state,[255n,255n,255n,255n,255n,255n,255n,255n],at,ls,s)
    case 4n 0n Push{Frontier{next,_},Push{Pool{},s}}:
      packed_cursor(next,ls,s,state)
    case 4n 4n Push{Used{1n,_},Push{Output{_,Nil{},_,GrowthHeader{_}},s}}:
      packed_length(ls,s,state)
    case _ _ _: Trap{}

# Inspect the profile marker before matching any symbolic buffer contents.
def scalar_store(width: Nat, offset: Nat, stack: Stack, ls: Locals, state: State) -> Flow:
  match state:
    case Writing{sp,buf,data,used,pos,cap,Area{top,mem,GrowthHeader{n}}}:
      checked_growth_store(sp,buf,top,mem,width,offset,stack,ls,n,data,used,pos,cap)
    case Writing{sp,buf,xs,n,pos,cap,Area{top,mem,Packing{images,data}}}:
      area : Workspace = Area{top,mem,Packing{images,data}}
      packed_store(width,offset,stack,ls,Writing{sp,buf,xs,n,pos,cap,area})
    case st: ordinary_store(width,offset,stack,ls,st)

def block_load(n: Nat, src: Slot, state: State) -> Slot:
  match state:
    case Writing{sp, prefix, suffix, len, cursor, spare, area}:
      snapshot_bytes(n, src, area)
    case _:
      Unknown{}

# Projected cells are relative to the source row. Loads from the copy
# use byte offsets relative to the start of the frame.
def frame_cells(+base: Nat, cells: Slot) -> Slot:
  match cells:
    case Cell{at,value,rest}: Cell{Nat.add(base,at),value,frame_cells(base,rest)}
    case _: Unknown{}

def is_dword(value: Slot) -> Bool:
  match value:
    case Full32{_}: True{}
    case _: False{}

# Retain a known i32 only when all four bytes precede the destination.
# A full row copy overwrites even its unprojected columns and padding.
# Do not carry addresses, wider fields or a suffix of the old image.
def row_prefix(old: Slot, +base: Nat, fresh: Slot) -> Slot:
  match old:
    case Cell{+at,+value,rest}:
      +tail = row_prefix(rest,base,fresh)
      keep = Bool.and(Nat.is_le(4n+at,base),is_dword(value))
      Bool.pick(Slot,keep,Cell{at,value,tail},tail)
    case _: fresh

# Scratch is disjoint from all immutable input tables.
def copy_row(dst: Slot, +width: Nat, stride: Nat, data: Slot, ls: Locals, s: Stack,
             sp: Slot, +top: Nat, old: Slot) -> Flow:
  match dst:
    case Frame{0n}:
      ok = Bool.and(Nat.is_eq(width, stride), Nat.is_le(width, top))
      Fork{ok, Run{ls, s, Copying{sp, top, data}}, Trap{}}
    case Frame{+base}:
      ok = Bool.and(Nat.is_eq(width, stride), room(base, width, top))
      cells = row_prefix(old,base,frame_cells(base,data))
      Fork{ok, Run{ls, s, Copying{sp, top, cells}}, Trap{}}
    case _:
      Trap{}

# An immutable row at frame zero may share the scratch area with byte
# stores. Walk back to its snapshot, rejecting any intervening write
# that touches one of the eight bytes being loaded. A snapshot is not a
# byte, so fetch cannot mistake a projected field for a known byte.
def saved_word(+at: Nat, bytes: Locals) -> Slot:
  match bytes:
    case SetAt{+pos,value,rest}:
      match value:
        case Small{_}:
          clear = Bool.or(Nat.is_le(Nat.add(at,8n),pos),Nat.is_lt(pos,at))
          Bool.pick(Slot,clear,saved_word(at,rest),Unknown{})
        case RowData{stride,fields}:
          ok = Bool.and(Nat.is_eq(pos,0n),room(at,8n,stride))
          Bool.pick(Slot,ok,field(fields,at),Unknown{})
        case _: Unknown{}
    case _: Unknown{}

def saved_load(value: Slot, ls: Locals, s: Stack, state: State) -> Flow:
  match value:
    case Long{x}: Run{ls,Push{Long{x},s},state}
    case _: Trap{}

def copied(+at: Nat, wide: Bool, ls: Locals, s: Stack, state: State) -> Flow:
  match state:
    case Revising{sp,xs,top,+data}:
      load_field(field(data,at),wide,ls,s,Revising{sp,xs,top,data})
    case WordFrame{sp,+top,+rows}:
      valid = Bool.and(wide,room(at,8n,top))
      loaded = push(span_read(at,rows),ls,s,WordFrame{sp,top,rows})
      Fork{valid,loaded,Trap{}}
    case Copying{sp, top, +data}:
      load_field(field(data, at), wide, ls, s, Copying{sp, top, data})
    case Writing{sp,xs,ys,n,pos,cap,Area{+top,+mem,Unknown{}}}:
      +at = at
      st : State = Writing{sp,xs,ys,n,pos,cap,Area{top,mem,Unknown{}}}
      # Reject an absent snapshot directly. The literal writer can then
      # try an ordinary eight-byte load from its own scratch space.
      Bool.pick(Flow,Bool.and(wide,room(at,8n,top)),saved_load(saved_word(at,mem),ls,s,st),Trap{})
    case _:
      Trap{}

def copy_to_frontier(dst: Slot, pos: Nat, flow: Flow) -> Flow:
  match dst:
    case Frontier{at,spare}: Fork{Nat.is_eq(at,pos),flow,Trap{}}
    case _: Trap{}

# Check the buffer only after identifying a staged table row. Byte
# writers can have a symbolic prefix and must reach write_bytes.
def table_copy(prefix: List<&2, Nat>, suffix: List<&2, Nat>, flow: Flow) -> Flow:
  match prefix suffix:
    case Nil{} Nil{}: flow
    case _ _: Trap{}

# Match a complete packed record in declaration order. The pending
# list is reversed, exactly as for stores into a temporary frame.
def argument_cells(cols: Slot, +values: List<&2,Nat>, +at: Nat, +i: Nat, bytes: Nat,
                   cells: List<&2,S.Cell>, ls: Locals, s: Stack, state: State) -> Flow:
  match cols state:
    case Column{off,key,w,rest} st:
      x = S.cell(values,i)
      next = argument_cells(rest,values,Nat.add(at,column_size(w)),1n+i,bytes,S.Scalar{x} <> cells,ls,s,st)
      Fork{Bool.and(Nat.is_eq(off,at),Nat.is_eq(key,i)),next,Trap{}}
    case Unknown{} Writing{sp,Nil{},Nil{},0n,0n,cap,Area{0n,mem,Building{stride,1n,layout,cols,rows,Nil{},False{},Nil{}}}}:
      area : Workspace = Area{0n,mem,Building{stride,1n,layout,Unknown{},rows,cells,True{},Nil{}}}
      Fork{Nat.is_eq(at,bytes),Run{ls,s,Writing{sp,Nil{},Nil{},0n,0n,cap,area}},Trap{}}
    case _ _:
      Trap{}

# A record passed by value fills a whole row if its fields have the places
# and widths of the columns.
def given_cell(w: Width, value: Slot) -> List<&2,S.Cell>:
  match w value:
    case Word{} Long{x}: [S.Scalar{x}]
    case Dword{} Full32{x}: [S.Scalar{x}]
    case Unsigned16{} Half{x}: [S.Scalar{x}]
    case Byte{} Small{x}: [S.Scalar{x}]
    case Boolean{} Flag{b}: [S.Scalar{Bool.pick(Nat,b,1n,0n)}]
    # Minus one, which a row kept on the frame can hold.
    case Word{} Limit{True{},0n}: [S.Ones{64n}]
    case Dword{} AllOnes32{}: [S.Ones{32n}]
    case _ _: Nil{}

def one_cell(cells: List<&2,S.Cell>) -> Bool:
  match cells:
    case c <> Nil{}: True{}
    case _: False{}

def given_before(cells: List<&2,S.Cell>, rest: List<&2,S.Cell>) -> List<&2,S.Cell>:
  match cells:
    case c <> more: c <> rest
    case Nil{}: rest

def given_row(cols: Slot, fields: Slot) -> List<&2,S.Cell>:
  match cols fields:
    case Column{off,key,w,rest} Cell{at,value,more}: given_before(given_cell(w,value),given_row(rest,more))
    case _ _: Nil{}

def given_fits(cols: Slot, fields: Slot, +at: Nat, +i: Nat, stride: Nat) -> Bool:
  match cols fields:
    case Column{off,key,w,rest} Cell{place,value,more}:
      +w = w
      here = Bool.and(Nat.is_eq(off,at),Bool.and(Nat.is_eq(place,at),Nat.is_eq(key,i)))
      known = one_cell(given_cell(w,value))
      Bool.and(Bool.and(here,known),given_fits(rest,more,Nat.add(at,column_size(w)),1n+i,stride))
    case Unknown{} Unknown{}: Nat.is_eq(at,stride)
    case _ _: False{}

# The same for a row that the frame keeps. Its cells have the offsets of the
# frame, and `from` is where the copied bytes start.
def held_fits(cols: Slot, fields: Slot, +from: Nat, +at: Nat, +i: Nat, stride: Nat) -> Bool:
  match cols fields:
    case Column{off,key,w,rest} Cell{place,value,more}:
      +w = w
      here = Bool.and(Nat.is_eq(off,at),Bool.and(Nat.is_eq(place,Nat.add(from,at)),Nat.is_eq(key,i)))
      known = one_cell(given_cell(w,value))
      Bool.and(Bool.and(here,known),held_fits(rest,more,from,Nat.add(at,column_size(w)),1n+i,stride))
    case Unknown{} Unknown{}: Nat.is_eq(at,stride)
    case _ _: False{}

def last_first(cells: List<&2,S.Cell>, done: List<&2,S.Cell>) -> List<&2,S.Cell>:
  match cells:
    case Nil{}: done
    case c <> rest: last_first(rest,c <> done)

# Only an unset, packed record can be the destination of a whole-row
# return. An invalid layout must fail given_fits, even at the last field.
def result_columns(layout: Slot) -> Slot:
  match layout:
    case Entry{at,key,Column{0n,0n,width,Unknown{}},rest}: Column{at,key,width,result_columns(rest)}
    case Unknown{}: Unknown{}
    case _: Position{}

def returned_cells(data: Slot, +i: Nat) -> Slot:
  match data:
    case Cell{at,value,rest}: Entry{at,i,value,returned_cells(rest,1n+i)}
    case _: Unknown{}

def copy_view(dst: Slot, view: Slot, ls: Locals, s: Stack, st: State) -> Flow:
  match dst view:
    case Frame{at} Packed{ptr,size,xs}: write_frame(st,xs,at,ls,s)
    case _ _: Trap{}

def transfer(src: Slot, +state: State, n: Nat, dst: Slot, ls: Locals, s: Stack) -> Flow:
  match src state n:
    case RowArgument{size,values} Writing{sp,Nil{},Nil{},0n,0n,+cap,Area{0n,mem,Building{+stride,1n,layout,+cols,rows,Nil{},False{},Nil{}}}} +width:
      area : Workspace = Area{0n,mem,Building{stride,1n,layout,cols,rows,Nil{},False{},Nil{}}}
      st : State = Writing{sp,Nil{},Nil{},0n,0n,cap,area}
      ok = Bool.and(Nat.is_eq(width,size),Bool.and(Nat.is_eq(width,stride),Nat.is_le(width,cap)))
      Fork{ok,copy_to_frontier(dst,0n,argument_cells(cols,values,0n,0n,width,Nil{},ls,s,st)),Trap{}}
    case Record{ptr,0n,ReadOnly{+fields}} Writing{sp,Nil{},Nil{},0n,0n,+cap,Area{top,mem,Building{+stride,1n,layout,+cols,rows,Nil{},False{},Nil{}}}} +width:
      new = last_first(given_row(cols,fields),Nil{})
      area : Workspace = Area{top,mem,Building{stride,1n,layout,Unknown{},rows,new,True{},Nil{}}}
      ok = Bool.and(Nat.is_eq(width,stride),Bool.and(Nat.is_le(width,cap),given_fits(cols,fields,0n,0n,stride)))
      Fork{ok,copy_to_frontier(dst,0n,Run{ls,s,Writing{sp,Nil{},Nil{},0n,0n,cap,area}}),Trap{}}
    case Record{ptr,from,Held{+fields}} Writing{sp,Nil{},Nil{},0n,0n,+cap,Area{top,mem,Building{+stride,1n,layout,+cols,rows,Nil{},False{},Nil{}}}} +width:
      new = last_first(given_row(cols,fields),Nil{})
      area : Workspace = Area{top,mem,Building{stride,1n,layout,Unknown{},rows,new,True{},Nil{}}}
      ok = Bool.and(Nat.is_eq(width,stride),Bool.and(Nat.is_le(width,cap),held_fits(cols,fields,from,0n,0n,stride)))
      Fork{ok,copy_to_frontier(dst,0n,Run{ls,s,Writing{sp,Nil{},Nil{},0n,0n,cap,area}}),Trap{}}
    case Existing{i,RowData{stride,cols},0n} Revising{sp,+xs,+top,old} +width:
      # Snapshot all projected columns at the instant of memory.copy.
      # Only a complete row copied to the base of a reserved frame fits.
      match dst:
        case Frame{0n}:
          ok = Bool.and(Nat.is_eq(width,stride),Nat.is_le(width,top))
          data = project(cols,S.row_at(xs,i))
          Fork{ok,Run{ls,s,Revising{sp,xs,top,data}},Trap{}}
        case _: Trap{}
    case Record{ptr,0n,RowData{+stride,+data}} Editing{sp,fields} width:
      match dst:
        case Mutable{dest,0n,initial}:
          ok = Bool.and(Nat.is_eq(width,stride),given_fits(result_columns(fields),data,0n,0n,stride))
          Bool.pick(Flow,ok,stored(returned_cells(data,0n),sp,ls,s),Trap{})
        case _: Trap{}
    case Record{ptr,0n,ReadOnly{RowData{+stride,+data}}} Editing{sp,fields} width:
      match dst:
        case Mutable{dest,0n,initial}:
          ok = Bool.and(Nat.is_eq(width,stride),given_fits(result_columns(fields),data,0n,0n,stride))
          Bool.pick(Flow,ok,stored(returned_cells(data,0n),sp,ls,s),Trap{})
        case _: Trap{}
    case Record{ptr, 0n, RowData{stride, data}} Copying{sp, top, old} width:
      copy_row(dst, width, stride, data, ls, s, sp, top, old)
    case Record{ptr, 0n, ReadOnly{RowData{stride, data}}} Copying{sp, top, old} width:
      copy_row(dst, width, stride, data, ls, s, sp, top, old)
    # Only a complete immutable row can be copied to the base of a
    # byte writer's frame. Discard older scratch contents, including
    # earlier row projections and any bytes the new copy overwrites.
    case Record{ptr,0n,RowData{+stride,fields}} Writing{sp,xs,ys,n,pos,cap,Area{+top,old,Unknown{}}} +width:
      match dst:
        case Frame{0n}:
          ok = Bool.and(Nat.is_eq(width,stride),Nat.is_le(width,top))
          mem : Locals = SetAt{0n,RowData{stride,fields},BaseLocals{}}
          st : State = Writing{sp,xs,ys,n,pos,cap,Area{top,mem,Unknown{}}}
          Fork{ok,Run{ls,s,st},Trap{}}
        case _: Trap{}
    case Record{ptr,0n,ReadOnly{RowData{+stride,fields}}} Writing{sp,xs,ys,n,pos,cap,Area{+top,old,Unknown{}}} +width:
      match dst:
        case Frame{0n}:
          ok = Bool.and(Nat.is_eq(width,stride),Nat.is_le(width,top))
          mem : Locals = SetAt{0n,RowData{stride,fields},BaseLocals{}}
          st : State = Writing{sp,xs,ys,n,pos,cap,Area{top,mem,Unknown{}}}
          Fork{ok,Run{ls,s,st},Trap{}}
        case _: Trap{}
    case Frame{at} Returning{base, out, bytes, top} 16n:
      copy_record(at, dst, ls, s, Returning{base, out, bytes, top})
    case Frame{+at} Writing{sp,prefix,suffix,+n,+pos,+cap,Area{+top,+mem,Building{+stride,+limit,layout,Unknown{},xs,cells,False{},added}}} +width:
      area : Workspace = Area{top,mem,Building{stride,limit,layout,Unknown{},xs,cells,True{},added}}
      flow : Flow = Run{ls,s,Writing{sp,Nil{},Nil{},n,pos,cap,area}}
      aligned = Bool.and(Nat.is_lt(n,limit),Nat.is_eq(pos,Nat.mul(n,stride)))
      source = Bool.and(Nat.is_eq(at,row_slot(mem,top,stride,limit,pos)),Nat.is_le(Nat.add(at,width),top))
      fits = Bool.and(Nat.is_le(Nat.add(pos,width),cap),source)
      Fork{Bool.and(aligned,Bool.and(Nat.is_eq(width,stride),fits)),table_copy(prefix,suffix,copy_to_frontier(dst,pos,flow)),Trap{}}
    # The code can initialize its private frame from an immutable data
    # segment. The input must supply exactly this address and byte count.
    case Static{a,b,c} Writing{sp,prefix,suffix,len,cursor,cap,Area{top,mem,Unknown{}}} width:
      +ls = ls
      st : State = Writing{sp,prefix,suffix,len,cursor,cap,Area{top,mem,Unknown{}}}
      copy_view(dst,read_view(ls,a,b,c,width),ls,s,st)
    case ptr +st k:
      write_bytes(block_load(k, ptr, st), dst, ls, s, st)

# After i32.wrap_i64 on a slice length, extending the low word
# recovers the length. The reservation already fits in a Wasm32 address.
def extend_count(+n: Nat, ls: Locals, s: Stack, +state: State) -> Flow:
  match state:
    case Writing{sp, prefix, suffix, length, cursor, +spare, area}:
      next : State = Writing{sp, prefix, suffix, length, cursor, spare, area}
      Fork{Nat.is_le(n,spare), Run{ls, Push{Long{n}, s}, next}, Trap{}}
    # Nothing bounds the count here, so only its low word is left.
    case Plain{sp}:
      Run{ls, Push{Extended{B.low(32n,n)}, s}, Plain{sp}}
    case _:
      Trap{}

def load8s(address: Slot, state: State) -> Slot:
  match address state:
    case Record{ptr, at, fields} _:
      loaded8s(field(fields,at))
    case Existing{i,RowData{stride,cols},at} Editing{sp,fields}:
      loaded8s(slice_cell(fields,cols,i,at))
    case _ _:
      Unknown{}

def load16(address: Slot, state: State) -> Slot:
  match address state:
    case Frame{at} Revising{sp,xs,top,data}: loaded16(field(data,at))
    case Frame{at} Copying{sp, top, fields}:
      loaded16(field(fields, at))
    case Record{ptr, at, fields} _:
      loaded16(field(fields,at))
    case Mutable{ptr, at, initial} Editing{sp, fields}:
      loaded16(field(fields,at))
    case Existing{i,RowData{stride,cols},at} Editing{sp,fields}:
      loaded16(slice_cell(fields,cols,i,at))
    case _ _:
      Unknown{}

def loadu16(address: Slot, state: State) -> Slot:
  match address state:
    case Frame{at} Copying{sp, top, fields}:
      loadedu16(field(fields, at))
    case Record{ptr, at, fields} _:
      loadedu16(field(fields, at))
    case Mutable{ptr, at, initial} Editing{sp, fields}:
      loadedu16(field(fields, at))
    case _ _:
      Unknown{}

def as_word(x: Nat, state: State) -> Slot:
  match state:
    case Writing{sp, prefix, suffix, length, cursor, spare, area}:
      Wide{x}
    case _:
      Long{x}

def increment(amount: Nat, +i: Nat, +limit: Nat, ls: Locals, s: Stack, state: State) -> Flow:
  match amount:
    case 1n:
      Fork{Nat.is_lt(i, limit), Run{ls, Push{Index{1n+i, limit}, s}, state}, Trap{}}
    case _:
      Trap{}

def union(a: Nat, b: Nat) -> Nat:
  B.word_or(64n,a,b)

# Initial allowance for the scratch area at global zero.
def scratch() -> Nat:
  48n

# The aligned, positive signed LEBs of two groups beyond Small32. A zero
# result denotes an unsupported pair, never a successful allocation.
def frame_amount(size: Immediate) -> Nat:
  match size:
    case Groups{+lo,+hi}:
      ok = Bool.and(Bool.and(Nat.is_lt(lo,128n),Nat.is_eq(Nat.mod(lo,8n),0n)),
                    Bool.and(Nat.is_ge(hi,2n),Nat.is_lt(hi,128n)))
      Bool.pick(Nat,ok,number(Groups{lo,hi}),0n)

# The ordinary interpreter uses a conservative execution limit based on
# the first reachable frame. Reusing the prefix here keeps a full scan
# out of every transition. This limit never exceeds reservation(code).
# A by-value temporary can be larger than the writer reservation.
# Use the actual size from the frame allocation prefix when present.
def frame_size(code: Code) -> Nat:
  match code:
    case Step{ReadFrame{}, Step{Tee{i}, Step{FrameAdd{size}, tail}}}:
      +n = frame_amount(size)
      Bool.pick(Nat, Nat.is_gt(n, scratch()), n, scratch())
    case Step{ReadFrame{}, Step{Tee{i}, Step{Small32{+n}, Step{Add32{}, tail}}}}:
      Bool.pick(Nat, Nat.is_gt(n, scratch()), n, scratch())
    case _:
      scratch()

# Frameless wrappers may resolve another table and branch before a
# helper allocates its frame. Find the first frame access in code order,
# including linked bodies. All allocations on every path are still
# checked against the one shared budget.
def forwarded_frame(code: Code, after: Nat) -> Nat:
  match code:
    case End{}: after
    case Step{ReadFrame{},tail}: frame_size(Step{ReadFrame{},tail})
    case Step{WriteFrame{},tail}: scratch()
    case Step{inst,tail}: forwarded_frame(tail,after)
    case Block{body,tail}: forwarded_frame(body,forwarded_frame(tail,after))
    case Loop{body,tail}: forwarded_frame(body,forwarded_frame(tail,after))
    case Call{i,n,body,tail}: forwarded_frame(body,forwarded_frame(tail,after))
    case IfVoid{yes,tail}: forwarded_frame(yes,forwarded_frame(tail,after))
    case IfElse{yes,no,tail}: forwarded_frame(yes,forwarded_frame(no,forwarded_frame(tail,after)))
    case If32{yes,no,tail}: forwarded_frame(yes,forwarded_frame(no,forwarded_frame(tail,after)))
    case If64{yes,no,tail}: forwarded_frame(yes,forwarded_frame(no,forwarded_frame(tail,after)))

def allowance(code: Code) -> Nat:
  match code:
    case Block{body,tail}: forwarded_frame(body,forwarded_frame(tail,scratch()))
    case other: frame_size(other)

# Current writer prologues allocate one frame per invocation. Take
# maxima across branches, loop bodies and sequential calls, then add
# the callee peak to the caller's live frame. Dynamic addresses and
# resizes still have to fit in the resulting shared allowance.
type Frames is Data:
  Depth{local: Nat, nested: Nat}

# Each argument is read once, so that a long piece of code with many nested
# maxima stays cheap to evaluate.
def larger(a: Nat,b: Nat) -> Nat:
  match a b:
    case 0n b: b
    case 1n+a 0n: 1n+a
    case 1n+a 1n+b: 1n+larger(a,b)

def join_frames(a: Frames,b: Frames) -> Frames:
  match a b:
    case Depth{x,y} Depth{i,j}: Depth{larger(x,i),larger(y,j)}

def peak(frames: Frames) -> Nat:
  match frames:
    case Depth{n,child}: Nat.add(n,child)

def stack_frames(code: Code) -> Frames:
  match code:
    case End{}: Depth{0n,0n}
    case Step{Known{places,shape,slot,Needed{at,keys,rows,k,n}},tail}:
      join_frames(Depth{n,0n},stack_frames(tail))
    case Step{ReadFrame{},Step{Tee{i},Step{FrameAdd{size},tail}}}:
      join_frames(Depth{frame_amount(size),0n},stack_frames(tail))
    case Step{ReadFrame{},Step{Tee{i},Step{Small32{n},Step{Add32{},tail}}}}:
      join_frames(Depth{n,0n},stack_frames(tail))
    case Step{inst,tail}: stack_frames(tail)
    case Block{body,tail}: join_frames(stack_frames(body),stack_frames(tail))
    case Loop{body,tail}: join_frames(stack_frames(body),stack_frames(tail))
    case Call{i,n,body,tail}:
      join_frames(Depth{0n,peak(stack_frames(body))},stack_frames(tail))
    case IfVoid{yes,tail}: join_frames(stack_frames(yes),stack_frames(tail))
    case IfElse{yes,no,tail}: join_frames(stack_frames(yes),join_frames(stack_frames(no),stack_frames(tail)))
    case If32{yes,no,tail}: join_frames(stack_frames(yes),join_frames(stack_frames(no),stack_frames(tail)))
    case If64{yes,no,tail}: join_frames(stack_frames(yes),join_frames(stack_frames(no),stack_frames(tail)))

def reservation(code: Code) -> Nat:
  larger(scratch(),peak(stack_frames(code)))

def pages(ls: Locals) -> Bool:
  match ls:
    case EmptyPages{}:
      True{}
    case FlagAt{a,b,c,x,prev}:
      pages(prev)
    case VariablesAt{places,record,prev}:
      pages(prev)
    case AnswersAt{slot,answers,prev}:
      pages(prev)
    case ImageAt{low,mid,high,ptr,bytes,prev}:
      pages(prev)
    case _:
      False{}

def page_input(+ls: Locals, x: Slot, s: Stack, state: State) -> Flow:
  Fork{pages(shared(ls)), Run{ls, Push{x, s}, state}, Trap{}}

# Retain a possible packed pointer until a numeric consumer needs the
# actual shifted word. Wasm uses only the low six bits of the count.
def shifted_value(x: Nat, n: Nat) -> Nat:
  B.low(64n,B.shift(B.low(6n,n),x))

# Inspect the operand before the count. Integer counts may be symbolic.
# Packed lengths use the high 32 bits and require that exact shift.
def shl64(value: Slot, count: Nat) -> Slot:
  match value count:
    case Long{x} n: Shifted64{x,n}
    # A second shift consumes the first truncated word. Each count is
    # masked separately, so a sequence can discard all 64 bits.
    case Shifted64{x,k} n: Shifted64{shifted_value(x,k),n}
    case Limit{True{},0n} n: Long{B.boundary(True{},B.low(6n,n))}
    case Extended{x} 32n: Raised{32n,x}
    case Extended{x} n: Shifted64{x,n}
    case _ _: Unknown{}

# A pointer may only be packed with a length shifted into the upper half.
# Defer this check until the other operand is known to be a pointer.
def packed_shift(k: Nat, valid: Flow) -> Flow:
  match k:
    case 32n: valid
    case _: Trap{}

def shr64(value: Slot, count: Nat) -> Slot:
  match value count:
    case Long{x} n: Long{B.high(B.low(6n,n),x)}
    case Wide{x} 14n: Wide{B.high(14n,x)}
    case Wide{x} 7n: Wide{B.high(7n,x)}
    case Wide{x} 32n: Wide{B.high(32n,x)}
    case FrameView{_,n} 32n: Long{n}
    case OutputView{n} 32n: Long{n}
    case GrowthHeader{n} 32n: Length{n}
    case Rows{_,_,Reserved{cols},rows} 32n: SavedLength{S.rows(rows),0n}
    case Published{stride,cols,count,value} 32n: SavedLength{value,count}
    case Rows{_,_,_,rows} 32n: Long{S.rows(rows)}
    case EmptySlice{_,_,_} 32n: Long{0n}
    case Packed{_,n,_} 32n: Long{n}
    case DirectSlice{_,n,_} 32n: Long{n}
    case Region{_,_,n,_} 32n: Length{n}
    case _ _: Unknown{}

def select_column(columns: Slot, +at: Nat, +width: Nat, +value: Nat, +index: Nat) -> Slot:
  match columns:
    case Column{off,key,kind,more}:
      Bool.pick(Slot,Nat.is_eq(off,at),
        Bool.pick(Slot,Nat.is_eq(column_size(kind),width),Changed{index,key,value},Unknown{}),
        select_column(more,at,width,value,index))
    case _: Unknown{}

# Existing addresses name an index, not a snapshot of a row. A pointer
# retained in a local therefore sees later stores to the same table.
def edit_store(change: Slot, sp: Slot, xs: List<&2,List<&2,Nat>>, top: Nat, data: Slot, ls: Locals, s: Stack) -> Flow:
  match change:
    case Changed{i,k,x}: Run{ls,s,Revising{sp,S.replaced(xs,i,k,x),top,data}}
    case _: Trap{}

# i32.const 0/1, i32.wrap_i64 and arithmetic can produce distinct
# stack representations for the same four bytes. Pointers, row handles
# and other widths cannot be stored as scalar fields here.
def edit32(value: Slot, cols: Slot, at: Nat, i: Nat) -> Slot:
  match value:
    case Offset{x}: select_column(cols,at,4n,B.low(32n,x),i)
    case Flag{b}: select_column(cols,at,4n,Bool.pick(Nat,b,1n,0n),i)
    case Small{x}: select_column(cols,at,4n,B.low(32n,x),i)
    case Full32{x}: select_column(cols,at,4n,x,i)
    case Pattern{bits}: select_column(cols,at,4n,B.value(B.truncate(32n,bits)),i)
    case _: Unknown{}

# A constant such as -1 keeps its compact form in the change. The entry
# holds the row, the field and the constant.
def compact_change(change: Slot, value: Slot) -> Slot:
  match change:
    case Changed{i,k,_}: Entry{i,k,value,Unknown{}}
    case _: Unknown{}

def compact_atom(value: Slot) -> S.Atom:
  match value:
    case Limit{negative,k}: S.Limit{negative,k}
    case AllOnes32{}: S.Flags{B.expand([127n,127n,127n,127n,15n],32n)}
    case _: S.EmptyRecord{}

def replace_slice(change: Slot, offset: Nat, ordinal: Nat, value: Slot, rest: Slot) -> Slot:
  match change value:
    case Changed{i,k,x} Rows{ptr,stride,SliceAt{pos,columns},xs}:
      Entry{offset,ordinal,Rows{ptr,stride,SliceAt{pos,columns},S.replaced(xs,i,k,x)},rest}
    case Changed{i,k,x} Inline{Rows{ptr,stride,SliceAt{pos,columns},xs}}:
      Entry{offset,ordinal,Inline{Rows{ptr,stride,SliceAt{pos,columns},S.replaced(xs,i,k,x)}},rest}
    case Entry{i,k,v,Unknown{}} Rows{ptr,stride,SliceAt{pos,columns},xs}:
      Entry{offset,ordinal,Rows{ptr,stride,SliceAt{pos,columns},S.replaced_by(xs,i,k,compact_atom(v))},rest}
    case Entry{i,k,v,Unknown{}} Inline{Rows{ptr,stride,SliceAt{pos,columns},xs}}:
      Entry{offset,ordinal,Inline{Rows{ptr,stride,SliceAt{pos,columns},S.replaced_by(xs,i,k,compact_atom(v))}},rest}
    case Entry{i,k,v,Unknown{}} Header{h,Rows{ptr,stride,SliceAt{pos,columns},xs}}:
      Entry{offset,ordinal,Header{h,Rows{ptr,stride,SliceAt{pos,columns},S.replaced_by(xs,i,k,compact_atom(v))}},rest}
    case Append{Filling{x}} Inline{Rows{ptr,stride,SliceAt{pos,Column{0n,0n,width,Append{Spare{arena}}}},xs}}:
      Entry{offset,ordinal,Inline{Rows{ptr,stride,SliceAt{pos,Column{0n,0n,width,Append{Placed{arena,x}}}},xs}},rest}
    case Append{Moved{}} Inline{Rows{ptr,stride,SliceAt{pos,Column{0n,0n,width,Append{Placed{True{},x}}}},xs}}:
      Entry{offset,ordinal,Inline{Rows{ptr,stride,SliceAt{pos,Column{0n,0n,width,Append{Placed{False{},x}}}},xs}},rest}
    case Append{Grown{}} Inline{Rows{ptr,stride,SliceAt{pos,Column{0n,0n,width,Append{Placed{False{},x}}}},xs}}:
      Entry{offset,ordinal,Inline{Rows{ptr,stride,SliceAt{pos,Column{0n,0n,width,Unknown{}}},S.extend_cells(xs,S.Scalar{x} <> Nil{})}},rest}
    case Changed{i,k,x} Header{h,Rows{ptr,stride,SliceAt{pos,columns},xs}}:
      Entry{offset,ordinal,Header{h,Rows{ptr,stride,SliceAt{pos,columns},S.replaced(xs,i,k,x)}},rest}
    case _ _: Unknown{}

# A flag column holds 0 or 1, so it cannot receive an arbitrary byte.
def byte_cell(kind: Width, change: Slot) -> Slot:
  match kind:
    case Byte{}: change
    case _: Unknown{}

def byte_column(columns: Slot, +at: Nat, +value: Nat, +i: Nat) -> Slot:
  match columns:
    case Column{off,key,kind,more}:
      Bool.pick(Slot,Nat.is_eq(off,at),byte_cell(kind,Changed{i,key,value}),byte_column(more,at,value,i))
    case _: Unknown{}

# A Small operand is one byte, so its low eight bits are the value itself.
# The element of a byte array takes the operand as it is, like any other
# stored byte. A column of a wider row names the low bits, because the
# source describes an update there by its eight-bit operation.
def byte_change(columns: Slot, +at: Nat, +value: Nat, +i: Nat) -> Slot:
  match columns:
    case Column{off,key,Byte{},Unknown{}}:
      Bool.pick(Slot,Nat.is_eq(off,at),Changed{i,key,value},Unknown{})
    case Column{off,key,kind,more}: byte_column(Column{off,key,kind,more},at,B.low(8n,value),i)
    case _: Unknown{}

def slice_change(v: Slot, width: Nat, at: Nat, i: Nat, layout: Slot) -> Slot:
  match v width:
    case Long{x} 8n: select_column(layout,at,8n,x,i)
    case Limit{negative,k} 8n: compact_change(select_column(layout,at,8n,0n,i),Limit{negative,k})
    case AllOnes32{} 4n: compact_change(select_column(layout,at,4n,0n,i),AllOnes32{})
    case value 4n: edit32(value,layout,at,i)
    case Flag{b} 1n: select_column(layout,at,1n,Bool.pick(Nat,b,1n,0n),i)
    case Small{x} 1n: byte_change(layout,at,x,i)
    case Mask{} 1n: byte_change(layout,at,255n,i)
    case Signed8{x} 1n: byte_column(layout,at,x,i)
    case _ _: Unknown{}

def changed_slice(+changed: Slot, fields: Slot, +key: Nat) -> Slot:
  match fields:
    case Entry{+offset,+ordinal,+value,+rest}:
      Bool.pick(Slot,Nat.is_eq(key,offset),
        replace_slice(changed,offset,ordinal,value,rest),
        keep_field(offset,ordinal,value,changed_slice(changed,rest,key)))
    case _: Unknown{}

# A layout names every byte of a packed row when each column starts where
# the last one ends and the end is the stride. Then no field can be missing.
def names_every_byte(columns: Slot, +at: Nat, +stride: Nat) -> Bool:
  match columns:
    case Column{off,key,kind,more}:
      Bool.and(Nat.is_eq(off,at),names_every_byte(more,Nat.add(at,column_size(kind)),stride))
    case _: Nat.is_eq(at,stride)

# Row i takes every column of a row that was read before the first change.
def moved_row(columns: Slot, +i: Nat, +row: List<&2,Nat>, xs: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  match columns:
    case Column{off,+key,kind,more}: moved_row(more,i,row,S.replaced(xs,i,key,S.cell(row,key)))
    case _: xs

def copied_rows(columns: Slot, +i: Nat, +j: Nat, +xs: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  moved_row(columns,i,S.row_at(xs,j),xs)

def copy_rows(+i: Nat, +j: Nat, offset: Nat, ordinal: Nat, value: Slot, rest: Slot) -> Slot:
  match value:
    case Rows{ptr,stride,SliceAt{pos,+columns},xs}:
      Entry{offset,ordinal,Rows{ptr,stride,SliceAt{pos,columns},copied_rows(columns,i,j,xs)},rest}
    case Inline{Rows{ptr,stride,SliceAt{pos,+columns},xs}}:
      Entry{offset,ordinal,Inline{Rows{ptr,stride,SliceAt{pos,columns},copied_rows(columns,i,j,xs)}},rest}
    case Header{h,Rows{ptr,stride,SliceAt{pos,+columns},xs}}:
      Entry{offset,ordinal,Header{h,Rows{ptr,stride,SliceAt{pos,columns},copied_rows(columns,i,j,xs)}},rest}
    case _: Unknown{}

def copy_in_table(+i: Nat, +j: Nat, fields: Slot, +key: Nat) -> Slot:
  match fields:
    case Entry{+offset,+ordinal,+value,+rest}:
      Bool.pick(Slot,Nat.is_eq(key,offset),
        copy_rows(i,j,offset,ordinal,value,rest),
        keep_field(offset,ordinal,value,copy_in_table(i,j,rest,key)))
    case _: Unknown{}

# memory.copy between two rows of one table. Both addresses had their
# bounds checked when they were made. The rows may be the same one.
def copy_existing(from: Slot, to: Slot, +j: Nat, +i: Nat, +size: Nat, +stride: Nat, width: Nat,
                  sp: Slot, fields: Slot, ls: Locals, s: Stack) -> Flow:
  match from to:
    case SliceAt{+key,+columns} SliceAt{other,_}:
      ok = Bool.and(Nat.is_eq(size,stride),Bool.and(Nat.is_eq(width,stride),
        Bool.and(Nat.is_eq(key,other),names_every_byte(columns,0n,stride))))
      Fork{ok,stored(copy_in_table(i,j,fields,key),sp,ls,s),Trap{}}
    case _ _: Trap{}

# An i64.const -1 stays in its compact form up to this store.
def slice_word(v: Slot, descriptor: Slot) -> Slot:
  match v descriptor:
    case Limit{True{},0n} Rows{ptr,stride,cols,xs}: Long{S.all_ones(xs)}
    case Limit{True{},0n} Inline{Rows{ptr,stride,cols,xs}}: Long{S.all_ones(xs)}
    case Limit{True{},0n} Header{h,Rows{ptr,stride,cols,xs}}: Long{S.all_ones(xs)}
    case other _: other

def slice_store(cols: Slot, at: Nat, width: Nat, v: Slot, i: Nat,
                sp: Slot, +fields: Slot, ls: Locals, s: Stack) -> Flow:
  match cols:
    case SliceAt{+key,layout}:
      change : Slot = slice_change(slice_word(v,field(fields,key)),width,at,i,layout)
      stored(changed_slice(change,fields,key),sp,ls,s)
    case _: Trap{}

# A push stores the element in the free row, then the arena cursor if
# there is one, then the new length. The rows change with the length.
def filling(change: Slot) -> Slot:
  match change:
    case Changed{i,k,x}: Append{Filling{x}}
    case _: Unknown{}

def push_store(cell: Width, width: Nat, v: Slot, key: Nat, sp: Slot, fields: Slot, ls: Locals, s: Stack) -> Flow:
  change : Slot = filling(slice_change(v,width,0n,0n,Column{0n,0n,cell,Unknown{}}))
  stored(changed_slice(change,fields,key),sp,ls,s)

# A terminating negative SLEB group has six data bits and its sign.
# Replicate that sign through bit 31 before interpreting the pattern.
def negative32(low: List<&2,Nat>, top: Nat) -> List<&2,Nat>:
  match low:
    case Nil{}: [64n+top,127n,127n,127n,15n]
    case x <> rest: x <> negative32(rest,top)

# Mixed i32 constants and locals use the same low 32 bits. Keep an OR
# with a compact literal in bit form even when its top bit is set.
def or_operand(x: Slot) -> Slot:
  match x:
    case Small{n}: Full32{n}
    case Large{n}: Full32{n}
    case Mask{}: Full32{255n}
    case LowMask{}: Pattern{B.expand([127n,127n,3n],32n)}
    case Limb{k,_,n}: Full32{B.low(32n,B.shift(k,n))}
    case AllOnes32{}: Pattern{B.expand([127n,127n,127n,127n,15n],32n)}
    case v: v

def or32(a: Slot, b: Slot) -> Slot:
  match a b:
    case Pattern{xs} Pattern{ys}:
      Pattern{B.union(B.truncate(32n,xs),B.truncate(32n,ys))}
    case Pattern{xs} Full32{n}:
      Pattern{B.union(B.truncate(32n,xs),B.digits(32n,n))}
    case Full32{n} Pattern{ys}:
      Pattern{B.union(B.digits(32n,n),B.truncate(32n,ys))}
    case Full32{l} Full32{r}:
      Full32{B.value(B.union(B.digits(32n,l),B.digits(32n,r)))}
    case _ _:
      Unknown{}

# Only an actual frame address makes this literal an activation limit.
# Keep ordinary masks symbolic, including those with many LEB groups.
def literal32(stack: Stack, groups: List<&2,Nat>) -> Slot:
  match stack:
    case Push{Frame{at},s}:
      match groups:
        case 0n <> 0n <> 0n <> 4n <> Nil{}: Ceiling{}
        case other: Pattern{B.expand(other,32n)}
    case _: Pattern{B.expand(groups,32n)}

# Comparison instructions share the bit-pattern order with the source.
# The result is a flag. Of the six opcodes, only ne accepts unordered inputs.
def float_relation(op: Instr, wide: Bool, ordered: Bool, c: Cmp) -> Slot:
  match op wide:
    case FEq32{} False{}: Flag{Bool.and(ordered,Cmp.is_eq(c))}
    case FNe32{} False{}: Flag{Bool.not(Bool.and(ordered,Cmp.is_eq(c)))}
    case FLt32{} False{}: Flag{Bool.and(ordered,Cmp.is_lt(c))}
    case FGt32{} False{}: Flag{Bool.and(ordered,Cmp.is_gt(c))}
    case FLe32{} False{}: Flag{Bool.and(ordered,Cmp.is_le(c))}
    case FGe32{} False{}: Flag{Bool.and(ordered,Cmp.is_ge(c))}
    case FEq64{} True{}: Flag{Bool.and(ordered,Cmp.is_eq(c))}
    case FNe64{} True{}: Flag{Bool.not(Bool.and(ordered,Cmp.is_eq(c)))}
    case FLt64{} True{}: Flag{Bool.and(ordered,Cmp.is_lt(c))}
    case FGt64{} True{}: Flag{Bool.and(ordered,Cmp.is_gt(c))}
    case FLe64{} True{}: Flag{Bool.and(ordered,Cmp.is_le(c))}
    case FGe64{} True{}: Flag{Bool.and(ordered,Cmp.is_ge(c))}
    case _ _: Unknown{}

def same_literal(xs: List<&2,Bool>, ys: List<&2,Bool>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case x <> xs y <> ys: Bool.and(Bool.not(Bool.xor(x,y)),same_literal(xs,ys))
    case _ _: False{}

# The signed order of a 32-bit word and the bits of a literal. A writer of
# immediates asks for -2^6, and then the test has the form of its source,
# as in `constant_check`.
def below_literal(+x: Nat, +ys: List<&2,Bool>) -> Bool:
  Bool.pick(Bool,same_literal(ys,B.truncate(32n,B.endpoint(True{},6n))),
    Bool.not(S.lower_bound(6n,B.extend(31n,32n,x))),
    B.signed_below(B.digits(32n,x),ys,False{}))

# A test of 2^k-1, which is a positive i64 only up to 63 bits.
def largest_order(k: Nat, answer: Slot) -> Slot:
  Bool.pick(Slot,Nat.is_lt(k,64n),answer,Unknown{})

# Every comparison that needs no other rule. Matching the two operands
# here keeps their cases out of the branch of each instruction below.
# The low word of a missing node link is signed -1. It is below
# either i32 constant represented by a flag, without expanding it.
def compare_missing(op: Instr) -> Slot:
  match op:
    case LtS32{}: Flag{True{}}
    case GeS32{}: Flag{False{}}
    case _: Unknown{}

def compare_slots(op: Instr, right: Slot, left: Slot, m: Nat) -> Slot:
  match right left:
    case Small{b} Small{a}:
      compare32(op, a, b)
    # A conditional can leave the constants 0 or 1 on either side.
    case Flag{b} Flag{a}:
      compare32(op, Bool.pick(Nat, a, 1n, 0n), Bool.pick(Nat, b, 1n, 0n))
    case Flag{_} AllOnes32{}:
      compare_missing(op)
    # i32.const 0 and 1 use Flag even when compared to a byte.
    case Flag{b} Small{a}:
      compare32(op, a, Bool.pick(Nat, b, 1n, 0n))
    case Small{b} Flag{a}:
      compare32(op, Bool.pick(Nat, a, 1n, 0n), b)
    case Flag{b} Full32{a}:
      compare32(op, a, Bool.pick(Nat, b, 1n, 0n))
    case Full32{b} Flag{a}:
      compare32(op, Bool.pick(Nat, a, 1n, 0n), b)
    case Small{b} Full32{a}:
      compare32(op, a, b)
    case Full32{b} Small{a}:
      compare32(op, a, b)
    # An offset keeps the 64-bit number that it was made from.
    case Small{b} Offset{a}:
      compare32(op, B.low(32n,a), b)
    case Flag{b} Offset{a}:
      compare32(op, B.low(32n,a), Bool.pick(Nat, b, 1n, 0n))
    case Full32{b} Offset{a}:
      compare32(op, B.low(32n,a), b)
    case Offset{b} Small{a}:
      compare32(op, a, B.low(32n,b))
    case Offset{b} Flag{a}:
      compare32(op, Bool.pick(Nat, a, 1n, 0n), B.low(32n,b))
    case Offset{b} Full32{a}:
      compare32(op, a, B.low(32n,b))
    case Offset{b} Offset{a}:
      compare32(op, B.low(32n,a), B.low(32n,b))
    case Large{b} Full32{a}:
      compare32(op, a, b)
    case Full32{b} Large{a}:
      compare32(op, a, b)
    case Signed16{b} Full32{a}:
      compare32(op, a, B.extend(15n,16n,b))
    case Full32{b} Signed16{a}:
      compare32(op, B.extend(15n,16n,a), b)
    case Signed16{b} Signed16{a}:
      compare32(op, B.extend(15n,16n,a), B.extend(15n,16n,b))
    case Flag{b} Signed16{a}:
      compare32(op, B.extend(15n,16n,a), Bool.pick(Nat, b, 1n, 0n))
    case Small{b} Signed16{a}:
      compare32(op, B.extend(15n,16n,a), b)
    case Signed8{b} Signed8{a}:
      compare32(op, B.extend(7n,24n,a), B.extend(7n,24n,b))
    case Flag{b} Signed8{a}:
      compare32(op, B.extend(7n,24n,a), Bool.pick(Nat, b, 1n, 0n))
    case Small{b} Signed8{a}:
      compare32(op, B.extend(7n,24n,a), b)
    case Half{b} Half{a}:
      compare32(op, a, b)
    case Flag{b} Half{a}:
      compare32(op, a, Bool.pick(Nat, b, 1n, 0n))
    case Small{b} Half{a}:
      compare32(op, a, b)
    case Full32{b} Full32{a}:
      compare32(op, a, b)
    case Long{b} Long{a}:
      compare(op, a, b, m)
    # A zero-extended u32 is an ordinary i64 to a later comparison.
    case Long{b} Extended{a}:
      compare(op, a, b, m)
    case Extended{b} Long{a}:
      compare(op, a, b, m)
    case Long{b} Shifted64{a,n}:
      compare(op, shifted_value(a,n), b, m)
    case Shifted64{b,k} Long{a}:
      compare(op, a, shifted_value(b,k), m)
    case Shifted64{b,k} Shifted64{a,n}:
      compare(op, shifted_value(a,n), shifted_value(b,k), m)
    case Extended{b} Extended{a}:
      compare(op, a, b, m)
    case Extended{b} Shifted64{a,n}:
      compare(op, shifted_value(a,n), b, m)
    case Shifted64{b,k} Extended{a}:
      compare(op, a, shifted_value(b,k), m)
    case _ _:
      Unknown{}

def step_with(i: Instr, stack: Stack, +ls: Locals, +state: State, m: Nat, budget: Nat) -> Flow:
  match i stack:
    case Get{n} s:
      push(get(ls, n), ls, s, state)
    case Set{n} Push{x, s}:
      Run{SetAt{n, x, ls}, s, state}
    # i64.const 0, local.tee n, i64.const -1, i64.xor. The tee
    # stores zero. Only the stack receives the inverted value.
    case Ones64{n} s:
      Run{SetAt{n,Long{0n},ls},Push{Limit{True{},0n},s},state}
    case Tee{n} Push{+x, s}:
      Run{SetAt{n, x, ls}, Push{x, s}, state}
    case ReadSP{} s:
      Run{ls, Push{read_sp(state), s}, state}
    case WriteSP{} Push{x, s}:
      Run{ls, s, write_sp(state, x)}
    # The receipt requires global 11 to be zero for this profile.
    case ReadAliases{} s:
      Run{ls, Push{Flag{False{}}, s}, state}
    # Inlined helpers save and restore this global. A nonzero
    # value would invalidate the premise of all subsequent reads.
    case RestoreAliases{} Push{Flag{False{}}, s}:
      Run{ls, s, state}
    case ReadMark{} s:
      page_input(ls, Flag{False{}}, s, state)
    case RestoreMark{} Push{Flag{False{}}, s}:
      Fork{pages(shared(ls)), Run{ls,s,state}, Trap{}}
    case ReadPageStart{} s:
      page_input(ls, PageStart{}, s, state)
    case ReadPageEnd{} s:
      page_input(ls, PageEnd{}, s, state)
    case Lt32{} Push{PageStart{}, Push{x, s}}:
      Run{ls, Push{OpaqueBit{}, s}, state}
    case Ge32{} Push{PageEnd{}, Push{x, s}}:
      Run{ls, Push{Flag{True{}}, s}, state}
    # Inspect the operand tags before the Boolean. A comparison on
    # symbolic input can still be ORed with another known flag.
    case Or32{} Push{Flag{b}, Push{OpaqueBit{}, s}}:
      Fork{b, Run{ls, Push{Flag{True{}}, s}, state}, Trap{}}
    # Offset retains the original index until its 32-bit use.
    case Eq32{} Push{Offset{b}, Push{Full32{a}, s}}:
      Run{ls, Push{Flag{Nat.is_eq(a,B.low(32n,b))}, s}, state}
    case Ne32{} Push{Offset{b}, Push{Full32{a}, s}}:
      Run{ls, Push{Flag{Nat.is_ne(a,B.low(32n,b))}, s}, state}
    case Eq32{} Push{Full32{b}, Push{Offset{a}, s}}:
      Run{ls, Push{Flag{Nat.is_eq(B.low(32n,a),b)}, s}, state}
    case Ne32{} Push{Full32{b}, Push{Offset{a}, s}}:
      Run{ls, Push{Flag{Nat.is_ne(B.low(32n,a),b)}, s}, state}
    case Eq32{} Push{Flag{+b}, Push{Flag{a}, s}}:
      Run{ls, Push{Flag{Bool.pick(Bool,a,b,Bool.not(b))}, s}, state}
    case Ne32{} Push{Flag{+b}, Push{Flag{a}, s}}:
      Run{ls, Push{Flag{Bool.pick(Bool,a,Bool.not(b),b)}, s}, state}
    # The page table lookup and resets are outside this profile.
    # A successful run must skip them on every executed path.
    case ReadBuckets{} _:
      Trap{}
    case ResetBuckets{} _:
      Trap{}
    case ResetPageStart{} _:
      Trap{}
    case ResetPageEnd{} _:
      Trap{}
    case ReturnOne{} Push{x, EmptyStack{}}:
      Fork{pages(shared(ls)), Exited{x,state}, Trap{}}
    case LoadS8{} Push{address, s}:
      push(load8s(address,state), ls, s, state)
    case LoadS16{} Push{address, s}:
      push(load16(address,state), ls, s, state)
    case LoadU16{} Push{address, s}:
      push(loadu16(address,state), ls, s, state)
    case Load32{offset} Push{address, s}:
      push(load32(offset, address, state), ls, s, state)
    case Add32{} Push{Flag{True{}},Push{Existing{i,cols,0n},s}}:
      Run{ls,Push{Existing{i,cols,1n},s},state}
    case Add32{} Push{Small{at},Push{Existing{i,cols,0n},s}}:
      Run{ls,Push{Existing{i,cols,at},s},state}
    case Add32{} Push{Large{at},Push{Existing{i,cols,0n},s}}:
      Run{ls,Push{Existing{i,cols,at},s},state}
    case Load64{} Push{Existing{i,RowData{stride,cols},at},s}:
      match state:
        case Revising{sp,+xs,top,data}:
          load_field(field(project(cols,S.row_at(xs,i)),at),True{},ls,s,Revising{sp,xs,top,data})
        case Editing{sp,+fields}:
          load_field(slice_cell(fields,cols,i,at),True{},ls,s,Editing{sp,fields})
        case _: Trap{}
    case Load8{} Push{Existing{i,RowData{stride,cols},at},s}:
      match state:
        case Editing{sp,+fields}:
          load_field(slice_cell(fields,cols,i,at),False{},ls,s,Editing{sp,fields})
        case _: Trap{}
    case Store64{} Push{Long{v},Push{Existing{i,RowData{stride,cols},at},s}}:
      match state:
        case Revising{sp,xs,top,data}:
          edit_store(select_column(cols,at,8n,v,i),sp,xs,top,data,ls,s)
        case Editing{sp,fields}:
          slice_store(cols,at,8n,Long{v},i,sp,fields,ls,s)
        case _: Trap{}
    case Store64{} Push{Limit{negative,k},Push{Existing{i,RowData{stride,cols},at},s}}:
      match state:
        case Editing{sp,fields}: slice_store(cols,at,8n,Limit{negative,k},i,sp,fields,ls,s)
        case _: Trap{}
    case Store32{off} Push{v,Push{Existing{i,RowData{stride,cols},at},s}}:
      match state:
        case Revising{sp,xs,top,data}:
          edit_store(edit32(v,cols,Nat.add(at,off),i),sp,xs,top,data,ls,s)
        case Editing{sp,fields}:
          slice_store(cols,Nat.add(at,off),4n,v,i,sp,fields,ls,s)
        case _: Trap{}
    case Eq32{} Push{AllOnes32{},Push{Append{Tail{key,next}},s}}:
      Run{ls,Push{Flag{False{}},s},state}
    case Add32{} Push{Flag{True{}},Push{Append{Tail{key,False{}}},s}}:
      Run{ls,Push{Append{Tail{key,True{}}},s},state}
    case Gt32{} Push{Append{SpaceLeft{limit}},Push{Append{Tail{key,True{}}},s}}:
      Fork{Nat.is_eq(limit,key),Run{ls,Push{Flag{False{}},s},state},Trap{}}
    case Shl32{} Push{Small{+n},Push{Append{Tail{key,False{}}},s}}:
      Fork{Nat.is_lt(n,32n),Run{ls,Push{Append{TailScaled{key,Z.weight(n)}},s},state},Trap{}}
    case Add32{} Push{Append{TailScaled{+key,n}},Push{Append{PushBase{base,stride,width}},s}}:
      Fork{Bool.and(Nat.is_eq(key,base),Nat.is_eq(n,stride)),Run{ls,Push{Append{FreeRow{key,width}},s},state},Trap{}}
    # The control block follows the free space, which holds one row or
    # more and lies in memory that is already allocated.
    case Lt32{} Push{Append{LowEnd{base}},Push{Append{FreeRow{key,width}},s}}:
      Fork{Nat.is_eq(base,key),Run{ls,Push{Flag{False{}},s},state},Trap{}}
    case Gt32{} Push{Append{Control{base}},Push{Append{FreeRow{key,width}},s}}:
      Fork{Nat.is_eq(base,key),Run{ls,Push{Flag{False{}},s},state},Trap{}}
    case Sub32{} Push{Append{FreeRow{key,width}},Push{Append{Control{base}},s}}:
      Fork{Nat.is_eq(base,key),Run{ls,Push{Available{0n,free_bytes(width)},s},state},Trap{}}
    case Add32{} Push{Offset{n},Push{Append{FreeRow{key,width}},s}}:
      Fork{Nat.is_eq(n,free_bytes(width)),Run{ls,Push{Append{NextFree{key}},s},state},Trap{}}
    case Gt32{} Push{Capacity{},Push{Append{NextFree{key}},s}}:
      Run{ls,Push{Flag{False{}},s},state}
    case Store32{0n} Push{Append{NextFree{+key}},Push{Append{Control{base}},s}}:
      match state:
        case Editing{sp,fields}:
          Fork{Nat.is_eq(base,key),stored(changed_slice(Append{Moved{}},fields,key),sp,ls,s),Trap{}}
        case _: Trap{}
    case Store32{0n} Push{v,Push{Append{FreeRow{key,width}},s}}:
      match state:
        case Editing{sp,fields}: push_store(width,4n,v,key,sp,fields,ls,s)
        case _: Trap{}
    case Store64{} Push{v,Push{Append{FreeRow{key,width}},s}}:
      match state:
        case Editing{sp,fields}: push_store(width,8n,v,key,sp,fields,ls,s)
        case _: Trap{}
    case Store32{4n} Push{Append{Tail{+key,True{}}},Push{Mutable{ptr,at,initial},s}}:
      match state:
        case Editing{sp,fields}:
          Fork{Nat.is_eq(key,at),stored(changed_slice(Append{Grown{}},fields,key),sp,ls,s),Trap{}}
        case _: Trap{}
    case StoreByte{} Push{v,Push{Existing{i,RowData{stride,cols},at},s}}:
      match state:
        case Editing{sp,fields}:
          slice_store(cols,at,1n,v,i,sp,fields,ls,s)
        case _: Trap{}
    case Store32{off} Push{v, Push{Mutable{ptr, at, initial}, s}}:
      match state:
        case Editing{sp, fields}: stored(overwrite32(fields, Nat.add(at, off), v), sp, ls, s)
        case _: Trap{}
    case Store32{offset} s:
      scalar_store(4n,offset,s,ls,state)
    case StoreByte{} Push{Small{byte}, Push{OutputCell{i}, s}}:
      replace_byte(i,byte,ls,s,state)
    case StoreByte{} Push{Flag{b}, Push{OutputCell{i}, s}}:
      replace_byte(i,Bool.pick(Nat,b,1n,0n),ls,s,state)
    case StoreByte{} Push{Small{byte}, Push{Frontier{at, n}, s}}:
      scalar_store(1n,0n,Push{Small{byte},Push{Frontier{at,n},s}},ls,state)
    case StoreByte{} Push{Flag{b}, Push{Frontier{at, n}, s}}:
      scalar_store(1n,0n,Push{Flag{b},Push{Frontier{at,n},s}},ls,state)
    case Static32{lo, mid, hi} s:
      Run{ls, Push{Static{lo, mid, hi}, s}, state}
    case Variable32{lo, mid, hi} s:
      push(variable(ls, lo, mid, hi), ls, s, state)
    case LoadPair{} Push{Frame{at}, s}:
      push(block_load(2n, Frame{at}, state), ls, s, state)
    case StoreHalf{} Push{Flag{b},Push{Frame{at},s}}:
      write_bytes(Parcel{[Bool.pick(Nat,b,1n,0n),0n]},Frame{at},ls,s,state)
    case LoadBytes64{} Push{Frame{at},s}:
      push(block_load(8n,Frame{at},state),ls,s,state)
    case StoreBytes64{} Push{Parcel{+xs},Push{Frontier{at,n},s}}:
      copied = write_bytes(Parcel{xs},Frontier{at,n},ls,s,state)
      Fork{Nat.is_eq(S.count(xs),8n),copied,Trap{}}
    case StorePair{} Push{Flag{False{}}, Push{Frame{at}, s}}:
      write_bytes(Parcel{[0n,0n]}, Frame{at}, ls, s, state)
    case StorePair{} Push{Parcel{a <> b <> Nil{}}, Push{Frame{at}, s}}:
      write_bytes(Parcel{[a,b]}, Frame{at}, ls, s, state)
    case StoreByte{} Push{Small{x}, Push{Frame{at}, s}}:
      write_byte(x, at, ls, s, state)
    case StoreByte{} Push{Flag{b}, Push{Frame{at}, s}}:
      write_bytes(Parcel{[Bool.pick(Nat,b,1n,0n)]}, Frame{at}, ls, s, state)
    case StoreByte{} Push{Signed8{x}, Push{Frame{at}, s}}:
      write_byte(x, at, ls, s, state)
    case Fill{} Push{Large{size},Push{Flag{False{}},Push{Frame{at},s}}}:
      clear_span(at,size,state,ls,s)
    case Copy{} Push{Large{size},Push{Frame{src},Push{Frame{dst},s}}}:
      clone_span(src,dst,size,state,ls,s)
    case Fill{} Push{Small{n}, Push{Flag{False{}}, Push{Frame{at}, s}}}:
      write_bytes(Parcel{zeros(n)}, Frame{at}, ls, s, state)
    case Copy{} Push{Small{size}, Push{Existing{j,RowData{stride,from},0n}, Push{Existing{i,RowData{width,to},0n}, s}}}:
      match state:
        case Editing{sp,fields}: copy_existing(from,to,j,i,size,stride,width,sp,fields,ls,s)
        case _: Trap{}
    case Copy{} Push{Small{n}, Push{src, Push{dst, s}}}:
      transfer(src, state, n, dst, ls, s)
    # The row that is built in the frame moves to its place at once.
    case CopyEight{} Push{Frame{at}, Push{Frontier{+to,room}, s}}:
      transfer(Frame{at}, state, 8n, Frontier{to,room}, ls, s)
    case Copy{} Push{Large{n}, Push{RowArgument{size,values}, Push{dst, s}}}:
      transfer(RowArgument{size,values}, state, n, dst, ls, s)
    case Copy{} Push{Large{n}, Push{Record{ptr,at,Held{fields}}, Push{dst, s}}}:
      transfer(Record{ptr,at,Held{fields}}, state, n, dst, ls, s)
    case Copy{} Push{Large{n}, Push{Record{ptr,0n,ReadOnly{fields}}, Push{dst, s}}}:
      transfer(Record{ptr,0n,ReadOnly{fields}}, state, n, dst, ls, s)
    case Copy{} Push{Offset{n}, Push{Pointer{ptr, +data}, Push{Frontier{pos, spare}, s}}}:
      copied = write_bytes(Parcel{data}, Frontier{pos, spare}, ls, s, state)
      Fork{Nat.is_eq(n,S.count(data)), copied, Trap{}}
    # A part of an input array. It ends inside the array, as its slice did.
    case Copy{} Push{Offset{+n}, Push{Address{base, +at, +data}, Push{Frontier{pos, spare}, s}}}:
      copied = write_bytes(Parcel{S.take_bytes(n,S.drop_bytes(at,data))}, Frontier{pos, spare}, ls, s, state)
      Fork{Nat.is_le(Nat.add(at,n),S.count(data)), copied, Trap{}}
    case Copy{} Push{Offset{n}, Push{Frame{at}, Push{Frontier{pos, spare}, s}}}:
      write_bytes(block_load(n, Frame{at}, state), Frontier{pos, spare}, ls, s, state)
    case Add32{} Push{Flag{True{}}, Push{Used{+n, +spare}, s}}:
      Fork{Nat.is_lt(n, spare), Run{ls, Push{Used{1n+n, spare}, s}, state}, Trap{}}
    # The arena floor is at or below the initial cursor. The complete
    # reservation fits below the control block and within current memory.
    case Lt32{} Push{Floor{}, Push{Frontier{n, spare}, s}}:
      Run{ls, Push{Flag{False{}}, s}, state}
    case Gt32{} Push{Small{n}, Push{Offset{x}, s}}:
      Run{ls, Push{Flag{Nat.is_gt(B.low(32n,x),n)}, s}, state}
    case Gt32{} Push{Pool{}, Push{Frontier{n, spare}, s}}:
      Run{ls, Push{Flag{False{}}, s}, state}
    case Gt32{} Push{Capacity{}, Push{Frontier{n, spare}, s}}:
      Run{ls, Push{Flag{False{}}, s}, state}
    case Sub32{} Push{Flag{True{}}, Push{Full32{x}, s}}:
      Run{ls, Push{Full32{S.difference(32n,x,1n)}, s}, state}
    case Sub32{} Push{Frontier{n, spare}, Push{Pool{}, s}}:
      Run{ls, Push{Available{n, spare}, s}, state}
    case Extend32{} Push{Available{n, spare}, s}:
      Run{ls, Push{Available64{n, spare}, s}, state}
    case Gt64{} Push{Available64{n, spare}, Push{Long{by}, s}}:
      Fork{Nat.is_le(Nat.add(n, by), spare), Run{ls, Push{Flag{False{}}, s}, state}, Trap{}}
    # Only the low six bits affect the integer result. Keep this
    # separate from Shifted64, whose packed pointer consumers need
    # the original count.
    case Shl64{} Push{Pattern{+bits}, Push{Long{x}, s}}:
      push(Bool.pick(Slot,Nat.is_eq(B.width(bits),64n),
        Long{B.low(64n,B.shift(B.value(B.truncate(6n,bits)),x))},Unknown{}),ls,s,state)
    case Shl64{} Push{Long{n}, Push{x, s}}:
      push(shl64(x,n),ls,s,state)
    case Shr64{} Push{Long{n}, Push{x, s}}:
      push(shr64(x,n),ls,s,state)
    # The scratch slice is packed into i64 as a 32-bit pointer and
    # a 32-bit byte count. Preserve both until the final memory.copy.
    case Extend32{} Push{Frame{at}, s}:
      Run{ls, Push{SliceBase{at}, s}, state}
    case Or64{} Push{Shifted64{+n,k}, Push{SliceBase{at}, s}}:
      packed_shift(k,Fork{Nat.is_le(n,scratch()), Run{ls, Push{FrameView{at,n}, s}, state}, Trap{}})
    case Wrap64{} Push{FrameView{at, n}, s}:
      Run{ls, Push{Frame{at}, s}, state}
    case Extend32{} Push{Offset{n}, s}:
      extend_count(n, ls, s, state)
    case Xor64{} Push{Long{b}, Push{Pattern{xs}, s}}:
      Run{ls, Push{Long{S.seeded(64n,xs,b)}, s}, state}
    case Xor64{} Push{Pattern{xs}, Push{Long{a}, s}}:
      Run{ls, Push{Long{S.seeded(64n,xs,a)}, s}, state}
    case Xor64{} Push{Limit{True{},k}, Push{Long{a}, s}}:
      Run{ls, Push{Long{B.xor_negative(a,k)}, s}, state}
    case Xor64{} Push{Limit{True{},k}, Push{Shifted64{a,n}, s}}:
      Run{ls, Push{Long{B.xor_negative(shifted_value(a,n),k)}, s}, state}
    case Ctz64{} Push{Long{x}, s}:
      Run{ls, Push{Long{S.trailing(64n,x)}, s}, state}
    case Eqz64{} Push{Long{x}, s}:
      Run{ls,Push{Flag{Nat.is_eq(x,0n)},s},state}
    case Select{} Push{Flag{b}, Push{no, Push{yes,+s}}}:
      Fork{b,Run{ls,Push{yes,s},state},Run{ls,Push{no,s},state}}
    # A saved i64 argument is already the unsigned representative.
    # Keep the quotient in the same form so a digit loop can repeat.
    case DivU64{} Push{Long{+y}, Push{Wide{x},s}}:
      Fork{Nat.is_eq(y,0n),Trap{},Run{ls,Push{Wide{Nat.div(x,y)},s},state}}
    case RemU64{} Push{Long{+y}, Push{Wide{x},s}}:
      Fork{Nat.is_eq(y,0n),Trap{},Run{ls,Push{Long{Nat.mod(x,y)},s},state}}
    case DivU64{} Push{Long{+y}, Push{Long{x},s}}:
      Fork{Nat.is_eq(y,0n),Trap{},Run{ls,Push{Long{S.unsigned_result(False{},x,y)},s},state}}
    case RemU64{} Push{Long{+y}, Push{Long{x},s}}:
      Fork{Nat.is_eq(y,0n),Trap{},Run{ls,Push{Long{S.unsigned_result(True{},x,y)},s},state}}
    case RemS64{} Push{Long{+y}, Push{Long{x},s}}:
      Fork{Nat.is_eq(y,0n),Trap{},Run{ls,Push{Long{S.rem_signed(x,y)},s},state}}
    case DivS64{} Push{Long{+y}, Push{Limit{+low,63n},s}}:
      Fork{S.endpoint_safe(low,y),Run{ls,Push{Long{S.endpoint_quotient(63n,low,y)},s},state},Trap{}}
    case DivS64{} Push{Long{+y}, Push{Long{+x},s}}:
      Fork{S.div_safe(x,y),Run{ls,Push{Long{S.quotient(x,y)},s},state},Trap{}}
    case Mul64{} Push{Long{factor}, Push{Wide{x}, s}}:
      Run{ls, Push{Wide{S.multiply(64n,x,factor)}, s}, state}
    case Mul64{} Push{Power{bits}, Push{Long{+x}, s}}:
      Run{ls, Push{Long{S.multiply(64n,x,S.factor(x,bits))}, s}, state}
    case Mul64{} Push{Long{+x}, Push{Power{bits}, s}}:
      Run{ls, Push{Long{S.multiply(64n,S.factor(x,bits),x)}, s}, state}
    # A dynamic right operand may be any i64. Avoid reducing it to
    # decide whether the literal-one fast path applies.
    case Product64{} Push{Long{y}, Push{Long{x}, s}}:
      Run{ls, Push{Long{S.multiply(64n,x,y)}, s}, state}
    case Product64{} Push{Long{+x}, Push{Power{bits}, s}}:
      Run{ls, Push{Long{S.multiply(64n,S.factor(x,bits),x)}, s}, state}
    case Mul64{} Push{Pattern{bits}, Push{Long{x}, s}}:
      Run{ls, Push{Long{S.by_literal(64n,x,bits)}, s}, state}
    case Mul64{} Push{Pattern{bits}, Push{Limit{True{},k}, s}}:
      Run{ls, Push{Long{S.by_literal(64n,B.boundary(True{},k),bits)}, s}, state}
    # Both views encode i64.mul. Inspect only the constant operand,
    # leaving a symbolic value on the other side untouched.
    case Double64{} Push{Long{+x}, Push{Long{2n}, s}}:
      Run{ls, Push{Long{S.sum(64n,x,x)}, s}, state}
    case Mul64{} Push{Long{1n}, Push{Long{n}, s}}:
      Run{ls, Push{Long{n}, s}, state}
    case Mul64{} Push{Long{y}, Push{Long{x}, s}}:
      Run{ls, Push{Long{S.multiply(64n,x,y)}, s}, state}
    case Extend32{} Push{Used{n, spare}, s}:
      Run{ls, Push{Used64{n, spare}, s}, state}
    case Add64{} Push{Long{by}, Push{Used64{n, +spare}, s}}:
      +end = Nat.add(n, by)
      Fork{Nat.is_le(end, spare), Run{ls, Push{Used64{end, spare}, s}, state}, Trap{}}
    case Gt64{} Push{Limit{False{},32n}, Push{Long{x}, s}}:
      Run{ls, Push{Flag{Z.high(32n,x)}, s}, state}
    case Gt64{} Push{Limit{False{},32n}, Push{Used64{n, spare}, s}}:
      Run{ls, Push{Flag{False{}}, s}, state}
    case Wrap64{} Push{Used64{n, spare}, s}:
      Run{ls, Push{Used{n, spare}, s}, state}
    case ReadFrame{} s:
      push(frame(state), ls, s, state)
    case WriteFrame{} Push{Frame{at}, s}:
      resize(at, budget, ls, s, state)
    case ReadLimit{} s:
      Run{ls, Push{Ceiling{}, s}, state}
    case Pages{} s:
      Run{ls, Push{PageCount{}, s}, state}
    # A count that a branch chose from two constants stays small. No rule
    # in this group tests the count itself, so it can remain symbolic.
    case Shl32{} Push{Small{n}, Push{Small{x}, s}}:
      Run{ls,Push{Full32{B.low(32n,B.shift(B.low(5n,n),x))},s},state}
    case Shl32{} Push{Small{n}, Push{Flag{b}, s}}:
      Run{ls,Push{Full32{B.low(32n,B.shift(B.low(5n,n),Bool.pick(Nat,b,1n,0n)))},s},state}
    case Shl32{} Push{Small{n}, Push{PageCount{}, s}}:
      Bool.pick(Flow,Nat.is_eq(n,16n),Run{ls,Push{Capacity{},s},state},Trap{})
    # i32.const size, i32.add at a fresh relative frame base saved
    # by local.tee. This is the only rule for a fresh reservation.
    case FrameAdd{size} Push{Frame{0n},EmptyStack{}}:
      match ls:
        case SetAt{+i,Frame{0n},rest}:
          +end = frame_amount(size)
          ok = Bool.and(Nat.is_lt(i,128n),Bool.and(Nat.is_gt(end,0n),Nat.is_le(end,budget)))
          Fork{ok,Run{SetAt{i,Frame{0n},rest},Push{Frame{end},EmptyStack{}},state},Trap{}}
        case _: Trap{}
    # Displacements into an already live frame use its top, never the
    # allowance of a new call. A static base points to an aligned word.
    case Add32{} Push{Large{+at}, Push{Frame{0n}, s}}:
      match state:
        case Copying{sp,+top,fields}:
          ok = Bool.and(Nat.is_gt(at,0n),room(at,8n,top))
          Fork{ok,Run{ls,Push{Frame{at},s},Copying{sp,top,fields}},Trap{}}
        case WordFrame{sp,+top,rows}:
          ok = Bool.and(Nat.is_gt(at,0n),room(at,8n,top))
          Fork{ok,Run{ls,Push{Frame{at},s},WordFrame{sp,top,rows}},Trap{}}
        case _: Trap{}
    # Test the scale only for a frame. A table address must reduce
    # for an arbitrary scale in TableMemory.indexed.
    case Add32{} Push{Scaled{i,n}, Push{Frame{base}, s}}:
      Bool.pick(Flow,Nat.is_eq(n,8n),indexed_span(base,i,state,ls,s),Trap{})
    # The first iteration uses i32.const 0. Later counters have an
    # Offset tag. Increment only as far as a word count in this frame.
    # As for Add32, leave the factor symbolic for ordinary offsets.
    case Mul32{} Push{Small{n},Push{Flag{False{}},s}}:
      match state:
        case WordFrame{sp,top,rows}:
          Bool.pick(Flow,Nat.is_eq(n,8n),Run{ls,Push{Scaled{0n,8n},s},WordFrame{sp,top,rows}},Trap{})
        case _: Trap{}
    case Add32{} Push{Flag{True{}},Push{Flag{False{}},s}}:
      next_span_index(0n,state,ls,s)
    case Add32{} Push{Flag{True{}},Push{Offset{i},s}}:
      next_span_index(i,state,ls,s)
    case Add32{} Push{Flag{b}, Push{Frame{at}, s}}:
      +end = Nat.add(at, Bool.pick(Nat,b,1n,0n))
      Fork{Nat.is_le(end, budget), Run{ls, Push{Frame{end}, s}, state}, Trap{}}
    case Add32{} Push{Small{n}, Push{Frame{at}, s}}:
      +end = Nat.add(at, n)
      Fork{Nat.is_le(end, budget), Run{ls, Push{Frame{end}, s}, state}, Trap{}}
    # A computed index must stay inside the frame that is already
    # allocated. It does not need the budget for a new frame.
    case Add32{} Push{Offset{n}, Push{Frame{at}, s}}:
      +end = Nat.add(at, n)
      +state = state
      Fork{allocated(end,frame(state)), Run{ls, Push{Frame{end}, s}, state}, Trap{}}
    # Text can be written from the end of a frame array to its front.
    # Stores and copies check that an address is in the frame. The final
    # difference of two addresses is the byte count.
    case Sub32{} Push{Flag{True{}}, Push{Frame{1n+at}, s}}:
      Run{ls, Push{Frame{at}, s}, state}
    case Sub32{} Push{Frame{+b}, Push{Frame{+a}, s}}:
      Fork{Nat.is_le(b,a), Run{ls, Push{Offset{Nat.sub(a,b)}, s}, state}, Trap{}}
    case Add32{} Push{Small{n}, Push{Offset{x}, s}}:
      Run{ls, Push{Offset{Nat.add(n,x)}, s}, state}
    case StoreByte{} Push{Offset{x}, Push{Frame{at}, s}}:
      write_byte(B.low(8n,B.low(32n,x)), at, ls, s, state)
    case Lt32{} Push{Frame{b}, Push{Frame{a}, s}}:
      Run{ls, Push{Flag{Nat.is_lt(a, b)}, s}, state}
    case Gt32{} Push{Ceiling{}, Push{Frame{at}, s}}:
      Run{ls, Push{Flag{False{}}, s}, state}
    case Gt32{} Push{Capacity{}, Push{Frame{at}, s}}:
      Run{ls, Push{Flag{False{}}, s}, state}
    case StoreNext64{} Push{v, Push{Frame{at}, s}}:
      store64(Push{v, Push{Frame{Nat.add(at, 8n)}, s}}, ls, state)
    case Br{d} EmptyStack{}:
      Jump{d, ls, state}
    case BrIf{d} Push{Flag{b}, EmptyStack{}}:
      Fork{b, Jump{d, ls, state}, Run{ls, EmptyStack{}, state}}
    case Br{d} _:
      Trap{}
    case BrIf{d} _:
      Trap{}
    case False32{} s:
      Run{ls, Push{Flag{False{}}, s}, state}
    case True32{} s:
      Run{ls, Push{Flag{True{}}, s}, state}
    # 8 MiB library frame bound. Encode.limits records this exact
    # instruction separately from the mutable limit in global 10.
    case Literal32{groups} +s:
      Run{ls, Push{literal32(s,groups), s}, state}
    case Negative32{low,top} s:
      Run{ls, Push{Pattern{B.expand(negative32(low,top),32n)}, s}, state}
    case Large32{n} s:
      Run{ls, Push{Large{number(n)}, s}, state}
    case Small32{n} s:
      Run{ls, Push{Small{n}, s}, state}
    case Mask32{} s:
      Run{ls, Push{Mask{}, s}, state}
    case Mask16{} s:
      Run{ls, Push{LowMask{}, s}, state}
    case MinusOne{} s:
      Run{ls, Push{AllOnes32{}, s}, state}
    case Count64{} s:
      Run{ls, Push{Long{32n}, s}, state}
    case Eq64{} Push{Long{b}, Push{Wide{a}, s}}:
      Run{ls, Push{Flag{Nat.is_eq(a,b)}, s}, state}
    case Ne64{} Push{Long{b}, Push{Wide{a}, s}}:
      Run{ls, Push{Flag{Nat.is_ne(a,b)}, s}, state}
    case Le64{} Push{Long{b}, Push{Wide{a}, s}}:
      Run{ls, Push{Flag{Nat.is_le(a,b)}, s}, state}
    case Ge64{} Push{Long{b}, Push{Wide{a}, s}}:
      Run{ls, Push{Flag{Nat.is_ge(a,b)}, s}, state}
    case Eq64{} Push{Limit{True{},63n}, Push{Limit{low,63n},s}}:
      Run{ls,Push{Flag{low},s},state}
    case Ne64{} Push{Limit{True{},bits}, Push{Long{a},s}}:
      Run{ls,Push{Flag{Bool.not(S.negative_equal(bits,a))},s},state}
    case Eq64{} Push{Limit{True{}, bits}, Push{Long{a}, s}}:
      Run{ls, Push{Flag{S.negative_equal(bits,a)}, s}, state}
    case Eq64{} Push{Limit{True{}, bits}, Push{Wide{a}, s}}:
      Run{ls, Push{Flag{S.negative_equal(bits,a)}, s}, state}
    case LtS64{} Push{Limit{True{}, bits}, Push{Wide{a}, s}}:
      Run{ls, Push{Flag{Bool.not(S.lower_bound(bits,a))}, s}, state}
    case LtS64{} Push{Limit{True{}, bits}, Push{Long{a}, s}}:
      Run{ls, Push{Flag{Bool.not(S.lower_bound(bits,a))}, s}, state}
    case LtS64{} Push{Long{b}, Push{Limit{True{},k}, s}}:
      push(limit_order(b,k,True{}),ls,s,state)
    case LtS64{} Push{Limit{True{},j}, Push{Limit{False{},k}, s}}:
      push(largest_order(k,Flag{False{}}),ls,s,state)
    case LtS64{} Push{Long{+b}, Push{Limit{False{},+k}, s}}:
      push(largest_order(k,Flag{Bool.and(Bool.not(Z.high(63n,b)),Z.high(k,b))}),ls,s,state)
    case GeS64{} Push{Long{+b}, Push{Limit{False{},+k}, s}}:
      push(largest_order(k,Flag{Bool.or(Z.high(63n,b),Bool.not(Z.high(k,b)))}),ls,s,state)
    case GeS64{} Push{Long{b}, Push{Limit{True{},k}, s}}:
      push(limit_order(b,k,False{}),ls,s,state)
    # A zero-extended u32 length is nonnegative in signed i64.
    case LtS64{} Push{Wide{t}, Push{Length{n}, s}}:
      Run{ls,Push{Flag{Nat.is_lt(n,S.requested(t))},s},state}
    case LeS64{} Push{Wide{t}, Push{Length{n}, s}}:
      Run{ls,Push{Flag{Nat.is_lt(n,S.through(t))},s},state}
    case LtS64{} Push{Long{b}, Push{Wide{a}, s}}:
      Run{ls, Push{Flag{Cmp.is_lt(Z.compare(a,b))}, s}, state}
    case GtS64{} Push{Long{b}, Push{Wide{a}, s}}:
      Run{ls, Push{Flag{Cmp.is_gt(Z.compare(a,b))}, s}, state}
    case LeS64{} Push{Long{b}, Push{Wide{a}, s}}:
      Run{ls, Push{Flag{Cmp.is_le(Z.compare(a,b))}, s}, state}
    case GeS64{} Push{Long{b}, Push{Wide{a}, s}}:
      Run{ls, Push{Flag{Cmp.is_ge(Z.compare(a,b))}, s}, state}
    case GeS64{} Push{Power{bits}, Push{Wide{a}, s}}:
      Run{ls, Push{Flag{Bool.not(Z.fits(bits,a))}, s}, state}
    case Ge64{} Push{Power{bits}, Push{Wide{a}, s}}:
      Run{ls, Push{Flag{Z.high(bits,a)}, s}, state}
    case Ge64{} Push{Power{bits}, Push{Long{a}, s}}:
      Run{ls, Push{Flag{Z.high(bits,a)}, s}, state}
    case Or64{} Push{Long{b}, Push{Wide{a}, s}}:
      Run{ls, Push{Wide{union(a,b)}, s}, state}
    case And64{} Push{Long{+mask}, Push{Wide{+x}, s}}:
      v = Bool.pick(Slot,Nat.is_eq(mask,255n),Octet{B.low(8n,x)},Wide{B.masked(64n,x,mask)})
      Run{ls, Push{v, s}, state}
    case And64{} Push{Limit{False{},32n}, Push{Wide{x}, s}}:
      Run{ls, Push{Wide{B.low(32n,x)}, s}, state}
    case And64{} Push{Limit{False{},bits}, Push{Long{v}, s}}:
      Run{ls, Push{Long{B.low(bits,v)}, s}, state}
    case And64{} Push{Limit{False{},bits}, Push{Extended{v}, s}}:
      Run{ls, Push{Long{B.low(bits,v)}, s}, state}
    case And64{} Push{Pattern{xs}, Push{Long{v}, s}}:
      Run{ls, Push{Long{B.value(B.intersect(B.digits(64n,v),xs))}, s}, state}
    case Eq64{} Push{Pattern{xs}, Push{Long{v}, s}}:
      Run{ls, Push{Flag{B.matches(xs,v)}, s}, state}
    case Ne64{} Push{Pattern{xs}, Push{Long{v}, s}}:
      Run{ls, Push{Flag{Bool.not(B.matches(xs,v))}, s}, state}
    case Lt64{} Push{Pattern{xs}, Push{Long{v}, s}}:
      Run{ls, Push{Flag{B.unsigned_below(B.digits(64n,v),B.truncate(64n,xs),False{})}, s}, state}
    case Ge64{} Push{Pattern{xs}, Push{Long{v}, s}}:
      Run{ls, Push{Flag{Bool.not(B.unsigned_below(B.digits(64n,v),B.truncate(64n,xs),False{}))}, s}, state}
    # A signed threshold can occur on the right of gt_s and on the
    # left of sub. Pattern also carries i32 literals, so check its
    # width before applying the ordinary two-word instruction.
    case GtS64{} Push{Pattern{+xs}, Push{Long{a}, s}}:
      push(Bool.pick(Slot,Nat.is_eq(B.width(xs),64n),
        compare(GtS64{},a,B.value(xs),m),Unknown{}),ls,s,state)
    case Sub64{} Push{Long{b}, Push{Pattern{+xs}, s}}:
      push(Bool.pick(Slot,Nat.is_eq(B.width(xs),64n),
        compare(Sub64{},B.value(xs),b,m),Unknown{}),ls,s,state)
    case Or64{} Push{Power{bits}, Push{Long{v}, s}}:
      Run{ls, Push{Long{B.value(B.union(B.digits(64n,v),B.unit64(bits)))}, s}, state}
    case And64{} Push{Power{bits}, Push{Long{v}, s}}:
      Run{ls, Push{Long{B.single(bits,v)}, s}, state}
    case And32{} Push{Small{mask}, Push{Full32{x}, s}}:
      Run{ls, Push{Full32{B.masked(32n,x,mask)}, s}, state}
    case And32{} Push{Pattern{xs}, Push{Offset{x}, s}}:
      Run{ls,Push{Full32{B.value(B.intersect(B.digits(32n,B.low(32n,x)),B.truncate(32n,xs)))},s},state}
    case And32{} Push{Pattern{xs}, Push{Full32{x}, s}}:
      Run{ls,Push{Pattern{B.intersect(B.digits(32n,x),B.truncate(32n,xs))},s},state}
    case And32{} Push{Flag{b}, Push{Flag{a},s}}:
      Run{ls,Push{Flag{Bool.and(a,b)},s},state}
    case And32{} Push{Flag{b}, Push{Small{x}, s}}:
      Run{ls, Push{Small{B.masked(8n,x,Bool.pick(Nat,b,1n,0n))}, s}, state}
    case And32{} Push{Small{mask}, Push{Small{x}, s}}:
      Run{ls, Push{Small{B.masked(8n,x,mask)}, s}, state}
    case And32{} Push{Mask{}, Push{Signed8{x}, s}}:
      Run{ls, Push{Small{x}, s}, state}
    case And32{} Push{LowMask{}, Push{Signed16{x}, s}}:
      Run{ls, Push{Half{x}, s}, state}
    case And32{} Push{Mask{}, Push{Full32{x}, s}}:
      Run{ls, Push{Small{B.low(8n,x)}, s}, state}
    case And32{} Push{Mask{}, Push{Half{x}, s}}:
      Run{ls, Push{Small{B.low(8n, x)}, s}, state}
    case And32{} Push{LowMask{}, Push{Full32{x}, s}}:
      Run{ls, Push{Half{B.low(16n, x)}, s}, state}
    # Two loaded bytes are subtracted at 32 bits. The later mask keeps
    # the low byte, so a borrow stays visible until then.
    case Sub32{} Push{Small{b}, Push{Small{a}, s}}:
      Run{ls, Push{Full32{S.difference(32n,a,b)}, s}, state}
    case Sub32{} Push{Full32{b}, Push{Small{a}, s}}:
      Run{ls, Push{Full32{S.difference(32n,a,b)}, s}, state}
    case Add32{} Push{Small{b}, Push{Small{a}, s}}:
      Run{ls, Push{Full32{S.sum(32n,a,b)}, s}, state}
    case Add32{} Push{Small{b}, Push{Full32{a}, s}}:
      Run{ls, Push{Full32{S.sum(32n,a,b)}, s}, state}
    case Add32{} Push{Flag{True{}}, Push{Full32{a}, s}}:
      Run{ls, Push{Full32{S.sum(32n,a,1n)}, s}, state}
    case Shl32{} Push{Pattern{+bits}, Push{Full32{x}, s}}:
      push(Bool.pick(Slot,Nat.is_eq(B.width(bits),32n),
        Full32{B.low(32n,B.shift(B.value(B.truncate(5n,bits)),x))},Unknown{}),ls,s,state)
    case Shl32{} Push{AllOnes32{}, Push{Full32{x}, s}}:
      Run{ls, Push{Full32{B.low(32n,B.shift(31n,x))}, s}, state}
    case Shl32{} Push{Full32{n}, Push{Full32{x}, s}}:
      Run{ls, Push{Full32{B.low(32n,B.shift(B.low(5n,n),x))}, s}, state}
    case Shl32{} Push{Full32{n}, Push{Small{x}, s}}:
      Run{ls,Push{Full32{B.low(32n,B.shift(B.low(5n,n),x))},s},state}
    case Shl32{} Push{Full32{n}, Push{Flag{b}, s}}:
      Run{ls,Push{Full32{B.low(32n,B.shift(B.low(5n,n),Bool.pick(Nat,b,1n,0n)))},s},state}
    # Offset retains the original i64 magnitude for indexed accesses.
    # Here both wrapped operands feed a numeric instruction directly.
    case Shl32{} Push{Offset{n}, Push{Offset{x}, s}}:
      Run{ls, Push{Full32{B.low(32n,B.shift(B.low(5n,n),B.low(32n,x)))}, s}, state}
    # The optimizer inlines bit-field operations with an immediate
    # zero. Wrapping a saved i64 still discards its upper half.
    case Shr32{} Push{Flag{False{}}, Push{Full32{a}, s}}:
      Run{ls, Push{Full32{a}, s}, state}
    case Shl32{} Push{Flag{False{}}, Push{Full32{a}, s}}:
      Run{ls, Push{Full32{a}, s}, state}
    case Shl32{} Push{Flag{False{}}, Push{Offset{a}, s}}:
      Run{ls, Push{Full32{B.low(32n,a)}, s}, state}
    # Inlined field access uses a small i32.const count. Like a
    # dynamic i32 count, it contributes only its low five bits.
    case Shr32{} Push{Small{n}, Push{Full32{x}, s}}:
      Run{ls, Push{Full32{B.high(B.low(5n,n),x)}, s}, state}
    case Shr32{} Push{Full32{b}, Push{Full32{a}, s}}:
      Run{ls, Push{Full32{B.high(B.low(5n,b),a)}, s}, state}
    case Shr32{} Push{Offset{8n}, Push{Half{x}, s}}:
      Run{ls, Push{Half{B.high(8n, x)}, s}, state}
    case Shr32{} Push{Offset{8n}, Push{Full32{x}, s}}:
      Run{ls, Push{Full32{B.high(8n, x)}, s}, state}
    case Shr32{} Push{Offset{16n}, Push{Full32{x}, s}}:
      Run{ls, Push{Full32{B.high(16n, x)}, s}, state}
    case Shr32{} Push{Offset{24n}, Push{Full32{x}, s}}:
      Run{ls, Push{Full32{B.high(24n, x)}, s}, state}
    # Shifting 2^k - 1 right by n leaves 2^(k - n) - 1, or zero. The
    # pattern for k = 64 is -1, which an arithmetic shift preserves.
    case ShrS64{} Push{Long{n}, Push{Limit{False{},+k}, s}}:
      Fork{Nat.is_lt(k,64n), Run{ls, Push{Limit{False{},Nat.sub(k,B.low(6n,n))}, s}, state}, Trap{}}
    case ShrS64{} Push{Long{n}, Push{Wide{x}, s}}:
      Run{ls, Push{Wide{S.signed_shift(x,B.low(6n,n))}, s}, state}
    case Wrap64{} Push{Octet{x}, s}:
      Run{ls, Push{Small{x}, s}, state}
    case Wrap64{} Push{Power{bits}, s}:
      Run{ls, Push{Pattern{B.truncate(32n,B.unit64(bits))}, s}, state}
    case Wrap64{} Push{OutputView{len}, s}:
      Run{ls, Push{OutputBase{},s}, state}
    case Wrap64{} Push{Wide{x}, Push{OutputBase{}, s}}:
      Run{ls, Push{OutputIndex{x}, Push{OutputBase{},s}}, state}
    case Add32{} Push{OutputIndex{x}, Push{OutputBase{}, s}}:
      Run{ls, Push{OutputCell{x},s}, state}
    case Wrap64{} Push{Wide{x}, s}:
      Run{ls, Push{Full32{B.low(32n, x)}, s}, state}
    # A caller may pass an i64 constant where a separately compiled
    # helper wraps and masks its argument before writing a byte.
    case And32{} Push{Mask{}, Push{Offset{x}, s}}:
      Run{ls, Push{Small{B.low(8n,B.low(32n,x))}, s}, state}
    case And32{} Push{Mask{}, Push{Flag{b}, s}}:
      Run{ls, Push{Flag{b}, s}, state}
    case And32{} Push{Mask{}, Push{Small{x}, s}}:
      Run{ls, Push{Small{x}, s}, state}
    # A shift is accepted only at the width of the narrow operand.
    # B.combine and B.no_truncation justify the disjoint masks and OR.
    case And32{} Push{LowMask{}, Push{Flag{b}, s}}:
      Run{ls, Push{Flag{b}, s}, state}
    case And32{} Push{LowMask{}, Push{Small{x}, s}}:
      Run{ls, Push{Small{x}, s}, state}
    case And32{} Push{LowMask{}, Push{Half{x}, s}}:
      Run{ls, Push{Half{x}, s}, state}
    case And32{} Push{LowMask{}, Push{Raised{8n, x}, s}}:
      Run{ls, Push{Raised{8n, x}, s}, state}
    case And32{} Push{LowMask{}, Push{Offset{8n}, s}}:
      Run{ls, Push{Offset{8n}, s}, state}
    case And32{} Push{Small{15n}, Push{Offset{8n}, s}}:
      Run{ls, Push{Offset{8n}, s}, state}
    case And32{} Push{Small{mask}, Push{Offset{x}, s}}:
      Run{ls, Push{Full32{B.masked(32n,B.low(32n,x),mask)}, s}, state}
    case Shl32{} Push{Offset{8n}, Push{Small{x}, s}}:
      Run{ls, Push{Raised{8n, x}, s}, state}
    case Shl32{} Push{Offset{16n}, Push{Half{x}, s}}:
      Run{ls, Push{Raised{16n, x}, s}, state}
    case Or32{} Push{Raised{8n, hi}, Push{Small{lo}, s}}:
      Run{ls, Push{Half{B.join(8n, lo, hi)}, s}, state}
    case Or32{} Push{Small{lo}, Push{Raised{8n, hi}, s}}:
      Run{ls, Push{Half{B.join(8n, lo, hi)}, s}, state}
    case Or32{} Push{Raised{16n, hi}, Push{Half{lo}, s}}:
      Run{ls, Push{Full32{B.join(16n, lo, hi)}, s}, state}
    case Or32{} Push{Half{lo}, Push{Raised{16n, hi}, s}}:
      Run{ls, Push{Full32{B.join(16n, lo, hi)}, s}, state}
    case Shl32{} Push{Offset{16n}, Push{Small{x}, s}}:
      Run{ls, Push{Limb{16n, 24n, x}, s}, state}
    case Shl32{} Push{Offset{24n}, Push{Small{x}, s}}:
      Run{ls, Push{Limb{24n, 32n, x}, s}, state}
    case Or32{} Push{Limb{16n, 24n, hi}, Push{Half{lo}, s}}:
      Run{ls, Push{Limb{0n, 24n, B.join(16n, lo, hi)}, s}, state}
    case Or32{} Push{Limb{24n, 32n, hi}, Push{Limb{0n, 24n, lo}, s}}:
      Run{ls, Push{Full32{B.join(24n, lo, hi)}, s}, state}
    case Extend32{} Push{Small{x}, s}:
      Run{ls, Push{Long{x}, s}, state}
    case Extend32{} Push{Half{x}, s}:
      Run{ls, Push{Long{x}, s}, state}
    case Extend32{} Push{Pattern{bits}, s}:
      Run{ls, Push{Extended{B.value(bits)}, s}, state}
    case Extend32{} Push{Full32{x}, s}:
      Run{ls, Push{Extended{x}, s}, state}
    case Or64{} Push{Raised{32n, hi}, Push{Extended{lo}, s}}:
      Run{ls, Push{Long{B.join(32n, lo, hi)}, s}, state}
    case Or64{} Push{Extended{lo}, Push{Raised{32n, hi}, s}}:
      Run{ls, Push{Long{B.join(32n, lo, hi)}, s}, state}
    # i32.or followed by i32.const 255 and i32.and. Bits above the
    # low octet cannot affect the masked result of a bitwise operation.
    case ByteOr{} Push{Small{b}, Push{Small{a}, s}}:
      Run{ls, Push{Small{B.value(B.union(B.digits(8n,a),B.digits(8n,b)))}, s}, state}
    case Or32{} Push{Small{b}, Push{Small{a}, s}}:
      Run{ls, Push{Small{B.value(B.union(B.digits(32n,a),B.digits(32n,b)))}, s}, state}
    # Two half words still use a 32-bit instruction. Keep all bits
    # until the compiler applies the low sixteen-bit mask.
    case Or32{} Push{Half{b}, Push{Half{a}, s}}:
      Run{ls,Push{Pattern{B.union(B.digits(32n,a),B.digits(32n,b))},s},state}
    case Or32{} Push{Flag{b}, Push{Flag{a}, s}}:
      Run{ls, Push{Flag{Bool.or(a, b)}, s}, state}
    case Or32{} Push{b, Push{a, s}}:
      push(or32(or_operand(a),or_operand(b)), ls, s, state)
    case ExtendS32{} Push{Signed16{x}, s}:
      Run{ls, Push{Long{B.extend(31n, 32n, B.extend(15n, 16n, x))}, s}, state}
    case ExtendS32{} Push{Pattern{+bits}, s}:
      push(Bool.pick(Slot,Nat.is_eq(B.width(bits),32n),
        Pattern{B.signed32(bits)},Unknown{}),ls,s,state)
    case ExtendS32{} Push{AllOnes32{}, s}:
      Run{ls, Push{Pattern{B.ones(64n)}, s}, state}
    case ExtendS32{} Push{Full32{x}, s}:
      Run{ls, Push{Long{B.extend(31n, 32n, x)}, s}, state}
    case ExtendS32{} Push{Offset{x}, s}:
      Run{ls, Push{Long{B.extend(31n, 32n, B.low(32n,x))}, s}, state}
    case Eqz32{} Push{Full32{x}, s}:
      Run{ls, Push{Flag{Nat.is_eq(x, 0n)}, s}, state}
    case Eqz32{} Push{Pattern{bits}, s}:
      Run{ls, Push{Flag{B.matches(B.truncate(32n,bits),0n)}, s}, state}
    # Match the lower slot before inspecting the flag. This keeps
    # comparisons of two symbolic flags reducible. The ordinary
    # Small comparison below already handles both 0 and 1.
    case Eq32{} Push{Flag{b}, Push{Pattern{bits}, s}}:
      push(Bool.pick(Slot,b,Unknown{},Flag{B.matches(B.truncate(32n,bits),0n)}),ls,s,state)
    case Ne32{} Push{Flag{b}, Push{Pattern{bits}, s}}:
      push(Bool.pick(Slot,b,Unknown{},Flag{Bool.not(B.matches(B.truncate(32n,bits),0n))}),ls,s,state)
    case Eqz32{} Push{Flag{b}, s}:
      Run{ls, Push{Flag{Bool.not(b)}, s}, state}
    case Load64{} Push{Header{address, packed}, s}:
      packed_load(packed, ls, s, state)
    # All saved indices have the same immutable prefix. Comparing their
    # suffix ordinals is exact under the non-overflowing u32 header ABI.
    case Ge64{} Push{SavedLength{y,j},Push{SavedLength{x,i},s}}:
      Run{ls,Push{Flag{Bool.not(Nat.is_lt(i,j))},s},state}
    # An external index into the old prefix is an ordinary unsigned
    # value. It must be checked against the length, not a row ordinal.
    case Ge64{} Push{SavedLength{length,0n},Push{Long{i},s}}:
      Run{ls,Push{Flag{Nat.is_ge(i,length)},s},state}
    case Eq64{} Push{SavedLength{length,0n},Push{Long{i},s}}:
      Run{ls,Push{Flag{Nat.is_eq(i,length)},s},state}
    case Wrap64{} Push{Published{stride,cols,n,value},s}:
      Run{ls,Push{PublishedBase{stride,cols},s},state}
    case Wrap64{} Push{SavedLength{n,i},s}:
      Run{ls,Push{SavedOffset{n,i},s},state}
    case Shl32{} Push{Small{+n},Push{SavedOffset{x,i},s}}:
      Fork{Nat.is_lt(n,32n),Run{ls,Push{SavedScale{Z.weight(n),i},s},state},Trap{}}
    case Mul32{} Push{Small{n},Push{SavedOffset{x,i},s}}:
      Run{ls,Push{SavedScale{n,i},s},state}
    case Add32{} Push{SavedScale{n,i},Push{PublishedBase{stride,cols},s}}:
      Fork{Nat.is_eq(n,stride),Run{ls,Push{NewCell{0n,cols,i},s},state},Trap{}}
    case Add32{} Push{Small{at},Push{NewCell{0n,cols,i},s}}:
      Run{ls,Push{NewCell{at,cols,i},s},state}
    case Wrap64{} Push{Rows{ptr, stride, columns, rows}, s}:
      Run{ls, Push{RowBase{ptr, stride, columns, rows}, s}, state}
    case Xor32{} Push{Small{y}, Push{Pattern{xs}, s}}:
      Run{ls, Push{Full32{S.seeded(32n,xs,y)}, s}, state}
    case Xor32{} Push{Small{y}, Push{Full32{x}, s}}:
      Run{ls, Push{Full32{B.exclusive(32n,x,y)}, s}, state}
    case Xor32{} Push{Full32{y}, Push{Full32{x}, s}}:
      Run{ls, Push{Full32{B.exclusive(32n,x,y)}, s}, state}
    case Xor32{} Push{AllOnes32{}, Push{Full32{x}, s}}:
      Run{ls,Push{Pattern{B.xor(B.digits(32n,x),B.expand([127n,127n,127n,127n,15n],32n))},s},state}
    case Mul32{} Push{Pattern{ys}, Push{Full32{x}, s}}:
      Run{ls, Push{Pattern{B.digits(32n,S.by_literal(32n,x,ys))}, s}, state}
    case Add32{} Push{Offset{y}, Push{Full32{x}, s}}:
      Run{ls, Push{Full32{S.sum(32n,x,B.low(32n,y))}, s}, state}
    case Add32{} Push{Full32{y}, Push{Full32{x}, s}}:
      Run{ls, Push{Full32{S.sum(32n,x,y)}, s}, state}
    case Mul32{} Push{Full32{y}, Push{Full32{x}, s}}:
      Run{ls, Push{Full32{S.multiply(32n,x,y)}, s}, state}
    # The optimizer can cancel i32.wrap_i64(i64.extend_i32_s(x)).
    # Keep the signed index used by Goose for the row bounds check.
    case Mul32{} Push{Small{n}, Push{Full32{i}, s}}:
      Run{ls, Push{Scaled{signed_index(31n,32n,i), n}, s}, state}
    case Mul32{} Push{Large{n}, Push{Full32{i}, s}}:
      Run{ls, Push{Scaled{signed_index(31n,32n,i), n}, s}, state}
    case Shl32{} Push{Small{+n}, Push{Full32{i}, s}}:
      Fork{Nat.is_lt(n,32n), Run{ls, Push{Scaled{signed_index(31n,32n,i), Z.weight(n)}, s}, state}, Trap{}}
    case Shl32{} Push{Flag{True{}}, Push{Full32{i}, s}}:
      Run{ls, Push{Scaled{signed_index(31n,32n,i), 2n}, s}, state}
    case Add32{} Push{Full32{i}, Push{RowBase{base, stride, columns, rows}, s}}:
      row_address(base, stride, columns, rows, signed_index(31n,32n,i), 1n, ls, s, state)
    case Mul32{} Push{Flag{True{}}, Push{Offset{i}, s}}:
      Run{ls, Push{Offset{i}, s}, state}
    case Mul32{} Push{Small{n}, Push{Offset{i}, s}}:
      Run{ls, Push{Scaled{i, n}, s}, state}
    case Mul32{} Push{Large{n}, Push{Offset{i}, s}}:
      Run{ls, Push{Scaled{i, n}, s}, state}
    # Wasm reduces the count modulo 32. Larger counts have no rule.
    case Shl32{} Push{Small{+n}, Push{Offset{i}, s}}:
      push(Bool.pick(Slot,Nat.is_lt(n,32n),Scaled{i, Z.weight(n)},Unknown{}),ls,s,state)
    case Shl32{} Push{Flag{True{}}, Push{Offset{i}, s}}:
      Run{ls, Push{Scaled{i, 2n}, s}, state}
    case Add32{} Push{Scaled{i, n}, Push{RowBase{base, stride, columns, rows}, s}}:
      row_address(base, stride, columns, rows, i, n, ls, s, state)
    case Add32{} Push{Offset{i}, Push{RowBase{base, stride, columns, rows}, s}}:
      row_address(base, stride, columns, rows, i, 1n, ls, s, state)
    # Length is a packed u32. Index starts at zero and cannot advance
    # past the chosen length. Signed and unsigned i64 comparisons agree.
    case Eq64{} Push{Length{n}, Push{Length{k}, s}}:
      Run{ls, Push{Flag{Nat.is_eq(k,n)}, s}, state}
    case Eq64{} Push{Long{n}, Push{Length{k}, s}}:
      Run{ls, Push{Flag{Nat.is_eq(k,n)}, s}, state}
    case Eq64{} Push{Length{n}, Push{Long{k}, s}}:
      Run{ls, Push{Flag{Nat.is_eq(k,n)}, s}, state}
    case Ge64{} Push{Long{n}, Push{Index{i, limit}, s}}:
      Run{ls, Push{Flag{Nat.is_ge(i,n)}, s}, state}
    case GeS64{} Push{Length{n}, Push{Index{i, limit}, s}}:
      Run{ls, Push{Flag{Nat.is_ge(i, n)}, s}, state}
    case Ge64{} Push{Length{n}, Push{Index{i, limit}, s}}:
      Run{ls, Push{Flag{Nat.is_ge(i, n)}, s}, state}
    # The packed length of a slice is a u32, extended with zeros.
    case GeS64{} Push{Length{n}, Push{Long{i}, s}}:
      Run{ls, Push{Flag{Cmp.is_ge(Z.compare(i,n))}, s}, state}
    case Ge64{} Push{Length{n}, Push{Long{i}, s}}:
      Run{ls, Push{Flag{Nat.is_ge(i,n)}, s}, state}
    case Gt64{} Push{Length{n}, Push{Long{i}, s}}:
      Run{ls, Push{Flag{greater(i, n)}, s}, state}
    case LtS64{} Push{Power{bits}, Push{Long{v}, s}}:
      Run{ls, Push{Flag{Z.fits(bits, v)}, s}, state}
    # A 64-bit value against the smallest signed value of a narrower type.
    case GeS64{} Push{Limit{True{}, bits}, Push{Long{v}, s}}:
      Run{ls, Push{Flag{S.lower_bound(bits, v)}, s}, state}
    case GeS64{} Push{Power{bits}, Push{Long{v}, s}}:
      Run{ls, Push{Flag{Bool.not(Z.fits(bits, v))}, s}, state}
    case LeS64{} Push{Limit{False{}, bits}, Push{Long{v}, s}}:
      Run{ls, Push{Flag{Z.fits(bits, v)}, s}, state}
    case GtS64{} Push{Limit{False{}, bits}, Push{Long{v}, s}}:
      Run{ls, Push{Flag{Bool.not(Z.fits(bits, v))}, s}, state}
    case GtS64{} Push{Limit{True{}, bits}, Push{Long{v}, s}}:
      Run{ls, Push{Flag{Cmp.is_gt(S.against(bits,v))}, s}, state}
    case Power64{bits} s:
      Run{ls, Push{Power{bits}, s}, state}
    # A nonnegative three-group i64 literal fits in the pointer half.
    # Preserve the pointer but grant access to no initialized bytes.
    case EmptyView{+low, +mid, +high} s:
      ok = Bool.and(Nat.is_lt(low,128n),Bool.and(Nat.is_lt(mid,128n),Nat.is_lt(high,64n)))
      Fork{ok,Run{ls,Push{EmptySlice{low,mid,high},s},state},Trap{}}
    case StaticView{low, mid, high, width} s:
      +ls = ls
      Run{ls, Push{read_view(ls,low,mid,high,width),s},state}
    case Magnitude64{groups} s:
      Run{ls, Push{Pattern{B.expand(groups,64n)}, s}, state}
    case Extended64{value} s:
      Run{ls, Push{Long{number(value)}, s}, state}
    case Boundary64{sign, bits} s:
      Run{ls, Push{Limit{sign, bits}, s}, state}
    case Const64{n} s:
      Run{ls, Push{Long{n}, s}, state}
    # Keep literal pointer groups compact in saved locals and calls.
    # Convert them at i32.wrap_i64, which actually asks for the address.
    case Wrap64{} Push{EmptySlice{low, mid, high}, s}:
      ptr = number(Groups{low,number(Groups{mid,high})})
      Run{ls, Push{Pointer{ptr, Nil{}}, s}, state}
    case Wrap64{} Push{Packed{ptr, size, data}, s}:
      Run{ls, Push{Pointer{ptr, data}, s}, state}
    case Wrap64{} Push{DirectSlice{ptr, size, data}, s}:
      Run{ls, Push{Pointer{ptr, data}, s}, state}
    case Wrap64{} Push{Region{base, offset, size, data}, s}:
      Run{ls, Push{Address{base, offset, data}, s}, state}
    case Wrap64{} Push{Limit{True{},0n},s}:
      Run{ls,Push{AllOnes32{},s},state}
    # A negative i64 literal keeps its low word as a compact pattern.
    case Wrap64{} Push{Limit{True{},k},s}:
      Run{ls,Push{Pattern{B.truncate(32n,B.endpoint(True{},k))},s},state}
    case Wrap64{} Push{Pattern{bits},s}:
      Run{ls,Push{Pattern{B.truncate(32n,bits)},s},state}
    case Eq32{} Push{AllOnes32{},Push{Full32{x},s}}:
      Run{ls,Push{Flag{B.matches(B.expand([127n,127n,127n,127n,15n],32n),x)},s},state}
    case Ne32{} Push{AllOnes32{},Push{Full32{x},s}}:
      Run{ls,Push{Flag{Bool.not(B.matches(B.expand([127n,127n,127n,127n,15n],32n),x))},s},state}
    # Comparing a zero-extended u16 against a folded i32 constant
    # still compares all 32 bits, including the constant's upper half.
    case Eq32{} Push{Pattern{+bits},Push{Half{x},s}}:
      push(Bool.pick(Slot,Nat.is_eq(B.width(bits),32n),
        Flag{B.matches(bits,x)},Unknown{}),ls,s,state)
    case Eq32{} Push{Pattern{bits},Push{Full32{x},s}}:
      Run{ls,Push{Flag{B.matches(B.truncate(32n,bits),x)},s},state}
    case Ne32{} Push{Pattern{bits},Push{Full32{x},s}}:
      Run{ls,Push{Flag{Bool.not(B.matches(B.truncate(32n,bits),x))},s},state}
    case Wrap64{} Push{Long{n}, s}:
      Run{ls, Push{Offset{n}, s}, state}
    case Wrap64{} Push{Length{n}, s}:
      Run{ls, Push{Offset{n}, s}, state}
    case Wrap64{} Push{Index{i, limit}, s}:
      Run{ls, Push{Offset{i}, s}, state}
    case Extend32{} Push{Pointer{ptr, data}, s}:
      Run{ls, Push{Low{ptr, 0n, data}, s}, state}
    case Extend32{} Push{Address{ptr, at, data}, s}:
      Run{ls, Push{Low{ptr, at, data}, s}, state}
    case Or64{} Push{Shifted64{+n,k}, Push{Low{ptr, +at, +data}, s}}:
      packed_shift(k,Fork{Nat.is_le(Nat.add(at, n), S.count(data)),
        Run{ls, Push{Region{ptr, at, n, data}, s}, state}, Trap{}})
    case Drop{} Push{x, s}:
      Run{ls, s, state}
    case Add32{} Push{Small{n}, Push{Dest{addr, 0n}, s}}:
      Fork{Nat.is_eq(n,8n), Run{ls, Push{Dest{addr, 8n}, s}, state}, Trap{}}
    case Add32{} Push{Small{n}, Push{Ref{location, ptr, data, pos}, s}}:
      Fork{Nat.is_eq(n,8n), Run{ls, Push{Position{}, s}, state}, Trap{}}
    case Add32{} Push{Flag{True{}}, Push{Mutable{ptr, +at, fields}, s}}:
      moved_place(at, ls, Run{ls, Push{Mutable{ptr, Nat.add(at,1n), fields}, s}, state})
    case Add32{} Push{Small{n}, Push{Mutable{ptr, +at, fields}, s}}:
      moved_place(at, ls, Run{ls, Push{Mutable{ptr, Nat.add(at,n), fields}, s}, state})
    case Add32{} Push{Large{n}, Push{Mutable{ptr, +at, fields}, s}}:
      moved_place(at, ls, Run{ls, Push{Mutable{ptr, Nat.add(at,n), fields}, s}, state})
    case Add32{} Push{Mask{}, Push{Mutable{ptr, +at, fields}, s}}:
      moved_place(at, ls, Run{ls, Push{Mutable{ptr, Nat.add(at,255n), fields}, s}, state})
    case LoadField{wide, off} Push{Mutable{ptr, at, initial}, s}:
      read_current(Nat.add(at, number(off)), wide, ls, s, state)
    case LoadField{wide, off} Push{Record{ptr, at, fields}, s}:
      load_field(field(fields, Nat.add(at, number(off))), wide, ls, s, state)
    # Fold the memory instruction's immediate into the column address.
    # An offset of eight has a dedicated instruction in the decoder.
    case StoreNext64{} Push{Long{x},Push{NewCell{at,cols,index},s}}:
      write_cell(index,Nat.add(at,8n),cols,8n,S.Scalar{x},ls,s,state)
    case StoreField{True{},off} Push{Long{x},Push{NewCell{at,cols,index},s}}:
      write_cell(index,Nat.add(at,number(off)),cols,8n,S.Scalar{x},ls,s,state)
    case StoreField{True{},off} Push{Long{x},Push{Frame{at},s}}:
      stage(Nat.add(at,number(off)),8n,S.Scalar{x},ls,s,state)
    case StoreField{False{},off} Push{Flag{b},Push{Frame{at},s}}:
      write_bytes(Parcel{[Bool.pick(Nat,b,1n,0n)]},Frame{Nat.add(at,number(off))},ls,s,state)
    case StoreField{wide, off} Push{v, Push{Mutable{ptr, at, initial}, s}}:
      write_current(Nat.add(at, number(off)), v, wide, ls, s, state)
    case StoreNext64{} Push{v, Push{Mutable{ptr, at, initial}, s}}:
      write_current(Nat.add(at, 8n), v, True{}, ls, s, state)
    case Load8{} Push{Static{a, b, c}, s}:
      push(read_flag(ls, a, b, c), ls, s, state)
    case Load8{} Push{Mutable{ptr, at, initial}, s}:
      read_current(at, False{}, ls, s, state)
    case Load64{} Push{Mutable{ptr, at, initial}, s}:
      read_current(at, True{}, ls, s, state)
    case StoreByte{} Push{v, Push{Mutable{ptr, at, initial}, s}}:
      write_current(at, v, False{}, ls, s, state)
    case Store64{} Push{v, Push{Mutable{ptr, at, initial}, s}}:
      write_current(at, v, True{}, ls, s, state)
    case Add32{} Push{Flag{True{}}, Push{Record{ptr, +at, fields}, s}}:
      moved_place(at, ls, Run{ls, Push{Record{ptr, Nat.add(at,1n), fields}, s}, state})
    case Add32{} Push{Small{n}, Push{Record{ptr, +at, fields}, s}}:
      moved_place(at, ls, Run{ls, Push{Record{ptr, Nat.add(at,n), fields}, s}, state})
    case Add32{} Push{Large{n}, Push{Record{ptr, +at, fields}, s}}:
      moved_place(at, ls, Run{ls, Push{Record{ptr, Nat.add(at,n), fields}, s}, state})
    case Add32{} Push{Mask{}, Push{Record{ptr, +at, fields}, s}}:
      moved_place(at, ls, Run{ls, Push{Record{ptr, Nat.add(at,255n), fields}, s}, state})
    case Load8{} Push{Frame{at}, s}:
      copied(at, False{}, ls, s, state)
    case Load64{} Push{Frame{at}, s}:
      copied(at, True{}, ls, s, state)
    case Load8{} Push{Existing{i,RowData{stride,cols},at},s}:
      match state:
        case Editing{sp,+fields}:
          load_field(slice_cell(fields,cols,i,at),False{},ls,s,Editing{sp,fields})
        case _: Trap{}
    case LoadField{wide,off} Push{Existing{i,RowData{stride,cols},at},s}:
      match state:
        case Editing{sp,+fields}:
          load_field(slice_cell(fields,cols,i,Nat.add(at,number(off))),wide,ls,s,Editing{sp,fields})
        case _: Trap{}
    case Load8{} Push{Record{ptr, at, fields}, s}:
      load_field(field(fields, at), False{}, ls, s, state)
    case Load64{} Push{Record{ptr, at, fields}, s}:
      load_field(field(fields, at), True{}, ls, s, state)
    case Load64{} s:
      load64(s, ls, state)
    case Store64{} s:
      scalar_store(8n,0n,s,ls,state)
    case Add64{} Push{Long{b}, Push{Limit{negative,bits}, s}}:
      Run{ls, Push{Long{S.bound_result(S.Plus{},64n,negative,bits,b)}, s}, state}
    case Sub64{} Push{Long{b}, Push{Limit{negative,bits}, s}}:
      Run{ls, Push{Long{S.bound_result(S.Minus{},64n,negative,bits,b)}, s}, state}
    case Sub64{} Push{Wide{b}, Push{Long{a}, s}}:
      Run{ls, Push{Wide{S.difference(64n,a,b)}, s}, state}
    case Eqz64{} Push{Wide{x}, s}:
      Run{ls, Push{Flag{Nat.is_eq(x,0n)}, s}, state}
    case Add64{} Push{Wide{b}, Push{Long{a}, s}}:
      Run{ls, Push{Wide{S.sum(64n,a,b)}, s}, state}
    case Add64{} Push{Long{b}, Push{Wide{a}, s}}:
      Run{ls, Push{Wide{S.sum(64n,a,b)}, s}, state}
    case Add64{} Push{SavedLength{by,i}, Push{Long{pos}, s}}:
      add64(pos, by, get(ls, 0n), ls, s, state)
    # A shifted integer used by i64.add is a numeric operand. Apply
    # the same masked shift count and addition as for ordinary words.
    case Add64{} Push{Long{by}, Push{Shifted64{pos,n}, s}}:
      add64(shifted_value(pos,n), by, get(ls, 0n), ls, s, state)
    case Add64{} Push{Long{by}, Push{Long{pos}, s}}:
      add64(pos, by, get(ls, 0n), ls, s, state)
    case Add64{} Push{Long{by}, Push{Index{i, limit}, s}}:
      increment(by, i, limit, ls, s, state)
    case Add32{} Push{Flag{True{}}, Push{Pointer{ptr, data}, s}}:
      Run{ls, Push{Address{ptr, 1n, data}, s}, state}
    case Add32{} Push{Small{n}, Push{Pointer{ptr, data}, s}}:
      Run{ls, Push{Address{ptr, n, data}, s}, state}
    case Add32{} Push{Offset{i}, Push{Pointer{ptr, data}, s}}:
      Run{ls, Push{Address{ptr, i, data}, s}, state}
    case Add32{} Push{Offset{i}, Push{Address{ptr, at, data}, s}}:
      Run{ls, Push{Address{ptr, Nat.add(at, i), data}, s}, state}
    case Add32{} Push{Offset{amount}, Push{Frontier{n, +spare}, s}}:
      +end = Nat.add(n, amount)
      Fork{Nat.is_le(end, spare), Run{ls, Push{Frontier{end, spare}, s}, state}, Trap{}}
    case Load8{} Push{Pointer{ptr, +data}, s}:
      Fork{Nat.is_lt(0n, S.count(data)), Run{ls, Push{Small{byte(data, 0n)}, s}, state}, Trap{}}
    case Load8{} Push{Address{ptr, +i, +data}, s}:
      Fork{Nat.is_lt(i, S.count(data)), Run{ls, Push{Small{byte(data, i)}, s}, state}, Trap{}}
    # A returned narrow integer may already be sign-extended.
    case Extend8{} Push{Signed8{x}, s}:
      Run{ls, Push{Signed8{x}, s}, state}
    case Extend16{} Push{Signed16{x}, s}:
      Run{ls, Push{Signed16{x}, s}, state}
    case From32{} Push{Full32{x}, s}:
      Run{ls, Push{Float32{x}, s}, state}
    case From32{} Push{Flag{False{}}, s}:
      Run{ls, Push{Float32{0n}, s}, state}
    case From64{} Push{Long{x}, s}:
      Run{ls, Push{Float64{x}, s}, state}
    case To32{} Push{Float32{x}, s}:
      Run{ls, Push{Full32{x}, s}, state}
    case To64{} Push{Float64{x}, s}:
      Run{ls, Push{as_word(x, state), s}, state}
    # Wasm leaves the sign and payload of a converted NaN open.
    case Demote{} Push{Float64{+x}, s}:
      Fork{S.ordered64(x), Run{ls, Push{Float32{S.demoted64(x)}, s}, state}, Trap{}}
    case Promote{} Push{Float32{+x}, s}:
      Fork{S.ordered32(x), Run{ls, Push{Float64{S.promoted32(x)}, s}, state}, Trap{}}
    case Extend16{} Push{Half{x}, s}:
      Run{ls, Push{Signed16{x}, s}, state}
    case Extend16{} Push{Flag{False{}}, s}:
      Run{ls, Push{Signed16{0n}, s}, state}
    case Extend8{} Push{Small{x}, s}:
      Run{ls, Push{Signed8{x}, s}, state}
    case Extend8{} Push{Flag{False{}}, s}:
      Run{ls, Push{Signed8{0n}, s}, state}
    case Extend8{} Push{Flag{True{}}, s}:
      Run{ls, Push{Signed8{1n}, s}, state}
    # Arithmetic at 32 bits on words, bytes and halves. A later mask or
    # sign extension reduces the result of a narrow operation.
    case ShrS32{} Push{Offset{n}, Push{Full32{x}, s}}:
      Run{ls, Push{Full32{shift_signed32(x,B.low(32n,n))}, s}, state}
    case ShrS32{} Push{Small{n}, Push{Full32{x}, s}}:
      Run{ls, Push{Full32{shift_signed32(x,n)}, s}, state}
    case Shl32{} Push{Offset{n}, Push{Full32{x}, s}}:
      Run{ls, Push{Full32{B.low(32n,B.shift(B.low(5n,B.low(32n,n)),x))}, s}, state}
    case Sub32{} Push{Full32{b}, Push{Full32{a}, s}}:
      Run{ls, Push{Full32{S.difference(32n,a,b)}, s}, state}
    # i32.wrap_i64 can leave a negative left literal as bits. Pop the
    # subtrahend first. The minuend must already be a 32-bit word.
    case Sub32{} Push{Full32{b}, Push{AllOnes32{}, s}}:
      Run{ls, Push{Full32{S.packed_result(S.Minus{},32n,B.ones(32n),b)}, s}, state}
    case Sub32{} Push{Full32{b}, Push{Pattern{+bits}, s}}:
      push(Bool.pick(Slot,Nat.is_eq(B.width(bits),32n),
        Full32{S.packed_result(S.Minus{},32n,bits,b)},Unknown{}),ls,s,state)
    case Sub32{} Push{Full32{b}, Push{Flag{a}, s}}:
      Run{ls, Push{Full32{S.difference(32n,Bool.pick(Nat,a,1n,0n),b)}, s}, state}
    case Sub32{} Push{Small{b}, Push{Full32{a}, s}}:
      Run{ls, Push{Full32{S.difference(32n,a,b)}, s}, state}
    case Sub32{} Push{Flag{False{}}, Push{Full32{a}, s}}:
      Run{ls, Push{Full32{S.difference(32n,a,0n)}, s}, state}
    # A negated literal keeps its low word as bits. Compare them directly.
    case LtS32{} Push{AllOnes32{}, Push{Full32{x}, s}}:
      Run{ls, Push{Flag{B.signed_below(B.digits(32n,x),B.expand([127n,127n,127n,127n,15n],32n),False{})}, s}, state}
    case LtS32{} Push{Pattern{ys}, Push{Full32{x}, s}}:
      Run{ls, Push{Flag{below_literal(x,B.truncate(32n,ys))}, s}, state}
    case LtS32{} Push{Pattern{ys}, Push{Offset{x}, s}}:
      Run{ls, Push{Flag{below_literal(B.low(32n,x),B.truncate(32n,ys))}, s}, state}
    case LeS32{} Push{AllOnes32{}, Push{Full32{x}, s}}:
      Run{ls, Push{Flag{B.signed_below(B.digits(32n,x),B.expand([127n,127n,127n,127n,15n],32n),True{})}, s}, state}
    case LeS32{} Push{Pattern{ys}, Push{Full32{x}, s}}:
      Run{ls, Push{Flag{B.signed_below(B.digits(32n,x),B.truncate(32n,ys),True{})}, s}, state}
    case GtS32{} Push{AllOnes32{}, Push{Full32{x}, s}}:
      Run{ls, Push{Flag{Bool.not(B.signed_below(B.digits(32n,x),B.expand([127n,127n,127n,127n,15n],32n),True{}))}, s}, state}
    case GtS32{} Push{Pattern{ys}, Push{Full32{x}, s}}:
      Run{ls, Push{Flag{Bool.not(B.signed_below(B.digits(32n,x),B.truncate(32n,ys),True{}))}, s}, state}
    case GeS32{} Push{AllOnes32{}, Push{Full32{x}, s}}:
      Run{ls, Push{Flag{Bool.not(B.signed_below(B.digits(32n,x),B.expand([127n,127n,127n,127n,15n],32n),False{}))}, s}, state}
    case GeS32{} Push{Pattern{ys}, Push{Full32{x}, s}}:
      Run{ls, Push{Flag{Bool.not(B.signed_below(B.digits(32n,x),B.truncate(32n,ys),False{}))}, s}, state}
    case Add32{} Push{Pattern{bits}, Push{Full32{a}, s}}:
      Run{ls, Push{Full32{S.sum(32n,a,B.value(B.truncate(32n,bits)))}, s}, state}
    case Xor32{} Push{AllOnes32{}, Push{Small{x}, s}}:
      Run{ls,Push{Pattern{B.xor(B.digits(32n,x),B.ones(32n))},s},state}
    case Xor32{} Push{Half{b}, Push{Half{a}, s}}:
      Run{ls,Push{Pattern{B.xor(B.digits(32n,a),B.digits(32n,b))},s},state}
    case Xor32{} Push{AllOnes32{}, Push{Half{x}, s}}:
      Run{ls,Push{Pattern{B.xor(B.digits(32n,x),B.ones(32n))},s},state}
    case And32{} Push{Mask{}, Push{AllOnes32{}, s}}:
      Run{ls, Push{Small{255n}, s}, state}
    case And32{} Push{Mask{}, Push{Pattern{bits}, s}}:
      Run{ls, Push{Small{B.value(B.truncate(8n,bits))}, s}, state}
    case And32{} Push{LowMask{}, Push{Pattern{bits}, s}}:
      Run{ls, Push{Half{B.value(B.truncate(16n,bits))}, s}, state}
    case And32{} Push{Full32{b}, Push{Full32{a}, s}}:
      Run{ls, Push{Full32{B.masked(32n,a,b)}, s}, state}
    case And32{} Push{Half{b}, Push{Half{a}, s}}:
      Run{ls, Push{Half{B.masked(16n,a,b)}, s}, state}
    case Extend8{} Push{Full32{x}, s}:
      Run{ls, Push{Signed8{B.low(8n,x)}, s}, state}
    case Extend8{} Push{Offset{x}, s}:
      Run{ls, Push{Signed8{B.low(8n,x)}, s}, state}
    case Extend16{} Push{Full32{x}, s}:
      Run{ls, Push{Signed16{B.low(16n,x)}, s}, state}
    case Extend16{} Push{Offset{x}, s}:
      Run{ls, Push{Signed16{B.low(16n,x)}, s}, state}
    case ExtendS32{} Push{Signed8{x}, s}:
      Run{ls, Push{Long{B.extend(31n,32n,B.extend(7n,24n,x))}, s}, state}
    case Extend32{} Push{Half{x}, s}:
      Run{ls, Push{Long{x}, s}, state}
    case Extend32{} Push{Flag{b}, s}:
      Run{ls, Push{Long{Bool.pick(Nat,b,1n,0n)}, s}, state}
    case Unreachable{} _:
      Trap{}
    case Abort{target} _:
      Trap{}
    case Unentered{bytes} _:
      Trap{}
    case WriteBytes{target} Push{bytes, s}:
      host_write(target, bytes, ls, s, state)
    # List the right operands. A rule for every slot would make one-operand
    # instructions such as i32.wrap_i64 wait for a second operand.
    case op Push{Float32{+b}, Push{Float32{+a}, s}}:
      order = S.float_order(31n,B.digits(32n,a),B.digits(32n,b))
      push(float_relation(op,False{},Bool.and(S.ordered32(a),S.ordered32(b)),order),ls,s,state)
    case op Push{Float64{+b}, Push{Float64{+a}, s}}:
      order = S.float_order(63n,B.digits(64n,a),B.digits(64n,b))
      push(float_relation(op,True{},Bool.and(S.ordered64(a),S.ordered64(b)),order),ls,s,state)
    case op Push{Small{b}, Push{a, s}}:
      push(compare_slots(op, Small{b}, a, m), ls, s, state)
    case op Push{Flag{b}, Push{a, s}}:
      push(compare_slots(op, Flag{b}, a, m), ls, s, state)
    case op Push{Full32{b}, Push{a, s}}:
      push(compare_slots(op, Full32{b}, a, m), ls, s, state)
    case op Push{Offset{b}, Push{a, s}}:
      push(compare_slots(op, Offset{b}, a, m), ls, s, state)
    case op Push{Large{b}, Push{a, s}}:
      push(compare_slots(op, Large{b}, a, m), ls, s, state)
    case op Push{Signed16{b}, Push{a, s}}:
      push(compare_slots(op, Signed16{b}, a, m), ls, s, state)
    case op Push{Signed8{b}, Push{a, s}}:
      push(compare_slots(op, Signed8{b}, a, m), ls, s, state)
    case op Push{Half{b}, Push{a, s}}:
      push(compare_slots(op, Half{b}, a, m), ls, s, state)
    case op Push{Long{b}, Push{a, s}}:
      push(compare_slots(op, Long{b}, a, m), ls, s, state)
    case op Push{Extended{b}, Push{a, s}}:
      push(compare_slots(op, Extended{b}, a, m), ls, s, state)
    case op Push{Shifted64{b,k}, Push{a, s}}:
      push(compare_slots(op, Shifted64{b,k}, a, m), ls, s, state)
    case _ _:
      Trap{}

# An update through a table pointer and updates through disjoint
# references have separate storage. Preserve both across every call,
# branch and block, including scratch allocation in the table writer.
def retain(flow: Flow, +fields: Slot, +xs: List<&2,List<&2,Nat>>, +edit: Slot) -> Flow:
  match flow:
    case Run{ls,s,st}: Run{ls,s,Linking{st,fields,xs,edit}}
    case Jump{d,ls,st}: Jump{d,ls,Linking{st,fields,xs,edit}}
    case Exited{x,st}: Exited{x,Linking{st,fields,xs,edit}}
    case Fork{b,l,r}: Fork{b,retain(l,fields,xs,edit),retain(r,fields,xs,edit)}
    case Trap{}: Trap{}

def word_store(value: Slot) -> Slot:
  match value:
    case Long{x}: Long{x}
    case SavedLength{n,i}: Long{n}
    case _: Unknown{}

def store_ref(ls: Locals, s: Stack, st: State, xs: List<&2,List<&2,Nat>>, edit: Slot, next: Slot) -> Flow:
  match next:
    case Unknown{}: Trap{}
    case items: Run{ls,s,Linking{st,items,xs,edit}}

def set_word(at: Nat, v: Slot, ls: Locals, s: Stack, st: State, fields: Slot,
             xs: List<&2,List<&2,Nat>>, edit: Slot) -> Flow:
  store_ref(ls,s,st,xs,edit,overwrite(fields,at,word_store(v),True{}))

def store_patch(ls: Locals, s: Stack, st: State, fields: Slot, xs: List<&2,List<&2,Nat>>, prev: Slot, edit: Slot) -> Flow:
  match prev edit:
    case Unknown{} Changed{row,key,x}: Run{ls,s,Linking{st,fields,xs,Changed{row,key,x}}}
    case _ _: Trap{}

def revise_cell(columns: Slot, at: Nat, width: Nat, value: Nat, i: Nat, ls: Locals, s: Stack,
                st: State, fields: Slot, xs: List<&2,List<&2,Nat>>, prev: Slot) -> Flow:
  store_patch(ls,s,st,fields,xs,prev,select_column(columns,at,width,value,i))

# Check the stride and the actual index separately, just as on reads.
# The saved row base names only the table in argument zero.
def existing(+stride: Nat, factor: Nat, +i: Nat, columns: Slot, length: Nat, ls: Locals, s: Stack, st: State) -> Flow:
  Fork{Nat.is_eq(stride,factor),
    Fork{Nat.is_lt(i,length),Run{ls,Push{Existing{i,columns,0n},s},st},Trap{}},Trap{}}

def link_published(+st: State, stride: Nat, n: Nat, i: Nat, cols: Slot, ls: Locals, s: Stack,
              fields: Slot, +xs: List<&2,List<&2,Nat>>, edit: Slot) -> Flow:
  match st:
    case Writing{_,_,_,1n,_,_,_}:
      existing(stride,n,i,cols,1n+S.rows(xs),ls,s,Linking{st,fields,xs,edit})
    case _: Trap{}

def link_step(+inst: Instr, +stack: Stack, +ls: Locals, +st: State, +fields: Slot,
              +xs: List<&2,List<&2,Nat>>, +edit: Slot, m: Nat, budget: Nat) -> Flow:
  match inst stack:
    case Load64{} Push{RefWord{ptr,at,x},s}:
      push(field(fields,at),ls,s,Linking{st,fields,xs,edit})
    case Store64{} Push{v,Push{RefWord{ptr,at,x},s}}:
      set_word(at,v,ls,s,st,fields,xs,edit)
    case Load64{} Push{Mutable{ptr,at,old},s}:
      push(field(fields,at),ls,s,Linking{st,fields,xs,edit})
    case Store64{} Push{v,Push{Mutable{ptr,at,old},s}}:
      set_word(at,v,ls,s,st,fields,xs,edit)
    case Store64{} Push{Limit{True{},0n},Push{Frame{at},s}}:
      retain(stage(at,8n,S.Ones{64n},ls,s,st),fields,xs,edit)
    case Ge64{} Push{SavedLength{n,j},Push{Long{i},s}}:
      Run{ls,Push{Flag{Nat.is_ge(i,n)},s},Linking{st,fields,xs,edit}}
    case Add32{} Push{Scaled{i,n},Push{RowBase{base,stride,cols,rows},s}}:
      existing(stride,n,i,cols,S.rows(rows),ls,s,Linking{st,fields,xs,edit})
    case Add32{} Push{Scaled{i,n},Push{PublishedBase{stride,cols},s}}:
      link_published(st,stride,n,i,cols,ls,s,fields,xs,edit)
    case Add32{} Push{_,Push{PublishedBase{_,_},_}}: Trap{}
    case Add32{} Push{_,Push{RowBase{_,_,_,_},_}}: Trap{}
    case Add32{} Push{Small{at},Push{Existing{i,cols,0n},s}}:
      Run{ls,Push{Existing{i,cols,at},s},Linking{st,fields,xs,edit}}
    case Store32{off} Push{Offset{x},Push{Existing{i,cols,at},s}}:
      revise_cell(cols,Nat.add(at,off),4n,B.low(32n,x),i,ls,s,st,fields,xs,edit)
    case Store64{} Push{SavedLength{x,j},Push{Existing{i,cols,at},s}}:
      revise_cell(cols,at,8n,x,i,ls,s,st,fields,xs,edit)
    case i s:
      retain(step_with(i,s,ls,st,m,budget),fields,xs,edit)

def revised(xs: List<&2,List<&2,Nat>>, change: Slot) -> S.Value:
  match change:
    case Unknown{}: S.table(xs)
    case Changed{i,c,x}: S.set_row(xs,i,c,x)
    case _: S.Fault{}

def link_result(state: State, fields: Slot, xs: List<&2,List<&2,Nat>>, change: Slot) -> S.Value:
  match state fields:
    case Plain{Saved{}} Entry{0n,0n,Long{first},Entry{8n,1n,Long{last},Unknown{}}}:
      S.apply(~S.pair,revised(xs,change),S.apply(~S.pair,S.word(first),S.word(last)))
    case Writing{Saved{},Nil{},Nil{},1n,+pos,+cap,Area{0n,mem,Building{width,1n,layout,cols,rows,Nil{},False{},row <> Nil{}}}}
         Entry{0n,0n,Long{first},Entry{8n,1n,Long{last},Entry{16n,2n,Long{count},Unknown{}}}}:
      result = S.apply(~S.pair,S.word(first),S.apply(~S.pair,S.word(last),S.word(count)))
      S.within(Bool.and(Nat.is_eq(pos,cap),Nat.is_eq(cap,width)),
        S.apply(~S.pair,revised(S.extend_cells(rows,row),change),result))
    case _ _: S.Fault{}

def link_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Linking{st,fields,rows,edit}: link_step(i,s,ls,st,fields,rows,edit,m,budget)
    case _: Trap{}

# The arguments of a function with its own proof, as its caller passes them.
def given_slot(v: Slot) -> S.Value:
  match v:
    case Packed{ptr,n,data}: S.Good{S.View{0n,n,data}}
    case Header{h,Packed{p,n,xs}}: S.Good{S.View{0n,n,xs}}
    case Header{h,DirectSlice{p,n,xs}}: S.Good{S.View{0n,n,xs}}
    case Inline{DirectSlice{p,n,xs}}: S.Good{S.View{0n,n,xs}}
    # The bytes that a writer finds in its buffer.
    case Output{h,xs,room,Unknown{}}: S.Good{S.Buffer{xs,Nil{}}}
    # An i8 is passed with its sign extended.
    case Signed8{n}: S.i8(n)
    case other: S.argument(scalar(other))

# A local does not know the type of its parameter. The constants zero and one
# of an i32 are flags here, and stand for any number of 32 bits or less. An i8
# is passed with its sign extended, so a byte without its sign is no argument.
def taken_slot(as: Taken, v: Slot) -> S.Value:
  match as v:
    case AsFlag{} Flag{b}: S.bit(b)
    case AsFlag{} _: S.Fault{}
    case AsByte{} Signed8{n}: S.i8(n)
    case AsByte{} Flag{b}: S.i8(Bool.pick(Nat,b,1n,0n))
    case AsByte{} Small{+n}: Bool.pick(S.Value,Nat.is_lt(n,128n),S.i8(n),S.Fault{})
    case AsByte{} _: S.Fault{}
    case AsNumber{} Flag{b}: S.word(Bool.pick(Nat,b,1n,0n))
    case AsNumber{} Signed8{n}: S.Fault{}
    case AsNumber{} other: given_slot(other)
    case AsPlain{} other: given_slot(other)

def given_cells(+fields: Slot, offsets: List<&2,Nat>, keys: List<&2,Nat>) -> S.Value:
  match offsets keys:
    case Nil{} Nil{}: S.blank()
    case +at <> more key <> rest: S.put(key,given_slot(field(fields,at)),given_cells(fields,more,rest))
    case _ _: S.Fault{}

def given_record(v: Slot, offsets: List<&2,Nat>, keys: List<&2,Nat>) -> S.Value:
  match v:
    case Record{r,0n,RowData{w,data}}: S.Fault{}
    case Record{r,0n,Held{data}}: S.Fault{}
    case Record{r,0n,ReadOnly{RowData{w,data}}}: S.Fault{}
    case Record{r,0n,ReadOnly{fields}}: given_cells(fields,offsets,keys)
    case Record{r,0n,fields}: given_cells(fields,offsets,keys)
    case _: S.Fault{}

def given_places(places: Passed, +ls: Locals) -> S.Value:
  match places:
    case Given{as,i,rest}: S.apply(~S.pair,taken_slot(as,get(ls,i)),given_places(rest,ls))
    case Drawn{i,offsets,keys,rest}: S.apply(~S.pair,given_record(get(ls,i),offsets,keys),given_places(rest,ls))
    case Flagged{a,b,c,rest}: S.apply(~S.pair,scalar(read_flag(ls,a,b,c)),given_places(rest,ls))
    case Complete{}: S.blank()

def known_answers(ls: Locals, +slot: Nat) -> S.Value:
  match ls:
    case SetAt{i,v,prev}: known_answers(prev,slot)
    case GlobalView{x,y,z,xs,prev}: known_answers(prev,slot)
    case ImageAt{x,y,z,ptr,xs,prev}: known_answers(prev,slot)
    case FlagAt{x,y,z,bit,prev}: known_answers(prev,slot)
    case VariablesAt{places,record,prev}: known_answers(prev,slot)
    case AnswersAt{i,answers,prev}: Bool.pick(S.Value,Nat.is_eq(i,slot),S.Good{answers},known_answers(prev,slot))
    case _: S.Fault{}

def known_result(places: Passed, shape: S.Shape, slot: Nat, +ls: Locals) -> S.Value:
  S.answered(shape,known_answers(ls,slot),given_places(places,ls))

# Such a call only answers here. It has to find every write settled, so the
# state holds nothing but the frame.
def known_answer(result: S.Value, ls: Locals, s: Stack, st: State) -> Flow:
  match result st:
    case S.Good{S.Word{x}} Plain{sp}: Run{ls,Push{Long{x},s},Plain{sp}}
    case S.Good{S.Bit{b}} Plain{sp}: Run{ls,Push{Flag{b},s},Plain{sp}}
    case S.Good{S.Word{x}} Copying{sp,top,data}: Run{ls,Push{Long{x},s},Copying{sp,top,data}}
    case S.Good{S.Bit{b}} Copying{sp,top,data}: Run{ls,Push{Flag{b},s},Copying{sp,top,data}}
    case _ _: Trap{}

# A store with a constant offset hits the column of an existing row that
# lies there. The rules for the instructions without an offset check it. At
# the end of a table it fills the next column of a new row.
def row_store(inst: Instr, wide: Bool, off: Nat, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match s:
    case Push{v,Push{Existing{i,cols,at},t}}:
      step_with(Bool.pick(Instr,wide,Store64{},StoreByte{}),Push{v,Push{Existing{i,cols,Nat.add(at,off)},t}},ls,state,m,budget)
    case Push{v,Push{Frontier{0n,n},t}}: fresh_column(off,Bool.pick(Nat,wide,8n,1n),v,ls,t,state)
    case s: step_with(inst,s,ls,state,m,budget)

def advance_step(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match i:
    case Known{places,shape,slot,needs}:
      +ls = ls
      known_answer(known_result(places,shape,slot,ls),ls,s,state)
    case StoreField{+wide,+off}: row_store(StoreField{wide,off},wide,number(off),s,ls,state,m,budget)
    case StoreNext64{}: row_store(StoreNext64{},True{},8n,s,ls,state,m,budget)
    case other: step_with(other,s,ls,state,m,budget)

def step(i: Instr, stack: Stack, ls: Locals, state: State, m: Nat) -> Flow:
  step_with(i,stack,ls,state,m,scratch())

def leave(f: Flow) -> Flow:
  match f:
    case Jump{0n, ls, state}:
      Run{ls, EmptyStack{}, state}
    case Jump{1n+d, ls, state}:
      Jump{d, ls, state}
    case Fork{b, y, n}:
      Fork{b, leave(y), leave(n)}
    case other:
      other

# A block or call cannot consume operands below its inputs. Keep the
# older operands in the caller, then put the results back on top.
def append(values: Stack, saved: Stack) -> Stack:
  match values:
    case EmptyStack{}:
      saved
    case Push{v, rest}:
      Push{v, append(rest, saved)}

def restore_paths(+saved: Stack, f: Flow) -> Flow:
  match f:
    case Run{ls, stack, state}:
      Run{ls, append(stack, saved), state}
    case Fork{b, yes, no}:
      Fork{b, restore_paths(saved, yes), restore_paths(saved, no)}
    case other:
      other

def restore(saved: Stack, f: Flow) -> Flow:
  match saved:
    case EmptyStack{}:
      f
    case rest:
      restore_paths(rest, f)

def pending(arity: Nat, stack: Stack) -> Stack:
  match arity stack:
    case 0n rest:
      rest
    case 1n+n Push{x, rest}:
      pending(n, rest)
    case _ _:
      EmptyStack{}

# The last argument fills the highest numbered parameter. Underflow
# traps here before the pending operands can be observed.
def enter(+arity: Nat, stack: Stack, ls: Locals, state: State) -> Flow:
  match arity stack:
    case 0n _:
      Run{ls, EmptyStack{}, state}
    case 1n+n Push{x, rest}:
      enter(n, rest, SetAt{n, x, ls}, state)
    case _ _:
      Trap{}

# An unsigned i32 extension is an i64 result. Its temporary packed
# representation is local to the function that extended it.
def returned(stack: Stack) -> Stack:
  match stack:
    case Push{Extended{x}, EmptyStack{}}: Push{Long{x}, EmptyStack{}}
    case other: other

def resume(result: Flow, +caller: Locals) -> Flow:
  match result:
    case Run{frame, stack, state}:
      Run{caller, returned(stack), state}
    case Exited{x, state}:
      Run{caller, Push{x, EmptyStack{}}, state}
    case Fork{b, yes, no}:
      Fork{b, resume(yes, caller), resume(no, caller)}
    case _:
      Trap{}

# A loop can only change its first tested local. Replace each other
# local.get with its fixed value and give the changing local index 0
# inside the private iteration frame. Writes to other locals, the global
# or memory, as well as calls and nested loops, are unsupported.
type Line is Data:
  Finish{}
  Immediate{value: Slot, tail: Line}
  Do{op: Instr, tail: Line}
  Check{tail: Line}
  Invalid{}

# These values carry their own contents. A record, a row or an address
# in the frame depends on stores that the private iteration cannot see.
def settled(value: Slot, tail: Line) -> Line:
  match value:
    case Length{n}: Immediate{Length{n}, tail}
    case Region{base, at, n, data}: Immediate{Region{base, at, n, data}, tail}
    case Address{base, at, data}: Immediate{Address{base, at, data}, tail}
    case Pointer{base, data}: Immediate{Pointer{base, data}, tail}
    case _: Invalid{}

# List every instruction that a byte scanner may repeat. Each result
# depends only on the stack and the changing local, never on the state
# that the loop discards. An instruction outside this list is a fault.
def resolve_op(i: Instr, +tail: Line, index: Nat, ls: Locals) -> Line:
  match i:
    case Get{+j}:
      Bool.pick(Line, Nat.is_eq(index, j), Do{Get{0n}, tail}, settled(get(ls, j), tail))
    case Set{j}:
      Bool.pick(Line, Nat.is_eq(index, j), Do{Set{0n}, tail}, Invalid{})
    case Count64{}: Do{Count64{}, tail}
    case Const64{n}: Do{Const64{n}, tail}
    case Shr64{}: Do{Shr64{}, tail}
    case Add64{}: Do{Add64{}, tail}
    case GeS64{}: Do{GeS64{}, tail}
    case Ge64{}: Do{Ge64{}, tail}
    case Wrap64{}: Do{Wrap64{}, tail}
    case Add32{}: Do{Add32{}, tail}
    case Load8{}: Do{Load8{}, tail}
    case False32{}: Do{False32{}, tail}
    case Eq32{}: Do{Eq32{}, tail}
    case Br{d}: Do{Br{d}, tail}
    case BrIf{d}: Do{BrIf{d}, tail}
    case _:
      Invalid{}

def resolve(code: Code, +index: Nat, +ls: Locals) -> Line:
  match code:
    case End{}:
      Finish{}
    case Step{i, rest}:
      resolve_op(i, resolve(rest, index, ls), index, ls)
    case IfVoid{Step{Small32{line}, Step{Abort{target}, End{}}}, rest}:
      Check{resolve(rest, index, ls)}
    case _:
      Invalid{}

# Each iteration runs the same instruction semantics as surrounding
# code. An explicit abort block in the unoptimized body is a trap on
# its taken branch. The supported loop has no modular subtraction.
def execute_line(+ops: Line, f: Flow) -> Flow:
  match ops f:
    case Finish{} flow:
      flow
    case c Fork{b, l, r}:
      Fork{b, execute_line(c, l), execute_line(c, r)}
    case _ Jump{d, ls, state}:
      Jump{d, ls, state}
    case Do{i, tail} Run{ls, s, state}:
      execute_line(tail, step(i, s, ls, state, 0n))
    case Immediate{v, tail} Run{ls, s, state}:
      execute_line(tail, push(v, ls, s, state))
    case Check{tail} Run{ls, Push{Flag{b}, EmptyStack{}}, state}:
      Fork{b, Trap{}, execute_line(tail, Run{ls, EmptyStack{}, state})}
    case _ _:
      Trap{}

type Turn is Data:
  More{index: Nat}
  Stop{index: Nat}
  Bad{}

def branch(depth: Nat, counter: Slot) -> Turn:
  match depth counter:
    case 0n Index{i, limit}:
      More{i}
    case 1n Index{i, limit}:
      Stop{i}
    case _ _:
      Bad{}

def outcome(f: Flow) -> Turn:
  match f:
    case Jump{d, ls, Plain{Saved{}}}:
      branch(d, get(ls, 0n))
    case Fork{b, y, n}:
      Bool.pick(Turn, b, outcome(y), outcome(n))
    case _:
      Bad{}

def turn(ops: Line, limit: Nat, i: Nat) -> Turn:
  ls : Locals = SetAt{0n, Index{i, limit}, BaseLocals{}}
  outcome(execute_line(ops, Run{ls, EmptyStack{}, Plain{Saved{}}}))

def forward(t: Turn) -> Nat:
  match t:
    case More{i}:
      i
    case _:
      0n

def resume_turn(t: Turn, next: S.Value) -> S.Value:
  match t:
    case More{i}:
      next
    case Stop{i}:
      S.word(i)
    case Bad{}:
      S.Fault{}

# A final iteration must branch out of the loop. Never infer an exit
# solely from the counter reaching a bound or from running out of fuel.
def roll(fuel: Nat, +ops: Line, +limit: Nat, i: Nat) -> S.Value:
  match fuel:
    case 0n:
      resume_turn(turn(ops, limit, i), S.Fault{})
    case 1n+n:
      +t = turn(ops, limit, i)
      resume_turn(t, roll(n, ops, limit, forward(t)))

def completed(result: S.Value) -> Bool:
  match result:
    case S.Good{S.Word{i}}:
      True{}
    case _:
      False{}

def tally(result: S.Value) -> Nat:
  match result:
    case S.Good{S.Word{i}}:
      i
    case _:
      0n

def exit_loop(+result: S.Value, counter: Nat, ls: Locals, state: State) -> Flow:
  Fork{completed(result), Jump{0n, SetAt{counter, Long{tally(result)}, ls}, state}, Trap{}}

def start_loop(counter: Slot, bound: Slot, ops: Line) -> S.Value:
  match counter bound:
    case Long{0n} Length{+n}:
      roll(n, ops, n, 0n)
    case Long{0n} Region{base, offset, +n, data}:
      roll(n, ops, n, 0n)
    case _ _:
      S.Fault{}

def repeat(+body: Code, +ls: Locals, state: State) -> Flow:
  match body:
    case Step{Get{+c}, Step{Get{+bound}, tail}}:
      code : Code = Step{Get{c}, Step{Get{bound}, tail}}
      exit_loop(start_loop(get(ls, c), get(ls, bound), resolve(code, c, ls)), c, ls, state)
    case _:
      Trap{}

# The forwarding helper can exit through both nested loops immediately.
# Execute their real instructions once. Any taken back edge is a fault
# unless the loop belongs to the separately proved bounded scan profile.
def once(f: Flow) -> Flow:
  match f:
    case Jump{0n, ls, state}:
      Trap{}
    case Jump{1n+i, ls, state}:
      Jump{i, ls, state}
    case Fork{b, yes, no}:
      Fork{b, once(yes), once(no)}
    case other:
      other

# The code after the exit branch has no meaning, so the first pass has to
# leave the loop. Any other path traps there and never reaches a back edge.
def unentered(body: Code) -> Bool:
  match body:
    case Step{BrIf{1n}, Step{Unentered{bytes}, End{}}}: True{}
    case Step{i, tail}: unentered(tail)
    case Block{inner, tail}: unentered(tail)
    case Loop{inner, tail}: unentered(tail)
    case If32{yes, no, tail}: unentered(tail)
    case If64{yes, no, tail}: unentered(tail)
    case IfVoid{yes, tail}: unentered(tail)
    case IfElse{yes, no, tail}: unentered(tail)
    case Call{index, arity, inner, tail}: unentered(tail)
    case End{}: False{}

def loop_result(body: Code, ls: Locals, state: State, first: Flow) -> Flow:
  match body:
    case End{}:
      once(first)
    case Step{Get{c}, Step{Get{bound}, tail}}:
      repeat(Step{Get{c}, Step{Get{bound}, tail}}, ls, state)
    case Step{ReadAliases{}, tail}:
      once(first)
    case Step{Get{c}, Step{Eqz32{}, tail}}:
      once(first)
    case other:
      Bool.pick(Flow, unentered(other), once(first), Trap{})

def product(view: Slot, position: Slot) -> S.Value:
  match view position:
    case EmptySlice{low, mid, high} Long{i}:
      S.Good{S.Pair{S.View{0n, 0n, Nil{}}, S.Word{i}}}
    case Packed{ptr, size, data} Long{i}:
      S.Good{S.Pair{S.View{0n, size, data}, S.Word{i}}}
    case Region{base, at, size, data} Long{i}:
      S.Good{S.Pair{S.View{at, size, data}, S.Word{i}}}
    case _ _:
      S.Fault{}

def result(stack: Stack) -> S.Value:
  match stack:
    case Push{EmptySlice{low, mid, high}, EmptyStack{}}:
      S.view(Nil{})
    case Push{Packed{base, size, data}, EmptyStack{}}:
      S.Good{S.View{0n, size, data}}
    case Push{Region{base, at, size, data}, EmptyStack{}}:
      S.Good{S.View{at, size, data}}
    # The second declared result is at the top of the operand stack.
    case Push{Flag{b}, Push{Shifted64{x,n}, EmptyStack{}}}:
      S.Good{S.Pair{S.Word{shifted_value(x,n)},S.Bit{b}}}
    case Push{Long{b}, Push{Long{a}, EmptyStack{}}}:
      S.Good{S.Pair{S.Word{a},S.Word{b}}}
    # A missing lookup leaves its negative sentinel below the ordinal.
    case Push{Long{b}, Push{Limit{negative,bits}, EmptyStack{}}}:
      S.Good{S.Pair{S.Limit{negative,bits},S.Word{b}}}
    case Push{Long{i}, Push{view, EmptyStack{}}}:
      product(view, Long{i})
    case Push{Limit{negative, bits}, EmptyStack{}}:
      S.boundary(negative, bits)
    case Push{Pattern{xs}, EmptyStack{}}:
      S.Good{S.Flags{xs}}
    case Push{AllOnes32{}, EmptyStack{}}:
      S.Good{S.Flags{B.expand([127n,127n,127n,127n,15n],32n)}}
    case Push{Power{bits}, EmptyStack{}}:
      S.power(bits)
    case Push{Float64{x}, EmptyStack{}}:
      S.f64(x)
    case Push{Long{x}, EmptyStack{}}:
      S.word(x)
    case Push{Shifted64{x,n}, EmptyStack{}}:
      S.word(shifted_value(x,n))
    case Push{Offset{x}, EmptyStack{}}:
      S.word(B.low(32n,x))
    case Push{Signed8{x}, EmptyStack{}}:
      S.i8(x)
    case Push{Signed16{x}, EmptyStack{}}:
      S.i16(x)
    case Push{Half{x}, EmptyStack{}}:
      S.word(x)
    case Push{Extended{x}, EmptyStack{}}:
      S.word(x)
    case Push{Full32{x}, EmptyStack{}}:
      S.word(x)
    case Push{Small{x}, EmptyStack{}}:
      S.word(x)
    case Push{Flag{b}, EmptyStack{}}:
      S.bit(b)
    case Push{Flag{b}, Push{Pattern{+xs}, EmptyStack{}}}:
      Bool.pick(S.Value,Nat.is_eq(B.width(xs),32n),
        S.Good{S.Pair{S.Flags{xs}, S.Bit{b}}},S.Fault{})
    case Push{Flag{b}, Push{Offset{x}, EmptyStack{}}}:
      S.Good{S.Pair{S.Word{B.low(32n,x)}, S.Bit{b}}}
    case Push{Flag{b}, Push{Region{ptr, at, n, data}, EmptyStack{}}}:
      S.Good{S.Pair{S.View{at, n, data}, S.Bit{b}}}
    case Push{Flag{b}, Push{Float32{x}, EmptyStack{}}}:
      S.Good{S.Pair{S.Float{32n, x}, S.Bit{b}}}
    case Push{Flag{b}, Push{Float64{x}, EmptyStack{}}}:
      S.Good{S.Pair{S.Float{64n, x}, S.Bit{b}}}
    case Push{Flag{b}, Push{Signed16{x}, EmptyStack{}}}:
      S.Good{S.Pair{S.Int{16n, x}, S.Bit{b}}}
    case Push{Flag{b}, Push{Half{x}, EmptyStack{}}}:
      S.Good{S.Pair{S.Word{x}, S.Bit{b}}}
    case Push{Flag{b}, Push{Full32{x}, EmptyStack{}}}:
      S.Good{S.Pair{S.Word{x}, S.Bit{b}}}
    case Push{Flag{b}, Push{Long{x}, EmptyStack{}}}:
      S.Good{S.Pair{S.Word{x}, S.Bit{b}}}
    case Push{Flag{b}, Push{Extended{x}, EmptyStack{}}}:
      S.Good{S.Pair{S.Word{x}, S.Bit{b}}}
    case Push{Flag{b}, Push{Signed8{x}, EmptyStack{}}}:
      S.Good{S.Pair{S.Int{8n, x}, S.Bit{b}}}
    case Push{Flag{b}, Push{Small{x}, EmptyStack{}}}:
      S.Good{S.Pair{S.Word{x}, S.Bit{b}}}
    case Push{Flag{b}, Push{Flag{False{}}, EmptyStack{}}}:
      S.Good{S.Pair{S.Word{0n}, S.Bit{b}}}
    case Push{Flag{b}, Push{Flag{True{}}, EmptyStack{}}}:
      S.Good{S.Pair{S.Word{1n}, S.Bit{b}}}
    case _:
      S.Fault{}

# A returned address must be the incoming destination itself. Unwritten
# fields have Unknown values, which product rejects.
def indirect(stack: Stack, +out: Locals) -> S.Value:
  match stack:
    case Push{Dest{addr, 0n}, EmptyStack{}}:
      product(get(out, 0n), get(out, 8n))
    case Push{Flag{b}, Push{Dest{addr, 0n}, EmptyStack{}}}:
      S.apply(~S.pair, product(get(out, 0n), get(out, 8n)), S.bit(b))
    case _:
      S.Fault{}

def appended(index: Slot, rows: List<&2,List<&2,Nat>>) -> S.Value:
  match index:
    case SavedLength{idx,i}: S.Good{S.Pair{S.Word{idx},S.Table{rows}}}
    case Long{idx}: S.Good{S.Pair{S.Word{idx},S.Table{rows}}}
    case _: S.Fault{}

# Select the output representation before looking inside its prefix.
# An arbitrary byte prefix need not reduce to a list constructor.
def observe_write(image: Slot, prefix: List<&2,Nat>, suffix: List<&2,Nat>, length: Nat, cursor: Nat, spare: Nat) -> S.Value:
  match image prefix suffix length cursor:
    case Building{stride,1n,layout,cols,xs,Nil{},False{},Nil{}} Nil{} Nil{} 0n 0n:
      S.table(xs)
    case Building{stride,1n,layout,cols,xs,Nil{},False{},row <> Nil{}} Nil{} Nil{} 1n +pos:
      ok = Bool.and(Nat.is_eq(pos,spare),Nat.is_eq(pos,stride))
      S.choose(S.bit(ok),S.table(S.extend_cells(xs,row)),S.Fault{})
    case Building{_,_,_,_,_,_,_,_} _ _ _ _: S.Fault{}
    case _ xs +ys n pos:
      ok = Bool.and(Nat.is_eq(n,S.count(ys)),Nat.is_eq(pos,S.count(ys)))
      S.choose(S.bit(ok),S.Good{S.Buffer{xs,ys}},S.Fault{})

# The reservation is the maximum over returning branches. Count the
# completed rows without evaluating the individual cell payloads.
def publications(added: List<&2,List<&2,S.Cell>>) -> Nat:
  match added:
    case Nil{}: 0n
    case h <> t: 1n+publications(t)

def complete_batch(+n: Nat, +limit: Nat, +stride: Nat, count: Nat, cursor: Nat, cap: Nat) -> Bool:
  full = Bool.and(Nat.is_eq(cap,Nat.mul(limit,stride)),Nat.is_eq(cursor,Nat.mul(n,stride)))
  used = Bool.and(Nat.is_lt(0n,n),Bool.and(Nat.is_le(n,limit),Nat.is_eq(n,count)))
  Bool.and(full,used)

# Decode an ABI result only when the original global has been restored.
def observe(f: Flow) -> S.Value:
  match f:
    case Run{ls,EmptyStack{},Revising{Saved{},rows,0n,Unknown{}}}: S.table(rows)
    case Run{ls,EmptyStack{},Linking{st,fields,rows,edit}}: link_result(st,fields,rows,edit)
    case Run{ls,Push{idx,EmptyStack{}},Writing{Saved{},Nil{},Nil{},n,cursor,cap,Area{0n,mem,Building{stride,limit,layout,cols,xs,Nil{},False{},+added}}}}:
      exact = complete_batch(n,limit,stride,publications(added),cursor,cap)
      S.choose(S.bit(exact),appended(idx,materialized_rows(added,xs)),S.Fault{})
    case Run{ls, EmptyStack{}, Editing{Saved{}, fields}}:
      snapshot(fields)
    # An i64& cell is the only field, with Position marking its end. The
    # returned values are paired with the word it holds on this exit.
    case Run{ls, stack, Editing{Saved{}, Entry{0n, 0n, v, Position{}}}}:
      S.apply(~S.pair, result(stack), scalar(v))
    case Run{ls, EmptyStack{}, Writing{Saved{}, prefix, suffix, length, cursor, spare, Area{0n, bytes, image}}}:
      observe_write(image,prefix,suffix,length,cursor,spare)
    case Run{ls, stack, Returning{Plain{Saved{}}, out, scratch, 0n}}:
      indirect(stack, out)
    case Run{ls, stack, Returning{Borrowed{Saved{}, data, pos}, out, scratch, 0n}}:
      S.apply(~S.pair, indirect(stack, out), S.cursor(data, pos))
    case Run{ls,EmptyStack{},FinalAppend{Saved{},0n,value}}: value
    case Run{ls, stack, Plain{Saved{}}}:
      result(stack)
    case Run{ls, stack, Borrowed{Saved{}, data, pos}}:
      S.apply(~S.pair, result(stack), S.cursor(data, pos))
    case Fork{b, y, n}:
      S.choose(S.bit(b), observe(y), observe(n))
    case _:
      S.Fault{}

# An integer writer called with the exclusive output reference can
# use its own ten-byte reservation. The loop selects a calling convention,
# never a result. The entire linked body still runs in the machine.
def looping(code: Code) -> Bool:
  match code:
    case End{}:
      False{}
    case Loop{body,tail}:
      True{}
    case Block{inner,tail}:
      Bool.or(looping(inner),looping(tail))
    case IfVoid{yes,tail}:
      Bool.or(looping(yes),looping(tail))
    case IfElse{yes,no,tail}:
      Bool.or(looping(yes),Bool.or(looping(no),looping(tail)))
    case If32{yes,no,tail}:
      Bool.or(looping(yes),Bool.or(looping(no),looping(tail)))
    case If64{yes,no,tail}:
      Bool.or(looping(yes),Bool.or(looping(no),looping(tail)))
    case Step{i,tail}:
      looping(tail)
    case Call{i,n,callee,tail}:
      looping(tail)

type Invocation is Data:
  Ordinary{entry: Flow}
  Segment{entry: Flow, prefix: List<&2,Nat>, suffix: List<&2,Nat>, length: Nat, cursor: Nat, spare: Nat, top: Nat}

def subframe(ptr: Nat, x: Nat, state: State, base: Locals) -> Invocation:
  match state:
    case Writing{Saved{},xs,ys,i,j,cap,Area{top,bytes,Unknown{}}}:
      +out : Slot = Output{ptr,Nil{},10n,Unknown{}}
      ls : Locals = SetAt{1n,Wide{B.low(64n,x)},SetAt{0n,out,base}}
      Segment{Run{ls,EmptyStack{},initial(out)},xs,ys,i,j,cap,top}
    case _:
      Ordinary{Trap{}}

def writer_call(loop: Bool, ptr: Nat, out: Slot, x: Nat, state: State, base: Locals) -> Invocation:
  match loop:
    case True{}:
      subframe(ptr,x,state,base)
    case False{}:
      Ordinary{enter(2n,Push{Wide{x},Push{out,EmptyStack{}}},base,state)}

# A callee that receives a part of an input array beside the record that
# it updates. The part was checked against the array when it was packed,
# so the callee sees only those bytes, at the address where they start.
# The record's address stays the same, and its layout comes with the
# current fields, as it does when a function is entered from outside.
def part_call(part: Slot, owner: Nat, initial: Slot, state: State, base: Locals) -> Flow:
  match state:
    case Editing{sp,+fields}:
      Run{SetAt{1n,part,SetAt{0n,Mutable{owner,0n,fields},base}},EmptyStack{},Editing{sp,fields}}
    case other:
      Run{SetAt{1n,part,SetAt{0n,Mutable{owner,0n,initial},base}},EmptyStack{},other}

def invoke(body: Code, +arity: Nat, +stack: Stack, state: State, base: Locals) -> Invocation:
  match arity stack:
    case 2n Push{Region{ptr,+at,+n,data},Push{Mutable{owner,0n,fields},rest}}:
      Ordinary{part_call(Packed{Nat.add(ptr,at),n,S.take_bytes(n,S.drop_bytes(at,data))},owner,fields,state,base)}
    case 2n Push{Long{x},Push{Output{+ptr,xs,n,image},rest}}:
      writer_call(looping(body),ptr,Output{ptr,xs,n,image},x,state,base)
    case 2n Push{Wide{x},Push{Output{+ptr,xs,n,image},rest}}:
      writer_call(looping(body),ptr,Output{ptr,xs,n,image},x,state,base)
    case a s:
      Ordinary{enter(a,s,base,state)}

def intact(result: S.Value) -> Bool:
  match result:
    case S.Good{S.Buffer{Nil{},more}}:
      Nat.is_le(S.count(more),10n)
    case _:
      False{}

def emitted(result: S.Value) -> List<&2,Nat>:
  match result:
    case S.Good{S.Buffer{prefix,more}}:
      more
    case _:
      Nil{}

# Frame offsets in a segment start at the incoming scratch pointer.
# Every allocation and every new frame address must fit the remaining
# part of the same region. Ordinary calls keep the caller's coordinates.
def unallocated(invocation: Invocation, budget: Nat) -> Nat:
  match invocation:
    case Ordinary{entry}:
      budget
    case Segment{entry,xs,ys,i,j,cap,top}:
      Nat.sub(budget,top)

# The caller must have published both counters before transferring
# control. observe checks them again relative to the callee's start.
# Only a successful invocation can expose the enlarged suffix. Drop
# temporary stack contents because the callee can have reused them.
def reserved(i: Nat, j: Nat, +size: Nat, cap: Nat) -> Bool:
  Bool.and(Nat.is_eq(i,size),Bool.and(Nat.is_eq(j,size),Nat.is_le(Nat.add(size,10n),cap)))

def merge(+result: S.Value, ls: Locals, +xs: List<&2,Nat>, +ys: List<&2,Nat>,
          i: Nat, j: Nat, +cap: Nat, top: Nat) -> Flow:
  ok = Bool.and(reserved(i,j,S.count(ys),cap),intact(result))
  +next = S.concat(ys,emitted(result))
  +size = S.count(next)
  state : State = Writing{Saved{},xs,next,size,size,cap,Area{top,BaseLocals{},Unknown{}}}
  Fork{ok,Run{ls,EmptyStack{},state},Trap{}}

def return_to(invocation: Invocation, result: Flow, ls: Locals) -> Flow:
  match invocation:
    case Ordinary{entry}:
      resume(result,ls)
    case Segment{entry,xs,ys,i,j,cap,top}:
      merge(observe(result),ls,xs,ys,i,j,cap,top)

# Wait for the segment budget before entering its body. Both arms
# execute the original instructions. A proof with a symbolic budget
# can reason about all caller paths without expanding every callee.
def buffered(fuel: Nat, entry: Flow) -> Flow:
  match fuel:
    case 0n:
      entry
    case 1n+n:
      entry

def call_entry(action: Invocation, fuel: Nat) -> Flow:
  match action:
    case Segment{entry,xs,ys,i,j,cap,top}:
      buffered(fuel,entry)
    case Ordinary{entry}:
      entry

# An inlined helper uses the caller budget. A separate segment has
# its own budget. In run both budgets are ten rounds.
def call_limit(action: Invocation, caller: Nat, segment: Nat) -> Nat:
  match action:
    case Segment{entry,xs,ys,i,j,cap,top}:
      segment
    case Ordinary{entry}:
      caller

def dispatch_by(~block: Code -> Code -> Locals -> Stack -> State -> Flow -> Flow,
                ~advance: Instr -> Stack -> Locals -> State -> Nat -> Nat -> Flow,
          ~handle: Code -> Locals -> State -> Flow -> Nat -> Nat -> Flow,
          ~after: Code -> Nat -> Stack -> State -> Locals -> Nat -> Flow -> Flow,
          +code: Code, f: Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat) -> Flow:
  match code f:
    case End{} x:
      x
    case c Fork{b, l, r}:
      Fork{b, dispatch_by(~block,~advance,~handle,~after, c, l, m, limit, inner, budget), dispatch_by(~block,~advance,~handle,~after, c, r, m, limit, inner, budget)}
    case _ Jump{d, ls, state}:
      Jump{d, ls, state}
    case _ Exited{x, state}:
      Exited{x, state}
    case Step{i, tail} Run{ls, s, state}:
      dispatch_by(~block,~advance,~handle,~after, tail, advance(i, s, ls, state, m, budget), m, limit, inner, budget)
    case Block{+body, +tail} Run{+ls, +saved, +state}:
      inside = dispatch_by(~block,~advance,~handle,~after,body,Run{ls,EmptyStack{},state},m,limit,inner,budget)
      rest = dispatch_by(~block,~advance,~handle,~after,tail,restore(saved,leave(inside)),m,limit,inner,budget)
      block(body,tail,ls,saved,state,rest)
    case Loop{+body, tail} Run{+ls, EmptyStack{}, +state}:
      first = dispatch_by(~block,~advance,~handle,~after, body, Run{ls, EmptyStack{}, state}, m, limit, inner, budget)
      dispatch_by(~block,~advance,~handle,~after, tail, handle(body, ls, state, first, m, limit), m, limit, inner, budget)
    case Call{index, +arity, +body, tail} Run{+ls, +stack, +state}:
      +context = invoke(body, arity, stack, state, shared(ls))
      called = dispatch_by(~block,~advance,~handle,~after, body, call_entry(context,inner), m,
                       call_limit(context,limit,inner), inner, unallocated(context,budget))
      normal = restore(pending(arity, stack), return_to(context, called, ls))
      dispatch_by(~block,~advance,~handle,~after,tail,after(body,arity,stack,state,ls,m,normal),m,limit,inner,budget)
    case IfVoid{yes, tail} Run{ls, Push{Flag{b}, saved}, state}:
      +state : Flow = Run{ls, EmptyStack{}, state}
      dispatch_by(~block,~advance,~handle,~after, tail, restore(saved, leave(Fork{b, dispatch_by(~block,~advance,~handle,~after, yes, state, m, limit, inner, budget), state})), m, limit, inner, budget)
    case IfElse{yes, no, tail} Run{ls, Push{Flag{b}, saved}, state}:
      # Each arm has an empty input/output stack and one label.
      # Restore the enclosing operands only on normal completion.
      +start : Flow = Run{ls, EmptyStack{}, state}
      paths : Flow = Fork{b,dispatch_by(~block,~advance,~handle,~after,yes,start,m,limit,inner,budget),
                            dispatch_by(~block,~advance,~handle,~after,no,start,m,limit,inner,budget)}
      dispatch_by(~block,~advance,~handle,~after,tail,restore(saved,leave(paths)),m,limit,inner,budget)
    case If64{yes, no, tail} Run{ls, Push{Flag{b}, s}, state}:
      +state : Flow = Run{ls, s, state}
      paths : Flow = Fork{b, dispatch_by(~block,~advance,~handle,~after, yes, state, m, limit, inner, budget), dispatch_by(~block,~advance,~handle,~after, no, state, m, limit, inner, budget)}
      dispatch_by(~block,~advance,~handle,~after, tail, leave(paths), m, limit, inner, budget)
    case If32{yes, no, tail} Run{ls, Push{Flag{b}, s}, state}:
      +state : Flow = Run{ls, s, state}
      paths : Flow = Fork{b, dispatch_by(~block,~advance,~handle,~after, yes, state, m, limit, inner, budget), dispatch_by(~block,~advance,~handle,~after, no, state, m, limit, inner, budget)}
      dispatch_by(~block,~advance,~handle,~after, tail, leave(paths), m, limit, inner, budget)
    case _ _:
      Trap{}

def ordinary_block(body: Code,tail: Code,ls: Locals,saved: Stack,state: State,normal: Flow) -> Flow:
  normal

def dispatch(~advance: Instr -> Stack -> Locals -> State -> Nat -> Nat -> Flow,
          ~handle: Code -> Locals -> State -> Flow -> Nat -> Nat -> Flow,
          ~after: Code -> Nat -> Stack -> State -> Locals -> Nat -> Flow -> Flow,
          +code: Code, f: Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat) -> Flow:
  dispatch_by(~ordinary_block,~advance,~handle,~after,code,f,m,limit,inner,budget)

def ordinary_call(body: Code, arity: Nat, stack: Stack, state: State, ls: Locals, m: Nat, normal: Flow) -> Flow:
  normal

def drive(~advance: Instr -> Stack -> Locals -> State -> Nat -> Nat -> Flow,
          ~handle: Code -> Locals -> State -> Flow -> Nat -> Nat -> Flow,
            +code: Code, f: Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat) -> Flow:
  dispatch(~advance,~handle,~ordinary_call,code,f,m,limit,inner,budget)

def machine(~handle: Code -> Locals -> State -> Flow -> Nat -> Nat -> Flow,
            +code: Code, f: Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat) -> Flow:
  drive(~advance_step,~handle,code,f,m,limit,inner,budget)

def nested(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  loop_result(body,ls,state,first)

# Bring the leading argument, the frame temporary and the first local
# read by the body to the front of the lookup chain. LebMachine.visible
# proves that these writes of the current values preserve every lookup.
def refresh(+key: Nat, +ls: Locals) -> Locals:
  SetAt{key,get(ls,key),ls}

def first_local(body: Code) -> Nat:
  match body:
    case Block{Step{Get{i}, tail}, rest}:
      i
    case Step{Get{i}, tail}:
      i
    case _:
      0n

def window(body: Code, ls: Locals) -> Locals:
  refresh(first_local(body),refresh(2n,refresh(0n,ls)))

# A uniform view for slice loops. Repeating the current values of the
# first few locals makes the next iteration independent of the depth of
# the assignment history. Higher indices are still read from that history.
def prefix(n: Nat, +ls: Locals) -> Locals:
  match n:
    case 0n:
      ls
    case 1n+i:
      +i = i
      SetAt{i,get(ls,i),prefix(i,ls)}

# Include both the limit and the first load's base in the locals
# normalized across a counted byte loop. All other slots are inherited.
def counted_prefix(+j: Nat, +base: Nat) -> Nat:
  +high = Bool.pick(Nat,Nat.is_lt(j,base),base,j)
  Bool.pick(Nat,Nat.is_lt(high,9n),9n,1n+high)

# A table read often assigns its first temporary with local.tee.
# Refresh the preceding locals so the loop invariant can name a high
# stack pointer and saved alias flag. Calls have separate locals, so
# follow only the caller's straight-line code up to that first tee.
def read_prefix(ops: Code) -> Nat:
  match ops:
    case Step{Tee{+j},tail}: Bool.pick(Nat,Nat.is_lt(j,9n),9n,j)
    case Step{_,tail}: read_prefix(tail)
    case Call{_,_,_,tail}: read_prefix(tail)
    case _: 9n

# A loop that joins several loads keeps the length and the data address
# above its temporaries. Find the highest local that a trip reads.
def highest(ops: Code, +top: Nat) -> Nat:
  match ops:
    case Step{Get{+i},tail}: highest(tail,Bool.pick(Nat,Nat.is_lt(top,i),i,top))
    case Step{_,tail}: highest(tail,top)
    case Call{_,_,_,tail}: highest(tail,top)
    case Block{_,tail}: highest(tail,top)
    case IfVoid{_,tail}: highest(tail,top)
    case _: top

# A loop that folds each byte into an accumulator reads it before the
# bounds check of the load.
def folding(ops: Code, +n: Nat) -> Nat:
  match ops:
    case Step{BrIf{1n},Step{Get{a},Step{Get{i},Step{Get{j},Step{Ge64{},rest}}}}}: 1n+highest(rest,n)
    case _: n

def resume_locals(body: Code, ls: Locals) -> Locals:
  match body:
    # A traversal by whole blocks compares its cursor with the last start
    # of a block.
    case Step{Get{i},Step{Get{+j},Step{GtS64{},Step{BrIf{1n},+ops}}}}:
      +ls = ls
      Bool.pick(Locals,Nat.is_lt(j,9n),window(Step{Get{i},Step{Get{j},Step{GtS64{},Step{BrIf{1n},ops}}}},ls),
        prefix(1n+highest(ops,j),ls))
    # The copies made by an inlined type query are above local eight.
    case Step{Get{i},Step{Set{j},Step{Get{k},Step{Set{r},Step{ReadAliases{},ops}}}}}:
      prefix(14n,ls)
    # A row iterator refreshes its header before comparing two
    # counters. This prefix also covers the owner and copy address.
    case Step{Get{i},Step{Small32{off},Step{Add32{},ops}}}:
      prefix(12n,ls)
    case Step{Get{+i},Step{Get{+j},Step{GeS64{},ops}}}:
      # A second slice bound can occupy the local after the limit.
      prefix(folding(ops,counted_prefix(i,1n+j)),ls)
    case Step{Get{i},Step{False32{},Step{LtS32{},ops}}}:
      prefix(9n,ls)
    case Step{Get{i},Step{Large32{size},Call{index,2n,resolver,tail}}}:
      prefix(8n,ls)
    # An i64 cursor is reloaded before any temporary is read.
    case Step{Get{i},Step{Small32{size},Call{index,2n,resolver,tail}}}:
      prefix(9n,ls)
    # After inlining a walk, the owner used by the first load can be
    # outside the low locals. Backedge.prefix_preserves covers any size.
    case Step{Get{i},Step{Const64{0n},Step{LtS64{},Step{BrIf{1n},Block{Step{Get{+j},body},tail}}}}}:
      prefix(Bool.pick(Nat,Nat.is_lt(j,9n),9n,1n+j),ls)
    case Step{Get{i},Step{Const64{0n},Step{LtS64{},Step{BrIf{1n},Step{Get{base},ops}}}}}:
      prefix(read_prefix(ops),ls)
    case Step{Get{i},Step{Const64{0n},Step{LtS64{},ops}}}:
      prefix(9n,ls)
    case Step{Get{i},Step{Const64{0n},Step{GeS64{},ops}}}:
      prefix(9n,ls)
    case Step{Get{i},Step{Const64{0n},Step{GtS64{},ops}}}:
      prefix(9n,ls)
    case Step{Get{i},Step{Const64{0n},Step{LeS64{},ops}}}:
      prefix(9n,ls)
    # The signed form keeps the store address and the rest of the value.
    case Step{Get{+i},Step{True32{},Step{Sub32{},ops}}}:
      prefix(12n,ls)
    # A digit loop tests its remaining value. Every other local it
    # carries, such as the position and the array base, is lower.
    case Step{Get{+i},Step{Const64{0n},Step{Le64{},ops}}}:
      prefix(1n+i,ls)
    case Step{Get{i},Step{Get{+j},Step{Ge64{},Step{BrIf{1n},
         Step{Get{+base},Step{Get{k},Step{Wrap64{},ops}}}}}}}:
      prefix(counted_prefix(j,base),ls)
    case Step{Get{i},Step{Get{+j},Step{Ge64{},ops}}}:
      prefix(Bool.pick(Nat,Nat.is_lt(j,9n),9n,1n+j),ls)
    case other:
      window(other,ls)

def iteration(body: Code, ls: Locals, state: State, m: Nat) -> Flow:
  # A repeated pass can use existing initialized scratch, but it
  # cannot allocate a fresh frame or advance the scratch pointer.
  machine(~nested,body,Run{ls,EmptyStack{},state},m,0n,0n,0n)

# Keep the next iteration suspended while proving one step at a
# symbolic remaining budget. Both cases execute the identical body.
def scheduled(remaining: Nat, body: Code, ls: Locals, state: State, m: Nat) -> Flow:
  match remaining:
    case 0n:
      iteration(body,ls,state,m)
    case 1n+n:
      iteration(body,ls,state,m)

# Re-execute the exact quoted body on each branch to the loop header.
# Only this edge consumes budget. A deeper branch exits the loop, and
# the enclosing block consumes its own label separately.
def rounds_by(~turn: Nat -> Code -> Locals -> State -> Nat -> Flow,+fuel: Nat, +body: Code, f: Flow, +m: Nat) -> Flow:
  match fuel f:
    case k Fork{b, yes, no}:
      +k : Nat = k
      Fork{b,rounds_by(~turn,k,body,yes,m),rounds_by(~turn,k,body,no,m)}
    case 0n Jump{0n, ls, state}:
      Trap{}
    case 1n+n Jump{0n, ls, state}:
      +n = n
      rounds_by(~turn,n,body,turn(n,body,resume_locals(body,ls),state,m),m)
    case _ Jump{1n+d, ls, state}:
      Jump{d,ls,state}
    case _ other:
      other

def rounds(fuel: Nat, body: Code, f: Flow, m: Nat) -> Flow:
  rounds_by(~scheduled,fuel,body,f,m)

# An unsigned counter loop may enter once for each element and
# once more to test for completion. An extra backedge still traps.
def counted(bound: Slot, counter: Nat, initial: Slot, body: Code, ls: Locals, state: State, m: Nat) -> Flow:
  match bound initial:
    case Long{n} _:
      rounds(1n+n,body,Jump{0n,ls,state},m)
    # A subslice exposes a packed u32 length. Refine the counter
    # only when the actual local starts at zero. Every increment
    # still checks the bound before preserving the Index tag.
    case Length{+n} Long{0n}:
      frame : Locals = SetAt{counter,Index{0n,n},ls}
      rounds(1n+n,body,Jump{0n,frame,state},m)
    case _ _:
      Trap{}

# Packed subviews and signed i64 ranges share the same first
# three instructions. A tagged packed width keeps the NUL scanner's
# existing iteration semantics. Only a plain word uses the row budget.
def signed_rounds(bound: Slot, body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match bound:
    case Long{n}: rounds(limit,body,Jump{0n,ls,state},m)
    case _: loop_result(body,ls,state,first)

def block_rounds(low: Bool, bound: Nat, body: Code, +ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match low:
    case True{}: loop_result(body,ls,state,first)
    case False{}: signed_rounds(get(ls,bound),body,ls,state,first,m,limit)

# With the alias head (global 11) clear the inner br_if exits both
# loops and the block. The function returns its original address.
def empty_resolver(body: Code) -> Bool:
  match body:
    case Block{Loop{Step{ReadAliases{},Step{Set{2n},Loop{Step{Get{2n},Step{Eqz32{},Step{BrIf{2n},rest}}},End{}}}},End{}},Step{Get{0n},End{}}}: True{}
    case _: False{}

# These are the emitted counted byte initializers. After n iterations
# the counter equals n, the last store address is base+n-1, and
# the value temporary still contains zero. Only the empty alias path
# through the pointer resolver can reach the stores here. The indices
# name the counter, store address and value temporary of each loop.
def fill_repeat(+counter: Nat,+address: Nat,+temporary: Nat,ls: Locals,ok: Bool,i: Slot,limit: Slot,value: Slot,start: Slot,state: State) -> Flow:
  match ok i limit value start state:
    case True{} Flag{False{}} Offset{1n+(+n)} Flag{False{}} Frame{+base}
         Writing{sp,buf,ys,len,pos,cap,Area{+top,mem,Unknown{}}}:
      +last : Nat = Nat.add(n,base)
      done : Locals = SetAt{counter,Offset{1n+n},SetAt{temporary,Flag{False{}},SetAt{address,Frame{last},ls}}}
      area : Workspace = Area{top,put_bytes(zeros(1n+n),base,mem),Unknown{}}
      Fork{Nat.is_lt(last,top),Jump{0n,done,Writing{sp,buf,ys,len,pos,cap,area}},Trap{}}
    case _ _ _ _ _ _: Trap{}

def span_rounds(bound: Slot,code: Code,ls: Locals,state: State,first: Flow,m: Nat) -> Flow:
  match bound state:
    case Offset{+n} WordFrame{sp,+top,rows}:
      start : Flow = Jump{0n,ls,WordFrame{sp,top,rows}}
      Fork{Nat.is_le(Nat.mul(n,8n),top),rounds(1n+n,code,start,m),Trap{}}
    case _ st: loop_result(code,ls,st,first)

def bounded(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match body:
    case Step{Get{11n},Step{Get{9n},Step{Ge32{},Step{BrIf{1n},Step{Get{8n},
         Step{Get{11n},Step{True32{},Step{Mul32{},Step{Add32{},Step{Set{12n},
         Step{Get{10n},Step{Set{13n},Step{Get{12n},Step{True32{},Call{index1,2n,resolver1,
         Step{Get{13n},Step{StoreByte{},Step{Get{11n},Step{True32{},Step{Add32{},
         Step{Set{11n},Step{Br{0n},End{}}}}}}}}}}}}}}}}}}}}}}}:
      +ls = ls
      fill_repeat(11n,12n,13n,ls,empty_resolver(resolver1),get(ls,11n),get(ls,9n),get(ls,10n),get(ls,8n),state)
    case Step{Get{8n},Step{Get{6n},Step{Ge32{},Step{BrIf{1n},Step{Get{5n},
         Step{Get{8n},Step{True32{},Step{Mul32{},Step{Add32{},Step{Set{9n},
         Step{Get{7n},Step{Set{10n},Step{Get{9n},Step{True32{},Call{index1,2n,resolver1,
         Step{Get{10n},Step{StoreByte{},Step{Get{8n},Step{True32{},Step{Add32{},
         Step{Set{8n},Step{Br{0n},End{}}}}}}}}}}}}}}}}}}}}}}}:
      +ls = ls
      fill_repeat(8n,9n,10n,ls,empty_resolver(resolver1),get(ls,8n),get(ls,6n),get(ls,7n),get(ls,5n),state)
    case Step{Get{i},Step{Get{+j},Step{Ge32{},Step{BrIf{1n},ops}}}}:
      +ls = ls
      code : Code = Step{Get{i},Step{Get{j},Step{Ge32{},Step{BrIf{1n},ops}}}}
      span_rounds(get(ls,j),code,ls,state,first,m)
    # A signed range may start away from zero or have a negative
    # bound. Use the actual table budget and execute both comparisons.
    case Step{Get{i},Step{Get{+j},Step{GeS64{},ops}}}:
      +ls = ls
      signed_rounds(get(ls,j),Step{Get{i},Step{Get{j},Step{GeS64{},ops}}},ls,state,first,m,limit)
    # A traversal by whole blocks keeps its last start above the low
    # locals, as in resume_locals.
    case Step{Get{i},Step{Get{+j},Step{GtS64{},Step{BrIf{1n},ops}}}}:
      block_rounds(Nat.is_lt(j,9n),j,Step{Get{i},Step{Get{j},Step{GtS64{},Step{BrIf{1n},ops}}}},ls,state,first,m,limit)
    case Step{Get{+i},Step{Get{+j},Step{Ge64{},ops}}}:
      +ls = ls
      counted(get(ls,j),i,get(ls,i),Step{Get{i},Step{Get{j},Step{Ge64{},ops}}},ls,state,m)
    # A probe starts by resolving a borrowed record on every visit.
    # Preserve the whole instruction sequence and charge every backedge.
    case Step{Get{i},Step{Large32{size},Call{index,2n,resolver,tail}}}:
      rounds(limit,Step{Get{i},Step{Large32{size},Call{index,2n,resolver,tail}}},Jump{0n,ls,state},m)
    # The same for a loop that starts by loading its i64 cursor.
    case Step{Get{i},Step{Small32{size},Call{index,2n,resolver,tail}}}:
      rounds(limit,Step{Get{i},Step{Small32{size},Call{index,2n,resolver,tail}}},Jump{0n,ls,state},m)
    # An unsigned word has at most twenty decimal digits, and the
    # last turn only leaves the loop. The usual ten rounds are raised
    # to those 21. Any further backedge traps.
    case Step{Get{i},Step{Const64{0n},Step{Le64{},rest}}}:
      rounds(Nat.add(limit,11n),Step{Get{i},Step{Const64{0n},Step{Le64{},rest}}},Jump{0n,ls,state},m)
    # The signed form stores before it tests, so 20 rounds would do.
    case Step{Get{i},Step{True32{},Step{Sub32{},rest}}}:
      rounds(Nat.add(limit,11n),Step{Get{i},Step{True32{},Step{Sub32{},rest}}},Jump{0n,ls,state},m)
    case Step{Get{i},Step{Const64{mask},rest}}:
      rounds(limit,Step{Get{i},Step{Const64{mask},rest}},Jump{0n,ls,state},m)
    case Step{Get{i},Step{False32{},Step{LtS32{},rest}}}:
      rounds(limit,Step{Get{i},Step{False32{},Step{LtS32{},rest}}},Jump{0n,ls,state},m)
    # An inlined type query copies the receiver and cursor first. The
    # caller can store another cursor before taking the backedge.
    case Step{Get{i},Step{Set{j},Step{Get{k},Step{Set{r},Step{ReadAliases{},rest}}}}}:
      rounds(limit,Step{Get{i},Step{Set{j},Step{Get{k},Step{Set{r},Step{ReadAliases{},rest}}}}},Jump{0n,ls,state},m)
    case Block{Step{Get{i},tail},rest}:
      rounds(limit,Block{Step{Get{i},tail},rest},Jump{0n,ls,state},m)
    case other:
      loop_result(other,ls,state,first)

def limited_in(code: Code, f: Flow, m: Nat, +limit: Nat, budget: Nat) -> Flow:
  machine(~bounded,code,f,m,limit,limit,budget)

def limited(code: Code, f: Flow, m: Nat, limit: Nat) -> Flow:
  limited_in(code,f,m,limit,scratch())

def exec(code: Code, f: Flow, m: Nat) -> Flow:
  limited(code,f,m,10n)

def run_in(code: Code, +ls: Locals, m: Nat, limit: Nat, budget: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe(limited_in(code,start,m,limit,budget))

def run_buffered(code: Code, +ls: Locals, m: Nat, +limit: Nat, budget: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe(limited_in(code,buffered(limit,start),m,limit,budget))

def run_segments(+code: Code, +ls: Locals, m: Nat, limit: Nat, inner: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe(machine(~bounded,code,start,m,limit,inner,allowance(code)))

def run_with(code: Code, locals: Locals, m: Nat, limit: Nat) -> S.Value:
  +code = code
  run_in(code,locals,m,limit,allowance(code))

# A predicate evaluated below a copied record cannot borrow the
# enclosing frame. Inspect both arms and direct callees, even if an
# argument would short circuit one of them. A normal return must also
# restore the incoming stack pointer (checked by observe).
# Only the element visitor handles a scratch store. No called function
# or nested loop inherits permission to write the visitor's frame.
def read_steps(code: Code, +scratch: Bool) -> Bool:
  match code:
    case End{}: True{}
    case Step{ReadFrame{},_}: False{}
    case Step{WriteFrame{},_}: False{}
    case Step{Store32{_},_}: False{}
    case Step{StoreField{_,_},_}: False{}
    case Step{StoreByte{},_}: False{}
    case Step{StoreHalf{},_}: False{}
    case Step{Store64{},_}: False{}
    case Step{StoreBytes64{},next}: Bool.and(scratch,read_steps(next,scratch))
    case Step{StoreBytes32{},_}: False{}
    case Step{StoreF32{},_}: False{}
    case Step{StoreF64{},_}: False{}
    case Step{StoreNext64{},_}: False{}
    case Step{StorePair{},_}: False{}
    case Step{Copy{},_}: False{}
    case Step{AppendText{_,_,_,_,_,_,_,_,_,_,_,_,_},_}: False{}
    case Step{CopyEight{},_}: False{}
    case Step{Fill{},_}: False{}
    case Step{Grow{},_}: False{}
    case Step{Unentered{_},_}: False{}
    case Step{ResetBuckets{},_}: False{}
    case Step{ResetPageStart{},_}: False{}
    case Step{ResetPageEnd{},_}: False{}
    case Step{RestoreMark{},_}: False{}
    case Step{WriteBytes{_},_}: False{}
    case Step{_,next}: read_steps(next,scratch)
    case Block{body,next}: Bool.and(read_steps(body,scratch),read_steps(next,scratch))
    case Loop{body,next}: Bool.and(read_steps(body,False{}),read_steps(next,scratch))
    case IfVoid{body,next}: Bool.and(read_steps(body,scratch),read_steps(next,scratch))
    case If32{yes,no,next}: Bool.and(read_steps(yes,scratch),Bool.and(read_steps(no,scratch),read_steps(next,scratch)))
    case If64{yes,no,next}: Bool.and(read_steps(yes,scratch),Bool.and(read_steps(no,scratch),read_steps(next,scratch)))
    case IfElse{yes,no,next}: Bool.and(read_steps(yes,scratch),Bool.and(read_steps(no,scratch),read_steps(next,scratch)))
    case Call{_,_,body,next}: Bool.and(read_steps(body,False{}),read_steps(next,scratch))

def reads_only(code: Code) -> Bool:
  read_steps(code,False{})

def return_bit(v: S.Value, ls: Locals, state: State) -> Flow:
  match v:
    case S.Good{S.Bit{b}}: Run{ls,Push{Flag{b},EmptyStack{}},state}
    case _: Trap{}

# For a record and two indices, run the complete quoted comparison
# with its own counted loops. The caller retains its locals and the
# snapshot. No frame address or pending operand crosses this boundary.
def predicate_call(body: Code, arity: Nat, stack: Stack, state: State, ls: Locals, m: Nat, normal: Flow) -> Flow:
  match arity stack state:
    case 3n Push{Long{j},Push{Long{i},Push{Record{ptr,0n,fields},EmptyStack{}}}} Copying{Saved{},top,row}:
      +body = body
      +ls = ls
      args : Locals = SetAt{2n,Long{j},SetAt{1n,Long{i},SetAt{0n,Record{ptr,0n,fields},shared(ls)}}}
      Bool.pick(Flow,reads_only(body),
        return_bit(run_with(body,args,m,10n),ls,Copying{Saved{},top,row}),Trap{})
    case _ _ _: normal

def copy_iteration(body: Code, ls: Locals, state: State, m: Nat) -> Flow:
  # Permit offsets within the current frame. No additional space
  # can be allocated, and each load still needs an initialized field.
  match state:
    case Copying{sp,+top,row}:
      start : Flow = Run{ls,EmptyStack{},Copying{sp,top,row}}
      dispatch(~advance_step,~nested,~predicate_call,body,start,m,0n,0n,top)
    case other: iteration(body,ls,other,m)

def copy_step(n: Nat, body: Code, ls: Locals, state: State, m: Nat) -> Flow:
  match n:
    case 0n: copy_iteration(body,ls,state,m)
    case 1n+_: copy_iteration(body,ls,state,m)

def copy_rounds(n: Nat, body: Code, f: Flow, m: Nat) -> Flow:
  rounds_by(~copy_step,n,body,f,m)

def copy_loop(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match body:
    # A copied row may be loaded after refreshing the array header,
    # or after checking and decrementing a reverse cursor.
    case Step{Get{i},Step{Small32{off},Step{Add32{},ops}}}:
      copy_rounds(limit,Step{Get{i},Step{Small32{off},Step{Add32{},ops}}},Jump{0n,ls,state},m)
    case Step{Get{i},Step{Const64{0n},Step{LeS64{},ops}}}:
      copy_rounds(limit,Step{Get{i},Step{Const64{0n},Step{LeS64{},ops}}},Jump{0n,ls,state},m)
    case Step{Get{i},Step{False32{},Step{LtS32{},rest}}}:
      copy_rounds(limit,Step{Get{i},Step{False32{},Step{LtS32{},rest}}},Jump{0n,ls,state},m)
    case other: bounded(other,ls,state,first,m,limit)

def copy_walk(+code: Code, +ls: Locals, m: Nat, +limit: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe(machine(~copy_loop,code,start,m,limit,limit,allowance(code)))

# Follow the quoted instructions, with room for one visit per row
# and a final condition check. Every taken backedge consumes budget.
def run_span(code: Code, locals: Locals, m: Nat, source: Slot) -> S.Value:
  match source:
    case Packed{ptr,n,data}: run_with(code,locals,m,1n+n)
    case Rows{ptr,stride,cols,xs}: run_with(code,locals,m,1n+S.rows(xs))
    case DirectSlice{ptr,n,data}: run_with(code,locals,m,1n+n)
    case _: S.Fault{}

def direct_slice(first: Slot, ls: Locals) -> Locals:
  match first:
    case Packed{ptr,n,data}: SetAt{0n,DirectSlice{ptr,n,data},ls}
    case _: ls

def span(code: Code, +locals: Locals, m: Nat, source: Nat) -> S.Value:
  run_span(code,direct_slice(get(locals,0n),locals),m,get(locals,source))

def walk(code: Code, locals: Locals, m: Nat, table: List<&2,List<&2,Nat>>) -> S.Value:
  match code:
    case Step{ReadFrame{},tail}: copy_walk(Step{ReadFrame{},tail},locals,m,1n+S.rows(table))
    case other: run_with(other,locals,m,1n+S.rows(table))

# A caller can walk several tables, each with its own search. Find the
# table that supplies a loop's links through a borrowed record. The record
# is the one in the frame of this call, so two calls of one function
# with different records use different tables.
def field_at(fields: Slot, +at: Nat) -> Slot:
  match fields:
    case Cell{off,value,rest}: Bool.pick(Slot,Nat.is_eq(off,at),value,field_at(rest,at))
    case _: Unknown{}

def visits_of(table: Slot) -> Nat:
  match table:
    case Header{_,Rows{_,_,_,xs}}: 1n+S.rows(xs)
    case Inline{Rows{_,_,_,xs}}: 1n+S.rows(xs)
    case Rows{_,_,_,xs}: 1n+S.rows(xs)
    case _: 0n

def field_offset(code: Code) -> Nat:
  match code:
    case Step{Small32{k},Step{Add32{},_}}: k
    case Step{Load32{_},_}: 0n
    case Step{Load64{},_}: 0n
    case Step{_,tail}: field_offset(tail)
    case Call{_,_,_,tail}: field_offset(tail)
    case _: 0n

def record_visits(record: Slot, at: Nat) -> Nat:
  match record:
    case Record{_,0n,fields}: visits_of(field_at(fields,at))
    case _: 0n

def either(a: Nat, b: Nat) -> Nat:
  match a:
    case 0n: b
    case 1n+n: 1n+n

# Forget each local that the loop writes. Those can still hold a table
# of an earlier loop when this one starts. The rest never change.
def fixed_locals(code: Code, ls: Locals) -> Locals:
  match code:
    case Step{Set{i},tail}: SetAt{i,Unknown{},fixed_locals(tail,ls)}
    case Step{Tee{i},tail}: SetAt{i,Unknown{},fixed_locals(tail,ls)}
    case Step{_,tail}: fixed_locals(tail,ls)
    case Call{_,_,_,tail}: fixed_locals(tail,ls)
    case Block{body,tail}: fixed_locals(tail,fixed_locals(body,ls))
    case Loop{body,tail}: fixed_locals(tail,fixed_locals(body,ls))
    case IfVoid{yes,tail}: fixed_locals(tail,fixed_locals(yes,ls))
    case IfElse{yes,no,tail}: fixed_locals(tail,fixed_locals(no,fixed_locals(yes,ls)))
    case If32{yes,no,tail}: fixed_locals(tail,fixed_locals(no,fixed_locals(yes,ls)))
    case If64{yes,no,tail}: fixed_locals(tail,fixed_locals(no,fixed_locals(yes,ls)))
    case End{}: ls

# The last table read of a visit loads the next link. A test before it
# may read other tables. No table is found for a loop that reads none.
# Zero then selects the default budget. Any finite budget is sound,
# because a loop that runs out of visits traps and returns no value.
def loop_visits(code: Code, +ls: Locals) -> Nat:
  match code:
    case Step{Get{i},+tail}: either(loop_visits(tail,ls),record_visits(get(ls,i),field_offset(tail)))
    case Step{_,tail}: loop_visits(tail,ls)
    case Call{_,_,_,tail}: loop_visits(tail,ls)
    case Block{body,tail}: either(loop_visits(tail,ls),loop_visits(body,ls))
    case Loop{body,tail}: either(loop_visits(tail,ls),loop_visits(body,ls))
    case IfVoid{yes,tail}: either(loop_visits(tail,ls),loop_visits(yes,ls))
    case IfElse{yes,no,tail}: either(loop_visits(tail,ls),either(loop_visits(no,ls),loop_visits(yes,ls)))
    case If32{yes,no,tail}: either(loop_visits(tail,ls),either(loop_visits(no,ls),loop_visits(yes,ls)))
    case If64{yes,no,tail}: either(loop_visits(tail,ls),either(loop_visits(no,ls),loop_visits(yes,ls)))
    case End{}: 0n

def own_budget(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  +body = body
  +ls = ls
  bounded(body,ls,state,first,m,either(loop_visits(body,fixed_locals(body,ls)),limit))

def own_copy(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  +body = body
  +ls = ls
  copy_loop(body,ls,state,first,m,either(loop_visits(body,fixed_locals(body,ls)),limit))

def opened_frame(+ls: Locals) -> Flow:
  Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}

def walk_tables(code: Code, ls: Locals, m: Nat) -> S.Value:
  match code:
    # As in walk, only a caller with a frame may copy whole rows.
    case Step{ReadFrame{},+tail}:
      observe(machine(~own_copy,Step{ReadFrame{},tail},opened_frame(ls),m,10n,10n,allowance(Step{ReadFrame{},tail})))
    case +other: observe(machine(~own_budget,other,opened_frame(ls),m,10n,10n,allowance(other)))

# The audited signature supplies exactly one exclusive, fixed-length
# table. Other tables are read-only and disjoint from this payload.
def run_edits(code: Code, ls: Locals, m: Nat, table: List<&2,List<&2,Nat>>) -> S.Value:
  +xs = table
  +ops = code
  start : Flow = Run{ls,EmptyStack{},Revising{Saved{},xs,0n,Unknown{}}}
  observe(limited_in(ops,start,m,1n+S.rows(xs),allowance(ops)))

# A scalar-returning caller must expose both its answer and the final
# projected receiver. Use the rows from this exit, including on an early hit.
def revision_value(stack: Stack, state: State, key: Nat, record: S.Value) -> S.Value:
  match stack state:
    case Push{Long{x},EmptyStack{}} Revising{Saved{},rows,0n,Unknown{}}:
      S.apply(~S.pair,S.word(x),S.update(S.table(rows),record,key))
    case Push{Flag{x},EmptyStack{}} Revising{Saved{},rows,0n,Unknown{}}:
      S.apply(~S.pair,S.bit(x),S.update(S.table(rows),record,key))
    case _ _: S.Fault{}

def revision_result(f: Flow, +key: Nat, +record: S.Value) -> S.Value:
  match f:
    case Run{ls,stack,state}:
      revision_value(returned(stack),state,key,record)
    case Fork{b,yes,no}:
      S.choose(S.bit(b),revision_result(yes,key,record),revision_result(no,key,record))
    case _: S.Fault{}

# A function can update scalar fields of one exclusive record and
# return one number or Boolean. Pair its answer with the whole record at the same exit.
# The original global must have been restored, as in observe.
def claim(stack: Stack, state: State) -> S.Value:
  match stack state:
    case Push{Flag{b},EmptyStack{}} Editing{Saved{},fields}:
      S.apply(~S.pair,S.bit(b),snapshot(fields))
    case Push{Long{x},EmptyStack{}} Editing{Saved{},fields}:
      S.apply(~S.pair,S.word(x),snapshot(fields))
    case Push{Full32{x},EmptyStack{}} Editing{Saved{},fields}:
      S.apply(~S.pair,S.word(x),snapshot(fields))
    case _ _: S.Fault{}

def observe_answer(f: Flow) -> S.Value:
  match f:
    case Run{ls,stack,state}: claim(returned(stack),state)
    case Fork{b,yes,no}: S.choose(S.bit(b),observe_answer(yes),observe_answer(no))
    case _: S.Fault{}

def answer_in(+code: Code, +ls: Locals, m: Nat, limit: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe_answer(limited_in(code,start,m,limit,allowance(code)))

def run_answer(code: Code, ls: Locals, m: Nat) -> S.Value:
  answer_in(code,ls,m,10n)

# A record result is written at an address that the caller supplies. The
# function returns that same address, after a store to every field.
def built(stack: Stack, state: State) -> S.Value:
  match stack state:
    case Push{Mutable{ptr,0n,initial},EmptyStack{}} Editing{Saved{},fields}: snapshot(fields)
    case _ _: S.Fault{}

def opened_result(ls: Locals) -> Flow:
  +ls = ls
  Run{ls,EmptyStack{},prepare(ls,Plain{Saved{}})}

def observe_built(f: Flow) -> S.Value:
  match f:
    case Run{ls,stack,state}: built(stack,state)
    case Fork{b,yes,no}: S.choose(S.bit(b),observe_built(yes),observe_built(no))
    case _: S.Fault{}

def run_built(+code: Code, +ls: Locals, m: Nat) -> S.Value:
  observe_built(limited_in(code,opened_result(ls),m,10n,allowance(code)))

def walk_answer(code: Code, ls: Locals, m: Nat, table: List<&2,List<&2,Nat>>) -> S.Value:
  answer_in(code,ls,m,1n+S.rows(table))

# A recursive table query uses the ordinary machine, including the
# full caller frame and every linked helper. Instantiate just the direct
# self call at smaller depth. Empty approximants always trap.
def exhausted() -> Code:
  Step{Unreachable{},End{}}

def same_index(i: Immediate, j: Immediate) -> Bool:
  match i j:
    case Groups{a,b} Groups{c,d}:
      Bool.and(Nat.is_eq(a,c),Nat.is_eq(b,d))

# Admit a single backedge, an unconditional br 0 at the very end.
# Check every nested branch relative to its own label depth. A call
# starts a new label space, so its body is outside this check.
def single_edge(c: Code, +depth: Nat) -> Bool:
  match c:
    case End{}:
      Bool.not(Nat.is_eq(depth,0n))
    case Step{Br{0n},End{}}:
      True{}
    case Step{Br{d},tail}:
      Bool.and(Bool.not(Nat.is_eq(depth,d)),single_edge(tail,depth))
    case Step{BrIf{d},tail}:
      Bool.and(Bool.not(Nat.is_eq(depth,d)),single_edge(tail,depth))
    case Step{op,tail}:
      single_edge(tail,depth)
    case Block{body,tail}:
      Bool.and(single_edge(body,1n+depth),single_edge(tail,depth))
    case Loop{body,tail}:
      Bool.and(single_edge(body,1n+depth),single_edge(tail,depth))
    case Call{i,n,body,tail}:
      single_edge(tail,depth)
    case IfVoid{yes,tail}:
      Bool.and(single_edge(yes,1n+depth),single_edge(tail,depth))
    case IfElse{yes,no,tail}:
      Bool.and(single_edge(yes,1n+depth),Bool.and(single_edge(no,1n+depth),single_edge(tail,depth)))
    case If32{yes,no,tail}:
      Bool.and(single_edge(yes,1n+depth),Bool.and(single_edge(no,1n+depth),single_edge(tail,depth)))
    case If64{yes,no,tail}:
      Bool.and(single_edge(yes,1n+depth),Bool.and(single_edge(no,1n+depth),single_edge(tail,depth)))

# The label remains a block around all copies. Every outward branch
# therefore crosses exactly the original number of labels. The empty
# loop requires an empty operand stack on the replaced backedge.
def rewind(c: Code, next: Code) -> Code:
  match c:
    case Step{Br{0n},End{}}: Loop{End{},next}
    case Step{op,tail}: Step{op,rewind(tail,next)}
    case Block{body,tail}: Block{body,rewind(tail,next)}
    case Call{i,n,body,tail}: Call{i,n,body,rewind(tail,next)}
    case IfVoid{yes,tail}: IfVoid{yes,rewind(tail,next)}
    case IfElse{yes,no,tail}: IfElse{yes,no,rewind(tail,next)}
    case If32{yes,no,tail}: If32{yes,no,rewind(tail,next)}
    case If64{yes,no,tail}: If64{yes,no,rewind(tail,next)}
    case other: exhausted()

def unroll(n: Nat, +body: Code) -> Code:
  match n:
    case 0n: exhausted()
    case 1n+n: rewind(body,unroll(n,body))

# A loop with several backedges, such as one that a continue leaves early.
# Each copy keeps the loop label as a block of its own, so a branch to the
# label starts the next copy and an outward branch crosses the original
# number of labels. The body must end with an unconditional br 0. It never
# falls out of the loop, and the code behind the loop is unreachable.
def returns(c: Code) -> Bool:
  match c:
    case End{}: False{}
    case Step{Br{0n},End{}}: True{}
    case Step{op,tail}: returns(tail)
    case Block{body,tail}: returns(tail)
    case Loop{body,tail}: returns(tail)
    case Call{i,n,body,tail}: returns(tail)
    case IfVoid{yes,tail}: returns(tail)
    case IfElse{yes,no,tail}: returns(tail)
    case If32{yes,no,tail}: returns(tail)
    case If64{yes,no,tail}: returns(tail)

def restarts(n: Nat, +body: Code) -> Code:
  match n:
    case 0n: exhausted()
    case 1n+n: Block{body,Loop{End{},restarts(n,body)}}

def copies(n: Nat, +body: Code) -> Code:
  Bool.pick(Code,returns(body),restarts(n,body),exhausted())

# The copies of a loop body, already budgeted, for either kind of loop.
def loop_copies(b: Code, +visits: Nat, +body: Code, tail: Code) -> Code:
  Bool.pick(Code,single_edge(b,0n),Block{unroll(visits,body),tail},copies(visits,body))

def relink_as(c: Code, +target: Immediate, +arity: Nat, +child: Code, +visits: Nat) -> Code:
  match c:
    case End{}: End{}
    case Step{op,tail}:
      Step{op,relink_as(tail,target,arity,child,visits)}
    case Block{body,tail}:
      Block{relink_as(body,target,arity,child,visits),relink_as(tail,target,arity,child,visits)}
    case Loop{+body,tail}:
      Block{Bool.pick(Code,single_edge(body,0n),
        unroll(visits,relink_as(body,target,arity,child,visits)),exhausted()),relink_as(tail,target,arity,child,visits)}
    case Call{+i,+n,body,tail}:
      Call{i,n,Bool.pick(Code,same_index(i,target),
        Bool.pick(Code,Nat.is_eq(n,arity),child,exhausted()),body),relink_as(tail,target,arity,child,visits)}
    case IfVoid{yes,tail}:
      IfVoid{relink_as(yes,target,arity,child,visits),relink_as(tail,target,arity,child,visits)}
    case IfElse{yes,no,tail}:
      IfElse{relink_as(yes,target,arity,child,visits),relink_as(no,target,arity,child,visits),relink_as(tail,target,arity,child,visits)}
    case If32{yes,no,tail}:
      If32{relink_as(yes,target,arity,child,visits),relink_as(no,target,arity,child,visits),relink_as(tail,target,arity,child,visits)}
    case If64{yes,no,tail}:
      If64{relink_as(yes,target,arity,child,visits),relink_as(no,target,arity,child,visits),relink_as(tail,target,arity,child,visits)}

def descend_as(depth: Nat, +visits: Nat, +target: Immediate, +arity: Nat, +body: Code) -> Code:
  match depth:
    case 0n: exhausted()
    case 1n+n: relink_as(body,target,arity,descend_as(n,visits,target,arity,body),visits)

def relink(c: Code, +target: Immediate, +child: Code, +visits: Nat) -> Code:
  relink_as(c,target,2n,child,visits)

def descend(depth: Nat, +visits: Nat, +target: Immediate, +body: Code) -> Code:
  descend_as(depth,visits,target,2n,body)

# A third argument carries the signed recursion depth. Every child still
# receives a fresh field budget. The linked nested queries keep their own.
def depth_query(code: Code, ls: Locals, m: Nat, target: Immediate, +table: List<&2,List<&2,Nat>>,
                key: Nat, record: S.Value, links: List<&2,List<&2,Nat>>) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},Revising{Saved{},table,0n,Unknown{}}}
  linked = descend_as(S.clone_budget(S.rows(table)),1n+S.rows(links),target,3n,code)
  revision_result(exec(linked,start,m),key,record)

# A third argument selects the mode of a query, and every child receives
# it unchanged. It does not bound the recursion, so the type table does.
def mode_query(code: Code, ls: Locals, m: Nat, target: Immediate, table: List<&2,List<&2,Nat>>,
               key: Nat, record: S.Value, links: List<&2,List<&2,Nat>>) -> S.Value:
  +rows = table
  start : Flow = Run{ls,EmptyStack{},Revising{Saved{},rows,0n,Unknown{}}}
  linked = descend_as(1n+S.rows(rows),1n+S.rows(links),target,3n,code)
  revision_result(exec(linked,start,m),key,record)

# Both child sites use the same direct function. Give each invocation
# a fresh budget for its field walk. This profile has no frame allocation.
def search(code: Code, ls: Locals, m: Nat, target: Immediate, table: List<&2,List<&2,Nat>>,
           links: List<&2,List<&2,Nat>>) -> S.Value:
  +ls = ls
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe(exec(descend(1n+S.rows(table),1n+S.rows(links),target,code),start,m))

# A read-only query that calls itself on the links of a row, with the
# given number of calls left. The bound covers nested calls. Loops of
# other callees keep their own bound.
def limited_calls(code: Code, +ls: Locals, m: Nat, target: Immediate, arity: Nat, calls: Nat, +visits: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe(limited(descend_as(calls,visits,target,arity,code),start,m,visits))

# A query that copies a row keeps the copy in a stack frame while it calls
# itself. The nested call starts with a frame of its own, whose addresses
# count from zero again. Give it nothing that names the frame of its
# caller, and give the caller its frame back only when the call has
# restored both stack pointers and returned a flag or a number. A loop that
# holds only an empty block marks the nested body. A compiled body may not
# have such a loop itself, see unmarked.
def apart_marker() -> Code:
  Block{End{},End{}}

def passable(value: Slot) -> Bool:
  match value:
    case Record{_,0n,_}: True{}
    case Long{_}: True{}
    case _: False{}

def passed(ls: Locals) -> Bool:
  match ls:
    case SetAt{_,value,rest}: Bool.and(passable(value),passed(rest))
    case _: True{}

def alone(first: Flow) -> Flow:
  match first:
    case Run{+ls,EmptyStack{},Copying{Saved{},_,_}}:
      Bool.pick(Flow,passed(ls),Run{ls,EmptyStack{},Plain{Saved{}}},Trap{})
    case _: Trap{}

def apart(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match body:
    case Block{End{},End{}}: alone(first)
    case other: bounded(other,ls,state,first,m,limit)

def give_back(+caller: State, f: Flow) -> Flow:
  match f:
    case Fork{b,yes,no}: Fork{b,give_back(caller,yes),give_back(caller,no)}
    case Run{ls,Push{Flag{b},rest},Plain{Saved{}}}: Run{ls,Push{Flag{b},rest},caller}
    case Run{ls,Push{Long{n},rest},Plain{Saved{}}}: Run{ls,Push{Long{n},rest},caller}
    case Run{ls,Push{Limit{b,k},rest},Plain{Saved{}}}: Run{ls,Push{Limit{b,k},rest},caller}
    case _: Trap{}

def rejoined(body: Code, arity: Nat, stack: Stack, state: State, ls: Locals, m: Nat, normal: Flow) -> Flow:
  match body:
    case Loop{Block{End{},End{}},_}: give_back(state,normal)
    case _: normal

# The budget is the frame of one call. Every call has as much of its own.
def apart_run(code: Code, f: Flow, m: Nat, +limit: Nat, budget: Nat) -> Flow:
  dispatch(~advance_step,~apart,~rejoined,code,f,m,limit,limit,budget)

def descend_apart(depth: Nat, +visits: Nat, +target: Immediate, +arity: Nat, +body: Code) -> Code:
  match depth:
    case 0n: exhausted()
    case 1n+n: relink_as(body,target,arity,Loop{apart_marker(),descend_apart(n,visits,target,arity,body)},visits)

# No loop of the query or of a callee may pass for the marker.
def unmarked(c: Code) -> Bool:
  match c:
    case End{}: True{}
    case Step{op,tail}: unmarked(tail)
    case Block{body,tail}: Bool.and(unmarked(body),unmarked(tail))
    case Loop{Block{End{},End{}},tail}: False{}
    case Loop{body,tail}: Bool.and(unmarked(body),unmarked(tail))
    case Call{i,n,body,tail}: Bool.and(unmarked(body),unmarked(tail))
    case IfVoid{yes,tail}: Bool.and(unmarked(yes),unmarked(tail))
    case IfElse{yes,no,tail}: Bool.and(unmarked(yes),Bool.and(unmarked(no),unmarked(tail)))
    case If32{yes,no,tail}: Bool.and(unmarked(yes),Bool.and(unmarked(no),unmarked(tail)))
    case If64{yes,no,tail}: Bool.and(unmarked(yes),Bool.and(unmarked(no),unmarked(tail)))

def limited_frames(+code: Code, +ls: Locals, m: Nat, target: Immediate, arity: Nat, calls: Nat, +visits: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  Bool.pick(S.Value,unmarked(code),
    observe(apart_run(descend_apart(calls,visits,target,arity,code),start,m,visits,frame_size(code))),S.Fault{})

# A callee that calls itself, with its number of arguments and of calls.
type Query is Data:
  Query{index: Immediate, arity: Nat, calls: Nat}

def query_body(qs: List<&2,Query>, +i: Immediate, +n: Nat, other: Code, +body: Code, +visits: Nat) -> Code:
  match qs:
    case Nil{}: other
    case Query{+j,+arity,calls} <> rest:
      Bool.pick(Code,same_index(i,j),
        Bool.pick(Code,Nat.is_eq(n,arity),descend_as(calls,visits,j,arity,body),exhausted()),
        query_body(rest,i,n,other,body,visits))

# Bind the recursive calls of each such callee. The caller may have been
# inlined, so look through the bodies of its other callees too.
def attached(c: Code, +qs: List<&2,Query>, +visits: Nat) -> Code:
  match c:
    case End{}: End{}
    case Step{op,t}: Step{op,attached(t,qs,visits)}
    case Block{b,t}: Block{attached(b,qs,visits),attached(t,qs,visits)}
    case Loop{b,t}: Loop{attached(b,qs,visits),attached(t,qs,visits)}
    case Call{+i,+n,+b,t}: Call{i,n,query_body(qs,i,n,attached(b,qs,visits),b,visits),attached(t,qs,visits)}
    case IfVoid{b,t}: IfVoid{attached(b,qs,visits),attached(t,qs,visits)}
    case IfElse{x,y,t}: IfElse{attached(x,qs,visits),attached(y,qs,visits),attached(t,qs,visits)}
    case If32{x,y,t}: If32{attached(x,qs,visits),attached(y,qs,visits),attached(t,qs,visits)}
    case If64{x,y,t}: If64{attached(x,qs,visits),attached(y,qs,visits),attached(t,qs,visits)}

# A read-only caller of such queries. Its own loops, those of its other
# callees and those inside the queries share one bound per entry.
def calling(code: Code, +ls: Locals, m: Nat, qs: List<&2,Query>, +visits: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe(limited(attached(code,qs,visits),start,m,visits))

# An unrolled backedge is an empty loop. Repeat the current values of the
# low locals there, as resume_locals does for a counted loop, so a visit
# does not depend on the assignments of the visits before it. Loops that
# were not unrolled belong to the address resolver.
def relinked(first: Flow) -> Flow:
  match first:
    case Run{ls,EmptyStack{},state}: Run{prefix(16n,ls),EmptyStack{},state}
    case _: Trap{}

def revisit(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match body:
    case End{}: relinked(first)
    case other: bounded(other,ls,state,first,m,limit)

# The budget is the largest frame that the code may allocate.
def nested_within(code: Code, f: Flow, m: Nat, budget: Nat) -> Flow:
  machine(~revisit,code,f,m,10n,10n,budget)

# The function cuts off its own depth argument. Every nested call, in the
# loop or in a tail expression, gets a fresh budget for its own loop.
def nested_exec(code: Code, f: Flow, m: Nat) -> Flow:
  nested_within(code,f,m,scratch())

def nested_calls(code: Code, ls: Locals, m: Nat, target: Immediate, +arity: Nat, limit: Nat,
                 +links: List<&2,List<&2,Nat>>) -> S.Value:
  +ls = ls
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe(nested_exec(descend_as(S.paced(1n+S.rows(links),limit),1n+S.rows(links),target,arity,code),start,m))

def entry_loop(root: Bool, body: Code, tail: Code) -> Code:
  match root:
    case True{}: Block{exhausted(),tail}
    case False{}: Loop{body,tail}

# Give every call of the search the same linked copies, also one in the
# body of another callee. The root has no budget for a loop of its own, so
# such a loop traps. Callees, such as the address resolver, keep theirs.
def search_entries(c: Code, +target: Immediate, +arity: Nat, +child: Code, +root: Bool) -> Code:
  match c:
    case End{}: End{}
    case Step{op,t}: Step{op,search_entries(t,target,arity,child,root)}
    case Block{b,t}: Block{search_entries(b,target,arity,child,root),search_entries(t,target,arity,child,root)}
    case Loop{b,t}: entry_loop(root,search_entries(b,target,arity,child,root),search_entries(t,target,arity,child,root))
    case Call{+i,+n,b,t}:
      Call{i,n,Bool.pick(Code,same_index(i,target),Bool.pick(Code,Nat.is_eq(n,arity),child,exhausted()),
        search_entries(b,target,arity,child,False{})),search_entries(t,target,arity,child,root)}
    case IfVoid{b,t}: IfVoid{search_entries(b,target,arity,child,root),search_entries(t,target,arity,child,root)}
    case IfElse{x,y,t}:
      IfElse{search_entries(x,target,arity,child,root),search_entries(y,target,arity,child,root),search_entries(t,target,arity,child,root)}
    case If32{x,y,t}:
      If32{search_entries(x,target,arity,child,root),search_entries(y,target,arity,child,root),search_entries(t,target,arity,child,root)}
    case If64{x,y,t}:
      If64{search_entries(x,target,arity,child,root),search_entries(y,target,arity,child,root),search_entries(t,target,arity,child,root)}

# A caller of such a function gives each entry the budgets of a root call.
def nested_entry(code: Code, ls: Locals, m: Nat, +target: Immediate, callee: Code, +arity: Nat, limit: Nat,
                 +links: List<&2,List<&2,Nat>>) -> S.Value:
  +ls = ls
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  child : Code = descend_as(S.paced(1n+S.rows(links),limit),1n+S.rows(links),target,arity,callee)
  observe(nested_exec(search_entries(code,target,arity,child,True{}),start,m))

def listed(+i: Immediate, ids: List<&2,Immediate>) -> Bool:
  match ids:
    case Nil{}: False{}
    case h <> t: Bool.or(same_index(i,h),listed(i,t))

# Give each loop of a body its own budget: `outer` visits for a loop at
# the top, `inner` for a loop inside it, on every entry. A deeper loop
# gets none and traps. The listed callees loop over integers and get the
# number of rounds in their source. Other callees, such as the address
# resolver, keep their loops.
def budgeted(c: Code, +outer: Nat, +inner: Nat, +ids: List<&2,Immediate>) -> Code:
  match c:
    case End{}: End{}
    case Step{op,t}: Step{op,budgeted(t,outer,inner,ids)}
    case Block{b,t}: Block{budgeted(b,outer,inner,ids),budgeted(t,outer,inner,ids)}
    case Loop{+b,t}:
      loop_copies(b,outer,budgeted(b,inner,0n,ids),budgeted(t,outer,inner,ids))
    case Call{+i,n,+b,t}:
      Call{i,n,Bool.pick(Code,listed(i,ids),budgeted(b,65n,0n,ids),b),budgeted(t,outer,inner,ids)}
    case IfVoid{b,t}: IfVoid{budgeted(b,outer,inner,ids),budgeted(t,outer,inner,ids)}
    case IfElse{x,y,t}:
      IfElse{budgeted(x,outer,inner,ids),budgeted(y,outer,inner,ids),budgeted(t,outer,inner,ids)}
    case If32{x,y,t}:
      If32{budgeted(x,outer,inner,ids),budgeted(y,outer,inner,ids),budgeted(t,outer,inner,ids)}
    case If64{x,y,t}:
      If64{budgeted(x,outer,inner,ids),budgeted(y,outer,inner,ids),budgeted(t,outer,inner,ids)}

def nested_loops(code: Code, ls: Locals, m: Nat, outer: Nat, inner: Nat, ids: List<&2,Immediate>) -> S.Value:
  +code = code
  +ls = ls
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe(nested_within(budgeted(code,outer,inner,ids),start,m,allowance(code)))

# The limits of all loops in one body, in the order of the code. `inside`
# holds the loops of this loop's body and `rest` the loops after it. A kept
# loop has no limit here and runs under the rules for loops in a callee.
type Trips is Data:
  NoTrips{}
  Trip{count: Nat, inside: Trips, rest: Trips}
  Kept{rest: Trips}

# The number of locals and the limits of some direct or indirect callees.
type Callees is Data:
  NoCallee{}
  Callee{index: Immediate, width: Nat, trips: Trips, rest: Callees}

def trip_count(trips: Trips) -> Nat:
  match trips:
    case NoTrips{}: 0n
    case Trip{n,inside,rest}: n
    case Kept{rest}: 0n

def trips_inside(trips: Trips) -> Trips:
  match trips:
    case NoTrips{}: NoTrips{}
    case Trip{n,inside,rest}: inside
    case Kept{rest}: NoTrips{}

def trips_after(trips: Trips) -> Trips:
  match trips:
    case NoTrips{}: NoTrips{}
    case Trip{n,inside,rest}: rest
    case Kept{rest}: rest

def is_kept(trips: Trips) -> Bool:
  match trips:
    case Kept{rest}: True{}
    case _: False{}

# The limits that are left behind the loops of a piece of code. A call has
# its own limits.
def trips_left(c: Code, trips: Trips) -> Trips:
  match c:
    case End{}: trips
    case Step{op,t}: trips_left(t,trips)
    case Block{b,t}: trips_left(t,trips_left(b,trips))
    case Loop{b,t}: trips_left(t,trips_after(trips))
    case Call{i,n,b,t}: trips_left(t,trips)
    case IfVoid{b,t}: trips_left(t,trips_left(b,trips))
    case IfElse{x,y,t}: trips_left(t,trips_left(y,trips_left(x,trips)))
    case If32{x,y,t}: trips_left(t,trips_left(y,trips_left(x,trips)))
    case If64{x,y,t}: trips_left(t,trips_left(y,trips_left(x,trips)))

def has_trips(+i: Immediate, callees: Callees) -> Bool:
  match callees:
    case NoCallee{}: False{}
    case Callee{h,width,trips,t}: Bool.or(same_index(i,h),has_trips(i,t))

def callee_trips(+i: Immediate, callees: Callees) -> Trips:
  match callees:
    case NoCallee{}: NoTrips{}
    case Callee{h,width,trips,t}: Bool.pick(Trips,same_index(i,h),trips,callee_trips(i,t))

def callee_width(+i: Immediate, callees: Callees) -> Nat:
  match callees:
    case NoCallee{}: 0n
    case Callee{h,width,trips,t}: Bool.pick(Nat,same_index(i,h),width,callee_width(i,t))

# Every round starts at such a mark. Valid code has no loop that only reads
# a local, because the value would be left on the stack.
def round_mark(width: Nat, next: Code) -> Code:
  Loop{Step{Get{width},End{}},next}

def recent(n: Nat, +ls: Locals, base: Locals) -> Locals:
  match n:
    case 0n: base
    case 1n+ +i: SetAt{i,get(ls,i),recent(i,ls,base)}

# Keep the current value of every local and forget the assignments before.
# All rounds then start from locals of the same form. A local at or above
# the width reads as unknown.
def new_round(+width: Nat, +ls: Locals) -> Locals:
  recent(width,ls,shared(ls))

def round_start(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match body:
    case Step{Get{width},End{}}: Run{new_round(width,ls),EmptyStack{},state}
    case other: bounded(other,ls,state,first,m,limit)

# Copies of a loop body. The block takes the place of the loop's label, so a
# branch to it starts the next round and an outward branch crosses as many
# labels as before.
def rounds_left(n: Nat, +width: Nat, +body: Code) -> Code:
  match n:
    case 0n: exhausted()
    case 1n+k: Block{body,round_mark(width,rounds_left(k,width,body))}

# The original body must end with an unconditional branch to the loop. It
# then never falls out of the loop, and the code behind it is unreachable.
def all_rounds(b: Code, +n: Nat, +width: Nat, body: Code) -> Code:
  Bool.pick(Code,returns(b),round_mark(width,rounds_left(n,width,body)),exhausted())

def has_loop(c: Code) -> Bool:
  match c:
    case End{}: False{}
    case Step{op,t}: has_loop(t)
    case Block{b,t}: Bool.or(has_loop(b),has_loop(t))
    case Loop{b,t}: True{}
    case Call{i,n,b,t}: has_loop(t)
    case IfVoid{b,t}: Bool.or(has_loop(b),has_loop(t))
    case IfElse{x,y,t}: Bool.or(has_loop(x),Bool.or(has_loop(y),has_loop(t)))
    case If32{x,y,t}: Bool.or(has_loop(x),Bool.or(has_loop(y),has_loop(t)))
    case If64{x,y,t}: Bool.or(has_loop(x),Bool.or(has_loop(y),has_loop(t)))

# Running no code gives a branch back at once, but waits for a run that is
# not known yet. Behind a loop, rounds would then not all have one form. An
# empty block changes nothing and treats both in the same way.
def behind(b: Code, t: Code) -> Code:
  match t:
    case End{}: Bool.pick(Code,has_loop(b),Block{End{},End{}},End{})
    case other: other

# Copy each loop body as often as its limit says, on every entry. The code
# traps when it needs another copy. A listed callee gets its own limits.
# Other callees, such as the address resolver, keep their loops.
def with_trips(c: Code, +width: Nat, +trips: Trips, +callees: Callees) -> Code:
  match c:
    case End{}: End{}
    case Step{op,t}: Step{op,with_trips(t,width,trips,callees)}
    case Block{+b,t}: Block{with_trips(b,width,trips,callees),behind(b,with_trips(t,width,trips_left(b,trips),callees))}
    case Loop{+b,t}:
      Bool.pick(Code,is_kept(trips),Loop{b,with_trips(t,width,trips_after(trips),callees)},
        all_rounds(b,trip_count(trips),width,with_trips(b,width,trips_inside(trips),callees)))
    case Call{+i,n,+b,t}:
      Call{i,n,Bool.pick(Code,has_trips(i,callees),with_trips(b,callee_width(i,callees),callee_trips(i,callees),callees),b),
        with_trips(t,width,trips,callees)}
    case IfVoid{+b,t}: IfVoid{with_trips(b,width,trips,callees),behind(b,with_trips(t,width,trips_left(b,trips),callees))}
    case IfElse{+x,+y,t}:
      +after = trips_left(x,trips)
      IfElse{with_trips(x,width,trips,callees),with_trips(y,width,after,callees),with_trips(t,width,trips_left(y,after),callees)}
    case If32{+x,+y,t}:
      +after = trips_left(x,trips)
      If32{with_trips(x,width,trips,callees),with_trips(y,width,after,callees),with_trips(t,width,trips_left(y,after),callees)}
    case If64{+x,+y,t}:
      +after = trips_left(x,trips)
      If64{with_trips(x,width,trips,callees),with_trips(y,width,after,callees),with_trips(t,width,trips_left(y,after),callees)}

# The budget is the largest frame that the code may allocate.
def looped_within(code: Code, f: Flow, m: Nat, budget: Nat) -> Flow:
  machine(~round_start,code,f,m,10n,10n,budget)

# Run a function whose loops all have a limit. A wrong limit can only lose
# an answer, because a loop that needs more rounds traps. A loop without a
# limit gets no round at all. The same holds for the width: a local that is
# left out reads as unknown after a round.
def looped(code: Code, ls: Locals, m: Nat, width: Nat, trips: Trips, callees: Callees) -> S.Value:
  +code = code
  +ls = ls
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe(looped_within(with_trips(code,width,trips,callees),start,m,allowance(code)))

# A read-only loop may finish by returning a packed row. As for
# run_built, the caller supplies the address of the result.
def looped_built(code: Code, ls: Locals, m: Nat, width: Nat, trips: Trips, callees: Callees) -> S.Value:
  +code = code
  observe_built(looped_within(with_trips(code,width,trips,callees),opened_result(ls),m,allowance(code)))

# The number that a function returns, beside the record at the same exit.
# The original global must have been restored, as in observe.
def record_and_number(f: Flow) -> S.Value:
  match f:
    case Run{ls,stack,Editing{Saved{},fields}}: S.apply(~S.pair,result(stack),snapshot(fields))
    case Fork{b,yes,no}: S.choose(S.bit(b),record_and_number(yes),record_and_number(no))
    case _: S.Fault{}

# The same for a function that returns a number and writes a record.
def looped_answer(code: Code, ls: Locals, m: Nat, width: Nat, trips: Trips, callees: Callees) -> S.Value:
  +code = code
  +ls = ls
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  record_and_number(looped_within(with_trips(code,width,trips,callees),start,m,allowance(code)))

# The same for a caller of queries that call themselves. Each entry of such a
# query has the given number of calls, and every call at most `visits` rounds
# in its own loop.
def looped_calling(code: Code, ls: Locals, m: Nat, width: Nat, trips: Trips, callees: Callees,
                   qs: List<&2,Query>, visits: Nat) -> S.Value:
  +code = code
  +ls = ls
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe(looped_within(with_trips(attached(code,qs,visits),width,trips,callees),start,m,allowance(code)))

def recursive(code: Code, ls: Locals, m: Nat, target: Immediate, table: List<&2,List<&2,Nat>>,
              key: Nat, record: S.Value, links: List<&2,List<&2,Nat>>) -> S.Value:
  +rows = table
  start : Flow = Run{ls,EmptyStack{},Revising{Saved{},rows,0n,Unknown{}}}
  linked = descend(1n+S.rows(rows),1n+S.rows(links),target,code)
  revision_result(exec(linked,start,m),key,record)

# Instantiate only the recursive roots named by the checked call graph.
# A caller can be inlined into another caller. Preserve all surrounding
# instructions and give each reached child both original table budgets.
def tracked(ids: List<&2,Immediate>,+i: Immediate) -> Bool:
  match ids:
    case Nil{}: False{}
    case h <> t: Bool.or(same_index(h,i),tracked(t,i))

def embedded(c: Code,+ids: List<&2,Immediate>,+depth: Nat,+visits: Nat) -> Code:
  match c:
    case End{}: End{}
    case Step{op,t}: Step{op,embedded(t,ids,depth,visits)}
    case Block{b,t}: Block{embedded(b,ids,depth,visits),embedded(t,ids,depth,visits)}
    case Loop{b,t}: Loop{embedded(b,ids,depth,visits),embedded(t,ids,depth,visits)}
    case Call{+i,n,+b,t}:
      Call{i,n,Bool.pick(Code,tracked(ids,i),descend(depth,visits,i,b),embedded(b,ids,depth,visits)),
        embedded(t,ids,depth,visits)}
    case IfVoid{b,t}: IfVoid{embedded(b,ids,depth,visits),embedded(t,ids,depth,visits)}
    case IfElse{x,y,t}:
      IfElse{embedded(x,ids,depth,visits),embedded(y,ids,depth,visits),embedded(t,ids,depth,visits)}
    case If32{x,y,t}:
      If32{embedded(x,ids,depth,visits),embedded(y,ids,depth,visits),embedded(t,ids,depth,visits)}
    case If64{x,y,t}:
      If64{embedded(x,ids,depth,visits),embedded(y,ids,depth,visits),embedded(t,ids,depth,visits)}

# A query of a tail search can contain further queries. Expand the
# innermost ones first, each with the budgets of the original tables.
# A back-reference stays only where relink replaces it: in the body of
# its own recursive function. Any other one is a trap, so no recursive
# call can be left out of the execution.
def layered(c: Code,+own: List<&2,Immediate>,+ids: List<&2,Immediate>,+depth: Nat,+visits: Nat) -> Code:
  match c:
    case End{}: End{}
    case Step{op,t}: Step{op,layered(t,own,ids,depth,visits)}
    case Block{b,t}: Block{layered(b,own,ids,depth,visits),layered(t,own,ids,depth,visits)}
    case Loop{b,t}: Loop{layered(b,own,ids,depth,visits),layered(t,own,ids,depth,visits)}
    case Call{+i,n,End{},t}:
      Call{i,n,Bool.pick(Code,tracked(own,i),End{},exhausted()),layered(t,own,ids,depth,visits)}
    case Call{+i,+n,+b,t}:
      Call{i,n,Bool.pick(Code,tracked(ids,i),descend_as(depth,visits,i,n,layered(b,[i],ids,depth,visits)),
        layered(b,[],ids,depth,visits)),layered(t,own,ids,depth,visits)}
    case IfVoid{b,t}: IfVoid{layered(b,own,ids,depth,visits),layered(t,own,ids,depth,visits)}
    case IfElse{x,y,t}:
      IfElse{layered(x,own,ids,depth,visits),layered(y,own,ids,depth,visits),layered(t,own,ids,depth,visits)}
    case If32{x,y,t}:
      If32{layered(x,own,ids,depth,visits),layered(y,own,ids,depth,visits),layered(t,own,ids,depth,visits)}
    case If64{x,y,t}:
      If64{layered(x,own,ids,depth,visits),layered(y,own,ids,depth,visits),layered(t,own,ids,depth,visits)}

def nested_queries(code: Code,ls: Locals,m: Nat,ids: List<&2,Immediate>,+ys: List<&2,List<&2,Nat>>,
                   key: Nat,record: S.Value,+xs: List<&2,List<&2,Nat>>) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},Revising{Saved{},ys,0n,Unknown{}}}
  linked = embedded(code,ids,1n+S.rows(ys),1n+S.rows(xs))
  revision_result(exec(linked,start,m),key,record)

# A cursor can follow a read-only table while updating another table.
# Only the former supplies the bound. Only the latter is replaceable.
def walk_framed(code: Code, ls: Locals, m: Nat, table: List<&2,List<&2,Nat>>, key: Nat, record: S.Value,
                links: List<&2,List<&2,Nat>>) -> S.Value:
  +ops = code
  start : Flow = Run{ls,EmptyStack{},Revising{Saved{},table,0n,Unknown{}}}
  revision_result(limited_in(ops,start,m,1n+S.rows(links),allowance(ops)),key,record)

# A predicate evaluated below a walk that later writes one table. Keep
# only the borrowed tables in its view of the record. A read through
# the exclusive table has no field and traps, so the callee can never
# observe the rows that were current when the walk started.
def borrowed(fields: Slot) -> Slot:
  match fields:
    case Cell{at,Header{h,Rows{d,stride,ReadOnly{cols},xs}},rest}:
      Cell{at,Header{h,Rows{d,stride,cols,xs}},borrowed(rest)}
    case Cell{at,Header{h,Packed{d,n,xs}},rest}: Cell{at,Header{h,Packed{d,n,xs}},borrowed(rest)}
    case Cell{at,_,rest}: borrowed(rest)
    case _: Unknown{}

# As in predicate_call, the complete quoted callee runs with its own
# counted loops. It cannot write, so the revised rows are unchanged.
def framed_call(body: Code, arity: Nat, stack: Stack, state: State, ls: Locals, m: Nat, normal: Flow) -> Flow:
  match arity stack state:
    case 3n Push{Long{j},Push{Long{i},Push{Record{ptr,0n,fields},EmptyStack{}}}} Revising{Saved{},rows,0n,Unknown{}}:
      +body = body
      +ls = ls
      args : Locals = SetAt{2n,Long{j},SetAt{1n,Long{i},SetAt{0n,Record{ptr,0n,borrowed(fields)},shared(ls)}}}
      Bool.pick(Flow,reads_only(body),
        return_bit(run_with(body,args,m,10n),ls,Revising{Saved{},rows,0n,Unknown{}}),Trap{})
    case _ _ _: normal

def framed_iteration(body: Code, ls: Locals, state: State, m: Nat) -> Flow:
  dispatch(~advance_step,~nested,~framed_call,body,Run{ls,EmptyStack{},state},m,0n,0n,0n)

def framed_step(n: Nat, body: Code, ls: Locals, state: State, m: Nat) -> Flow:
  match n:
    case 0n: framed_iteration(body,ls,state,m)
    case 1n+_: framed_iteration(body,ls,state,m)

def framed_loop(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match body:
    case Step{Get{i},Step{False32{},Step{LtS32{},rest}}}:
      rounds_by(~framed_step,limit,Step{Get{i},Step{False32{},Step{LtS32{},rest}}},Jump{0n,ls,state},m)
    case other: bounded(other,ls,state,first,m,limit)

# A cursor walk can stop at a row and write after the loop. Every
# predicate in the loop reads only borrowed tables.
def search_framed(code: Code, ls: Locals, m: Nat, table: List<&2,List<&2,Nat>>, key: Nat, record: S.Value,
                  links: List<&2,List<&2,Nat>>) -> S.Value:
  +ops = code
  +limit : Nat = 1n+S.rows(links)
  start : Flow = Run{ls,EmptyStack{},Revising{Saved{},table,0n,Unknown{}}}
  revision_result(machine(~framed_loop,ops,start,m,limit,limit,allowance(ops)),key,record)

def tail_query(code: Code,ls: Locals,m: Nat,+target: Immediate,+ids: List<&2,Immediate>,table: List<&2,List<&2,Nat>>,
               key: Nat,record: S.Value,links: List<&2,List<&2,Nat>>) -> S.Value:
  +ys = table
  +xs = links
  +depth : Nat = 1n+S.rows(ys)
  +visits : Nat = 1n+S.rows(xs)
  start : Flow = Run{ls,EmptyStack{},Revising{Saved{},ys,0n,Unknown{}}}
  linked = descend(depth,visits,target,layered(code,[target],ids,depth,visits))
  revision_result(limited(linked,start,m,visits),key,record)

# Two functions can call each other. The query calls itself and a helper,
# and the helper calls the query back. Every cycle passes through the
# query, so its calls alone spend the budget. A call to the helper runs
# the helper's own code, linked to the same child as the query around it.
def assisted(c: Code,+helper: Immediate,+body: Code) -> Code:
  match c:
    case End{}: End{}
    case Step{op,t}: Step{op,assisted(t,helper,body)}
    case Block{b,t}: Block{assisted(b,helper,body),assisted(t,helper,body)}
    case Loop{b,t}: Loop{assisted(b,helper,body),assisted(t,helper,body)}
    case Call{+i,+n,b,t}:
      Call{i,n,Bool.pick(Code,same_index(i,helper),Bool.pick(Code,Nat.is_eq(n,2n),body,exhausted()),b),assisted(t,helper,body)}
    case IfVoid{b,t}: IfVoid{assisted(b,helper,body),assisted(t,helper,body)}
    case IfElse{x,y,t}: IfElse{assisted(x,helper,body),assisted(y,helper,body),assisted(t,helper,body)}
    case If32{x,y,t}: If32{assisted(x,helper,body),assisted(y,helper,body),assisted(t,helper,body)}
    case If64{x,y,t}: If64{assisted(x,helper,body),assisted(y,helper,body),assisted(t,helper,body)}

def paired(+body: Code,+target: Immediate,+helper: Immediate,+other: Code,+child: Code,+visits: Nat) -> Code:
  relink(assisted(body,helper,relink(other,target,child,visits)),target,child,visits)

def descend_pair(depth: Nat,+visits: Nat,+target: Immediate,+helper: Immediate,+other: Code,+body: Code) -> Code:
  match depth:
    case 0n: exhausted()
    case 1n+n: paired(body,target,helper,other,descend_pair(n,visits,target,helper,other,body),visits)

# Both bodies can contain further queries, linked as in a tail query.
def pair_query(code: Code,ls: Locals,m: Nat,+target: Immediate,+helper: Immediate,other: Code,+ids: List<&2,Immediate>,
               table: List<&2,List<&2,Nat>>,key: Nat,record: S.Value,links: List<&2,List<&2,Nat>>) -> S.Value:
  +ys = table
  +xs = links
  +depth : Nat = 1n+S.rows(ys)
  +visits : Nat = 1n+S.rows(xs)
  start : Flow = Run{ls,EmptyStack{},Revising{Saved{},ys,0n,Unknown{}}}
  linked = descend_pair(depth,visits,target,helper,layered(other,[target],ids,depth,visits),layered(code,[target],ids,depth,visits))
  revision_result(limited(linked,start,m,visits),key,record)

# A caller outside the pair. Its own body asks the linked query, which gets
# the same budgets as when it is run directly. The caller can be the helper.
def enter_pair(code: Code,ls: Locals,m: Nat,+target: Immediate,+helper: Immediate,query: Code,other: Code,
               +ids: List<&2,Immediate>,table: List<&2,List<&2,Nat>>,key: Nat,record: S.Value,
               links: List<&2,List<&2,Nat>>) -> S.Value:
  +ys = table
  +xs = links
  +depth : Nat = 1n+S.rows(ys)
  +visits : Nat = 1n+S.rows(xs)
  start : Flow = Run{ls,EmptyStack{},Revising{Saved{},ys,0n,Unknown{}}}
  +linked = descend_pair(depth,visits,target,helper,layered(other,[target],ids,depth,visits),layered(query,[target],ids,depth,visits))
  revision_result(limited(relink(layered(code,[target],ids,depth,visits),target,linked,visits),start,m,visits),key,record)

# The caller has two backedges. Give its loop one block copy
# per visit. Keep all call bodies intact so their own signed walks
# still run under bounded, each with a fresh link-table budget.
def enter_scan(code: Code,ls: Locals,m: Nat,+target: Immediate,+helper: Immediate,query: Code,other: Code,
               +ids: List<&2,Immediate>,table: List<&2,List<&2,Nat>>,key: Nat,record: S.Value,
               links: List<&2,List<&2,Nat>>) -> S.Value:
  +ys = table
  +xs = links
  +depth : Nat = 1n+S.rows(ys)
  +visits : Nat = 1n+S.rows(xs)
  start : Flow = Run{ls,EmptyStack{},Revising{Saved{},ys,0n,Unknown{}}}
  +linked = descend_pair(depth,visits,target,helper,layered(other,[target],ids,depth,visits),layered(query,[target],ids,depth,visits))
  caller = assisted(layered(code,[target],ids,depth,visits),target,linked)
  revision_result(limited(budgeted(caller,visits,0n,[]),start,m,visits),key,record)

def run_framed(code: Code, ls: Locals, m: Nat, table: List<&2,List<&2,Nat>>, key: Nat, record: S.Value) -> S.Value:
  +xs = table
  walk_framed(code,ls,m,xs,key,record,xs)

def run_revised(code: Code, ls: Locals, m: Nat, table: List<&2,List<&2,Nat>>, key: Nat) -> S.Value:
  +table = table
  +key = key
  run_framed(code,ls,m,table,key,S.put(key,S.table(table),S.blank()))

# Straight-line host writes. Only the imported functions bound by the
# module audit have an effect. Import indices are one-based here so
# zero can represent an absent stream. A fault has no successful trace.
def stream(index: Immediate,out: Nat,err: Nat) -> S.Value:
  match index:
    case Groups{+i,0n}:
      S.choose(S.bit(Nat.is_eq(1n+i,out)),S.bit(False{}),
        S.choose(S.bit(Nat.is_eq(1n+i,err)),S.bit(True{}),S.Fault{}))
    case _: S.Fault{}

def bytes_of(v: Slot) -> S.Value:
  match v:
    case Packed{ptr,n,data}: S.Good{S.View{0n,n,data}}
    case _: S.Fault{}

def payload(i: Instr,ls: Locals) -> S.Value:
  match i:
    case Get{k}: bytes_of(get(ls,k))
    case StaticView{a,b,c,width}: bytes_of(read_view(ls,a,b,c,width))
    case EmptyView{a,b,c}:
      S.within(Bool.and(Nat.is_lt(a,128n),Bool.and(Nat.is_lt(b,128n),Nat.is_lt(c,64n))),S.view(Nil{}))
    case _: S.Fault{}

# At entry this slot holds the packed pointer and length left by the
# checked module initializer. Use a separate lookup from i64.const.
def global_view(ls: Locals,+a: Nat,+b: Nat,+c: Nat) -> S.Value:
  match ls:
    case SetAt{i,v,prev}: global_view(prev,a,b,c)
    case ImageAt{x,y,z,ptr,xs,prev}: global_view(prev,a,b,c)
    case GlobalView{x,y,z,xs,prev}:
      same = Bool.and(Nat.is_eq(a,x),Bool.and(Nat.is_eq(b,y),Nat.is_eq(c,z)))
      Bool.pick(S.Value,same,S.view(xs),global_view(prev,a,b,c))
    case _: S.Fault{}

# Specialized execution of a checked slice writer. The offset is
# reloaded through the same cell each turn. No addresses alias and
# there are ten consecutive writable bytes from the initial offset.
# A backedge after the tenth write is a fault.
def group_next(high: Nat, lo: Nat, xs: List<&2,Nat>, +at: Nat, later: S.Value) -> S.Value:
  match high:
    case 0n:
      +ys = S.replace_byte(xs,at,lo)
      S.Good{S.Pair{S.View{0n,S.count(ys),ys},S.Word{1n+at}}}
    case 1n+n: later

def group_machine(room: Nat,+width: Nat,+negative: Bool,+x: Nat,+xs: List<&2,Nat>,+at: Nat) -> S.Value:
  match room:
    case 0n: S.Fault{}
    case 1n+n:
      +lo = S.leb_word(7n,negative,x)
      next = S.replace_byte(xs,at,128n+lo)
      group_next(B.high(width,x),lo,xs,at,group_machine(n,width,negative,B.high(7n,x),next,1n+at))

def group_entry(signed: Bool,+x: Nat,xs: List<&2,Nat>,at: Nat) -> S.Value:
  match signed:
    case True{}:
      +negative = B.test(63n,x)
      group_machine(10n,6n,negative,S.leb_word(64n,negative,x),xs,at)
    case False{}:
      group_machine(10n,7n,False{},S.bits64(x),xs,at)

# Match complete store and backedge sequences. The bounds failure arm
# cannot be reached with ten bytes of room and the proved loop bound.
# The same empty-chain resolver path must apply to every memory access.
def group_shift(signed: Bool,code: Code) -> Bool:
  match signed code:
    case True{} Step{Get{3n},Step{Const64{7n},Step{ShrS64{},Step{Set{3n},Step{Br{0n},End{}}}}}}: True{}
    case False{} Step{Get{3n},Step{Const64{7n},Step{Shr64{},Step{Set{3n},Step{Br{0n},End{}}}}}}: True{}
    case _ _: False{}

def group_store(+signed: Bool,code: Code) -> Bool:
  match code:
    case Step{Get{7n},Step{True32{},Call{index1,2n,resolver1,Step{Get{8n},Step{StoreByte{},
         Step{Get{1n},Step{Tee{7n},Step{Small32{8n},Call{index2,2n,resolver2,Step{Load64{},
         Step{Const64{1n},Step{Add64{},Step{Set{5n},Step{Get{7n},Step{Small32{8n},
         Call{index3,2n,resolver3,Step{Get{5n},Step{Store64{},tail}}}}}}}}}}}}}}}}}}:
      ptrs = Bool.and(empty_resolver(resolver1),Bool.and(empty_resolver(resolver2),empty_resolver(resolver3)))
      Bool.and(ptrs,group_shift(signed,tail))
    case _: False{}

def group_payload(signed: Bool,code: Code) -> Bool:
  match code:
    case Step{Get{3n},Step{Const64{127n},Step{And64{},Step{Extended64{Groups{0n,1n}},Step{Or64{},
         Step{Wrap64{},Step{Mask32{},Step{And32{},Step{Set{8n},tail}}}}}}}}}:
      group_store(signed,tail)
    case _: False{}

def group_body(signed: Bool,code: Code) -> Bool:
  match code:
    case Step{Get{1n},Step{Small32{8n},Call{index1,2n,resolver1,Step{Load64{},Step{Tee{5n},
         Step{Get{4n},Step{Ge64{},IfVoid{Step{Small32{line},Step{Abort{abort},End{}}},Step{Get{6n},Step{Get{5n},
         Step{Wrap64{},Step{Add32{},Step{Set{7n},tail}}}}}}}}}}}}}:
      Bool.and(empty_resolver(resolver1),group_payload(signed,tail))
    case _: False{}

def group_last_store(code: Code) -> Bool:
  match code:
    case Step{Wrap64{},Step{Mask32{},Step{And32{},Step{Set{7n},Step{Get{6n},
         Step{True32{},Call{index1,2n,resolver1,Step{Get{7n},Step{StoreByte{},Step{Get{1n},
         Step{Tee{6n},Step{Small32{8n},Call{index2,2n,resolver2,Step{Load64{},Step{Const64{1n},
         Step{Add64{},Step{Set{3n},Step{Get{6n},Step{Small32{8n},Call{index3,2n,resolver3,
         Step{Get{3n},Step{Store64{},End{}}}}}}}}}}}}}}}}}}}}}}}:
      Bool.and(empty_resolver(resolver1),Bool.and(empty_resolver(resolver2),empty_resolver(resolver3)))
    case _: False{}

def group_last_byte(signed: Bool,code: Code) -> Bool:
  match signed code:
    case True{} Step{Const64{127n},Step{And64{},tail}}: group_last_store(tail)
    case False{} tail: group_last_store(tail)
    case _ _: False{}

def group_exit(signed: Bool,code: Code) -> Bool:
  match code:
    case Step{Get{0n},Step{Set{4n},Step{Get{1n},Step{Small32{8n},Call{index1,2n,resolver1,
         Step{Load64{},Step{Tee{5n},Step{Get{4n},Step{Count64{},Step{Shr64{},
         Step{Ge64{},IfVoid{Step{Small32{line},Step{Abort{abort},End{}}},Step{Get{4n},Step{Wrap64{},Step{Get{5n},
         Step{Wrap64{},Step{Add32{},Step{Set{6n},Step{Get{3n},tail}}}}}}}}}}}}}}}}}}}:
      Bool.and(empty_resolver(resolver1),group_last_byte(signed,tail))
    case _: False{}

def group_branch(ops: Code,last: Code) -> Maybe<&2,Bool>:
  match ops:
    case Block{Step{Get{3n},Step{Boundary64{True{},6n},Step{LtS64{},Step{BrIf{0n},Step{Get{3n},
         Step{Const64{64n},Step{LtS64{},Step{BrIf{2n},End{}}}}}}}}},body}:
      ok = Bool.and(group_body(True{},body),group_exit(True{},last))
      Bool.pick(Maybe<&2,Bool>,ok,Some{True{}},None{})
    case Step{Get{3n},Step{Extended64{Groups{0n,1n}},Step{Lt64{},Step{BrIf{1n},body}}}}:
      ok = Bool.and(group_body(False{},body),group_exit(False{},last))
      Bool.pick(Maybe<&2,Bool>,ok,Some{False{}},None{})
    case _: None{}

def group_mode(code: Code) -> Maybe<&2,Bool>:
  match code:
    case Block{Step{Get{2n},Step{Set{3n},Step{Get{0n},Step{Tee{4n},Step{Wrap64{},
         Step{Set{6n},Step{Get{4n},Step{Count64{},Step{Shr64{},Step{Set{4n},Block{Loop{ops,End{}},last}}}}}}}}}}},End{}}:
      group_branch(ops,last)
    case _: None{}

# In the inlined loop, the offset reference is local 6 and the word
# is local 16. Rename the six working registers injectively to reuse
# the standalone store proof. Calls have their own untouched locals.
def group_local(i: Nat) -> Nat:
  match i:
    case 6n: 1n
    case 7n: 6n
    case 8n: 7n
    case 9n: 8n
    case 16n: 3n
    case 17n: 4n
    case 18n: 5n
    case _: 99n

def group_locals(code: Code) -> Code:
  match code:
    case Step{Get{i},tail}: Step{Get{group_local(i)},group_locals(tail)}
    case Step{Tee{i},tail}: Step{Tee{group_local(i)},group_locals(tail)}
    case Step{Set{i},tail}: Step{Set{group_local(i)},group_locals(tail)}
    case Step{op,tail}: Step{op,group_locals(tail)}
    case Call{i,n,f,tail}: Call{i,n,f,group_locals(tail)}
    case IfVoid{yes,tail}: IfVoid{yes,group_locals(tail)}
    case other: other

def inline_store(code: Code) -> Bool:
  match code:
    case Step{Get{7n},Step{True32{},Call{index1,2n,resolver1,Step{Get{8n},Step{StoreByte{},
         Step{Get{6n},Step{Small32{8n},Call{index2,2n,resolver2,Step{Load64{},Step{Const64{1n},
         Step{Add64{},Step{Set{15n},Step{Get{6n},Step{Small32{8n},Call{index3,2n,resolver3,
         Step{Get{15n},Step{Store64{},End{}}}}}}}}}}}}}}}}}}:
      Bool.and(empty_resolver(resolver1),Bool.and(empty_resolver(resolver2),empty_resolver(resolver3)))
    case _: False{}

def inline_last(code: Code) -> Bool:
  match code:
    case Step{Get{6n},Step{Small32{8n},Call{index1,2n,resolver1,Step{Load64{},Step{Tee{17n},
         Step{Get{15n},Step{Count64{},Step{Shr64{},Step{Ge64{},IfVoid{Step{Small32{line},Step{Abort{abort},End{}}},
         Step{Get{15n},Step{Wrap64{},Step{Get{17n},Step{Wrap64{},Step{Add32{},
         Step{Set{7n},Step{Get{16n},Step{Const64{127n},Step{And64{},Step{Wrap64{},
         Step{Mask32{},Step{And32{},Step{Set{8n},tail}}}}}}}}}}}}}}}}}}}}}}}:
      Bool.and(empty_resolver(resolver1),inline_store(tail))
    case _: False{}

def inline_loop(code: Code) -> Bool:
  match code:
    case Block{Step{Get{16n},Step{Boundary64{True{},6n},Step{LtS64{},Step{BrIf{0n},Step{Get{16n},
         Step{Const64{64n},Step{LtS64{},Step{BrIf{2n},End{}}}}}}}}},body}:
      group_body(True{},group_locals(body))
    case _: False{}

def inline_groups(code: Code) -> Bool:
  match code:
    case Step{Get{15n},Step{Tee{17n},Step{Wrap64{},Step{Set{7n},Step{Get{17n},
         Step{Count64{},Step{Shr64{},Step{Set{17n},Block{Loop{ops,End{}},last}}}}}}}}}:
      Bool.and(inline_loop(ops),inline_last(last))
    case _: False{}

# An empty alias list makes the mirror return without storing.
def empty_mirror(code: Code) -> Bool:
  match code:
    case Block{Loop{Step{ReadAliases{},Step{Set{2n},Loop{Step{Get{2n},Step{Eqz32{},Step{BrIf{2n},rest}}},End{}}}},End{}},End{}}: True{}
    case _: False{}

# The output header is unshared, so its branch over the indirect
# update always succeeds. The cursor and length use the copy size.
def inline_publish(code: Code) -> Bool:
  match code:
    case Step{Get{8n},Step{Get{15n},Step{Wrap64{},Step{Get{4n},Step{Copy{},
         Step{Get{7n},Step{Get{9n},Step{Store32{0n},Step{Get{6n},Step{Get{5n},
         Step{Store32{4n},Step{Get{6n},Step{Small32{4n},Call{index1,2n,resolver1,Block{Step{Get{6n},Step{Load32{20n},Step{Eqz32{},Step{BrIf{0n},Step{Get{6n},
         Step{Get{5n},Step{Small32{loc},Step{DeadCall{target},End{}}}}}}}}},End{}}}}}}}}}}}}}}}}:
      empty_mirror(resolver1)
    case _: False{}

def inline_pages(code: Code) -> Bool:
  match code:
    case Step{Get{8n},Step{Get{16n},Step{Wrap64{},Step{Add32{},Step{Tee{9n},
         Step{Pages{},Step{Small32{16n},Step{Shl32{},Step{Gt32{},IfVoid{Step{Get{9n},Step{Small32{16n},Step{Shr32{},Step{Get{9n},Step{Mask16{},
         Step{And32{},Step{Eqz32{},Step{Eqz32{},Step{Add32{},Step{Pages{},
         Step{Sub32{},Step{Grow{},Step{MinusOne{},Step{Eq32{},IfVoid{Step{Small32{line},Step{Abort{abort},End{}}},End{}}}}}}}}}}}}}}}},tail}}}}}}}}}}:
      inline_publish(tail)
    case _: False{}

def inline_space(code: Code) -> Bool:
  match code:
    case Step{Get{16n},Step{Wrap64{},Step{Set{5n},Step{Get{4n},Step{Extend32{},
         Step{Const64{1n},Step{Mul64{},Step{Set{16n},Step{Get{6n},Step{Load32{8n},
         Step{Tee{7n},Step{Load32{0n},Step{Tee{8n},Step{Get{7n},Step{Load32{8n},
         Step{Lt32{},Step{Get{8n},Step{Get{7n},Step{Gt32{},Step{Or32{},
         Step{Get{16n},Step{Get{7n},Step{Get{8n},Step{Sub32{},Step{Extend32{},
         Step{Gt64{},Step{Or32{},IfVoid{Step{Small32{line},Step{Abort{abort},End{}}},tail}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      inline_pages(tail)
    case _: False{}

def inline_size(code: Code) -> Bool:
  match code:
    case Step{Get{6n},Step{Load32{20n},Step{Eqz32{},If32{Step{Get{6n},Step{Load32{4n},End{}}},Step{Get{6n},Step{Small32{loc},Step{DeadCall{target},Step{Count64{},Step{Shr64{},
         Step{Wrap64{},End{}}}}}}},
         Step{Extend32{},Step{Get{4n},Step{Extend32{},Step{Add64{},Step{Tee{16n},
         Step{Boundary64{False{},32n},Step{Gt64{},IfVoid{Step{Small32{line},Step{Abort{abort},End{}}},tail}}}}}}}}}}}}:
      inline_space(tail)
    case _: False{}

# The new view packs the same pointer with the cursor reloaded from
# the stack. Its length is the high half, used by all three updates.
def inline_prefix(code: Code) -> Bool:
  match code:
    case Step{Get{15n},Step{Wrap64{},Step{Extend32{},Step{Get{16n},Step{Count64{},
         Step{Shl64{},Step{Or64{},Step{Tee{15n},Step{Count64{},Step{Shr64{},
         Step{Wrap64{},Step{Set{4n},tail}}}}}}}}}}}}:
      inline_size(tail)
    case _: False{}

def inline_append(code: Code) -> Bool:
  match code:
    case Step{Get{0n},Step{Small32{24n},Call{index1,2n,resolver1,Step{Set{6n},Step{Get{4n},
         Step{Small32{11n},Call{index2,2n,resolver2,Step{Extend32{},Step{Const64{11n},Step{Count64{},
         Step{Shl64{},Step{Or64{},Step{Set{15n},Step{Get{5n},Step{Small32{8n},
         Call{index3,2n,resolver3,Step{Load64{},Step{Tee{16n},Step{Get{15n},Step{Count64{},
         Step{Shr64{},Step{Gt64{},IfVoid{Step{Small32{line},Step{Abort{abort},End{}}},tail}}}}}}}}}}}}}}}}}}}}}}}:
      ok = Bool.and(empty_resolver(resolver1),Bool.and(empty_resolver(resolver2),empty_resolver(resolver3)))
      Bool.and(ok,inline_prefix(tail))
    case _: False{}

# At this point the entire append is a terminal operation. The bounds
# test uses the length of the scratch view, which store8 preserves.
# The same checked endpoint controls the copy and both publications.
def append_groups(xs: List<&2,Nat>,after: S.Value) -> S.Value:
  match after:
    case S.Good{S.Pair{S.View{0n,size,data},S.Word{+end}}}:
      S.within(Nat.is_le(end,size),S.Good{S.Buffer{xs,S.take_bytes(end,data)}})
    case _: S.Fault{}

def inline_bytes(xs: List<&2,Nat>,word: Slot,buf: Slot,offset: Slot) -> Flow:
  match word buf offset:
    case Wide{x} Parcel{data} Parcel{1n <> 0n <> 0n <> 0n <> 0n <> 0n <> 0n <> 0n <> Nil{}}:
      result = append_groups(xs,group_entry(True{},x,data,1n))
      Run{SetAt{3n,Frame{0n},BaseLocals{}},EmptyStack{},FinalAppend{Saved{},48n,result}}
    case _ _ _: Trap{}

# Check the actual addresses from the prologue. The eleven bytes at 0
# and the eight-byte offset at 16 lie in disjoint parts of this frame.
def inline_slots(saved: Stack,state: State,out: Slot,sp: Slot,base: Slot,at: Slot,
                 ref: Slot,view: Slot,word: Slot) -> Flow:
  match saved state out sp base at ref view:
    case EmptyStack{} Writing{Saved{},xs,Nil{},0n,0n,11n,Area{48n,+mem,Unknown{}}}
         Output{_,_,11n,Unknown{}} Frame{0n} Frame{0n} Frame{16n} Frame{16n} FrameView{0n,11n}:
      inline_bytes(xs,word,fetch(11n,0n,mem),fetch(8n,16n,mem))
    case _ _ _ _ _ _ _ _: Trap{}

def inline_block(body: Code,tail: Code,ls: Locals,saved: Stack,state: State,normal: Flow) -> Flow:
  +ls = ls
  +body = body
  +tail = tail
  ok = Bool.and(inline_groups(body),inline_append(tail))
  next = inline_slots(saved,state,get(ls,0n),get(ls,3n),get(ls,4n),get(ls,5n),get(ls,6n),get(ls,15n),get(ls,16n))
  Bool.pick(Flow,ok,next,normal)

# Do not expose stale locals or scratch after the final copy. Only
# structural exits and restoration of the saved frame remain legal.
def inline_exit(i: Instr,s: Stack,ls: Locals,sp: Slot,top: Nat,result: S.Value) -> Flow:
  match i s top:
    case Br{d} EmptyStack{} n: Jump{d,ls,FinalAppend{sp,n,result}}
    case Get{3n} EmptyStack{} 48n:
      +ls = ls
      Run{ls,Push{get(ls,3n),EmptyStack{}},FinalAppend{sp,48n,result}}
    case WriteFrame{} Push{Frame{0n},EmptyStack{}} 48n:
      Run{ls,EmptyStack{},FinalAppend{sp,0n,result}}
    case _ _ _: Trap{}

def private_step(state: State,i: Instr,s: Stack,ls: Locals,m: Nat,budget: Nat) -> Flow:
  match state i s:
    case FinalAppend{sp,top,result} op stack: inline_exit(op,stack,ls,sp,top,result)
    # The scratch cursor starts at one, just past the opcode. Inspect
    # the literal only in this private workspace, never on a table cell.
    case Writing{sp,buf,ys,n,pos,cap,Area{+top,mem,Unknown{}}} Store64{} Push{Long{1n},Push{Frame{+at},rest}}:
      area : Workspace = Area{top,put_bytes(1n <> zeros(7n),at,mem),Unknown{}}
      Fork{Nat.is_le(8n+at,top),Run{ls,rest,Writing{sp,buf,ys,n,pos,cap,area}},Trap{}}
    case st op stack: advance_step(op,stack,ls,st,m,budget)

def inline_step(i: Instr,s: Stack,ls: Locals,state: State,m: Nat,budget: Nat) -> Flow:
  private_step(state,i,s,ls,m,budget)

def signed_op(+code: Code,+ls: Locals,m: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe(dispatch_by(~inline_block,~inline_step,~bounded,~ordinary_call,code,start,m,10n,10n,allowance(code)))

# A constant writer keeps an eight-byte pair frame live across a call
# to the signed opcode writer. Only an untouched output and the three
# scalar/pointer arguments may cross this boundary. The nested execution
# starts at the caller's top and may use the remaining 48 bytes.
def called_op(+body: Code,ls: Locals,m: Nat,ptr: Nat,xs: List<&2,Nat>,op: Nat,x: Nat) -> Flow:
  out : Slot = Output{ptr,xs,11n,Unknown{}}
  args : Locals = SetAt{2n,Wide{x},SetAt{1n,Small{op},SetAt{0n,out,BaseLocals{}}}}
  after : State = FinalAppend{Saved{},8n,signed_op(body,args,m)}
  Fork{Nat.is_le(allowance(body),48n),Run{ls,EmptyStack{},after},Trap{}}

def constant_call(body: Code,arity: Nat,stack: Stack,state: State,ls: Locals,m: Nat,normal: Flow) -> Flow:
  match arity stack state:
    case 3n Push{Wide{x},Push{Small{op},Push{Output{ptr,_,11n,Unknown{}},EmptyStack{}}}}
         Writing{Saved{},xs,Nil{},0n,0n,11n,Area{8n,mem,Unknown{}}}:
      called_op(body,ls,m,ptr,xs,op,x)
    case 3n Push{Long{x},Push{Small{op},Push{Output{ptr,_,11n,Unknown{}},EmptyStack{}}}}
         Writing{Saved{},xs,Nil{},0n,0n,11n,Area{8n,mem,Unknown{}}}:
      called_op(body,ls,m,ptr,xs,op,x)
    case _ _ _: normal

def constant_exit(i: Instr,s: Stack,ls: Locals,sp: Slot,top: Nat,result: S.Value) -> Flow:
  match i s top:
    case Br{d} EmptyStack{} n: Jump{d,ls,FinalAppend{sp,n,result}}
    case Get{i} EmptyStack{} 8n:
      +ls = ls
      Run{ls,Push{get(ls,i),EmptyStack{}},FinalAppend{sp,8n,result}}
    case RestoreAliases{} Push{Flag{False{}},EmptyStack{}} 8n:
      Run{ls,EmptyStack{},FinalAppend{sp,8n,result}}
    case WriteFrame{} Push{Frame{0n},EmptyStack{}} 8n:
      Run{ls,EmptyStack{},FinalAppend{sp,0n,result}}
    case _ _ _: Trap{}

# The i32 short test wraps -64 from i64. Its sign-extended byte is
# 0xc0. Comparing the i32 value with this bound preserves signed order.
def constant_check(i: Instr,s: Stack,ls: Locals,st: State,m: Nat,budget: Nat) -> Flow:
  match i s:
    case Wrap64{} Push{Limit{True{},6n},rest}:
      Run{ls,Push{Signed8{192n},rest},st}
    case LtS32{} Push{Signed8{192n},Push{Full32{x},rest}}:
      Run{ls,Push{Flag{Bool.not(S.lower_bound(6n,B.extend(31n,32n,x)))},rest},st}
    case op stack: advance_step(op,stack,ls,st,m,budget)

def constant_step(i: Instr,s: Stack,ls: Locals,state: State,m: Nat,budget: Nat) -> Flow:
  match state:
    case FinalAppend{sp,top,result}: constant_exit(i,s,ls,sp,top,result)
    case st: constant_check(i,s,ls,st,m,budget)

def write_constant(code: Code,+ls: Locals,m: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe(dispatch(~constant_step,~bounded,~constant_call,code,start,m,10n,10n,8n))

# A frameless guard may skip both calls. Otherwise the first writes
# at most eleven bytes and the second writes at most one. Each sees
# the original output pointer and flag globals, and must restore its
# own stack. Both argument loads and their order are checked here.
def constant_result(code: Code,ls: Locals,m: Nat) -> S.Value:
  match code ls:
    case Block{Block{Step{Get{1n},Step{Const64{0n},Step{Eq64{},Step{BrIf{0n},
         Step{Get{0n},Step{Get{1n},Call{index,2n,left,Step{Get{0n},Step{Const64{op},
         Call{index2,2n,right,End{}}}}}}}}}}},Step{Br{0n},End{}}},End{}}
         SetAt{1n,Wide{+x},SetAt{0n,Output{+ptr,+xs,12n,Unknown{}},+base}}:
      a : Locals = SetAt{1n,Wide{x},SetAt{0n,Output{ptr,xs,11n,Unknown{}},base}}
      b : Locals = SetAt{1n,Wide{op},SetAt{0n,Output{ptr,Nil{},1n,Unknown{}},base}}
      +m = m
      both = S.apply(~S.splice,write_constant(left,a,m),run_with(right,b,m,10n))
      S.choose(S.bit(Nat.is_eq(x,0n)),S.buffer(xs),both)
    case body args: write_constant(body,args,m)

# Constants passed to an outlined writer keep their compact immediate.
# Compute on the two's complement bits, low bit first, so no literal
# expands to a unary natural. Nil means that the slot is not a literal.
def literal64(v: Slot) -> List<&2,Bool>:
  match v:
    case Long{n}: B.digits(64n,n)
    case Limit{negative,k}: B.endpoint(negative,k)
    case Power{k}: B.unit64(k)
    case Pattern{+bits}: Bool.pick(List<&2,Bool>,Nat.is_eq(B.width(bits),64n),bits,Nil{})
    case _: Nil{}

def literal32_bits(v: Slot) -> List<&2,Bool>:
  match v:
    case Flag{b}: B.digits(32n,Bool.pick(Nat,b,1n,0n))
    case Small{n}: B.digits(32n,n)
    case Large{n}: B.digits(32n,n)
    case Full32{n}: B.digits(32n,n)
    case Offset{n}: B.digits(32n,n)
    case AllOnes32{}: B.ones(32n)
    case Mask{}: B.digits(32n,255n)
    case LowMask{}: B.expand([127n,127n,3n],32n)
    case Pattern{+bits}: Bool.pick(List<&2,Bool>,Nat.is_eq(B.width(bits),32n),bits,Nil{})
    case _: Nil{}

def signed_below(xs: List<&2,Bool>,ys: List<&2,Bool>,less: Bool) -> Bool:
  B.signed_below(xs,ys,less)

def literal_binary(i: Instr,a: List<&2,Bool>,b: List<&2,Bool>) -> Slot:
  match i:
    case LtS64{}: Flag{signed_below(a,b,False{})}
    case GeS64{}: Flag{Bool.not(signed_below(a,b,False{}))}
    case LtS32{}: Flag{signed_below(a,b,False{})}
    case GeS32{}: Flag{Bool.not(signed_below(a,b,False{}))}
    case And64{}: Pattern{B.intersect(a,b)}
    case And32{}: Pattern{B.intersect(a,b)}
    case Or64{}: Pattern{B.union(a,b)}
    case _: Unknown{}

# The kernel evaluates by name. Matching each bit before it is stored
# keeps a later use from repeating the arithmetic that produced it.
def settle_bits(bits: List<&2,Bool>,next: List<&2,Bool> -> Flow) -> Flow:
  match bits:
    case Nil{}: next(Nil{})
    case True{} <> rest: settle_bits(rest,known => next(True{} <> known))
    case False{} <> rest: settle_bits(rest,known => next(False{} <> known))

def settle_byte(n: Nat,next: Nat -> Flow) -> Flow:
  match n:
    case 0n: next(0n)
    case 1n+k: settle_byte(k,known => next(1n+known))

def settle_bytes(xs: List<&2,Nat>,next: List<&2,Nat> -> Flow) -> Flow:
  match xs:
    case Nil{}: next(Nil{})
    case x <> rest: settle_byte(x,known => settle_bytes(rest,tail => next(known <> tail)))

def push_literal(v: Slot,ls: Locals,s: Stack,st: State) -> Flow:
  match v:
    case Pattern{bits}: settle_bits(bits,known => push(Pattern{known},ls,s,st))
    case Small{n}: settle_byte(n,known => push(Small{known},ls,s,st))
    case Flag{True{}}: push(Flag{True{}},ls,s,st)
    case Flag{False{}}: push(Flag{False{}},ls,s,st)
    case _: Trap{}

# The width belongs to the instruction. Both operands must have it.
def literal_pair(i: Instr,n: Nat,+a: List<&2,Bool>,+b: List<&2,Bool>,ls: Locals,s: Stack,st: State) -> Flow:
  +n = n
  ok = Bool.and(Nat.is_eq(B.width(a),n),Nat.is_eq(B.width(b),n))
  push_literal(Bool.pick(Slot,ok,literal_binary(i,a,b),Unknown{}),ls,s,st)

def literal_unary(n: Nat,+bits: List<&2,Bool>,result: Slot,ls: Locals,s: Stack,st: State) -> Flow:
  push_literal(Bool.pick(Slot,Nat.is_eq(B.width(bits),n),result,Unknown{}),ls,s,st)

# An aligned word in the live frame is eight little-endian bytes.
def literal_bytes64(n: Nat,+bits: List<&2,Bool>) -> List<&2,Nat>:
  match n:
    case 0n: Nil{}
    case 1n+k: B.value(B.truncate(8n,bits)) <> literal_bytes64(k,B.skip(8n,bits))

def joined_bytes(xs: List<&2,Nat>) -> Nat:
  match xs:
    case Nil{}: 0n
    case x <> rest: B.join(8n,x,joined_bytes(rest))

def loaded_word(v: Slot) -> Slot:
  match v:
    case Parcel{xs}: Long{joined_bytes(xs)}
    case _: Unknown{}

def store_literal(+bits: List<&2,Bool>,at: Nat,ls: Locals,s: Stack,st: State) -> Flow:
  done = settle_bytes(literal_bytes64(8n,bits),known => write_bytes(Parcel{known},Frame{at},ls,s,st))
  Fork{Nat.is_eq(B.width(bits),64n),done,Trap{}}

# A byte address computed from the cursor must stay in the live frame.
def literal_address(+at: Nat,ls: Locals,s: Stack,st: State) -> Flow:
  match st:
    case Writing{sp,buf,ys,n,pos,cap,Area{+top,mem,image}}:
      Fork{Nat.is_lt(at,top),Run{ls,Push{Frame{at},s},Writing{sp,buf,ys,n,pos,cap,Area{top,mem,image}}},Trap{}}
    case _: Trap{}

def literal_op(i: Instr,s: Stack,ls: Locals,+st: State) -> Flow:
  match i s:
    case Wrap64{} Push{v,rest}:
      +bits = literal64(v)
      literal_unary(64n,bits,Pattern{B.truncate(32n,bits)},ls,rest,st)
    case ExtendS32{} Push{v,rest}:
      +bits = literal32_bits(v)
      literal_unary(32n,bits,Pattern{B.signed32(bits)},ls,rest,st)
    case And32{} Push{Mask{},Push{v,rest}}:
      +bits = literal32_bits(v)
      literal_unary(32n,bits,Small{B.value(B.truncate(8n,bits))},ls,rest,st)
    case ShrS64{} Push{Long{7n},Push{v,rest}}:
      +bits = literal64(v)
      literal_unary(64n,bits,Pattern{B.pad(64n,B.at(63n,bits),B.skip(7n,bits))},ls,rest,st)
    case Add32{} Push{Offset{n},Push{Frame{at},rest}}:
      literal_address(Nat.add(at,n),ls,rest,st)
    case Load64{} Push{Frame{at},rest}:
      push(loaded_word(block_load(8n,Frame{at},st)),ls,rest,st)
    case Store64{} Push{v,Push{Frame{at},rest}}:
      store_literal(literal64(v),at,ls,rest,st)
    case LtS64{} Push{b,Push{a,rest}}: literal_pair(LtS64{},64n,literal64(a),literal64(b),ls,rest,st)
    case GeS64{} Push{b,Push{a,rest}}: literal_pair(GeS64{},64n,literal64(a),literal64(b),ls,rest,st)
    case And64{} Push{b,Push{a,rest}}: literal_pair(And64{},64n,literal64(a),literal64(b),ls,rest,st)
    case Or64{} Push{b,Push{a,rest}}: literal_pair(Or64{},64n,literal64(a),literal64(b),ls,rest,st)
    case LtS32{} Push{b,Push{a,rest}}: literal_pair(LtS32{},32n,literal32_bits(a),literal32_bits(b),ls,rest,st)
    case GeS32{} Push{b,Push{a,rest}}: literal_pair(GeS32{},32n,literal32_bits(a),literal32_bits(b),ls,rest,st)
    case And32{} Push{b,Push{a,rest}}: literal_pair(And32{},32n,literal32_bits(a),literal32_bits(b),ls,rest,st)
    case _ _: Trap{}

# The ordinary rules go first. Except for the two cases in literal_step,
# only an instruction they reject can use the literal rules.
def literal_retry(f: Flow,i: Instr,s: Stack,ls: Locals,st: State) -> Flow:
  match f:
    case Trap{}: literal_op(i,s,ls,st)
    case other: other

def literal_rules(+i: Instr,+s: Stack,+ls: Locals,+st: State,m: Nat,budget: Nat) -> Flow:
  literal_retry(advance_step(i,s,ls,st,m,budget),i,s,ls,st)

# Outside a row under construction the ordinary rules reject this
# store, but only after inspecting the caller's bytes. Those can be
# variables here, so select the literal rule first. A constant of
# 512 or more starts as bits instead of a long unary natural. The
# ordinary rules still handle the masks of the unsigned encoder. Both
# forms denote the same 64 bits.
def literal_step(i: Instr,s: Stack,ls: Locals,st: State,m: Nat,budget: Nat) -> Flow:
  match i s st:
    case Store64{} Push{Long{x},Push{Frame{at},rest}} Writing{sp,buf,ys,n,pos,cap,Area{top,mem,Unknown{}}}:
      store_literal(B.digits(64n,x),at,ls,rest,Writing{sp,buf,ys,n,pos,cap,Area{top,mem,Unknown{}}})
    case Extended64{Groups{low,4n++high}} s st:
      push_literal(Pattern{B.expand([low,4n+high],64n)},ls,s,st)
    case i s st: literal_rules(i,s,ls,st,m,budget)

# A loop in the signed encoder runs once per emitted group. Another
# pass cannot allocate a frame or move the scratch pointer.
def literal_turn(remaining: Nat,body: Code,ls: Locals,state: State,m: Nat) -> Flow:
  drive(~literal_step,~nested,body,Run{ls,EmptyStack{},state},m,0n,0n,0n)

def literal_loop(body: Code,ls: Locals,state: State,first: Flow,m: Nat,limit: Nat) -> Flow:
  match body:
    case Block{Step{Get{i},tail},rest}:
      rounds_by(~literal_turn,limit,Block{Step{Get{i},tail},rest},Jump{0n,ls,state},m)
    case other: bounded(other,ls,state,first,m,limit)

def fixed_in(+code: Code,f: Flow,m: Nat,budget: Nat) -> Flow:
  drive(~literal_step,~literal_loop,code,f,m,10n,10n,budget)

# A fixed sequence of writer calls nests frames above the caller's.
# The budget is the checked peak of all simultaneously live frames.
def fixed_writer(+code: Code,+ls: Locals,m: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe(fixed_in(code,start,m,reservation(code)))

# A pair of writes reloads the field pointer twice. Execute each
# address calculation and its checked helper calls in order. Only
# the header pointer can be observed before either writer runs.
type FieldCall is Data:
  MissingField{}
  FieldWriter{body: Code,value: Nat,tail: Code}

def field_argument(inst: Instr) -> Bool:
  match inst:
    case Get{1n}: True{}
    case Const64{v}: True{}
    case Extended64{v}: True{}
    case Count64{}: True{}
    case _: False{}

def field_loaded(ok: Bool,f: Flow,body: Code,tail: Code) -> FieldCall:
  match ok f:
    case True{} Fork{True{},yes,_}: field_loaded(True{},yes,body,tail)
    case True{} Fork{False{},_,no}: field_loaded(True{},no,body,tail)
    case True{} Run{_,Push{Long{v},Push{Header{_,Packed{_,_,_}},EmptyStack{}}},Plain{Saved{}}}:
      FieldWriter{body,v,tail}
    case _ _: MissingField{}

def field_operand(code: Code,ls: Locals,m: Nat) -> FieldCall:
  match code:
    case Step{Get{0n},Step{Large32{size},Call{index0,2n,resolver0,Step{Small32{off},Step{Add32{},
         Step{Small32{4n},Call{index1,2n,resolver1,Step{Small32{4n},Call{index2,2n,resolver2,Step{Load32{0n},Step{+operand,Call{index,2n,body,tail}}}}}}}}}}}}:
      setup : Code = Step{Get{0n},Step{Large32{size},Call{index0,2n,resolver0,Step{Small32{off},Step{Add32{},
         Step{Small32{4n},Call{index1,2n,resolver1,Step{Small32{4n},Call{index2,2n,resolver2,Step{Load32{0n},Step{operand,End{}}}}}}}}}}}}
      field_loaded(field_argument(operand),exec(setup,Run{ls,EmptyStack{},Plain{Saved{}}},m),body,tail)
    case _: MissingField{}

def pair_exit(code: Code,early: Bool) -> Bool:
  match code early:
    case End{} False{}: True{}
    case Step{Br{1n},End{}} True{}: True{}
    case _ _: False{}

def second_write(call: FieldCall,early: Bool,first: Code,x: Nat,ls: Locals,xs: List<&2,Nat>,+h: Nat,+m: Nat) -> S.Value:
  match call:
    case FieldWriter{last,y,exit}:
      +base = shared(ls)
      a : Locals = SetAt{1n,Wide{x},SetAt{0n,Output{h,xs,11n,Unknown{}},base}}
      b : Locals = SetAt{1n,Wide{y},SetAt{0n,Output{h,Nil{},1n,Unknown{}},base}}
      both = S.apply(~S.splice,write_constant(first,a,m),run_with(last,b,m,10n))
      Bool.pick(S.Value,pair_exit(exit,early),both,S.Fault{})
    case MissingField{}: S.Fault{}

def first_write(call: FieldCall,early: Bool,+ls: Locals,xs: List<&2,Nat>,h: Nat,+m: Nat) -> S.Value:
  match call:
    case FieldWriter{first,x,tail}:
      second_write(field_operand(tail,ls,m),early,first,x,ls,xs,h,m)
    case MissingField{}: S.Fault{}

def field_writes(code: Code,early: Bool,+ls: Locals,xs: List<&2,Nat>,h: Nat,+m: Nat) -> S.Value:
  first_write(field_operand(code,ls,m),early,ls,xs,h,m)

def field_guard(ok: Bool,f: Flow,x: Nat,rest: S.Value,done: S.Value) -> S.Value:
  match ok f:
    case True{} Run{_,Push{Long{v},EmptyStack{}},Plain{Saved{}}}:
      S.choose(S.bit(Nat.is_ne(x,v)),rest,done)
    case _ _: S.Fault{}

# A taken br_if skips this whole arm. The fallthrough must leave
# the outer block after its writes, or leave immediately.
def field_arms(code: Code,+ls: Locals,+xs: List<&2,Nat>,+h: Nat,+x: Nat,+m: Nat) -> S.Value:
  match code:
    case Block{Step{Get{1n},Step{+tag,Step{Ne64{},Step{BrIf{0n},+body}}}},tail}:
      done = Bool.pick(S.Value,pair_exit(body,True{}),S.buffer(xs),field_writes(body,True{},ls,xs,h,m))
      field_guard(field_argument(tag),step(tag,EmptyStack{},ls,Plain{Saved{}},m),
        x,field_arms(tail,ls,xs,h,x,m),done)
    case other: field_writes(other,False{},ls,xs,h,m)

def field_sequence(code: Code,+ls: Locals,m: Nat) -> S.Value:
  match code ls:
    case Block{body,End{}} SetAt{1n,Long{x},SetAt{0n,
         Record{r,0n,Cell{off,Header{h,Packed{p,n,xs}},Unknown{}}},base}}:
      field_arms(body,ls,xs,h,x,m)
    case _ _: S.Fault{}

def field_pairs(+code: Code,ls: Locals,m: Nat) -> S.Value:
  Bool.pick(S.Value,Nat.is_le(56n,reservation(code)),field_sequence(code,ls,m),S.Fault{})

# Give the writer only the projected byte header. A load through any
# other field yields Unknown. Its output and the initial writing state
# share the same header and available capacity.
def field_result(code: Code,ls: Locals,m: Nat) -> S.Value:
  match ls:
    case SetAt{2n,Long{x},SetAt{1n,Long{w},SetAt{0n,
         Record{r,0n,Cell{off,Header{h,Packed{p,n,xs}},Unknown{}}},BaseLocals{}}}}:
      +out : Slot = Output{h,xs,11n,Unknown{}}
      receiver : Slot = Record{r,0n,Cell{off,out,Unknown{}}}
      args : Locals = SetAt{2n,Wide{x},SetAt{1n,Long{w},SetAt{0n,receiver,BaseLocals{}}}}
      start : Flow = Run{args,EmptyStack{},initial(out)}
      observe(dispatch(~constant_step,~bounded,~constant_call,code,start,m,10n,10n,8n))
    case _: S.Fault{}

def field_const(+code: Code,ls: Locals,m: Nat) -> S.Value:
  Bool.pick(S.Value,Nat.is_le(56n,reservation(code)),field_result(code,ls,m),S.Fault{})

# Lend the referenced byte array to one body. Every other field of the
# record stays readable, and nothing in the record can be written.
def lent(fields: Slot,room: Nat) -> Slot:
  match fields:
    case Cell{at,Header{h,Packed{p,n,xs}},rest}: Cell{at,Output{h,Nil{},room,Unknown{}},rest}
    case Cell{at,value,rest}: Cell{at,value,lent(rest,room)}
    case _: Unknown{}

def lent_prefix(fields: Slot) -> List<&2,Nat>:
  match fields:
    case Cell{at,Header{h,Packed{p,n,xs}},rest}: xs
    case Cell{at,value,rest}: lent_prefix(rest)
    case _: Nil{}

def field_receiver(record: Slot,room: Nat) -> Slot:
  match record:
    case Record{r,0n,cells}: Record{r,0n,lent(cells,room)}
    case _: Unknown{}

def field_prefix(record: Slot) -> List<&2,Nat>:
  match record:
    case Record{r,0n,cells}: lent_prefix(cells)
    case _: Nil{}

# Lengths and addresses read before a call are stale after it. Keep only
# values that no append can change. This clears the locals of the body
# that makes the call. undeferred does the same for each caller above it,
# and field_block and calls_apart exclude every other place.
def lasting(value: Slot) -> Slot:
  match value:
    case Record{a,at,cells}: Record{a,at,cells}
    case Output{h,xs,n,image}: Output{h,xs,n,image}
    case Packed{p,n,xs}: Packed{p,n,xs}
    case Long{x}: Long{x}
    case Wide{x}: Wide{x}
    case Full32{x}: Full32{x}
    case Small{x}: Small{x}
    case Flag{b}: Flag{b}
    case Frame{0n}: Frame{0n}
    case _: Unknown{}

def lasting_locals(ls: Locals) -> Locals:
  match ls:
    case SetAt{i,value,rest}: SetAt{i,lasting(value),lasting_locals(rest)}
    case base: base

# Set aside a called integer writer with the bytes published before it.
# It gets 64 bytes of the remaining reservation. The caller continues
# from the end of that text, so its space counts stay numbers however
# long the text is.
def field_defer(call: Slot,ls: Locals,i: Nat,j: Nat,+n: Nat,+cap: Nat) -> Flow:
  +end = Nat.add(n,64n)
  ok = Bool.and(Nat.is_eq(i,n),Bool.and(Nat.is_eq(j,n),Nat.is_le(end,cap)))
  state : State = Writing{Saved{},Nil{},Nil{},0n,0n,Nat.sub(cap,end),Area{0n,BaseLocals{},call}}
  Fork{ok,Run{lasting_locals(ls),EmptyStack{},state},Trap{}}

def field_loop(body: Code,ptr: Nat,x: Nat,state: State,ls: Locals,normal: Flow) -> Flow:
  match state:
    case Writing{Saved{},Nil{},+ys,i,j,cap,Area{0n,BaseLocals{},earlier}}:
      field_defer(DeferredCall{body,x,ptr,ys,earlier},ls,i,j,S.count(ys),cap)
    case _: normal

def deferred(calls: Slot) -> Nat:
  match calls:
    case DeferredCall{body,x,ptr,before,earlier}: 1n+deferred(earlier)
    case _: 0n

def deferred_calls(state: State) -> Nat:
  match state:
    case Writing{sp,xs,ys,i,j,cap,Area{top,mem,calls}}: deferred(calls)
    case _: 0n

# The arms of a condition can have operands below them as well, and a
# loop repeats its first locals. Neither may contain a call.
def calls_apart(code: Code,+inside: Bool) -> Bool:
  match code:
    case End{}: True{}
    case Step{i,tail}: calls_apart(tail,inside)
    case Block{body,tail}: Bool.and(calls_apart(body,inside),calls_apart(tail,inside))
    case Loop{body,tail}: Bool.and(calls_apart(body,True{}),calls_apart(tail,inside))
    case Call{index,arity,body,tail}: Bool.and(Bool.not(inside),calls_apart(tail,inside))
    case IfVoid{yes,tail}: Bool.and(calls_apart(yes,True{}),calls_apart(tail,inside))
    case IfElse{yes,no,tail}: Bool.and(calls_apart(yes,True{}),Bool.and(calls_apart(no,True{}),calls_apart(tail,inside)))
    case If64{yes,no,tail}: Bool.and(calls_apart(yes,True{}),Bool.and(calls_apart(no,True{}),calls_apart(tail,inside)))
    case If32{yes,no,tail}: Bool.and(calls_apart(yes,True{}),Bool.and(calls_apart(no,True{}),calls_apart(tail,inside)))

# A call that is set aside restarts the relative lengths and addresses, and
# its own caller drops the old ones. A function that makes such a call
# returns to a caller that can hold old ones as well. That caller drops them
# too. It cannot keep operands, and the body it called obeys the same rule
# about calls in arms and loops as the outer body.
# The count never goes down: nothing takes a recorded call out of the image.
def returned_late(+body: Code,+ls: Locals,stack: Stack,+state: State) -> Flow:
  match stack:
    case EmptyStack{}: Fork{calls_apart(body,False{}),Run{lasting_locals(ls),EmptyStack{},state},Trap{}}
    case _: Trap{}

def undeferred(+body: Code,+count: Nat,f: Flow) -> Flow:
  match f:
    case Fork{b,yes,no}: Fork{b,undeferred(body,count,yes),undeferred(body,count,no)}
    case Run{+ls,+stack,+state}:
      Fork{Nat.is_eq(deferred_calls(state),count),Run{ls,stack,state},returned_late(body,ls,stack,state)}
    case other: other

def field_step(body: Code,arity: Nat,stack: Stack,state: State,ls: Locals,other: Flow) -> Flow:
  match arity stack:
    case 2n Push{Long{x},Push{Output{ptr,_,_,_},EmptyStack{}}}: field_loop(body,ptr,x,state,ls,other)
    case 2n Push{Wide{x},Push{Output{ptr,_,_,_},EmptyStack{}}}: field_loop(body,ptr,x,state,ls,other)
    case _ _: other

def field_call(body: Code,arity: Nat,stack: Stack,state: State,ls: Locals,m: Nat,normal: Flow) -> Flow:
  +body = body
  +state = state
  field_step(body,arity,stack,state,ls,undeferred(body,deferred_calls(state),normal))

# Operands below a block would also keep an old length or address.
def field_block(body: Code,tail: Code,ls: Locals,saved: Stack,state: State,normal: Flow) -> Flow:
  match saved:
    case EmptyStack{}: normal
    case _: Trap{}

def called_text(earlier: S.Value,before: List<&2,Nat>,result: S.Value) -> S.Value:
  match earlier result:
    case S.Good{S.Buffer{Nil{},xs}} S.Good{S.Buffer{Nil{},ys}}:
      S.Good{S.Buffer{Nil{},S.concat(xs,S.concat(before,ys))}}
    case _ _: S.Fault{}

# Run every call in order, each in its own frame. A body that traps or
# writes more than its 64 bytes makes the whole result a fault.
def called_texts(calls: Slot,+m: Nat) -> S.Value:
  match calls:
    case Unknown{}: S.buffer(Nil{})
    case DeferredCall{body,x,ptr,before,earlier}:
      args : Locals = SetAt{1n,Wide{S.bits64(x)},SetAt{0n,Output{ptr,Nil{},64n,Unknown{}},BaseLocals{}}}
      called_text(called_texts(earlier,m),before,run_with(body,args,m,10n))
    case _: S.Fault{}

# The calls of one path in order, and the bytes written after the last.
type Ended is Data:
  Ended{calls: Slot, rest: S.Value}

def ended(f: Flow) -> Ended:
  match f:
    case Fork{b,yes,no}: Bool.pick(Ended,b,ended(yes),ended(no))
    case Run{ls,EmptyStack{},Writing{Saved{},ys,zs,i,j,cap,Area{0n,BaseLocals{},calls}}}:
      Ended{calls,observe_write(Unknown{},ys,zs,i,j,cap)}
    case _: Ended{Unknown{},S.Fault{}}

def field_text(calls: S.Value,rest: S.Value,xs: List<&2,Nat>) -> S.Value:
  match calls rest:
    case S.Good{S.Buffer{Nil{},ys}} S.Good{S.Buffer{Nil{},zs}}: S.Good{S.Buffer{xs,S.concat(ys,zs)}}
    case _ _: S.Fault{}

def field_result_of(end: Ended,xs: List<&2,Nat>,m: Nat) -> S.Value:
  match end:
    case Ended{calls,rest}: field_text(called_texts(calls,m),rest,xs)

# The body itself has no frame. Its reservation bounds every frame of the
# functions it calls. The prefix is kept out of the state, so its length
# has to stay unreadable. The lent header gives a length only when it
# names no free space, hence one more byte there. A write is still
# checked against the room in the state.
def lent_ended(+code: Code,receiver: Slot,ls: Locals,+m: Nat,room: Nat) -> Ended:
  state : State = Writing{Saved{},Nil{},Nil{},0n,0n,room,Area{0n,BaseLocals{},Unknown{}}}
  start : Flow = Run{SetAt{0n,receiver,ls},EmptyStack{},state}
  Bool.pick(Ended,calls_apart(code,False{}),
    ended(dispatch_by(~field_block,~advance_step,~bounded,~field_call,code,start,m,10n,10n,reservation(code))),
    Ended{Unknown{},S.Fault{}})

# Appends through one record field reload the reference before each write.
def field_ended(+code: Code,+ls: Locals,+m: Nat,+room: Nat) -> Ended:
  lent_ended(code,field_receiver(get(ls,0n),1n+room),ls,m,room)

def field_writer(+code: Code,+ls: Locals,+m: Nat,+room: Nat) -> S.Value:
  field_result_of(field_ended(code,ls,m,room),field_prefix(get(ls,0n)),m)

# The same calls in a body whose first argument is the byte array.
def buffer_ended(+code: Code,out: Slot,ls: Locals,m: Nat) -> Ended:
  match out:
    case Output{h,xs,+room,Unknown{}}: lent_ended(code,Output{h,Nil{},1n+room,Unknown{}},ls,m,room)
    case _: Ended{Unknown{},S.Fault{}}

def buffer_prefix(out: Slot) -> List<&2,Nat>:
  match out:
    case Output{h,xs,room,Unknown{}}: xs
    case _: Nil{}

def buffer_writer(+code: Code,+ls: Locals,+m: Nat) -> S.Value:
  field_result_of(buffer_ended(code,get(ls,0n),ls,m),buffer_prefix(get(ls,0n)),m)

# The same calls in a body that also reads records. The array stands at any
# position, and no store can reach a record.
def beside_ended(+code: Code,out: Slot,ls: Locals,+m: Nat,+position: Nat) -> Ended:
  match out:
    case Output{h,xs,+room,Unknown{}}:
      state : State = Writing{Saved{},Nil{},Nil{},0n,0n,room,Area{0n,BaseLocals{},Unknown{}}}
      start : Flow = Run{SetAt{position,Output{h,Nil{},1n+room,Unknown{}},ls},EmptyStack{},state}
      Bool.pick(Ended,calls_apart(code,False{}),
        ended(dispatch_by(~field_block,~advance_step,~bounded,~field_call,code,start,m,10n,10n,reservation(code))),
        Ended{Unknown{},S.Fault{}})
    case _: Ended{Unknown{},S.Fault{}}

def beside_writer(+code: Code,+ls: Locals,+m: Nat,+position: Nat) -> S.Value:
  +out = get(ls,position)
  field_result_of(beside_ended(code,out,ls,m,position),buffer_prefix(out),m)

# A field writer can also count up one i64 field of its record. The new
# number replaces the old one in the parameter. Every other copy of the
# record address still names the old number, so none of them survives.
def counted_cells(cells: Slot,+at: Nat,+x: Nat) -> Slot:
  match cells:
    case Cell{+k,Long{old},rest}: Bool.pick(Slot,Nat.is_eq(k,at),Cell{k,Long{x},rest},Unknown{})
    case Cell{k,value,rest}: Cell{k,value,counted_cells(rest,at,x)}
    case _: Unknown{}

def recordless(ls: Locals) -> Locals:
  match ls:
    case SetAt{i,Record{r,at,cells},rest}: SetAt{i,Unknown{},recordless(rest)}
    case SetAt{i,value,rest}: SetAt{i,value,recordless(rest)}
    case base: base

def counted_receiver(receiver: Slot,at: Nat,x: Nat,ls: Locals,state: State) -> Flow:
  match receiver state:
    case Record{r,0n,cells} Writing{Saved{},buf,ys,i,j,cap,area}:
      Run{SetAt{0n,Record{r,0n,counted_cells(cells,at,x)},recordless(ls)},EmptyStack{},Writing{Saved{},buf,ys,i,j,cap,area}}
    case _ _: Trap{}

def counted_store(+ls: Locals,at: Nat,x: Nat,state: State) -> Flow:
  counted_receiver(get(ls,0n),at,x,ls,state)

def counter_step(i: Instr,s: Stack,ls: Locals,state: State,m: Nat,budget: Nat) -> Flow:
  match i s:
    case Store64{} Push{Long{x},Push{Record{r,at,cells},EmptyStack{}}}: counted_store(ls,at,x,state)
    case op stack: advance_step(op,stack,ls,state,m,budget)

# The saved number on the stack, the record at the end, and the text.
type Counted is Data:
  Counted{answer: S.Value, record: Slot, text: Ended}

def uncounted() -> Counted:
  Counted{S.Fault{},Unknown{},Ended{Unknown{},S.Fault{}}}

def counter_end(f: Flow) -> Counted:
  match f:
    case Fork{b,yes,no}: Bool.pick(Counted,b,counter_end(yes),counter_end(no))
    case Run{+ls,Push{Long{x},EmptyStack{}},+state}:
      Counted{S.word(x),get(ls,0n),ended(Run{ls,EmptyStack{},state})}
    case _: uncounted()

def counted_number(cells: Slot) -> S.Value:
  match cells:
    case Cell{at,Long{x},rest}: S.word(x)
    case Cell{at,value,rest}: counted_number(rest)
    case _: S.Fault{}

def counted_field(record: Slot) -> S.Value:
  match record:
    case Record{r,0n,cells}: counted_number(cells)
    case _: S.Fault{}

def counted_result(end: Counted,xs: List<&2,Nat>,m: Nat,key: Nat,out: Nat,record: S.Value) -> S.Value:
  match end:
    case Counted{answer,last,text}:
      S.apply(~S.pair,answer,S.update(field_result_of(text,xs,m),S.update(counted_field(last),record,key),out))

# A store can stand under an arm of a condition, where operands below the
# condition are out of sight, or in a loop, which repeats its first
# locals. Either could bring an old number back.
def stores_apart(code: Code,+inside: Bool) -> Bool:
  match code:
    case End{}: True{}
    case Step{Store64{},tail}: Bool.and(Bool.not(inside),stores_apart(tail,inside))
    case Step{op,tail}: stores_apart(tail,inside)
    case Call{index,arity,body,tail}: stores_apart(tail,inside)
    case Block{body,tail}: Bool.and(stores_apart(body,inside),stores_apart(tail,inside))
    case Loop{body,tail}: Bool.and(stores_apart(body,True{}),stores_apart(tail,inside))
    case IfVoid{yes,tail}: Bool.and(stores_apart(yes,True{}),stores_apart(tail,inside))
    case IfElse{yes,no,tail}: Bool.and(stores_apart(yes,True{}),Bool.and(stores_apart(no,True{}),stores_apart(tail,inside)))
    case If64{yes,no,tail}: Bool.and(stores_apart(yes,True{}),Bool.and(stores_apart(no,True{}),stores_apart(tail,inside)))
    case If32{yes,no,tail}: Bool.and(stores_apart(yes,True{}),Bool.and(stores_apart(no,True{}),stores_apart(tail,inside)))

def counting(+code: Code) -> Bool:
  Bool.and(calls_apart(code,False{}),stores_apart(code,False{}))

def unrecorded(stack: Stack) -> Bool:
  match stack:
    case Push{Record{r,at,cells},below}: False{}
    case Push{value,below}: unrecorded(below)
    case EmptyStack{}: True{}

def storeless(code: Code) -> Bool:
  match code:
    case End{}: True{}
    case Step{Store64{},tail}: False{}
    case Step{op,tail}: storeless(tail)
    case Call{index,arity,body,tail}: Bool.and(storeless(body),storeless(tail))
    case Block{body,tail}: Bool.and(storeless(body),storeless(tail))
    case Loop{body,tail}: Bool.and(storeless(body),storeless(tail))
    case IfVoid{yes,tail}: Bool.and(storeless(yes),storeless(tail))
    case IfElse{yes,no,tail}: Bool.and(storeless(yes),Bool.and(storeless(no),storeless(tail)))
    case If32{yes,no,tail}: Bool.and(storeless(yes),Bool.and(storeless(no),storeless(tail)))
    case If64{yes,no,tail}: Bool.and(storeless(yes),Bool.and(storeless(no),storeless(tail)))

# The caller would keep its own number if such a callee stored another
# one. Only the address resolver gets the record, and it stores nothing.
def counted_call(body: Code,arity: Nat,stack: Stack,state: State,ls: Locals,m: Nat,normal: Flow) -> Flow:
  +stack = stack
  +body = body
  Bool.pick(Flow,Bool.pick(Bool,unrecorded(stack),True{},storeless(body)),field_call(body,arity,stack,state,ls,m,normal),Trap{})

# As for field_ended, the lent length needs one byte more than the room.
def field_counted(+code: Code,+ls: Locals,+m: Nat,+room: Nat) -> Counted:
  state : State = Writing{Saved{},Nil{},Nil{},0n,0n,room,Area{0n,BaseLocals{},Unknown{}}}
  start : Flow = Run{SetAt{0n,field_receiver(get(ls,0n),1n+room),ls},EmptyStack{},state}
  Bool.pick(Counted,counting(code),
    counter_end(dispatch_by(~field_block,~counter_step,~bounded,~counted_call,code,start,m,10n,10n,reservation(code))),uncounted())

def field_counter(+code: Code,+ls: Locals,+m: Nat,+room: Nat,key: Nat,out: Nat,record: S.Value) -> S.Value:
  counted_result(field_counted(code,ls,m,room),field_prefix(get(ls,0n)),m,key,out,record)

# A counting writer can call another one on the same record. The caller
# gets the final record of that call back, and no older copy survives.
# Both have to keep the record itself in their first local.
def counted_return(receiver: Slot,x: Nat,state: State,ls: Locals) -> Flow:
  match receiver:
    case Record{r,0n,cells}:
      Run{SetAt{0n,Record{r,0n,cells},recordless(lasting_locals(ls))},Push{Long{x},EmptyStack{}},state}
    case _: Trap{}

def lent_counter(f: Flow,+ls: Locals) -> Flow:
  match f:
    case Fork{b,yes,no}: Fork{b,lent_counter(yes,ls),lent_counter(no,ls)}
    case Run{frame,Push{Long{x},EmptyStack{}},state}: counted_return(get(frame,0n),x,state,ls)
    case _: Trap{}

def holds_record(receiver: Slot) -> Bool:
  match receiver:
    case Record{r,0n,cells}: True{}
    case _: False{}

def counter_call(body: Code,arity: Nat,stack: Stack,state: State,ls: Locals,m: Nat,normal: Flow) -> Flow:
  match arity stack:
    case 1n Push{Record{r,0n,cells},EmptyStack{}}:
      +ls = ls
      +body = body
      start : Flow = Run{SetAt{0n,Record{r,0n,cells},shared(ls)},EmptyStack{},state}
      Bool.pick(Flow,Bool.and(holds_record(get(ls,0n)),counting(body)),
        lent_counter(dispatch_by(~field_block,~counter_step,~bounded,~counted_call,body,start,m,10n,10n,reservation(body)),ls),Trap{})
    case n s: counted_call(body,n,s,state,ls,m,normal)

# An inlined search over one table can stand before the first write. Cut
# the body after the block that saves its result. The next block tests it.
type Searched is Data:
  Searched{search: Code, found: Nat, frame: Nat, writes: Code}
  Whole{}

def searched_block(scan: Code,rest: Code) -> Searched:
  match rest:
    case Block{Step{Get{+found},test},tail}:
      Searched{Block{scan,End{}},found,0n,Block{Step{Get{found},test},tail}}
    case _: Whole{}

def before_search(i: Instr,cut: Searched) -> Searched:
  match cut:
    case Searched{search,found,frame,writes}: Searched{Step{i,search},found,frame,writes}
    case Whole{}: Whole{}

def search_body(code: Code) -> Searched:
  match code:
    case Step{i,tail}: before_search(i,search_body(tail))
    case Block{scan,rest}: searched_block(scan,rest)
    case _: Whole{}

# Whether the code itself assigns a local. A called body has its own.
def assigns(code: Code,+i: Nat) -> Bool:
  match code:
    case Step{Set{j},tail}: Bool.or(Nat.is_eq(i,j),assigns(tail,i))
    case Step{Tee{j},tail}: Bool.or(Nat.is_eq(i,j),assigns(tail,i))
    case Step{Ones64{j},tail}: Bool.or(Nat.is_eq(i,j),assigns(tail,i))
    case Step{op,tail}: assigns(tail,i)
    case Call{f,n,body,tail}: assigns(tail,i)
    case Block{body,tail}: Bool.or(assigns(body,i),assigns(tail,i))
    case Loop{body,tail}: Bool.or(assigns(body,i),assigns(tail,i))
    case IfVoid{yes,tail}: Bool.or(assigns(yes,i),assigns(tail,i))
    case IfElse{yes,no,tail}: Bool.or(assigns(yes,i),Bool.or(assigns(no,i),assigns(tail,i)))
    case If32{yes,no,tail}: Bool.or(assigns(yes,i),Bool.or(assigns(no,i),assigns(tail,i)))
    case If64{yes,no,tail}: Bool.or(assigns(yes,i),Bool.or(assigns(no,i),assigns(tail,i)))
    case End{}: False{}

# Whether the code itself leaves the stack pointer and its saved base in
# local i alone.
def unframed(code: Code,+i: Nat) -> Bool:
  match code:
    case Step{ReadFrame{},tail}: False{}
    case Step{WriteFrame{},tail}: False{}
    case Step{ReadSP{},tail}: False{}
    case Step{WriteSP{},tail}: False{}
    case Step{Get{j},tail}: Bool.and(Bool.not(Nat.is_eq(i,j)),unframed(tail,i))
    case Step{op,tail}: unframed(tail,i)
    case Call{f,n,body,tail}: unframed(tail,i)
    case Block{body,tail}: Bool.and(unframed(body,i),unframed(tail,i))
    case Loop{body,tail}: Bool.and(unframed(body,i),unframed(tail,i))
    case IfVoid{yes,tail}: Bool.and(unframed(yes,i),unframed(tail,i))
    case IfElse{yes,no,tail}: Bool.and(unframed(yes,i),Bool.and(unframed(no,i),unframed(tail,i)))
    case If32{yes,no,tail}: Bool.and(unframed(yes,i),Bool.and(unframed(no,i),unframed(tail,i)))
    case If64{yes,no,tail}: Bool.and(unframed(yes,i),Bool.and(unframed(no,i),unframed(tail,i)))
    case End{}: True{}

# The epilogue restores the frame and loads the answer. A search that
# branches there would skip the writes. It has no label for that branch,
# so its result is a fault. The writes run with their frame at zero, which
# is not where the stack pointer stands, so they may not read it or the
# saved base. Nor may they move either before the epilogue.
def search_exit(cut: Searched,tail: Code) -> Searched:
  match cut tail:
    case Searched{search,found,_,+writes} Step{Get{+frame},Step{WriteFrame{},Step{Get{r},End{}}}}:
      Bool.pick(Searched,Bool.and(Bool.not(assigns(writes,frame)),unframed(writes,frame)),
        Searched{search,found,frame,Block{writes,Step{Get{frame},Step{WriteFrame{},Step{Get{r},End{}}}}}},Whole{})
    case _ _: Whole{}

def after_guard(yes: Code,cut: Searched) -> Searched:
  match cut:
    case Searched{search,found,frame,writes}: Searched{IfVoid{yes,search},found,frame,writes}
    case Whole{}: Whole{}

def search_parts(code: Code) -> Searched:
  match code:
    case Step{i,tail}: before_search(i,search_parts(tail))
    case IfVoid{yes,tail}: after_guard(yes,search_parts(tail))
    case Block{body,tail}: search_exit(search_body(body),tail)
    case _: Whole{}

def keeps(ls: Locals,+code: Code) -> Bool:
  match ls:
    case SetAt{i,value,rest}: Bool.and(Bool.not(assigns(code,i)),keeps(rest,code))
    case _: True{}

# The search can only read, and it leaves its frame open. Every exit has
# to save an i64 and the base of that frame.
def search_answer(found: Slot,frame: Slot) -> S.Value:
  match found frame:
    case Long{x} Frame{0n}: S.word(x)
    case Limit{True{},0n} Frame{0n}: S.boundary(True{},0n)
    case _ _: S.Fault{}

def search_result(f: Flow,+found: Nat,+frame: Nat) -> S.Value:
  match f:
    case Fork{b,yes,no}: S.choose(S.bit(b),search_result(yes,found,frame),search_result(no,found,frame))
    case Run{+ls,EmptyStack{},Copying{Saved{},top,row}}: search_answer(get(ls,found),get(ls,frame))
    case _: S.Fault{}

def search_run(+code: Code,+found: Nat,+frame: Nat,+ls: Locals,+m: Nat,+limit: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},Plain{Saved{}}}
  search_result(machine(~copy_loop,code,start,m,limit,limit,allowance(code)),found,frame)

# The writes start from the parameters, the result of the search and the
# open frame. Any other local of the search is unknown to them.
def searched_writes(+code: Code,+found: Nat,+frame: Nat,+ls: Locals,+m: Nat,+room: Nat,x: Slot) -> Counted:
  state : State = Writing{Saved{},Nil{},Nil{},0n,0n,room,Area{0n,BaseLocals{},Unknown{}}}
  +args : Locals = SetAt{0n,field_receiver(get(ls,0n),1n+room),ls}
  start : Flow = Run{SetAt{found,x,SetAt{frame,Frame{0n},args}},EmptyStack{},state}
  Bool.pick(Counted,counting(code),
    counter_end(dispatch_by(~field_block,~counter_step,~bounded,~counter_call,code,start,m,10n,10n,reservation(code))),uncounted())

def searched_number(result: S.Value,+code: Code,+found: Nat,+frame: Nat,+ls: Locals,+m: Nat,+room: Nat,key: Nat,out: Nat,
                    record: S.Value) -> S.Value:
  match result:
    case S.Good{S.Word{x}}:
      counted_result(searched_writes(code,found,frame,ls,m,room,Long{x}),field_prefix(get(ls,0n)),m,key,out,record)
    case S.Good{S.Limit{True{},0n}}:
      counted_result(searched_writes(code,found,frame,ls,m,room,Limit{True{},0n}),field_prefix(get(ls,0n)),m,key,out,record)
    case _: S.Fault{}

def searched_counter(cut: Searched,+ls: Locals,+m: Nat,+room: Nat,+limit: Nat,key: Nat,out: Nat,record: S.Value) -> S.Value:
  match cut:
    case Searched{+search,+found,+frame,+writes}:
      S.within(keeps(ls,search),searched_number(search_run(search,found,frame,ls,m,limit),
        writes,found,frame,ls,m,room,key,out,record))
    case Whole{}: S.Fault{}

def search_counter(+code: Code,+ls: Locals,+m: Nat,+room: Nat,+table: List<&2,List<&2,Nat>>,key: Nat,out: Nat,
                   record: S.Value) -> S.Value:
  searched_counter(search_parts(code),ls,m,room,1n+S.rows(table),key,out,record)

# A query on the record in local zero can select between two counting
# writers of the record in local one. The query never gets the second
# record and the writers never get the first. Cut the body after the query. A false reply goes to the second
# writer, which is a plain call whose number is the answer.
type Asked is Data:
  Asked{query: Code, yes: Code}
  Unasked{}

# Only arguments may stand before the query, because the writers start
# from the locals at entry.
def before_query(i: Instr,cut: Asked) -> Asked:
  match i cut:
    case Get{j} Asked{query,yes}: Asked{Step{Get{j},query},yes}
    case _ _: Unasked{}

def query_test(call: Code,rest: Code) -> Asked:
  match rest:
    case Step{Eqz32{},Step{BrIf{0n},yes}}: Asked{call,yes}
    case _: Unasked{}

def query_parts(code: Code) -> Asked:
  match code:
    case Step{i,tail}: before_query(i,query_parts(tail))
    case Call{i,n,body,rest}: query_test(Call{i,n,body,End{}},rest)
    case _: Unasked{}

type Second is Data:
  Second{value: Nat, body: Code}
  Unsent{}

def second_result(b: Nat,body: Code,rest: Code,+result: Nat) -> Second:
  match rest:
    case Step{Set{r},Step{Br{0n},End{}}}: Bool.pick(Second,Nat.is_eq(r,result),Second{b,body},Unsent{})
    case _: Unsent{}

# The value is a number of the caller, never one of its two records.
def second_value(code: Code,+result: Nat) -> Second:
  match code:
    case Step{Get{+b},Call{i,2n,body,rest}}: Bool.pick(Second,Nat.is_le(2n,b),second_result(b,body,rest,result),Unsent{})
    case _: Unsent{}

def second_writer(code: Code,+result: Nat) -> Second:
  match code:
    case Step{Get{1n},tail}: second_value(tail,result)
    case _: Unsent{}

# The first writer keeps its record in local one. Give it local zero, as
# in every other counting writer, and take the queried record away.
def renamed_get(i: Nat) -> Instr:
  match i:
    case 0n: Unreachable{}
    case 1n: Get{0n}
    case 2n+j: Get{2n+j}

def renamed(code: Code) -> Code:
  match code:
    case Step{Get{i},tail}: Step{renamed_get(i),renamed(tail)}
    case Step{op,tail}: Step{op,renamed(tail)}
    case Call{f,n,body,tail}: Call{f,n,body,renamed(tail)}
    case Block{body,tail}: Block{renamed(body),renamed(tail)}
    case Loop{body,tail}: Loop{renamed(body),renamed(tail)}
    case IfVoid{yes,tail}: IfVoid{renamed(yes),renamed(tail)}
    case IfElse{yes,no,tail}: IfElse{renamed(yes),renamed(no),renamed(tail)}
    case If32{yes,no,tail}: If32{renamed(yes),renamed(no),renamed(tail)}
    case If64{yes,no,tail}: If64{renamed(yes),renamed(no),renamed(tail)}
    case End{}: End{}

# The first writer has to leave through its own branch. If it fell into
# the second one, that would be a fault here.
def first_writer(yes: Code,+result: Nat) -> Code:
  Block{Block{yes,Step{Unreachable{},End{}}},Step{Get{result},End{}}}

def lending_counted(+code: Code,+ls: Locals,+m: Nat,+room: Nat) -> Counted:
  state : State = Writing{Saved{},Nil{},Nil{},0n,0n,room,Area{0n,BaseLocals{},Unknown{}}}
  start : Flow = Run{SetAt{0n,field_receiver(get(ls,0n),1n+room),ls},EmptyStack{},state}
  Bool.pick(Counted,counting(code),
    counter_end(dispatch_by(~field_block,~counter_step,~bounded,~counter_call,code,start,m,10n,10n,reservation(code))),uncounted())

def lending_counter(+code: Code,+ls: Locals,+m: Nat,+room: Nat,key: Nat,out: Nat,record: S.Value) -> S.Value:
  counted_result(lending_counted(code,ls,m,room),field_prefix(get(ls,0n)),m,key,out,record)

def first_counter(+yes: Code,+ls: Locals,+m: Nat,+room: Nat,key: Nat,out: Nat,record: S.Value) -> S.Value:
  S.within(Bool.not(Bool.or(assigns(yes,0n),assigns(yes,1n))),
    lending_counter(renamed(yes),SetAt{0n,get(ls,1n),ls},m,room,key,out,record))

# Both writers leave the queried record alone. It joins their answer.
def beside_query(+program: S.Value,answer: S.Value) -> S.Value:
  S.bind(answer,+y => S.apply(~S.pair,S.first(y),S.apply(~S.pair,program,S.second(y))))

def queried_result(query: S.Value,+yes: S.Value,+no: S.Value) -> S.Value:
  S.bind(query,+r => S.bind(S.second(r),+p => S.choose(S.first(r),beside_query(p,yes),beside_query(p,no))))

def queried_run(cut: Asked,second: Second,+result: Nat,ids: List<&2,Immediate>,+ls: Locals,+m: Nat,+room: Nat,
                +rows: List<&2,List<&2,Nat>>,+links: List<&2,List<&2,Nat>>,cache: Nat,program: S.Value,
                +table: List<&2,List<&2,Nat>>,+key: Nat,+out: Nat,+record: S.Value) -> S.Value:
  match cut second:
    case Asked{query,yes} Second{b,body}:
      queried_result(nested_queries(query,SetAt{1n,Unknown{},ls},m,ids,rows,cache,program,links),
        first_counter(first_writer(yes,result),ls,m,room,key,out,record),
        search_counter(body,SetAt{1n,get(ls,b),SetAt{0n,get(ls,1n),shared(ls)}},m,room,table,key,out,record))
    case _ _: S.Fault{}

def queried_counter(code: Code,ids: List<&2,Immediate>,+ls: Locals,+m: Nat,+room: Nat,
                    +rows: List<&2,List<&2,Nat>>,+links: List<&2,List<&2,Nat>>,cache: Nat,program: S.Value,
                    +table: List<&2,List<&2,Nat>>,+key: Nat,+out: Nat,+record: S.Value) -> S.Value:
  match code:
    case Block{Block{first,second},Step{Get{+r},End{}}}:
      queried_run(query_parts(first),second_writer(second,r),r,ids,ls,m,room,rows,links,cache,program,table,key,out,record)
    case _: S.Fault{}

def signed_const(+code: Code,ls: Locals,m: Nat) -> S.Value:
  Bool.pick(S.Value,Nat.is_le(56n,reservation(code)),constant_result(code,ls,m),S.Fault{})

def group_inputs(mode: Maybe<&2,Bool>,out: Slot,pos: Slot,value: Slot) -> S.Value:
  match mode out pos value:
    case Some{signed} Packed{ptr,n,xs} RefWord{cell,0n,+at} Long{x}:
      S.within(Nat.is_lt(9n+at,n),group_entry(signed,x,xs,at))
    case _ _ _ _: S.Fault{}

def slice_groups(code: Code,+ls: Locals,m: Nat) -> S.Value:
  group_inputs(group_mode(code),get(ls,0n),get(ls,1n),get(ls,2n))

# Each write consumes one packed view with no result. There are no
# stores on this path and the only internal call resolves the address.
def events(code: Code,+ls: Locals,+out: Nat,+err: Nat) -> S.Value:
  match code:
    case End{}: S.bit(True{})
    case Block{inner,End{}}: events(inner,ls,out,err)
    case Step{Static32{a,b,c},Step{Small32{8n},Call{target,2n,body,Step{Load64{},Step{WriteBytes{index},tail}}}}}:
      data = S.within(empty_resolver(body),global_view(ls,a,b,c))
      event = S.apply(~S.pair,stream(index,out,err),data)
      S.apply(~S.pair,event,events(tail,ls,out,err))
    case Step{arg,Step{WriteBytes{index},tail}}:
      event = S.apply(~S.pair,stream(index,out,err),payload(arg,ls))
      S.apply(~S.pair,event,events(tail,ls,out,err))
    case _: S.Fault{}

# Inlining a void helper may first save the argument in a temporary.
# The return block assigns the status, branches to its own exit and
# reloads the same result local. Keep both observations.
def output_status(arg: Slot,k: Nat,inner: Code,status: Code,slot: Nat,ls: Locals,out: Nat,err: Nat) -> S.Value:
  match arg status:
    case Packed{ptr,n,data} Step{Const64{v},Step{Set{i},Step{Br{0n},End{}}}}:
      frame : Locals = SetAt{k,Packed{ptr,n,data},ls}
      S.within(Nat.is_eq(i,slot),S.apply(~S.pair,events(inner,frame,out,err),S.word(v)))
    case _ _: S.Fault{}

def output(code: Code,ls: Locals,m: Nat,out: Nat,err: Nat) -> S.Value:
  match code:
    case Block{ops,End{}}: events(ops,ls,out,err)
    case Block{Step{StaticView{a,b,c,n},Step{Set{k},Block{inner,status}}},Step{Get{slot},End{}}}:
      +ls = ls
      output_status(read_view(ls,a,b,c,n),k,inner,status,slot,ls,out,err)
    case Step{ReadSP{},Step{Set{+i},Block{ops,Step{Get{j},Step{WriteSP{},End{}}}}}}:
      S.within(Nat.is_eq(i,j),events(ops,SetAt{i,Saved{},ls},out,err))
    case _: S.Fault{}

def run(code: Code, locals: Locals, m: Nat) -> S.Value:
  run_with(code,locals,m,10n)

# A record update may also write to a stream. The trace is one more
# logical field, numbered after every declared field of the record.
def host_trace(tail: Slot, +out: Nat, +err: Nat) -> S.Value:
  match tail:
    case Written{index, bytes, rest}:
      event = S.apply(~S.pair,stream(index,out,err),bytes_of(bytes))
      S.apply(~S.pair,event,host_trace(rest,out,err))
    case Unknown{}: S.bit(True{})
    case _: S.Fault{}

def traced_snapshot(fields: Slot, +key: Nat, +out: Nat, +err: Nat) -> S.Value:
  match fields:
    case Entry{at, ordinal, value, rest}:
      S.put(ordinal,scalar(value),traced_snapshot(rest,key,out,err))
    case tail: S.put(key,host_trace(tail,out,err),S.blank())

def traced_observe(f: Flow, +key: Nat, +out: Nat, +err: Nat) -> S.Value:
  match f:
    case Run{ls,EmptyStack{},Editing{Saved{},fields}}: traced_snapshot(fields,key,out,err)
    case Fork{b,y,n}: S.choose(S.bit(b),traced_observe(y,key,out,err),traced_observe(n,key,out,err))
    case _: S.Fault{}

def run_traced(+code: Code, +ls: Locals, m: Nat, key: Nat, out: Nat, err: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  traced_observe(limited_in(code,start,m,10n,allowance(code)),key,out,err)
# A long body reuses its temporaries, so equal values can lie at
# different depths of the assignment history on two paths that meet.
# Repeat the current value of the first 18 locals before a statement
# that starts from any local or an inlined call. Backedge.prefix_preserves
# proves that every lookup keeps its value.
def steady(i: Instr, s: Stack, ls: Locals) -> Locals:
  match i s:
    case Get{_} EmptyStack{}: prefix(18n,ls)
    case ReadAliases{} EmptyStack{}: prefix(18n,ls)
    case _ _: ls

def steady_step(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  +i = i
  +s = s
  step_with(i,s,steady(i,s,ls),state,m,budget)

def steadily(code: Code, f: Flow, m: Nat) -> Flow:
  dispatch(~steady_step,~bounded,~ordinary_call,code,f,m,10n,10n,scratch())

def run_steady(+code: Code, +ls: Locals, m: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe(dispatch(~steady_step,~bounded,~ordinary_call,code,start,m,10n,10n,allowance(code)))

# A function can end by passing an error to a routine that has no proof.
# The state then holds the target, the record and the arguments of that
# call. DeadCall quotes the call, so every other runner faults on it. This
# one states that the call is reached and says nothing about its effect.
def report_target(i: Immediate) -> Nat:
  match i:
    case Groups{a,b}: Nat.add(a,Nat.mul(b,128n))

def report_call(i: Immediate, s: Stack, ls: Locals, state: State) -> Flow:
  match s state:
    case Push{text,Push{token,Push{Record{ptr,0n,cells},EmptyStack{}}}} Plain{Saved{}}:
      event = S.apply(~S.pair,scalar(token),bytes_of(text))
      from : S.Value = S.Good{S.Pair{S.Word{report_target(i)},S.Word{ptr}}}
      Run{ls,EmptyStack{},FinalAppend{Saved{},0n,S.apply(~S.pair,from,S.apply(~S.pair,event,S.bit(True{})))}}
    case _ _: Trap{}

# The routine may have changed any memory. Only constants and locals can
# still be used, so a load, a store or a second report faults.
def report_exit(i: Instr, s: Stack, +ls: Locals, sp: Slot, top: Nat, event: S.Value) -> Flow:
  match i s:
    case Br{d} EmptyStack{}: Jump{d,ls,FinalAppend{sp,top,event}}
    case Const64{n} EmptyStack{}: Run{ls,Push{Long{n},EmptyStack{}},FinalAppend{sp,top,event}}
    case Get{n} EmptyStack{}: Run{ls,Push{get(ls,n),EmptyStack{}},FinalAppend{sp,top,event}}
    case Set{n} Push{x,EmptyStack{}}: Run{SetAt{n,x,ls},EmptyStack{},FinalAppend{sp,top,event}}
    case _ _: Trap{}

def report_state(state: State, i: Instr, s: Stack, ls: Locals, m: Nat, budget: Nat) -> Flow:
  match state i:
    case FinalAppend{sp,top,event} op: report_exit(op,s,ls,sp,top,event)
    case st DeadCall{target}: report_call(target,s,ls,st)
    case st op: advance_step(op,s,ls,st,m,budget)

def report_step(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  report_state(state,i,s,ls,m,budget)

# The loop rules repeat a body with the ordinary step, which can still load
# from the old record. So no loop can start once an error is reported.
def report_loop(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match state:
    case FinalAppend{sp,top,event}: Trap{}
    case st: bounded(body,ls,st,first,m,limit)

# A void function yields the trace alone, any other one also its result.
def report_with(trace: S.Value, stack: Stack) -> S.Value:
  match stack:
    case EmptyStack{}: trace
    case Push{x,rest}: S.apply(~S.pair,trace,result(Push{x,rest}))

def report_trace(event: S.Value, target: Nat, record: Nat) -> S.Value:
  match event:
    case S.Good{S.Pair{S.Pair{S.Word{i},S.Word{ptr}},trace}}:
      S.within(Bool.and(Nat.is_eq(i,target),Nat.is_eq(ptr,record)),S.Good{trace})
    case _: S.Fault{}

def report_observe(f: Flow, +target: Nat, +record: Nat) -> S.Value:
  match f:
    case Run{ls,s,Plain{Saved{}}}: report_with(S.bit(True{}),s)
    case Run{ls,s,FinalAppend{Saved{},0n,event}}: report_with(report_trace(event,target,record),s)
    case Fork{b,y,n}: S.choose(S.bit(b),report_observe(y,target,record),report_observe(n,target,record))
    case _: S.Fault{}

# The error has to go to the record that the function was given.
def report_result(record: Slot, after: Flow, target: Nat) -> S.Value:
  match record:
    case Record{ptr,0n,cells}: report_observe(after,target,ptr)
    case _: S.Fault{}

def run_reported(+code: Code, +ls: Locals, m: Nat, target: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},Plain{Saved{}}}
  after = drive(~report_step,~report_loop,code,start,m,10n,10n,allowance(code))
  report_result(get(ls,0n),after,target)

# Only the empty alias chain is allowed. Reject any live backedge.
def link_loop(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  once(first)
def link_start(+ls: Locals, st: State, receiver: Slot, first: Slot, last: Slot) -> Flow:
  match receiver first last:
    case Record{r,0n,Cell{off,Header{h,Rows{d,stride,cols,xs}},Unknown{}}} RefWord{a,0n,x} RefWord{b,8n,y}:
      refs : Slot = Entry{0n,0n,Long{x},Entry{8n,1n,Long{y},Unknown{}}}
      Run{ls,EmptyStack{},Linking{st,refs,xs,Unknown{}}}
    case Record{r,0n,Cell{off,Inline{Rows{d,stride,Reserved{cols},xs}},Unknown{}}} Mutable{a,0n,fields} Long{value}:
      Run{ls,EmptyStack{},Linking{st,fields,xs,Unknown{}}}
    case _ _ _: Trap{}

def run_links(+code: Code, +ls: Locals, m: Nat) -> S.Value:
  start = link_start(ls,initial(get(ls,0n)),get(ls,0n),get(ls,1n),get(ls,2n))
  observe(drive(~link_advance,~link_loop,code,start,m,10n,10n,allowance(code)))

# The frame holds every column of the row, in the order of the layout.
# Only the first write may take this path, so no row is added and no cell
# has changed. The staging area is empty again afterwards.
def placed_row(cells: List<&2,S.Cell>, +i: Nat, +xs: List<&2,List<&2,Nat>>, +column: Nat) -> List<&2,List<&2,Nat>>:
  match cells:
    case Nil{}: xs
    case S.Scalar{x} <> rest: placed_row(rest,i,S.replaced(xs,i,column,x),1n+column)
    # Large numbers wait for the table, as in a store of one column.
    case S.Ones{width} <> rest: placed_row(rest,i,S.replaced(xs,i,column,S.ones_in(xs,width)),1n+column)
    case S.PowerCell{bits} <> rest: placed_row(rest,i,S.replaced(xs,i,column,Z.weight(bits)),1n+column)
    case S.NegativePower{bits} <> rest: placed_row(rest,i,S.replaced(xs,i,column,B.boundary(True{},bits)),1n+column)

# Placing immediately uses the updated rows. Keep a maximum in its
# compressed form until the selected row is known. A regular writer
# still passes the decoded row to the record update.
def row_change(placing: Bool, +width: Nat, +i: Nat, cells: List<&2,S.Cell>, xs: List<&2,List<&2,Nat>>) -> Slot:
  match placing:
    case True{}: Rows{0n,width,Unknown{},placed_row(cells,i,xs,0n)}
    case False{}: RowArgument{width,S.materialize(cells)}

def replace_row(st: State, size: Nat, at: Nat, i: Nat, ls: Locals, s: Stack, fields: Slot,
                +xs: List<&2,List<&2,Nat>>, edit: Slot, placing: Bool) -> Flow:
  match st edit:
    case Writing{sp,Nil{},Nil{},0n,0n,+cap,Area{+top,+mem,Building{+stride,1n,+layout,Unknown{},rows,cells,False{},Nil{}}}} Unknown{}:
      +i = i
      +size = size
      +at = at
      area : Workspace = Area{top,mem,Building{stride,1n,layout,layout,rows,Nil{},False{},Nil{}}}
      ok = Bool.and(Nat.is_eq(size,stride),Bool.and(Nat.is_eq(at,row_slot(mem,top,stride,1n,0n)),Nat.is_le(Nat.add(at,size),top)))
      change : Slot = Existing{i,row_change(placing,stride,i,ordered(cells,Nil{}),xs),0n}
      Fork{ok,Run{ls,s,Linking{Writing{sp,Nil{},Nil{},0n,0n,cap,area},fields,xs,change}},Trap{}}
    case _ _: Trap{}

# The header of a table stored inside the record has no pointer of its
# own. Its address is the address of the field.
def inside(value: Slot, address: Slot) -> Slot:
  match value:
    case Inline{rows}: Header{0n,rows}
    case _: address

def header_address(address: Slot, fields: Slot) -> Slot:
  match address:
    case Mutable{ptr,+at,old}: inside(field(fields,at),Mutable{ptr,at,old})
    case other: other

def header_access(i: Instr, s: Stack, fields: Slot) -> Stack:
  match i s:
    case Load32{off} Push{p,rest}: Push{header_address(p,fields),rest}
    case Load64{} Push{p,rest}: Push{header_address(p,fields),rest}
    case Store32{off} Push{v,Push{p,rest}}: Push{v,Push{header_address(p,fields),rest}}
    case _ other: other

# A record that reuses a spare row or appends one, and then updates its
# scalar fields. Linking keeps the table and the fields apart, so a load
# after either write sees the current version.
def extend_step(+inst: Instr, +stack: Stack, +ls: Locals, +st: State, +fields: Slot,
                +xs: List<&2,List<&2,Nat>>, +edit: Slot, m: Nat, budget: Nat) -> Flow:
  match inst stack:
    case Load32{0n} Push{Mutable{ptr,at,old},s}:
      push(loaded32(field(fields,at)),ls,s,Linking{st,fields,xs,edit})
    case Store64{} Push{Long{x},Push{Existing{i,Reserved{cols},at},s}}:
      revise_cell(cols,at,8n,x,i,ls,s,st,fields,xs,edit)
    case Load8{} Push{Mutable{ptr,at,old},s}:
      load_field(field(fields,at),False{},ls,s,Linking{st,fields,xs,edit})
    case Eq64{} Push{SavedLength{n,j},Push{Long{i},s}}:
      Run{ls,Push{Flag{Nat.is_eq(i,n)},s},Linking{st,fields,xs,edit}}
    # The guard compares the signed count with the zero-extended length.
    case LtS64{} Push{SavedLength{n,j},Push{Long{i},s}}:
      Run{ls,Push{Flag{Cmp.is_lt(Z.compare(i,n))},s},Linking{st,fields,xs,edit}}
    # A complete staged row replaces the row at a checked index.
    case Copy{} Push{Small{size},Push{Frame{at},Push{Existing{i,Reserved{cols},0n},s}}}:
      replace_row(st,size,at,i,ls,s,fields,xs,edit,False{})
    case i s: link_step(i,s,ls,st,fields,xs,edit,m,budget)

def extend_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Linking{st,+fields,rows,edit}:
      +op = i
      extend_step(op,header_access(op,s,fields),ls,st,fields,rows,edit,m,budget)
    case _: Trap{}

# The receiver as a read-only callee sees it before the first write.
def frozen(fields: Slot, +xs: List<&2,List<&2,Nat>>) -> Slot:
  match fields:
    case Entry{off,key,Header{h,Rows{p,stride,Reserved{cols},old}},rest}:
      Cell{off,Header{h,Rows{p,stride,cols,xs}},frozen(rest,xs)}
    case Entry{off,key,Long{x},rest}: Cell{off,Long{x},frozen(rest,xs)}
    case _: Unknown{}

# A linked predicate may borrow the receiver while the table and the
# arena are untouched. It sees the current fields. Run its whole body with its own loop budget. It
# contains no store, and observe checks the stack pointer it restores.
def extend_call(body: Code, arity: Nat, stack: Stack, state: State, ls: Locals, m: Nat, normal: Flow) -> Flow:
  match arity stack state:
    case 2n Push{Long{x},Push{Mutable{ptr,0n,old},EmptyStack{}}}
         Linking{Writing{Saved{},Nil{},Nil{},0n,0n,cap,area},+fields,+xs,Unknown{}}:
      +body = body
      +ls = ls
      args : Locals = SetAt{1n,Long{x},SetAt{0n,Record{ptr,0n,frozen(fields,xs)},shared(ls)}}
      after : State = Linking{Writing{Saved{},Nil{},Nil{},0n,0n,cap,area},fields,xs,Unknown{}}
      Bool.pick(Flow,reads_only(body),return_bit(walk(body,args,m,xs),ls,after),Trap{})
    case _ _ _: normal

# A counted loop before the first write only searches the rows. Run it on the
# receiver as a read-only callee would see it. Afterwards forget each
# local that the loop may write, since it can point into the old rows.
def untouched(state: State) -> Bool:
  match state:
    case Plain{Saved{}}: True{}
    case _: False{}

def searched_flow(f: Flow, +ls: Locals, +state: State) -> Flow:
  match f:
    case Jump{d,old,end}: Bool.pick(Flow,untouched(end),Jump{d,ls,state},Trap{})
    case Fork{b,yes,no}: Fork{b,searched_flow(yes,ls,state),searched_flow(no,ls,state)}
    case _: Trap{}

def search_from(receiver: Slot, state: State, +body: Code, +ls: Locals, m: Nat) -> Flow:
  match receiver state:
    case Mutable{ptr,0n,old} Linking{Writing{sp,Nil{},Nil{},0n,0n,cap,area},+fields,+xs,Unknown{}}:
      frame : Locals = SetAt{0n,Record{ptr,0n,frozen(fields,xs)},ls}
      after : State = Linking{Writing{sp,Nil{},Nil{},0n,0n,cap,area},fields,xs,Unknown{}}
      Bool.pick(Flow,reads_only(body),
        searched_flow(bounded(body,frame,Plain{Saved{}},Trap{},m,1n+S.rows(xs)),fixed_locals(body,ls),after),Trap{})
    case _ _: Trap{}

def extend_loop(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match body:
    case Step{Get{i},Step{Get{j},Step{GeS64{},ops}}}:
      +ls = ls
      search_from(get(ls,0n),state,Step{Get{i},Step{Get{j},Step{GeS64{},ops}}},ls,m)
    case _: once(first)

# Start from the single writable record. Its only table supplies the
# reserved row, and every other observed field is a scalar.
def extend_start(+ls: Locals, receiver: Slot) -> Flow:
  match receiver:
    case Mutable{ptr,0n,Entry{off,key,Header{h,Rows{p,+stride,Reserved{+cols},+xs}},rest}}:
      cells : Slot = Entry{off,key,Header{h,Rows{p,stride,Reserved{cols},xs}},rest}
      Run{ls,EmptyStack{},Linking{row_writer(stride,cols,xs),cells,xs,Unknown{}}}
    case Mutable{ptr,0n,Entry{off,key,Inline{Rows{p,+stride,Reserved{+cols},+xs}},rest}}:
      cells : Slot = Entry{off,key,Inline{Rows{p,stride,Reserved{cols},xs}},rest}
      Run{ls,EmptyStack{},Linking{row_writer(stride,cols,xs),cells,xs,Unknown{}}}
    case _: Trap{}

def extended(fields: Slot, table: S.Value) -> S.Value:
  match fields:
    case Entry{off,key,Inline{rows},rest}: S.put(key,table,snapshot(rest))
    case Entry{off,key,Header{h,rows},rest}: S.put(key,table,snapshot(rest))
    case _: S.Fault{}

# A replaced row changes one column at a time, as the source does.
def rewritten(values: List<&2,Nat>, table: S.Value, +i: Nat, +column: Nat) -> S.Value:
  match values:
    case Nil{}: table
    case x <> rest:
      rewritten(rest,S.apply(~S.revise,table,S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(column),S.word(x)))),i,1n+column)

def reused(xs: List<&2,List<&2,Nat>>, change: Slot) -> S.Value:
  match change:
    case Existing{i,RowArgument{width,values},0n}: rewritten(values,S.table(xs),i,0n)
    case other: revised(xs,other)

# Exactly one of the two writes may have happened. An appended row must
# be complete and published, and must fill its whole reservation.
def extension(state: State, change: Slot, xs: List<&2,List<&2,Nat>>) -> S.Value:
  match state change:
    case Writing{Saved{},Nil{},Nil{},0n,0n,cap,Area{0n,mem,Building{width,1n,layout,cols,rows,Nil{},False{},Nil{}}}} edit:
      reused(xs,edit)
    case Writing{Saved{},Nil{},Nil{},1n,+pos,+cap,Area{0n,mem,Building{width,1n,layout,cols,rows,Nil{},False{},row <> Nil{}}}} Unknown{}:
      S.within(Bool.and(Nat.is_eq(pos,cap),Nat.is_eq(cap,width)),S.table(S.extend_cells(rows,row)))
    case _ _: S.Fault{}

def observe_extension(f: Flow) -> S.Value:
  match f:
    case Run{ls,EmptyStack{},Linking{st,fields,xs,edit}}: extended(fields,extension(st,edit,xs))
    case Fork{b,yes,no}: S.choose(S.bit(b),observe_extension(yes),observe_extension(no))
    case _: S.Fault{}

def run_extension(+code: Code, +ls: Locals, m: Nat) -> S.Value:
  observe_extension(dispatch(~extend_advance,~extend_loop,~extend_call,code,extend_start(ls,get(ls,0n)),m,10n,10n,allowance(code)))

# Enlarge arrays embedded in one exclusive record. The entry for each
# field holds its current rows. From the check of the free space on, a
# leading Cell keeps the enlargement until the cursor and then the length
# are published. Only headers and elements of other arrays can be read in
# the meantime.
def run_field(value: Slot, sp: Slot, fields: Slot, ls: Locals, s: Stack) -> Flow:
  match value:
    case Unknown{}: Trap{}
    case x: Run{ls,Push{x,s},Editing{sp,fields}}

def array_tag(value: Slot) -> Slot:
  match value:
    case Inline{Rows{ptr,stride,Growable{key,cols},xs}}: Flag{False{}}
    case _: Unknown{}

def array_length(value: Slot) -> Slot:
  match value:
    case Inline{Rows{ptr,stride,Growable{key,cols},xs}}: Full32{S.rows(xs)}
    case _: Unknown{}

def array_pool(value: Slot) -> Slot:
  match value:
    case Inline{Rows{ptr,stride,Growable{key,cols},xs}}: Enlarge{Arena{key}}
    case _: Unknown{}

def array_edge(value: Slot) -> Slot:
  match value:
    case Header{h,Rows{ptr,stride,Growable{key,cols},xs}}: Enlarge{Edge{key,stride,S.rows(xs)}}
    case Inline{Rows{ptr,stride,Growable{key,cols},xs}}: Enlarge{Edge{key,stride,S.rows(xs)}}
    case _: Unknown{}

# The cursor is read before any new element is initialized.
def pool_edge(+fields: Slot, key: Nat) -> Slot:
  match fields:
    case Entry{off,ordinal,value,rest}: array_edge(field(fields,key))
    case _: Unknown{}

# The reservation of an array holds its own new elements. The answer is
# only used for that array, that length and that number of elements.
def reserve(+fields: Slot, key: Nat, length: Nat, count: Nat, sp: Slot, ls: Locals, s: Stack) -> Flow:
  match fields:
    case Entry{off,ordinal,value,rest}:
      Run{ls,Push{Flag{False{}},s},Editing{sp,Cell{key,Enlarge{Room{True{},length,count}},fields}}}
    case _: Trap{}

# The reservation is mapped, so only the end of a checked reservation is
# known to lie within memory.
def mapped(+fields: Slot, key: Nat, at: Nat, n: Nat, sp: Slot, ls: Locals, s: Stack) -> Flow:
  match fields:
    case Cell{+owner,Enlarge{Room{agreed,+length,+count}},rest}:
      same = Bool.and(agreed,Bool.and(Nat.is_eq(at,length),Nat.is_eq(n,count)))
      Fork{Nat.is_eq(key,owner),
        Run{ls,Push{Flag{False{}},s},Editing{sp,Cell{owner,Enlarge{Room{same,length,count}},rest}}},Trap{}}
    case _: Trap{}

def stored_cell(value: Slot) -> List<&2,S.Cell>:
  match value:
    case AllOnes32{}: [S.Ones{32n}]
    case Offset{x}: [S.Scalar{B.low(32n,x)}]
    case Full32{x}: [S.Scalar{x}]
    case _: Nil{}

def fill_store(cells: List<&2,S.Cell>, +key: Nat, +stride: Nat, fields: Slot, sp: Slot, ls: Locals, s: Stack) -> Flow:
  match cells fields:
    case x <> Nil{} Enlarge{Filled{+owner,+width,Nil{}}}:
      Fork{Bool.and(Nat.is_eq(key,owner),Nat.is_eq(stride,width)),
        Run{ls,s,Editing{sp,Enlarge{Filled{owner,width,[x]}}}},Trap{}}
    case _ _: Trap{}

def rows_in(value: Slot) -> List<&2,List<&2,Nat>>:
  match value:
    case Header{h,Rows{ptr,stride,cols,xs}}: xs
    case Inline{Rows{ptr,stride,cols,xs}}: xs
    case _: Nil{}

# The cursor moves from the end of the current rows by as many elements
# as the loop has stored.
def publish_edge(+key: Nat, pool: Nat, length: Nat, count: Nat, fields: Slot, sp: Slot, ls: Locals, s: Stack) -> Flow:
  match fields:
    case Cell{+owner,Enlarge{Added{+current,+added,False{}}},+rest}:
      same = Bool.and(Nat.is_eq(key,pool),Nat.is_eq(key,owner))
      moved = Bool.and(Nat.is_eq(length,S.rows(rows_in(field(rest,key)))),Nat.is_eq(count,S.rows(added)))
      Fork{Bool.and(same,Bool.and(current,moved)),
        Run{ls,s,Editing{sp,Cell{owner,Enlarge{Added{current,added,True{}}},rest}}},Trap{}}
    case Cell{+owner,Enlarge{Copied{+current,+cells,False{}}},+rest}:
      same = Bool.and(Nat.is_eq(key,pool),Nat.is_eq(key,owner))
      moved = Bool.and(Nat.is_eq(length,S.rows(rows_in(field(rest,key)))),Nat.is_eq(count,1n))
      Fork{Bool.and(same,Bool.and(current,moved)),
        Run{ls,s,Editing{sp,Cell{owner,Enlarge{Copied{current,cells,True{}}},rest}}},Trap{}}
    case _: Trap{}

def with_rows(value: Slot, rows: List<&2,List<&2,Nat>>) -> Slot:
  match value:
    case Header{h,Rows{ptr,stride,Growable{key,cols},xs}}: Header{h,Rows{ptr,stride,Growable{key,cols},rows}}
    case Inline{Rows{ptr,stride,Growable{key,cols},xs}}: Inline{Rows{ptr,stride,Growable{key,cols},rows}}
    case _: Unknown{}

def set_rows(fields: Slot, +key: Nat, +rows: List<&2,List<&2,Nat>>) -> Slot:
  match fields:
    case Entry{+offset,+ordinal,+value,+rest}:
      Bool.pick(Slot,Nat.is_eq(key,offset),Entry{offset,ordinal,with_rows(value,rows),rest},
        keep_field(offset,ordinal,value,set_rows(rest,key,rows)))
    case _: Unknown{}

# The published length has to cover exactly the initialized elements.
def publish_length(+key: Nat, length: Nat, fields: Slot, sp: Slot, ls: Locals, s: Stack) -> Flow:
  match fields:
    case Cell{owner,Enlarge{Added{current,+added,True{}}},+rest}:
      +xs = rows_in(field(rest,key))
      ok = Bool.and(Nat.is_eq(key,owner),Nat.is_eq(length,Nat.add(S.rows(xs),S.rows(added))))
      Fork{ok,stored(set_rows(rest,key,S.join_rows(xs,added)),sp,ls,s),Trap{}}
    case Cell{owner,Enlarge{Copied{current,+cells,True{}}},+rest}:
      +xs = rows_in(field(rest,key))
      ok = Bool.and(Nat.is_eq(key,owner),Nat.is_eq(length,1n+S.rows(xs)))
      Fork{ok,stored(set_rows(rest,key,S.extend_cells(xs,cells)),sp,ls,s),Trap{}}
    case _: Trap{}

# Assign through an index computed from the current header. The index is
# in bounds, and enlarging an array never moves its rows.
def assign_row(change: Slot, +fields: Slot, +key: Nat, sp: Slot, ls: Locals, s: Stack) -> Flow:
  match change:
    case Changed{i,k,x}:
      stored(set_rows(fields,key,S.replaced(rows_in(field(fields,key)),i,k,x)),sp,ls,s)
    case _: Trap{}

# An element holds the value of the last store in this call.
def grown_cell(value: Slot, i: Nat, at: Nat) -> Slot:
  match value:
    case Inline{Rows{ptr,stride,Growable{key,cols},xs}}: loaded32(field(project(cols,S.row_at(xs,i)),at))
    case _: Unknown{}

def loaded64(value: Slot) -> Slot:
  match value:
    case Long{x}: Long{x}
    case _: Unknown{}

def grown_word(value: Slot, i: Nat, at: Nat) -> Slot:
  match value:
    case Inline{Rows{ptr,stride,Growable{key,cols},xs}}: loaded64(field(project(cols,S.row_at(xs,i)),at))
    case _: Unknown{}

def enlarge_step(+inst: Instr, +stack: Stack, +ls: Locals, +sp: Slot, +fields: Slot, m: Nat, budget: Nat) -> Flow:
  match inst stack:
    case Load32{20n} Push{Mutable{ptr,at,old},s}: run_field(array_tag(field(fields,at)),sp,fields,ls,s)
    case Load32{4n} Push{Mutable{ptr,at,old},s}: run_field(array_length(field(fields,at)),sp,fields,ls,s)
    case Load32{8n} Push{Mutable{ptr,at,old},s}: run_field(array_pool(field(fields,at)),sp,fields,ls,s)
    case Load32{0n} Push{Enlarge{Arena{key}},s}: run_field(pool_edge(fields,key),sp,fields,ls,s)
    case Load32{8n} Push{Enlarge{Arena{key}},s}: Run{ls,Push{Enlarge{Bottom{key}},s},Editing{sp,fields}}
    # A u32 length and a request that has been checked against 2^32.
    case Gt32{} Push{Full32{n},Push{Offset{t},s}}:
      Run{ls,Push{Flag{Nat.is_gt(B.low(32n,t),n)},s},Editing{sp,fields}}
    case Sub32{} Push{Full32{+n},Push{Offset{t},s}}:
      +size = B.low(32n,t)
      Fork{Nat.is_gt(size,n),Run{ls,Push{Enlarge{Missing{S.shortfall(n,size)}},s},Editing{sp,fields}},Trap{}}
    case Extend32{} Push{Enlarge{Missing{n}},s}: Run{ls,Push{Enlarge{Missing64{n}},s},Editing{sp,fields}}
    case Mul64{} Push{Long{w},Push{Enlarge{Missing64{n}},s}}:
      Run{ls,Push{Enlarge{MissingBytes{n,w}},s},Editing{sp,fields}}
    case Wrap64{} Push{Enlarge{MissingBytes{n,w}},s}:
      Run{ls,Push{Enlarge{MissingSize{n,w}},s},Editing{sp,fields}}
    # The reservation covers the missing elements. It starts above the
    # pool floor, ends below the control block and is already mapped.
    case Lt32{} Push{Enlarge{Bottom{key}},Push{Enlarge{Edge{owner,w,at}},s}}:
      Fork{Nat.is_eq(key,owner),Run{ls,Push{Flag{False{}},s},Editing{sp,fields}},Trap{}}
    case Gt32{} Push{Enlarge{Arena{+key}},Push{Enlarge{Edge{owner,w,at}},s}}:
      Fork{Nat.is_eq(key,owner),Run{ls,Push{Flag{False{}},s},Editing{sp,fields}},Trap{}}
    case Sub32{} Push{Enlarge{Edge{+owner,w,at}},Push{Enlarge{Arena{key}},s}}:
      Fork{Nat.is_eq(key,owner),Run{ls,Push{Enlarge{Space{owner,w,at}},s},Editing{sp,fields}},Trap{}}
    case Extend32{} Push{Enlarge{Space{key,w,at}},s}: Run{ls,Push{Enlarge{Space64{key,w,at}},s},Editing{sp,fields}}
    case Gt64{} Push{Enlarge{Space64{key,width,at}},Push{Enlarge{MissingBytes{n,w}},s}}:
      Fork{Nat.is_eq(w,width),reserve(fields,key,at,n,sp,ls,s),Trap{}}
    case Add32{} Push{Enlarge{MissingSize{n,w}},Push{Enlarge{Edge{key,width,at}},s}}:
      Fork{Nat.is_eq(w,width),Run{ls,Push{Enlarge{NewEdge{key,at,n}},s},Editing{sp,fields}},Trap{}}
    case Gt32{} Push{Capacity{},Push{Enlarge{NewEdge{key,at,n}},s}}:
      mapped(fields,key,at,n,sp,ls,s)
    # One visit of the fill loop.
    case Ge32{} Push{Enlarge{FillBound{}},Push{Enlarge{Here{left}},s}}:
      Run{ls,Push{Flag{Nat.is_eq(left,0n)},s},Editing{sp,fields}}
    case Shl32{} Push{Small{n},Push{Enlarge{Here{left}},s}}:
      Run{ls,Push{Enlarge{HereOffset{Z.weight(n)}},s},Editing{sp,fields}}
    case Add32{} Push{Enlarge{HereOffset{w}},Push{Enlarge{FillBase{key,width}},s}}:
      Run{ls,Push{Enlarge{HereCell{key,w}},s},Editing{sp,fields}}
    case Add32{} Push{Flag{True{}},Push{Enlarge{Here{1n+left}},s}}:
      Run{ls,Push{Enlarge{Next{left}},s},Editing{sp,fields}}
    case Store32{0n} Push{v,Push{Enlarge{HereCell{key,w}},s}}:
      fill_store(stored_cell(v),key,w,fields,sp,ls,s)
    case Store32{0n} Push{Enlarge{NewEdge{key,at,n}},Push{Enlarge{Arena{pool}},s}}:
      publish_edge(key,pool,at,n,fields,sp,ls,s)
    case Store32{4n} Push{Offset{t},Push{Mutable{ptr,at,old},s}}:
      publish_length(at,B.low(32n,t),fields,sp,ls,s)
    case Add32{} Push{Scaled{i,n},Push{RowBase{base,+stride,Growable{key,cols},rows},s}}:
      existing(stride,n,i,RowData{stride,Growable{key,cols}},S.rows(rows),ls,s,Editing{sp,fields})
    case Load32{off} Push{Existing{i,RowData{stride,Growable{key,cols}},at},s}:
      run_field(grown_cell(field(fields,key),i,Nat.add(at,off)),sp,fields,ls,s)
    case Store32{off} Push{v,Push{Existing{i,RowData{stride,Growable{key,cols}},at},s}}:
      assign_row(edit32(v,cols,Nat.add(at,off),i),fields,key,sp,ls,s)
    case WriteSP{} Push{Saved{},s}: Run{ls,s,Editing{Saved{},fields}}
    case WriteSP{} s: Trap{}
    # A view of static data that is not listed would be an unknown value.
    case StaticView{low,mid,high,width} s: Trap{}
    case i s: step_with(i,s,ls,Editing{sp,fields},m,budget)

def enlarge_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Editing{sp,fields}: enlarge_step(i,s,ls,sp,fields,m,budget)
    case _: Trap{}

type FillStep is Data:
  StopFill{}
  FillOne{cell: S.Cell}
  FillRow{cells: List<&2,S.Cell>}
  BadFill{}

# A visit assigns the two temporaries behind the counter and then the
# counter. They are unknown on entry, so a visit cannot depend on values
# left by an earlier one. No other local may change on the back edge. The
# unknown temporary below the counter marks where the visit started. No
# instruction can put an unknown value into a local, so a visit cannot
# hide an assignment behind a copy of the counter.
def fill_result(f: Flow) -> FillStep:
  match f:
    case Fork{b,l,r}: Bool.pick(FillStep,b,fill_result(l),fill_result(r))
    case Jump{1n,SetAt{i,Enlarge{Here{0n}},SetAt{t,Unknown{},ls}},
              Editing{Saved{},Enlarge{Filled{key,w,Nil{}}}}}: StopFill{}
    case Jump{0n,SetAt{+i,Enlarge{Next{left}},SetAt{y,v,SetAt{x,a,SetAt{+j,Enlarge{Here{old}},SetAt{t,Unknown{},ls}}}}},
              Editing{Saved{},Enlarge{Filled{key,w,cell <> Nil{}}}}}:
      temps = Bool.and(Nat.is_eq(x,1n+j),Nat.is_eq(y,2n+j))
      Bool.pick(FillStep,Bool.and(Nat.is_eq(i,j),temps),FillOne{cell},BadFill{})
    case _: BadFill{}

def fill_turn(left: Nat, body: Code, i: Nat, ls: Locals, key: Nat, stride: Nat, m: Nat) -> FillStep:
  frame : Locals = SetAt{i,Enlarge{Here{left}},ls}
  state : State = Editing{Saved{},Enlarge{Filled{key,stride,Nil{}}}}
  fill_result(drive(~enlarge_advance,~nested,body,Run{frame,EmptyStack{},state},m,0n,0n,0n))

def fill_end(step: FillStep) -> S.Value:
  match step:
    case StopFill{}: S.table(Nil{})
    case _: S.Fault{}

def fill_next(step: FillStep, later: S.Value) -> S.Value:
  match step later:
    case FillOne{x} S.Good{S.Table{ys}}: S.table(S.materialize([x]) <> ys)
    case _ _: S.Fault{}

# Visit every missing element, then require the guard to leave the loop.
def fill_steps(left: Nat, +body: Code, +i: Nat, +ls: Locals, +key: Nat, +stride: Nat, +m: Nat) -> S.Value:
  match left:
    case 0n: fill_end(fill_turn(0n,body,i,ls,key,stride,m))
    case 1n+k:
      +k = k
      fill_next(fill_turn(1n+k,body,i,ls,key,stride,m),fill_steps(k,body,i,ls,key,stride,m))

def has_word(value: S.Value) -> Bool:
  match value:
    case S.Good{S.Word{x}}: True{}
    case _: False{}

def has_table(value: S.Value) -> Bool:
  match value:
    case S.Good{S.Table{xs}}: True{}
    case _: False{}

def table_rows(value: S.Value) -> List<&2,List<&2,Nat>>:
  match value:
    case S.Good{S.Table{xs}}: xs
    case _: Nil{}

def filled(current: Bool, +rows: S.Value, +i: Nat, ls: Locals, key: Nat, sp: Slot, fields: Slot) -> Flow:
  done : Locals = SetAt{2n+i,Unknown{},SetAt{1n+i,Unknown{},SetAt{i,Unknown{},ls}}}
  Fork{has_table(rows),
    Jump{0n,done,Editing{sp,Cell{key,Enlarge{Added{current,table_rows(rows),False{}}},fields}}},Trap{}}

# The space check, the loop bound and the base address have to describe
# the same missing elements behind the current rows. The visits see the
# base only as the value that was checked here, so another cursor kept in
# some other local cannot take its place.
def dword_columns(cols: Slot, +n: Nat, count: Nat) -> Bool:
  match cols:
    case Column{at,key,Dword{},more}:
      Bool.and(Bool.and(Nat.is_eq(at,Nat.mul(4n,n)),Nat.is_eq(key,n)),dword_columns(more,1n+n,count))
    case Unknown{}: Nat.is_eq(n,count)
    case _: False{}

def filled_by(value: Slot, count: Nat) -> Bool:
  match value:
    case Inline{Rows{ptr,stride,Growable{key,cols},xs}}: dword_columns(cols,0n,count)
    case _: False{}

def fill_array(+owner: Slot, body: Code, +i: Nat, c: Nat, b: Nat, +count: Nat, +key: Nat, at: Nat, agreed: Bool, length: Nat, size: Nat, +ls: Locals, sp: Slot, fields: Slot, m: Nat) -> Flow:
  match owner:
    case Inline{Rows{ptr,+stride,+cols,+xs}}:
      frame : Locals = SetAt{2n+i,Unknown{},SetAt{1n+i,Unknown{},SetAt{c,Enlarge{FillBound{}},SetAt{b,Enlarge{FillBase{key,stride}},ls}}}}
      current = Bool.and(agreed,Bool.and(Nat.is_eq(at,S.rows(xs)),Bool.and(Nat.is_eq(length,S.rows(xs)),Nat.is_eq(size,count))))
      whole = Bool.and(Nat.is_eq(stride,4n),filled_by(Inline{Rows{0n,stride,cols,Nil{}}},1n))
      Fork{whole,filled(current,fill_steps(count,body,i,frame,key,stride,m),i,ls,key,sp,fields),Trap{}}
    case _: Trap{}

def fill_loop(counter: Slot, bound: Slot, base: Slot, body: Code, i: Nat, c: Nat, b: Nat, ls: Locals, state: State, m: Nat) -> Flow:
  match counter bound base state:
    case Flag{False{}} Enlarge{Missing{count}} Enlarge{Edge{+key,w,at}} Editing{sp,Cell{owner,Enlarge{Room{agreed,length,size}},+fields}}:
      Fork{Nat.is_eq(key,owner),fill_array(field(fields,key),body,i,c,b,count,key,at,agreed,length,size,ls,sp,fields,m),Trap{}}
    case _ _ _ _: Trap{}

# The bound and the base survive a visit only outside the counter and the
# two temporaries behind it.
def outside(+local: Nat, +i: Nat) -> Bool:
  Bool.or(Nat.is_lt(local,i),Nat.is_gt(local,2n+i))

def enlarge_loop(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match body:
    case Step{Get{+i},Step{Get{+c},Step{Ge32{},Step{BrIf{1n},Step{Get{+b},tail}}}}}:
      +ls = ls
      visit : Code = Step{Get{i},Step{Get{c},Step{Ge32{},Step{BrIf{1n},Step{Get{b},tail}}}}}
      Fork{Bool.and(outside(c,i),outside(b,i)),fill_loop(get(ls,i),get(ls,c),get(ls,b),visit,i,c,b,ls,state,m),Trap{}}
    # A counted loop would run apart from this state and be discarded.
    case Step{Get{i},Step{Get{c},tail}}: Trap{}
    case other: loop_result(other,ls,state,first)

def enlarged_fields(fields: Slot) -> S.Value:
  match fields:
    case Entry{off,ordinal,Inline{Rows{ptr,stride,Growable{key,cols},xs}},rest}:
      S.put(ordinal,S.table(xs),enlarged_fields(rest))
    case Unknown{}: S.blank()
    case _: S.Fault{}

def observe_enlarged(f: Flow) -> S.Value:
  match f:
    case Run{ls,EmptyStack{},Editing{Saved{},fields}}: enlarged_fields(fields)
    case Fork{b,y,n}: S.choose(S.bit(b),observe_enlarged(y),observe_enlarged(n))
    case _: S.Fault{}

# A module's writable record lives behind the parameters. No local holds it.
def module_record(ls: Locals) -> Slot:
  match ls:
    case SetAt{i,v,old}: module_record(old)
    case VariablesAt{places,record,old}: record
    case _: Unknown{}

# A mutable parameter still takes precedence in prepare. For a module
# resize, local zero may instead be the array index.
def run_resizes(+code: Code, +ls: Locals, m: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(module_record(ls)))}
  observe_enlarged(drive(~enlarge_advance,~enlarge_loop,code,start,m,10n,10n,allowance(code)))

# A function can also search a list threaded through one of the arrays,
# append a row to it and pass the receiver on. The new row is staged in
# the frame, in declaration order, and copied to the cursor as a whole.
# The state slot for global 1 holds the only frame while it is allocated.
# Global 1 itself has its entry value at each of these steps, so list_step
# keeps it out of the state.
def cell_count(cells: List<&2,S.Cell>) -> Nat:
  match cells:
    case Nil{}: 0n
    case _ <> more: 1n+cell_count(more)

def append_cell(cells: List<&2,S.Cell>, x: S.Cell) -> List<&2,S.Cell>:
  match cells:
    case Nil{}: [x]
    case y <> more: y <> append_cell(more,x)

def open_frame(sp: Slot, +at: Nat, budget: Nat, fields: Slot, ls: Locals, s: Stack) -> Flow:
  match sp:
    case Saved{}:
      ok = Bool.and(Nat.is_gt(at,0n),Nat.is_le(at,budget))
      Fork{ok,Run{ls,s,Editing{Enlarge{Draft{at,Nil{}}},fields}},Trap{}}
    case Enlarge{Draft{size,cells}}: Fork{Nat.is_eq(at,0n),Run{ls,s,Editing{Saved{},fields}},Trap{}}
    case _: Trap{}

def staged(draft: Slot, +at: Nat, new: List<&2,S.Cell>, +fields: Slot, ls: Locals, s: Stack) -> Flow:
  match draft new:
    case Enlarge{Draft{+size,+cells}} x <> Nil{}:
      next = Bool.and(Nat.is_eq(at,Nat.mul(4n,cell_count(cells))),Nat.is_le(Nat.add(4n,at),size))
      Fork{next,Run{ls,s,Editing{Enlarge{Draft{size,append_cell(cells,x)}},fields}},Trap{}}
    case _ _: Trap{}

def stride_of(value: Slot) -> Nat:
  match value:
    case Inline{Rows{ptr,stride,Growable{key,cols},xs}}: stride
    case _: 0n

# Consecutive i32 stores fill a row only if every column is an i32 at
# its own place in declaration order.
# Copy exactly one complete row to the current cursor of the array that
# it belongs to, after the free space there was checked for one row.
def copy_draft(draft: Slot, +key: Nat, +at: Nat, +size: Nat, fields: Slot, ls: Locals, s: Stack) -> Flow:
  match draft fields:
    case Enlarge{Draft{top,+cells}} Cell{+owner,Enlarge{Room{agreed,length,count}},+rest}:
      array = field(rest,key)
      +n = S.rows(rows_in(array))
      +width = cell_count(cells)
      whole = Bool.and(Nat.is_eq(size,stride_of(field(rest,key))),Nat.is_eq(size,Nat.mul(4n,width)))
      full = Bool.and(whole,filled_by(field(rest,key),width))
      current = Bool.and(agreed,Bool.and(Nat.is_eq(at,n),Bool.and(Nat.is_eq(length,n),Nat.is_eq(count,1n))))
      Fork{Bool.and(Nat.is_eq(key,owner),full),
        Run{ls,s,Editing{Enlarge{Draft{top,Nil{}}},Cell{owner,Enlarge{Copied{current,cells,False{}}},rest}}},Trap{}}
    case _ _: Trap{}

# A load after an update reads the current rows. Rows never move, so the
# address stays valid, and an array can only get longer. An i32 load of
# a column with another width is unknown.
def current_field(value: Slot, i: Nat, cols: Slot, at: Nat, sp: Slot, fields: Slot, ls: Locals, s: Stack) -> Flow:
  run_field(grown_cell(value,i,at),sp,fields,ls,s)

def list_step(+inst: Instr, +stack: Stack, +ls: Locals, +sp: Slot, +fields: Slot, m: Nat, budget: Nat) -> Flow:
  match inst stack:
    case ReadFrame{} s:
      match sp:
        case Saved{}: Run{ls,Push{Frame{0n},s},Editing{Saved{},fields}}
        case _: Trap{}
    case WriteFrame{} Push{Frame{at},s}: open_frame(sp,at,budget,fields,ls,s)
    # Global 1 always holds its value from the entry.
    case ReadSP{} s: Run{ls,Push{Saved{},s},Editing{sp,fields}}
    case WriteSP{} Push{Saved{},s}: Run{ls,s,Editing{sp,fields}}
    case WriteSP{} s: Trap{}
    case Load32{off} Push{Existing{i,RowData{stride,Growable{+key,cols}},at},s}:
      current_field(field(fields,key),i,cols,Nat.add(at,off),sp,fields,ls,s)
    case Load64{} Push{Existing{i,RowData{stride,Growable{+key,cols}},at},s}:
      run_field(grown_word(field(fields,key),i,at),sp,fields,ls,s)
    case Store32{off} Push{v,Push{Frame{at},s}}:
      staged(sp,Nat.add(at,off),stored_cell(v),fields,ls,s)
    # A head that is still the constant -1, before a head from a table.
    case Ne64{} Push{Long{b},Push{Limit{True{},bits},s}}:
      Run{ls,Push{Flag{Bool.not(S.negative_equal(bits,b))},s},Editing{sp,fields}}
    # One more row than the current length.
    case Add32{} Push{Flag{True{}},Push{Full32{n},s}}: Run{ls,Push{Enlarge{Count{1n+n}},s},Editing{sp,fields}}
    case Gt64{} Push{Enlarge{Space64{key,width,at}},Push{Long{w},s}}:
      Fork{Nat.is_eq(w,width),reserve(fields,key,at,1n,sp,ls,s),Trap{}}
    case Add32{} Push{Offset{w},Push{Enlarge{Edge{key,width,at}},s}}:
      Fork{Nat.is_eq(w,width),Run{ls,Push{Enlarge{NewEdge{key,at,1n}},s},Editing{sp,fields}},Trap{}}
    case Copy{} Push{Small{size},Push{Frame{0n},Push{Enlarge{Edge{key,width,at}},s}}}:
      copy_draft(sp,key,at,size,fields,ls,s)
    case Store32{4n} Push{Enlarge{Count{n}},Push{Mutable{ptr,at,old},s}}:
      publish_length(at,n,fields,sp,ls,s)
    case i s: enlarge_step(i,s,ls,sp,fields,m,budget)

def list_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Editing{sp,fields}: list_step(i,s,ls,sp,fields,m,budget)
    case _: Trap{}

# The outcome of a query on the receiver is a signed i64.
def answered(stack: Stack) -> S.Value:
  match stack:
    case Push{Long{x},EmptyStack{}}: S.word(x)
    case Push{Extended{x},EmptyStack{}}: S.word(x)
    case Push{Limit{negative,bits},EmptyStack{}}: S.boundary(negative,bits)
    case _: S.Fault{}

def answer_of(f: Flow) -> S.Value:
  match f:
    case Run{ls,stack,Editing{sp,Entry{off,key,value,rest}}}: answered(stack)
    case Fork{b,y,n}: S.choose(S.bit(b),answer_of(y),answer_of(n))
    case _: S.Fault{}

# Between two rows the frame is either released or has nothing staged.
def frame_size_of(sp: Slot) -> Maybe<&2,Nat>:
  match sp:
    case Saved{}: Some{0n}
    case Enlarge{Draft{size,Nil{}}}: Some{size}
    case _: None{}

def same_frame(before: Maybe<&2,Nat>, after: Maybe<&2,Nat>) -> Bool:
  match before after:
    case Some{x} Some{y}: Nat.is_eq(x,y)
    case _ _: False{}

def left_behind(+sp: Slot, f: Flow) -> S.Value:
  match f:
    case Run{ls,EmptyStack{},Editing{now,fields}}:
      S.within(same_frame(frame_size_of(sp),frame_size_of(now)),enlarged_fields(fields))
    case Fork{b,y,n}: S.choose(S.bit(b),left_behind(sp,y),left_behind(sp,n))
    case _: S.Fault{}

def minus_one(value: S.Value) -> Bool:
  match value:
    case S.Good{S.Limit{True{},0n}}: True{}
    case _: False{}

def is_word(value: S.Value) -> Bool:
  match value:
    case S.Good{S.Word{x}}: True{}
    case _: False{}

def number_of(value: S.Value) -> Nat:
  match value:
    case S.Good{S.Word{x}}: x
    case _: 0n

def completes(value: S.Value) -> Bool:
  match value:
    case S.Good{x}: True{}
    case _: False{}

def with_result(fields: Slot, +value: S.Value) -> Slot:
  match fields:
    case Entry{offset,+ordinal,old,rest}:
      Entry{offset,ordinal,with_rows(old,table_rows(S.member(value,ordinal))),with_result(rest,value)}
    case _: Unknown{}

def query_result(+value: S.Value, +ls: Locals, +state: State) -> Flow:
  Fork{minus_one(value),Run{ls,Push{Limit{True{},0n},EmptyStack{}},state},
    Fork{is_word(value),Run{ls,Push{Long{number_of(value)},EmptyStack{}},state},Trap{}}}

# A callee cannot finish an append that its caller began. The caller's
# fields then do not start with an array and with_result drops them.
def update_result(+value: S.Value, ls: Locals, sp: Slot, fields: Slot) -> Flow:
  Fork{completes(value),stored(with_result(fields,value),sp,ls,EmptyStack{}),Trap{}}

# Reduce a finished call to the receiver it leaves behind. The caller
# continues once instead of once for each path through the callee.
# A query has no store or call to a writer and leaves the receiver alone.
def receiver_call(body: Code, arity: Nat, stack: Stack, state: State, ls: Locals, m: Nat, normal: Flow) -> Flow:
  match arity stack state:
    case 2n Push{Long{x},Push{Mutable{ptr,0n,old},EmptyStack{}}} Editing{sp,fields}:
      Bool.pick(Flow,reads_only(body),query_result(answer_of(normal),ls,Editing{sp,fields}),Trap{})
    case 3n Push{x,Push{y,Push{Mutable{ptr,0n,old},EmptyStack{}}}} Editing{+sp,fields}:
      update_result(left_behind(sp,normal),ls,sp,fields)
    case 4n Push{x,Push{y,Push{z,Push{Mutable{ptr,0n,old},EmptyStack{}}}}} Editing{+sp,fields}:
      update_result(left_behind(sp,normal),ls,sp,fields)
    case _ _ _: normal

# Every local assigned in a loop except its cursor starts unknown, both
# on each visit and after the loop.
def forget(code: Code, +cursor: Nat, +ls: Locals) -> Locals:
  match code:
    case End{}: ls
    case Step{Set{+i},next}: forget(next,cursor,Bool.pick(Locals,Nat.is_eq(i,cursor),ls,SetAt{i,Unknown{},ls}))
    case Step{Tee{+i},next}: forget(next,cursor,Bool.pick(Locals,Nat.is_eq(i,cursor),ls,SetAt{i,Unknown{},ls}))
    case Step{Ones64{+i},next}: forget(next,cursor,Bool.pick(Locals,Nat.is_eq(i,cursor),ls,SetAt{i,Unknown{},ls}))
    case Step{i,next}: forget(next,cursor,ls)
    case Block{body,next}: forget(next,cursor,forget(body,cursor,ls))
    case Loop{body,next}: forget(next,cursor,forget(body,cursor,ls))
    case If32{yes,no,next}: forget(next,cursor,forget(no,cursor,forget(yes,cursor,ls)))
    case If64{yes,no,next}: forget(next,cursor,forget(no,cursor,forget(yes,cursor,ls)))
    case IfVoid{yes,next}: forget(next,cursor,forget(yes,cursor,ls))
    case IfElse{yes,no,next}: forget(next,cursor,forget(no,cursor,forget(yes,cursor,ls)))
    case Call{i,n,body,next}: forget(next,cursor,ls)

# One visit of a loop without stores, frames or calls to a writer leaves
# the loop, returns from the function or continues with another cursor.
type Visit is Data:
  Past{}
  Found{}
  Onward{cursor: Slot}
  Stray{}

def onward(cursor: Slot) -> Visit:
  match cursor:
    case Extended{x}: Onward{Long{x}}
    case Long{x}: Onward{Long{x}}
    case _: Stray{}

def visited(f: Flow, +cursor: Nat) -> Visit:
  match f:
    case Fork{b,yes,no}: Bool.pick(Visit,b,visited(yes,cursor),visited(no,cursor))
    case Jump{0n,ls,Editing{sp,Entry{off,key,value,rest}}}: onward(get(ls,cursor))
    case Jump{1n,ls,Editing{sp,Entry{off,key,value,rest}}}: Past{}
    case Jump{2n,ls,Editing{sp,Entry{off,key,value,rest}}}: Found{}
    case _: Stray{}

# Only an eight-byte row with two consecutive Dwords can supply this
# copy. Check the current table and the row index before reading it.
def packed_pair(value: Slot, +i: Nat, key: Nat, sp: Slot, fields: Slot, ls: Locals, s: Stack) -> Flow:
  match value:
    case Inline{Rows{ptr,8n,Growable{owner,Column{0n,0n,Dword{},Column{4n,1n,Dword{},Unknown{}}}},+xs}}:
      +row = S.row_at(xs,i)
      pair : Part = PackedPair{S.Scalar{S.cell(row,0n)},S.Scalar{S.cell(row,1n)}}
      Fork{Bool.and(Nat.is_eq(key,owner),Nat.is_lt(i,S.rows(xs))),
        Run{ls,Push{Enlarge{pair},s},Editing{sp,fields}},Trap{}}
    case _: Trap{}

def pair_room(sp: Slot) -> Bool:
  match sp:
    case Enlarge{Draft{16n,Nil{}}}: True{}
    case _: False{}

# A visit starts from an empty draft. Neither the snapshot nor a local
# assigned in this visit can be read in the next one before a new write.
def row_visit_step(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match i s state:
    case LoadBytes64{} Push{Existing{at,RowData{8n,Growable{+key,cols}},0n},rest} Editing{sp,+fields}:
      packed_pair(field(fields,key),at,key,sp,fields,ls,rest)
    case StoreBytes64{} Push{Enlarge{PackedPair{a,b}},Push{Frame{0n},rest}} Editing{Enlarge{Draft{16n,Nil{}}},fields}:
      Run{ls,rest,Editing{Enlarge{PackedPair{a,b}},fields}}
    case StoreBytes64{} _ _: Trap{}
    case Add32{} Push{Small{4n},Push{Frame{0n},rest}} Editing{Enlarge{PackedPair{a,b}},fields}:
      Run{ls,Push{Frame{4n},rest},Editing{Enlarge{PackedPair{a,b}},fields}}
    case Load32{off} Push{Frame{at},rest} Editing{Enlarge{PackedPair{S.Scalar{+a},S.Scalar{+b}}},fields}:
      +pos = Nat.add(at,off)
      sp : Slot = Enlarge{PackedPair{S.Scalar{a},S.Scalar{b}}}
      v : Slot = Bool.pick(Slot,Nat.is_eq(pos,0n),Full32{a},Bool.pick(Slot,Nat.is_eq(pos,4n),Full32{b},Unknown{}))
      run_field(v,sp,fields,ls,rest)
    case i s state: list_advance(i,s,ls,state,m,budget)

def visit_list(body: Code, +cursor: Nat, at: Slot, ls: Locals, state: State, m: Nat) -> Visit:
  start : Flow = Run{SetAt{cursor,at,ls},EmptyStack{},state}
  visited(drive(~row_visit_step,~nested,body,start,m,0n,0n,0n),cursor)

def next_cursor(visit: Visit) -> Slot:
  match visit:
    case Onward{at}: at
    case _: Unknown{}

def after_visit(visit: Visit, later: S.Value) -> S.Value:
  match visit:
    case Past{}: S.bit(False{})
    case Found{}: S.bit(True{})
    case Onward{at}: later
    case Stray{}: S.Fault{}

def search_list(fuel: Nat, +body: Code, +cursor: Nat, at: Slot, +ls: Locals, +state: State, +m: Nat) -> S.Value:
  match fuel:
    case 0n: S.Fault{}
    case 1n+n:
      +visit = visit_list(body,cursor,at,ls,state,m)
      after_visit(visit,search_list(n,body,cursor,next_cursor(visit),ls,state,m))

def is_bit(value: S.Value) -> Bool:
  match value:
    case S.Good{S.Bit{b}}: True{}
    case _: False{}

def bit_of(value: S.Value) -> Bool:
  match value:
    case S.Good{S.Bit{b}}: b
    case _: False{}

def searched(+value: S.Value, +ls: Locals, +state: State) -> Flow:
  Fork{is_bit(value),Fork{bit_of(value),Jump{1n,ls,state},Jump{0n,ls,state}},Trap{}}

# The array that links the rows bounds the visits. One more visit
# tests the cursor after the last row.
def list_visits(+body: Code, ls: Locals, +state: State, first: Flow, m: Nat, links: Nat) -> Flow:
  match body state:
    case Step{Get{+cursor},Step{Const64{0n},Step{LtS64{},Step{BrIf{1n},tail}}}} Editing{+sp,+fields}:
      +ls = ls
      +scope = forget(body,cursor,ls)
      +turn : Code = Step{Get{cursor},Step{Const64{0n},Step{LtS64{},Step{BrIf{1n},tail}}}}
      fuel : Nat = 1n+S.rows(rows_in(field(fields,links)))
      Bool.pick(Flow,reads_only(turn),
        searched(search_list(fuel,turn,cursor,get(ls,cursor),scope,Editing{sp,fields},m),
          SetAt{cursor,Unknown{},scope},Editing{sp,fields}),Trap{})
    case other st: enlarge_loop(other,ls,st,first,m,0n)

def list_loop(body: Code, ls: Locals, state: State, first: Flow, m: Nat, links: Nat) -> Flow:
  list_visits(body,ls,state,first,m,links)

# A walk of the same list can also change the receiver at every row. A
# visit starts from the current receiver with the locals assigned in the
# loop unknown, and hands its receiver and cursor to the next one.
type Round is Data:
  Rest{fields: Slot}
  Again{cursor: Slot, fields: Slot}
  Astray{}

def again(cursor: Slot, fields: Slot) -> Round:
  match cursor:
    case Extended{x}: Again{Long{x},fields}
    case Long{x}: Again{Long{x},fields}
    case _: Astray{}

# No visit may keep a frame or leave space reserved, so each one starts
# with the whole scratch area and only the arrays of the record.
def round_of(f: Flow, +cursor: Nat) -> Round:
  match f:
    case Fork{b,yes,no}: Bool.pick(Round,b,round_of(yes,cursor),round_of(no,cursor))
    case Jump{0n,ls,Editing{Saved{},Entry{off,key,value,rest}}}: again(get(ls,cursor),Entry{off,key,value,rest})
    case Jump{1n,ls,Editing{Saved{},Entry{off,key,value,rest}}}: Rest{Entry{off,key,value,rest}}
    case _: Astray{}

def take_round(body: Code, +cursor: Nat, at: Slot, ls: Locals, fields: Slot, m: Nat, +links: Nat) -> Round:
  start : Flow = Run{SetAt{cursor,at,ls},EmptyStack{},Editing{Saved{},fields}}
  round_of(dispatch(~list_advance,~list_loop,~receiver_call,body,start,m,links,links,scratch()),cursor)

def round_cursor(round: Round) -> Slot:
  match round:
    case Again{at,fields}: at
    case _: Unknown{}

def round_fields(round: Round) -> Slot:
  match round:
    case Again{at,fields}: fields
    case _: Unknown{}

def after_round(round: Round, later: S.Value) -> S.Value:
  match round:
    case Rest{fields}: enlarged_fields(fields)
    case Again{at,fields}: later
    case Astray{}: S.Fault{}

def relay(fuel: Nat, +body: Code, +cursor: Nat, at: Slot, +ls: Locals, fields: Slot, +m: Nat, +links: Nat) -> S.Value:
  match fuel:
    case 0n: S.Fault{}
    case 1n+n:
      +round = take_round(body,cursor,at,ls,fields,m,links)
      after_round(round,relay(n,body,cursor,round_cursor(round),ls,round_fields(round),m,links))

def past_loop(cells: Slot, ls: Locals) -> Flow:
  match cells:
    case Unknown{}: Trap{}
    case fields: Jump{0n,ls,Editing{Saved{},fields}}

def relay_result(+value: S.Value, ls: Locals, fields: Slot) -> Flow:
  Fork{completes(value),past_loop(with_result(fields,value),ls),Trap{}}

# The rows at the first visit bound the walk, also when it adds rows.
def list_rounds(+body: Code, ls: Locals, +state: State, first: Flow, m: Nat, +links: Nat) -> Flow:
  match body state:
    case Step{Get{+cursor},Step{Const64{0n},Step{LtS64{},Step{BrIf{1n},tail}}}} Editing{Saved{},+fields}:
      +ls = ls
      +scope = forget(body,cursor,ls)
      +turn : Code = Step{Get{cursor},Step{Const64{0n},Step{LtS64{},Step{BrIf{1n},tail}}}}
      fuel : Nat = 1n+S.rows(rows_in(field(fields,links)))
      relay_result(relay(fuel,turn,cursor,get(ls,cursor),scope,fields,m,links),SetAt{cursor,Unknown{},scope},fields)
    case _ _: Trap{}

# Only a loop that starts with a cursor test and changes the state walks
# the list this way. Every other loop keeps its own rule.
def relays(+body: Code) -> Bool:
  match body:
    case Step{Get{cursor},Step{Const64{0n},Step{LtS64{},Step{BrIf{1n},tail}}}}: Bool.not(reads_only(tail))
    case _: False{}

def walk_loop(body: Code, ls: Locals, state: State, first: Flow, m: Nat, links: Nat) -> Flow:
  +body = body
  +ls = ls
  +state = state
  +first = first
  +m = m
  +links = links
  Bool.pick(Flow,relays(body),list_rounds(body,ls,state,first,m,links),list_loop(body,ls,state,first,m,links))

def run_lists(+code: Code, +ls: Locals, m: Nat, +links: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},initial(get(ls,0n))}
  observe_enlarged(dispatch(~list_advance,~walk_loop,~receiver_call,code,start,m,links,links,allowance(code)))

# A function can also append to one growing array while it reads other
# records. The array is field zero of its own receiver. A number is
# stored directly at the cursor. A row is staged in the frame first.
def number_cell(value: Slot) -> List<&2,S.Cell>:
  match value:
    case Long{x}: [S.Scalar{x}]
    case Extended{x}: [S.Scalar{x}]
    case Limit{True{},0n}: [S.Ones{64n}]
    case _: Nil{}

def flag_cell(value: Slot) -> List<&2,S.Cell>:
  match value:
    case Flag{b}: [S.Scalar{Bool.pick(Nat,b,1n,0n)}]
    case _: Nil{}

def same_width(a: Width, b: Width) -> Bool:
  match a b:
    case Word{} Word{}: True{}
    case Dword{} Dword{}: True{}
    case Boolean{} Boolean{}: True{}
    case _ _: False{}

def width_bytes(width: Width) -> Nat:
  match width:
    case Word{}: 8n
    case Dword{}: 4n
    case Boolean{}: 1n
    case _: 0n

def array_columns(value: Slot) -> Slot:
  match value:
    case Inline{Rows{ptr,stride,Growable{key,cols},xs}}: cols
    case _: Unknown{}

def holds_numbers(value: Slot, width: Width) -> Bool:
  match value:
    case Inline{Rows{ptr,stride,Growable{key,Column{0n,0n,+own,Unknown{}}},xs}}:
      Bool.and(same_width(own,width),Nat.is_eq(stride,width_bytes(own)))
    case _: False{}

# One store initializes the whole element, after the free space at the
# cursor was checked for exactly one.
def store_number(cells: List<&2,S.Cell>, width: Width, +key: Nat, +at: Nat, fields: Slot, sp: Slot, ls: Locals, s: Stack) -> Flow:
  match cells fields:
    case x <> Nil{} Cell{+owner,Enlarge{Room{agreed,length,count}},+rest}:
      +n = S.rows(rows_in(field(rest,key)))
      place = Bool.and(Nat.is_eq(key,owner),holds_numbers(field(rest,key),width))
      current = Bool.and(agreed,Bool.and(Nat.is_eq(at,n),Bool.and(Nat.is_eq(length,n),Nat.is_eq(count,1n))))
      Fork{place,Run{ls,s,Editing{sp,Cell{owner,Enlarge{Copied{current,[x],False{}}},rest}}},Trap{}}
    case _ _: Trap{}

# The column that a store at this address fills has to be the next one in
# declaration order and as wide as the store.
def column_at(cols: Slot, n: Nat, +count: Nat, +at: Nat, width: Width) -> Bool:
  match cols n:
    case Column{off,key,own,more} 0n: Bool.and(Nat.is_eq(off,at),Bool.and(Nat.is_eq(key,count),same_width(own,width)))
    case Column{off,key,own,more} 1n+k: column_at(more,k,count,at,width)
    case _ _: False{}

def stage_in(cols: Slot, draft: Slot, new: List<&2,S.Cell>, +width: Width, +at: Nat, +fields: Slot, ls: Locals, s: Stack) -> Flow:
  match draft new:
    case Enlarge{Draft{+size,+cells}} x <> Nil{}:
      +count = cell_count(cells)
      next = Bool.and(column_at(cols,count,count,at,width),Nat.is_le(Nat.add(width_bytes(width),at),size))
      Fork{next,Run{ls,s,Editing{Enlarge{Draft{size,append_cell(cells,x)}},fields}},Trap{}}
    case _ _: Trap{}

def staged_column(draft: Slot, new: List<&2,S.Cell>, +width: Width, +at: Nat, +fields: Slot, ls: Locals, s: Stack) -> Flow:
  stage_in(array_columns(field(fields,0n)),draft,new,width,at,fields,ls,s)

# The columns follow each other without a gap and end with the row, so a
# complete draft sets every byte of it.
def packed_row(cols: Slot, +n: Nat, +at: Nat, count: Nat, stride: Nat) -> Bool:
  match cols:
    case Column{off,key,+width,more}:
      Bool.and(Bool.and(Nat.is_eq(off,at),Nat.is_eq(key,n)),packed_row(more,1n+n,Nat.add(width_bytes(width),at),count,stride))
    case Unknown{}: Bool.and(Nat.is_eq(n,count),Nat.is_eq(at,stride))
    case _: False{}

def push_draft(draft: Slot, +key: Nat, +at: Nat, +size: Nat, fields: Slot, ls: Locals, s: Stack) -> Flow:
  match draft fields:
    case Enlarge{Draft{top,+cells}} Cell{+owner,Enlarge{Room{agreed,length,count}},+rest}:
      +n = S.rows(rows_in(field(rest,key)))
      whole = Bool.and(Nat.is_eq(size,stride_of(field(rest,key))),
        packed_row(array_columns(field(rest,key)),0n,0n,cell_count(cells),size))
      current = Bool.and(agreed,Bool.and(Nat.is_eq(at,n),Bool.and(Nat.is_eq(length,n),Nat.is_eq(count,1n))))
      Fork{Bool.and(Nat.is_eq(key,owner),whole),
        Run{ls,s,Editing{Enlarge{Draft{top,Nil{}}},Cell{owner,Enlarge{Copied{current,cells,False{}}},rest}}},Trap{}}
    case _ _: Trap{}

# The pending row starts eight bytes above the snapshot. Record both
# stores in order. Only a complete row can reach the reserved output.
def draft_pair(sp: Slot, +at: Nat, new: List<&2,S.Cell>, +fields: Slot, ls: Locals, s: Stack) -> Flow:
  match sp new:
    case Enlarge{Draft{16n,Nil{}}} x <> Nil{}:
      Fork{Bool.and(Nat.is_eq(at,8n),column_at(array_columns(field(fields,0n)),0n,0n,0n,Dword{})),
        Run{ls,s,Editing{Enlarge{PairDraft{[x]}},fields}},Trap{}}
    case Enlarge{PairDraft{[x]}} y <> Nil{}:
      Fork{Bool.and(Nat.is_eq(at,12n),column_at(array_columns(field(fields,0n)),1n,1n,4n,Dword{})),
        Run{ls,s,Editing{Enlarge{PairDraft{[x,y]}},fields}},Trap{}}
    case _ _: Trap{}

def push_pair(sp: Slot, a: S.Cell, b: S.Cell, key: Nat, at: Nat, fields: Slot, ls: Locals, s: Stack) -> Flow:
  match sp:
    case Enlarge{PairDraft{[_,_]}}: push_draft(Enlarge{Draft{16n,[a,b]}},key,at,8n,fields,ls,s)
    case _: Trap{}

def number_step(+inst: Instr, +stack: Stack, +ls: Locals, +sp: Slot, +fields: Slot, m: Nat, budget: Nat) -> Flow:
  match inst stack:
    case LoadBytes64{} Push{Frame{8n},s}:
      match sp:
        case Enlarge{PairDraft{[+a,+b]}}: Run{ls,Push{Enlarge{PackedPair{a,b}},s},Editing{Enlarge{PairDraft{[a,b]}},fields}}
        case _: Trap{}
    case StoreBytes64{} Push{Enlarge{PackedPair{a,b}},Push{Enlarge{Edge{key,8n,at}},s}}:
      push_pair(sp,a,b,key,at,fields,ls,s)
    case Store32{0n} Push{v,Push{Frame{8n},s}}:
      match sp:
        case Enlarge{Draft{16n,Nil{}}}: draft_pair(Enlarge{Draft{16n,Nil{}}},8n,stored_cell(v),fields,ls,s)
        case sp: staged_column(sp,stored_cell(v),Dword{},8n,fields,ls,s)
    case Store32{0n} Push{v,Push{Frame{12n},s}}:
      match sp:
        case Enlarge{PairDraft{cells}}: draft_pair(Enlarge{PairDraft{cells}},12n,stored_cell(v),fields,ls,s)
        case sp: staged_column(sp,stored_cell(v),Dword{},12n,fields,ls,s)
    case Store64{} Push{v,Push{Enlarge{Edge{key,width,at}},s}}:
      store_number(number_cell(v),Word{},key,at,fields,sp,ls,s)
    case Store32{0n} Push{v,Push{Enlarge{Edge{key,width,at}},s}}:
      store_number(stored_cell(v),Dword{},key,at,fields,sp,ls,s)
    case Store64{} Push{v,Push{Frame{at},s}}:
      staged_column(sp,number_cell(v),Word{},at,fields,ls,s)
    case Store32{off} Push{v,Push{Frame{at},s}}:
      staged_column(sp,stored_cell(v),Dword{},Nat.add(off,at),fields,ls,s)
    case StoreByte{} Push{v,Push{Frame{at},s}}:
      staged_column(sp,flag_cell(v),Boolean{},at,fields,ls,s)
    case Copy{} Push{Small{size},Push{Frame{0n},Push{Enlarge{Edge{key,width,at}},s}}}:
      push_draft(sp,key,at,size,fields,ls,s)
    case i s: list_step(i,s,ls,sp,fields,m,budget)

def number_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Editing{sp,fields}: number_step(i,s,ls,sp,fields,m,budget)
    case _: Trap{}

# A counted loop would run apart from this state and be discarded.
def still_loop(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match body:
    case Step{Get{i},Step{Get{c},tail}}: Trap{}
    case other: loop_result(other,ls,state,first)

def gather_round(body: Code, +cursor: Nat, at: Slot, ls: Locals, fields: Slot, m: Nat) -> Round:
  start : Flow = Run{SetAt{cursor,at,ls},EmptyStack{},Editing{Saved{},fields}}
  round_of(drive(~number_advance,~still_loop,body,start,m,0n,0n,0n),cursor)

# The list is in a table that this function only reads. Its length bounds
# the visits, and running out of them is a fault.
def gather(fuel: Nat, +body: Code, +cursor: Nat, at: Slot, +ls: Locals, fields: Slot, +m: Nat) -> S.Value:
  match fuel:
    case 0n: S.Fault{}
    case 1n+n:
      +round = gather_round(body,cursor,at,ls,fields,m)
      after_round(round,gather(n,body,cursor,round_cursor(round),ls,round_fields(round),m))

# A search can copy the current row into private scratch space. It
# cannot change the array, and no visit inherits a previous copy.
def element_search(+turn: Code, +tail: Code, +cursor: Nat, +ls: Locals, +sp: Slot, +fields: Slot, m: Nat) -> Flow:
  +scope = forget(tail,cursor,ls)
  fuel : Nat = 1n+S.rows(rows_in(field(fields,0n)))
  Bool.pick(Flow,read_steps(turn,pair_room(sp)),
    searched(search_list(fuel,turn,cursor,get(ls,cursor),scope,Editing{sp,fields},m),
      SetAt{cursor,Unknown{},scope},Editing{sp,fields}),Trap{})

def element_visits(+body: Code, ls: Locals, state: State, first: Flow, m: Nat) -> Flow:
  match body state:
    case Step{Get{+i},Step{Get{+n},Step{Ge64{},Step{BrIf{1n},+tail}}}} Editing{sp,fields}:
      element_search(Step{Get{i},Step{Get{n},Step{Ge64{},Step{BrIf{1n},tail}}}},tail,i,ls,sp,fields,m)
    case Step{Get{+i},Step{Get{+n},Step{GeS64{},Step{BrIf{1n},+tail}}}} Editing{sp,fields}:
      element_search(Step{Get{i},Step{Get{n},Step{GeS64{},Step{BrIf{1n},tail}}}},tail,i,ls,sp,fields,m)
    case other st: still_loop(other,ls,st,first,m,0n)

def gather_loop(body: Code, ls: Locals, state: State, first: Flow, m: Nat, visits: Nat) -> Flow:
  match body state:
    case Step{Get{+cursor},Step{Const64{0n},Step{LtS64{},Step{BrIf{1n},tail}}}} Editing{Saved{},+fields}:
      +ls = ls
      +tail = tail
      +scope = forget(tail,cursor,ls)
      turn : Code = Step{Get{cursor},Step{Const64{0n},Step{LtS64{},Step{BrIf{1n},tail}}}}
      relay_result(gather(visits,turn,cursor,get(ls,cursor),scope,fields,m),SetAt{cursor,Unknown{},scope},fields)
    case other st: element_visits(other,ls,st,first,m)

def run_collect(+code: Code, +ls: Locals, m: Nat, out: Nat, +visits: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},initial(get(ls,out))}
  observe_enlarged(drive(~number_advance,~gather_loop,code,start,m,visits,visits,allowance(code)))

# Constant-fill loops use the ordinary instruction evaluator, including
# both linked resolver helpers. The enclosing blocks are discharged
# below. A back edge must publish one complete element and an exit must
# leave the state untouched.
type GrowthStep is Data:
  StopGrowth{}
  Grew{item: Nat}
  BadGrowth{}

# On a back edge only the two parameters survive. A read of a temporary
# before its next assignment therefore traps. Reject parameter writes.
def growth_locals(ls: Locals) -> Bool:
  match ls:
    case SetAt{1n,Wide{_},SetAt{0n,Output{_,Nil{},_,GrowthHeader{_}},BaseLocals{}}}: True{}
    case SetAt{2n+i,_,rest}: growth_locals(rest)
    case _: False{}

def growth_result(f: Flow) -> GrowthStep:
  match f:
    case Fork{b,l,r}: Bool.pick(GrowthStep,b,growth_result(l),growth_result(r))
    case Jump{1n,_,Writing{Saved{},Nil{},Nil{},0n,0n,_,Area{0n,BaseLocals{},GrowthHeader{_}}}}:
      StopGrowth{}
    case Jump{0n,ls,Writing{Saved{},Nil{},x <> Nil{},1n,+pos,+cap,Area{0n,BaseLocals{},GrowthHeader{_}}}}:
      Bool.pick(GrowthStep,Bool.and(growth_locals(ls),Nat.is_eq(pos,cap)),Grew{x},BadGrowth{})
    case _: BadGrowth{}

def growth_turn(+width: Nat, body: Code, +n: Nat, t: Nat, h: Nat, m: Nat) -> GrowthStep:
  out : Slot = Output{h,Nil{},width,GrowthHeader{n}}
  ls : Locals = SetAt{1n,Wide{t},SetAt{0n,out,BaseLocals{}}}
  state : State = Writing{Saved{},Nil{},Nil{},0n,0n,width,Area{0n,BaseLocals{},GrowthHeader{n}}}
  growth_result(exec(body,Run{ls,EmptyStack{},state},m))

def growth_end(step: GrowthStep, xs: List<&2,Nat>) -> S.Value:
  match step:
    case StopGrowth{}: S.buffer(xs)
    case _: S.Fault{}

def growth_next(step: GrowthStep, xs: List<&2,Nat>, later: S.Value) -> S.Value:
  match step:
    case StopGrowth{}: S.buffer(xs)
    case Grew{x}:
      match later:
        case S.Good{S.Buffer{prefix,tail}}: S.Good{S.Buffer{prefix,x <> tail}}
        case _: S.Fault{}
    case _: S.Fault{}

# Room is in whole elements. Even with no space left, execute the
# final guard. An attempted additional push cannot return success.
def growth_steps(+width: Nat, room: Nat, +body: Code, +xs: List<&2,Nat>, +n: Nat, +t: Nat, +h: Nat, +m: Nat) -> S.Value:
  match room:
    case 0n: growth_end(growth_turn(width,body,n,t,h,m),xs)
    case 1n+k: growth_next(growth_turn(width,body,n,t,h,m),xs,growth_steps(width,k,body,xs,1n+n,t,h,m))

def grow_scalar(width: Nat, code: Code, ls: Locals, m: Nat) -> S.Value:
  match code ls:
    case Block{Block{Loop{body,End{}},Step{Br{0n},End{}}},End{}} SetAt{1n,Wide{+t},SetAt{0n,Output{h,+xs,0n,Unknown{}},BaseLocals{}}}:
      +n = S.count(xs)
      growth_steps(width,S.shortfall(n,S.requested(t)),body,xs,n,t,h,m)
    case _ _: S.Fault{}

def grow8(code: Code, ls: Locals, m: Nat) -> S.Value:
  grow_scalar(1n,code,ls,m)

def grow32(code: Code, ls: Locals, m: Nat) -> S.Value:
  grow_scalar(4n,code,ls,m)

def grow64(code: Code, ls: Locals, m: Nat) -> S.Value:
  grow_scalar(8n,code,ls,m)

# Split only at the two enclosing blocks. Retain the complete prologue
# for execution, and require the exact restore of global 0 from local 2.
type RecordLoop is Data:
  Framed{entry: Code, body: Code}
  NoLoop{}

def prepend_step(i: Instr, loop: RecordLoop) -> RecordLoop:
  match loop:
    case Framed{head,body}: Framed{Step{i,head},body}
    case _: NoLoop{}

def prepend_check(check: Code, loop: RecordLoop) -> RecordLoop:
  match loop:
    case Framed{head,body}: Framed{IfVoid{check,head},body}
    case _: NoLoop{}

def record_loop(code: Code) -> RecordLoop:
  match code:
    case Step{i,tail}: prepend_step(i,record_loop(tail))
    case IfVoid{check,tail}: prepend_check(check,record_loop(tail))
    case Block{Block{Loop{body,End{}},Step{Br{0n},End{}}},Step{Get{2n},Step{WriteFrame{},End{}}}}:
      Framed{End{},body}
    case _: NoLoop{}

type RecordPlan is Data:
  FrameReady{top: Nat, body: Code}
  FieldReady{top: Nat, body: Code, owner: Nat, offset: Nat}
  NoFrame{}

def entered(f: Flow, +body: Code) -> RecordPlan:
  match f:
    case Fork{b,l,r}: Bool.pick(RecordPlan,b,entered(l,body),entered(r,body))
    case Run{SetAt{3n,Frame{_},SetAt{2n,Frame{0n},BaseLocals{}}},EmptyStack{},
             Writing{Saved{},Nil{},Nil{},0n,0n,0n,Area{top,BaseLocals{},Packing{Unknown{},Nil{}}}}}:
      FrameReady{top,body}
    case _: NoFrame{}

def record_plan(loop: RecordLoop, m: Nat) -> RecordPlan:
  match loop:
    case Framed{+head,body}:
      area : Workspace = Area{0n,BaseLocals{},Packing{Unknown{},Nil{}}}
      st : State = Writing{Saved{},Nil{},Nil{},0n,0n,0n,area}
      start : Flow = Run{BaseLocals{},EmptyStack{},st}
      entered(limited_in(head,start,m,10n,frame_size(head)),body)
    case _: NoFrame{}

# A record may hold a reference to the dynamic array. Every round has
# to read that field from the same owner to get the exclusive header.
def record_field(plan: RecordPlan, owner: Nat, offset: Nat) -> RecordPlan:
  match plan:
    case FrameReady{top,body}: FieldReady{top,body,owner,offset}
    case _: NoFrame{}

# Locals 0 and 1 still hold the arguments. Local 2 must still be the
# saved frame base on *both* edges, making the final restore exact.
def record_locals(ls: Locals) -> Bool:
  match ls:
    case SetAt{2n,Frame{0n},SetAt{1n,Wide{_},SetAt{0n,Output{_,Nil{},_,GrowthHeader{_}},BaseLocals{}}}}:
      True{}
    case SetAt{2n,Frame{0n},SetAt{1n,Wide{_},SetAt{0n,Record{_,0n,Cell{_,Output{_,Nil{},_,GrowthHeader{_}},Unknown{}}},BaseLocals{}}}}:
      True{}
    case SetAt{3n+i,_,rest}: record_locals(rest)
    case _: False{}

type RecordStep is Data:
  StopRecord{}
  Appended{data: List<&2,Nat>}
  BadRecord{}

def record_result(f: Flow, +top: Nat) -> RecordStep:
  match f:
    case Fork{b,l,r}: Bool.pick(RecordStep,b,record_result(l,top),record_result(r,top))
    case Jump{1n,ls,Writing{Saved{},Nil{},Nil{},0n,0n,_,Area{size,BaseLocals{},Packing{_,Nil{}}}}}:
      ok = Bool.and(record_locals(ls),Nat.is_eq(top,size))
      Bool.pick(RecordStep,ok,StopRecord{},BadRecord{})
    case Jump{0n,ls,Writing{Saved{},Nil{},+xs,1n,pos,+cap,Area{size,BaseLocals{},Packing{_,_}}}}:
      done = Bool.and(Nat.is_eq(pos,cap),Nat.is_eq(S.count(xs),cap))
      ok = Bool.and(record_locals(ls),Bool.and(Nat.is_eq(top,size),done))
      Bool.pick(RecordStep,ok,Appended{xs},BadRecord{})
    case _: BadRecord{}

# No scratch bytes or temporary values are assumed on a fresh visit.
# The step can succeed only by constructing and publishing one full row.
def record_body(+top: Nat, body: Code, +width: Nat, images: Slot, arg: Slot, t: Nat, m: Nat) -> RecordStep:
  ls : Locals = SetAt{2n,Frame{0n},SetAt{1n,Wide{t},SetAt{0n,arg,BaseLocals{}}}}
  area : Workspace = Area{top,BaseLocals{},Packing{images,Nil{}}}
  state : State = Writing{Saved{},Nil{},Nil{},0n,0n,width,area}
  record_result(limited_in(body,Run{ls,EmptyStack{},state},m,10n,top),top)

def record_turn(plan: RecordPlan, +width: Nat, images: Slot, n: Nat, t: Nat, h: Nat, m: Nat) -> RecordStep:
  match plan:
    case FrameReady{top,body}: record_body(top,body,width,images,Output{h,Nil{},width,GrowthHeader{n}},t,m)
    case FieldReady{top,body,owner,offset}:
      record_body(top,body,width,images,Record{owner,0n,Cell{offset,Output{h,Nil{},width,GrowthHeader{n}},Unknown{}}},t,m)
    case _: BadRecord{}

def record_end(step: RecordStep, xs: List<&2,List<&2,Nat>>) -> S.Value:
  match step:
    case StopRecord{}: S.Good{S.Pair{S.Table{xs},S.Table{Nil{}}}}
    case _: S.Fault{}

def record_next(step: RecordStep, xs: List<&2,List<&2,Nat>>, later: S.Value) -> S.Value:
  match step:
    case StopRecord{}: S.Good{S.Pair{S.Table{xs},S.Table{Nil{}}}}
    case Appended{row}:
      match later:
        case S.Good{S.Pair{S.Table{before},S.Table{tail}}}: S.Good{S.Pair{S.Table{before},S.Table{row <> tail}}}
        case _: S.Fault{}
    case _: S.Fault{}

def record_steps(room: Nat, +plan: RecordPlan, +width: Nat, +images: Slot,
                 +xs: List<&2,List<&2,Nat>>, +n: Nat, +t: Nat, +h: Nat, +m: Nat) -> S.Value:
  match room:
    case 0n: record_end(record_turn(plan,width,images,n,t,h,m),xs)
    case 1n+k: record_next(record_turn(plan,width,images,n,t,h,m),xs,record_steps(k,plan,width,images,xs,1n+n,t,h,m))

def grow_record(code: Code, ls: Locals, +m: Nat) -> S.Value:
  match ls:
    case SetAt{1n,Wide{+t},SetAt{0n,Rows{h,width,images,+xs},BaseLocals{}}}:
      +n = S.rows(xs)
      record_steps(S.shortfall(n,S.requested(t)),record_plan(record_loop(code),m),width,images,xs,n,t,h,m)
    case _: S.Fault{}

def grow_through(code: Code, ls: Locals, +m: Nat) -> S.Value:
  match ls:
    case SetAt{1n,Wide{+t},SetAt{0n,Record{owner,0n,Cell{offset,Rows{h,width,images,+xs},Unknown{}}},BaseLocals{}}}:
      +n = S.rows(xs)
      plan = record_field(record_plan(record_loop(code),m),owner,offset)
      record_steps(S.shortfall(n,S.through(t)),plan,width,images,xs,n,t,h,m)
    case _: S.Fault{}

# A record emitter borrows distinct dynamic arrays in program order.
# Interpret each region of the quoted code with just its active arena.
# The boundaries are empty operand stacks, except for the actual result
# of the optional local allocator. Never carry a pointer to a previous
# arena or an initialized scratch byte across a change of ownership.
type Allocation is Data:
  NoAllocation{}
  Allocated{rows: List<&2,List<&2,Nat>>}

def emit_return(flow: Flow, +rows: List<&2,List<&2,Nat>>, +events: S.Value) -> S.Value:
  match flow:
    case Run{ls,Push{Wide{i},EmptyStack{}},st}:
      local : S.Value = S.Good{S.Pair{S.Word{i},S.Table{rows}}}
      S.apply(~S.pair,local,S.apply(~S.pair,events,observe(Run{ls,EmptyStack{},st})))
    case Fork{b,y,n}:
      S.choose(S.bit(b),emit_return(y,rows,events),emit_return(n,rows,events))
    case _: S.Fault{}

def emit_finish(allocated: Allocation, events: S.Value, flow: Flow) -> S.Value:
  match allocated:
    case NoAllocation{}: S.apply(~S.pair,events,observe(flow))
    case Allocated{rows}: emit_return(flow,rows,events)

def emit_scalar(slot: Slot) -> Slot:
  match slot:
    case Long{x}: Wide{x}
    case Frame{at}: Frame{at}
    case _: Unknown{}

# Preserve the actual last assignment of every local, including shadows.
# Only the original receiver can supply the new writable code reference.
def writer_locals(ls: Locals, +out: Slot) -> Locals:
  match ls:
    case SetAt{0n,Record{_,0n,_},BaseLocals{}}: SetAt{0n,out,BaseLocals{}}
    case SetAt{i,v,old}: SetAt{i,emit_scalar(v),writer_locals(old,out)}
    case _: BaseLocals{}

def emit_bytes(flow: Flow, +allocated: Allocation, +out: Slot, +tail: Code, +m: Nat, +fuel: Nat) -> S.Value:
  match flow out:
    case Run{+ls,EmptyStack{},Writing{Saved{},Nil{},Nil{},n,pos,cap,Area{+top,mem,image}}}
         Record{r,0n,Cell{off,Output{h,+xs,+room,Unknown{}},Unknown{}}}:
      table : State = Writing{Saved{},Nil{},Nil{},n,pos,cap,Area{0n,mem,image}}
      events = observe(Run{BaseLocals{},EmptyStack{},table})
      output : Slot = Record{r,0n,Cell{off,Output{h,xs,room,Unknown{}},Unknown{}}}
      next : State = Writing{Saved{},xs,Nil{},0n,0n,room,Area{top,BaseLocals{},Unknown{}}}
      start : Flow = Run{writer_locals(ls,output),EmptyStack{},next}
      emit_finish(allocated,events,limited(tail,start,m,fuel))
    case Fork{b,y,n} dest:
      +dest = dest
      S.choose(S.bit(b),emit_bytes(y,allocated,dest,tail,m,fuel),emit_bytes(n,allocated,dest,tail,m,fuel))
    case _ _: S.Fault{}

# Optimized code wraps the inlined event in a block. Without inlining
# it is a direct call with three arguments. Both execute in full.
def emit_event(body: Code, exit: Code, f: Flow, allocated: Allocation, out: Slot, +m: Nat, +fuel: Nat) -> S.Value:
  match body:
    case Step{i,next}:
      emit_event(next,exit,exec(Step{i,End{}},f,m),allocated,out,m,fuel)
    case Block{inner,next}:
      emit_bytes(exec(Block{inner,End{}},f,m),allocated,out,Block{next,exit},m,fuel)
    case Call{index,3n,fn,next}:
      emit_bytes(exec(Call{index,3n,fn,End{}},f,m),allocated,out,Block{next,exit},m,fuel)
    case _: S.Fault{}

def frame_locals(ls: Locals, base: Locals) -> Locals:
  match ls:
    case BaseLocals{}: base
    case SetAt{2n+i,v,old}: SetAt{2n+i,v,frame_locals(old,base)}
    case _: BaseLocals{}

def emit_start(body: Code, exit: Code, frame: Locals, top: Nat, record: Slot, arg: Nat, stack: Stack,
               allocated: Allocation, out: Slot, m: Nat, +fuel: Nat) -> S.Value:
  match record:
    case Record{r,0n,Cell{off,Header{h,Rows{p,9n,Reserved{+layout},+xs}},fields}}:
      record : Slot = Record{r,0n,Cell{off,Header{h,Rows{p,9n,Reserved{layout},xs}},fields}}
      image : Slot = Building{9n,1n,layout,layout,xs,Nil{},False{},Nil{}}
      ls : Locals = SetAt{1n,Long{arg},SetAt{0n,record,BaseLocals{}}}
      st : State = Writing{Saved{},Nil{},Nil{},0n,0n,9n,Area{top,BaseLocals{},image}}
      emit_event(body,exit,Run{frame_locals(frame,ls),stack,st},allocated,out,m,fuel)
    case _: S.Fault{}

def emit_local(result: S.Value, tail: Code, exit: Code, frame: Locals, top: Nat, record: Slot,
               arg: Nat, out: Slot, m: Nat, +fuel: Nat) -> S.Value:
  match result:
    case S.Good{S.Pair{S.Word{i},S.Table{rows}}}:
      emit_start(tail,exit,frame,top,record,arg,Push{Long{i},EmptyStack{}},Allocated{rows},out,m,fuel)
    case _: S.Fault{}

# Give the allocation call only the local table and its scalar inputs.
# A zero scratch budget prevents it from borrowing the caller's frame.
def emit_body(rest: Slot, body: Code, exit: Code, frame: Locals, top: Nat, r: Nat, +arg: Nat, prefix: Slot,
              out: Slot, +m: Nat, +fuel: Nat) -> S.Value:
  match rest body:
    case Cell{off,Header{h,Rows{p,8n,Reserved{layout},xs}},fields}
         Step{Get{0n},Step{Get{1n},Call{idx,2n,fn,tail}}}:
      header : Slot = Header{h,Rows{p,8n,Reserved{layout},xs}}
      +r = r
      local : Slot = Record{r,0n,Cell{off,header,fields}}
      ls : Locals = SetAt{1n,Long{arg},SetAt{0n,local,BaseLocals{}}}
      emit_local(run_in(fn,ls,m,10n,0n),tail,exit,frame,top,Record{r,0n,prefix},arg,out,m,fuel)
    case Unknown{} code:
      emit_start(code,exit,frame,top,Record{r,0n,prefix},arg,EmptyStack{},NoAllocation{},out,m,fuel)
    case Cell{at,Long{x},Unknown{}} code:
      match prefix:
        case Cell{a,v,Cell{b,w,Cell{c,u,Unknown{}}}}:
          fields : Slot = Cell{a,v,Cell{b,w,Cell{c,u,Cell{at,Long{x},Unknown{}}}}}
          emit_start(code,exit,frame,top,Record{r,0n,fields},arg,EmptyStack{},NoAllocation{},out,m,fuel)
        case _: S.Fault{}
    case _ _: S.Fault{}

def emit_inputs(body: Code, exit: Code, frame: Locals, top: Nat, ls: Locals, room: Nat, m: Nat, +fuel: Nat) -> S.Value:
  match ls:
    case SetAt{1n,Long{arg},SetAt{0n,Record{+r,0n,Cell{a,table,Cell{b,flag,Cell{+c,Header{+h,Packed{p,n,+xs}},rest}}}},BaseLocals{}}}:
      prefix : Slot = Cell{a,table,Cell{b,flag,Cell{c,Header{h,Packed{p,n,xs}},Unknown{}}}}
      out : Slot = Record{r,0n,Cell{c,Output{h,xs,room,Unknown{}},Unknown{}}}
      emit_body(rest,body,exit,frame,top,r,arg,prefix,out,m,fuel)
    case _: S.Fault{}

def emit_ready(f: Flow, +body: Code, +exit: Code, +ls: Locals, +room: Nat, +m: Nat, +fuel: Nat) -> S.Value:
  match f:
    case Fork{b,y,n}:
      S.choose(S.bit(b),emit_ready(y,body,exit,ls,room,m,fuel),emit_ready(n,body,exit,ls,room,m,fuel))
    case Run{frame,EmptyStack{},Plain{Saved{}}}:
      emit_inputs(body,exit,frame,0n,ls,room,m,fuel)
    case Run{frame,EmptyStack{},Copying{Saved{},top,Unknown{}}}:
      emit_inputs(body,exit,frame,top,ls,room,m,fuel)
    case _: S.Fault{}

# Run the stack reservation before opening any output. An unsupported
# prologue, unbalanced stack or control transfer across a cut fails.
def emit_head(code: Code, f: Flow, ls: Locals, room: Nat, +m: Nat, +fuel: Nat) -> S.Value:
  match code f:
    case Step{i,tail} start:
      emit_head(tail,exec(Step{i,End{}},start,m),ls,room,m,fuel)
    case IfVoid{yes,tail} start:
      emit_head(tail,exec(IfVoid{yes,End{}},start,m),ls,room,m,fuel)
    case Block{body,exit} start:
      emit_ready(start,body,exit,ls,room,m,fuel)
    case _ _: S.Fault{}

# Expose loop fuel for a symbolic byte-writer proof. The public entry
# always uses ten visits, enough for a full unsigned i64 operand.
def emit_with(code: Code, ls: Locals, m: Nat, room: Nat, fuel: Nat) -> S.Value:
  emit_head(code,Run{BaseLocals{},EmptyStack{},Plain{Saved{}}},ls,room,m,fuel)

def emit(code: Code, ls: Locals, m: Nat, room: Nat) -> S.Value:
  emit_with(code,ls,m,room,10n)

# Several exclusive records occupy disjoint regions. Every pointer keeps
# the number of its record. A load, store or address computation runs in
# the state of that record alone, so it cannot reach another one. Moves,
# branches and scalar operations never see the record states.
def keep_owner(k: Nat, value: Slot) -> Slot:
  match value:
    case Flag{b}: Flag{b}
    case Small{n}: Small{n}
    case Large{n}: Large{n}
    case Full32{n}: Full32{n}
    case Pattern{bits}: Pattern{bits}
    case Signed8{bits}: Signed8{bits}
    case Signed16{bits}: Signed16{bits}
    case Offset{n}: Offset{n}
    case Long{n}: Long{n}
    case Limit{sign,bits}: Limit{sign,bits}
    case Power{bits}: Power{bits}
    case address: Owned{k,address}

# The operation saw only its own operands. Put its result back on the
# operands and locals that it could not observe. The supported operations
# cannot assign a local, so its empty frame has to come back unchanged.
def owned_result(f: Flow, +k: Nat, ls: Locals, s: Stack) -> Flow:
  match f:
    case Run{BaseLocals{},EmptyStack{},Editing{sp,fields}}:
      Run{ls,s,Editing{sp,fields}}
    case Run{BaseLocals{},Push{v,EmptyStack{}},Editing{sp,fields}}:
      Run{ls,Push{keep_owner(k,v),s},Editing{sp,fields}}
    case Fork{b,yes,no}:
      +ls = ls
      +s = s
      Fork{b,owned_result(yes,k,ls,s),owned_result(no,k,ls,s)}
    case _: Trap{}

# Each state is used once on a path. Checking the proof repeats the work
# of an unevaluated state for every use, which would double at each step.
def beside(record: State, f: Flow) -> Flow:
  match f:
    case Run{ls,s,others}: Run{ls,s,Stores{record,others}}
    case Jump{d,ls,others}: Jump{d,ls,Stores{record,others}}
    case Exited{x,others}: Exited{x,Stores{record,others}}
    case Fork{b,yes,no}:
      +record = record
      Fork{b,beside(record,yes),beside(record,no)}
    case _: Trap{}

def ahead(others: State, f: Flow) -> Flow:
  match f:
    case Run{ls,s,record}: Run{ls,s,Stores{record,others}}
    case Fork{b,yes,no}:
      +others = others
      Fork{b,ahead(others,yes),ahead(others,no)}
    case _: Trap{}

def owned_step(st: State, at: Nat, i: Instr, +k: Nat, operands: Stack, ls: Locals, s: Stack, m: Nat, budget: Nat) -> Flow:
  match st at:
    case Stores{record,others} 0n:
      ahead(others,owned_result(step_with(i,operands,BaseLocals{},record,m,budget),k,ls,s))
    case Stores{record,others} 1n+n:
      beside(record,owned_step(others,n,i,k,operands,ls,s,m,budget))
    case _ _: Trap{}

# Without a record address the instruction may only change locals, the
# operands or the stack pointer. A scratch frame is not supported here.
def shared_result(f: Flow) -> Flow:
  match f:
    case Run{ls,s,Plain{sp}}: Run{ls,s,Plain{sp}}
    case Jump{d,ls,Plain{sp}}: Jump{d,ls,Plain{sp}}
    case Exited{x,Plain{sp}}: Exited{x,Plain{sp}}
    case Fork{b,yes,no}: Fork{b,shared_result(yes),shared_result(no)}
    case _: Trap{}

def shared_step(st: State, i: Instr, s: Stack, ls: Locals, m: Nat, budget: Nat) -> Flow:
  match st:
    case Stores{record,others}: beside(record,shared_step(others,i,s,ls,m,budget))
    case Plain{sp}: shared_result(step_with(i,s,ls,Plain{sp},m,budget))
    case _: Trap{}

# Operations on an address alone, and those with a second operand above it.
def takes_address(i: Instr) -> Bool:
  match i:
    case Load8{}: True{}
    case LoadS8{}: True{}
    case LoadS16{}: True{}
    case Load32{_}: True{}
    case Load64{}: True{}
    case LoadField{_,_}: True{}
    case Wrap64{}: True{}
    case _: False{}

def joins_address(i: Instr) -> Bool:
  match i:
    case Add32{}: True{}
    case Shr64{}: True{}
    case StoreByte{}: True{}
    case Store32{_}: True{}
    case Store64{}: True{}
    case StoreNext64{}: True{}
    case StoreField{_,_}: True{}
    case _: False{}

def stores_step(+i: Instr, stack: Stack, +ls: Locals, +st: State, +m: Nat, +budget: Nat) -> Flow:
  match stack:
    case Push{Owned{+k,+a},+s}:
      Bool.pick(Flow,takes_address(i),
        owned_step(st,k,i,k,Push{a,EmptyStack{}},ls,s,m,budget),
        shared_step(st,i,Push{Owned{k,a},s},ls,m,budget))
    case Push{+v,Push{Owned{+k,+a},+s}}:
      Bool.pick(Flow,joins_address(i),
        owned_step(st,k,i,k,Push{v,Push{a,EmptyStack{}}},ls,s,m,budget),
        shared_step(st,i,Push{v,Push{Owned{k,a},s}},ls,m,budget))
    case other: shared_step(st,i,other,ls,m,budget)

def stores_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Stores{record,others}: stores_step(i,s,ls,Stores{record,others},m,budget)
    case _: Trap{}

# Bindings end with the last parameter. Consing from there leaves the
# records in parameter order, matching their owner numbers.
def open_stores(ls: Locals, st: State) -> State:
  match ls:
    case SetAt{i,Owned{k,Mutable{ptr,0n,fields}},rest}: open_stores(rest,Stores{Editing{Saved{},fields},st})
    case SetAt{i,value,rest}: open_stores(rest,st)
    case _: st

# Return every record, including those left unchanged on this path.
def store_values(st: State) -> S.Value:
  match st:
    case Stores{Editing{Saved{},fields},Plain{Saved{}}}: snapshot(fields)
    case Stores{Editing{Saved{},fields},others}:
      S.apply(~S.pair,snapshot(fields),store_values(others))
    case _: S.Fault{}

def observe_stores(f: Flow) -> S.Value:
  match f:
    case Run{ls,EmptyStack{},st}: store_values(st)
    case Fork{b,yes,no}: S.choose(S.bit(b),observe_stores(yes),observe_stores(no))
    case _: S.Fault{}

def run_stores(+code: Code, +ls: Locals, m: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},open_stores(ls,Plain{Saved{}})}
  observe_stores(drive(~stores_advance,~link_loop,code,start,m,10n,10n,allowance(code)))

# Parameter zero is a mutable record. Parameter one is a disjoint
# mutable slice of i64. Each address retains the owner selected by its
# parameter, even when both offsets are zero. The slice uses its own
# one-entry editing state. No record address can reach that entry.
def lend_words(ls: Locals, record: Slot, slice: Slot) -> Flow:
  match record slice:
    case Mutable{r,0n,+fields} Rows{ptr,8n,Column{0n,0n,Word{},Unknown{}},xs}:
      +table : Slot = Rows{ptr,8n,SliceAt{0n,Column{0n,0n,Word{},Unknown{}}},xs}
      +start : Locals = SetAt{0n,Owned{0n,Mutable{r,0n,fields}},SetAt{1n,Owned{1n,table},ls}}
      +second : State = Editing{Saved{},Entry{0n,0n,table,Unknown{}}}
      Run{start,EmptyStack{},Stores{Editing{Saved{},fields},Stores{second,Plain{Saved{}}}}}
    case _ _: Trap{}

def loan_result(f: Flow) -> S.Value:
  match f:
    case Run{_,EmptyStack{},Stores{Editing{Saved{},fields},Stores{Editing{Saved{},Entry{0n,0n,Rows{_,8n,SliceAt{0n,Column{0n,0n,Word{},Unknown{}}},xs},Unknown{}}},Plain{Saved{}}}}}:
      S.apply(~S.pair,snapshot(fields),S.table(xs))
    case Fork{b,yes,no}: S.choose(S.bit(b),loan_result(yes),loan_result(no))
    case _: S.Fault{}

def run_loan(+code: Code, +ls: Locals, m: Nat) -> S.Value:
  start : Flow = lend_words(ls,get(ls,0n),get(ls,1n))
  loan_result(drive(~stores_advance,~link_loop,code,start,m,10n,10n,allowance(code)))

# One record can also stage a whole row in a scratch frame and copy it
# over an existing row. The frame belongs to the part that every record
# shares. Its cells have to be written once each, in address order.
def staged_end(data: Slot) -> Nat:
  match data:
    case Cell{at,Long{x},rest}: Nat.add(8n,at)
    case Cell{at,v,rest}: Nat.add(4n,at)
    case _: 0n

def stage_cell(+at: Nat, size: Nat, v: Slot, sp: Slot, +top: Nat, +data: Slot, record: State, ls: Locals, s: Stack) -> Flow:
  ok = Bool.and(Nat.is_eq(at,staged_end(data)),Nat.is_le(Nat.add(at,size),top))
  Fork{ok,Run{ls,s,Stores{record,Copying{sp,top,Cell{at,v,data}}}},Trap{}}

def columns_size(cols: Slot) -> Nat:
  match cols:
    case Column{off,key,kind,rest}: Nat.add(column_size(kind),columns_size(rest))
    case _: 0n

# The copy changes one column at a time, as the source does. A column
# without a staged cell of its size leaves no record.
def place_row(cols: Slot, +layout: Slot, +data: Slot, +key: Nat, +i: Nat, fields: Slot) -> Slot:
  match cols:
    case Column{+off,k,kind,rest}:
      change : Slot = slice_change(field(data,off),column_size(kind),off,i,layout)
      place_row(rest,layout,data,key,i,changed_slice(change,fields,key))
    case Unknown{}: fields
    case _: Unknown{}

def beside_flow(f: Flow, others: State) -> Flow:
  match f:
    case Run{ls,s,record}: Run{ls,s,Stores{record,others}}
    case _: Trap{}

def copy_staged(cols: Slot, +size: Nat, +stride: Nat, i: Nat, +data: Slot, record: State, others: State, ls: Locals, s: Stack) -> Flow:
  match cols record:
    case SliceAt{key,+layout} Editing{sp,fields}:
      whole = Bool.and(Nat.is_eq(size,stride),Bool.and(Nat.is_eq(size,staged_end(data)),Nat.is_eq(size,columns_size(layout))))
      Fork{whole,beside_flow(stored(place_row(layout,layout,data,key,i,fields),sp,ls,s),others),Trap{}}
    case _ _: Trap{}

# Scalar steps may also open, address and close the scratch frame.
def scratch_result(f: Flow, record: State) -> Flow:
  match f:
    case Run{ls,s,Plain{sp}}: Run{ls,s,Stores{record,Plain{sp}}}
    case Run{ls,s,Copying{sp,top,data}}: Run{ls,s,Stores{record,Copying{sp,top,data}}}
    case Jump{d,ls,Plain{sp}}: Jump{d,ls,Stores{record,Plain{sp}}}
    case Jump{d,ls,Copying{sp,top,data}}: Jump{d,ls,Stores{record,Copying{sp,top,data}}}
    case Fork{b,yes,no}:
      +record = record
      Fork{b,scratch_result(yes,record),scratch_result(no,record)}
    case _: Trap{}

def mixed_step(+i: Instr, +stack: Stack, +ls: Locals, record: State, others: State, +m: Nat, +budget: Nat) -> Flow:
  match i stack others:
    case Store64{} Push{Long{x},Push{Frame{at},s}} Copying{sp,top,data}:
      stage_cell(at,8n,Long{x},sp,top,data,record,ls,s)
    case Store32{off} Push{v,Push{Frame{at},s}} Copying{sp,top,data}:
      stage_cell(Nat.add(off,at),4n,v,sp,top,data,record,ls,s)
    case Copy{} Push{Small{size},Push{Frame{0n},Push{Owned{0n,Existing{i,RowData{stride,cols},0n}},s}}} Copying{sp,top,data}:
      copy_staged(cols,size,stride,i,data,record,Copying{sp,top,Unknown{}},ls,s)
    # Staging uses the head cell to compute its next write offset. Keep
    # its old replacement rule even for a copy from an immutable row.
    case Copy{} Push{Small{n},Push{Record{ptr,0n,RowData{stride,data}},Push{Frame{at},s}}} Copying{sp,top,old}:
      scratch_result(copy_row(Frame{at},n,stride,data,ls,s,sp,top,Unknown{}),record)
    case i Push{Owned{0n,+a},+s} others:
      +record = record
      +others = others
      Bool.pick(Flow,takes_address(i),
        ahead(others,owned_result(step_with(i,Push{a,EmptyStack{}},BaseLocals{},record,m,budget),0n,ls,s)),
        scratch_result(step_with(i,Push{Owned{0n,a},s},ls,others,m,budget),record))
    case i Push{+v,Push{Owned{0n,+a},+s}} others:
      +record = record
      +others = others
      Bool.pick(Flow,joins_address(i),
        ahead(others,owned_result(step_with(i,Push{v,Push{a,EmptyStack{}}},BaseLocals{},record,m,budget),0n,ls,s)),
        scratch_result(step_with(i,Push{v,Push{Owned{0n,a},s}},ls,others,m,budget),record))
    case i s others: scratch_result(step_with(i,s,ls,others,m,budget),record)

def mixed_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Stores{record,others}: mixed_step(i,s,ls,record,others,m,budget)
    case _: Trap{}

# The probe has one visit for each row and one more. Every visit starts
# from the current values of the locals up to the highest one read. A
# nested loop is not part of this profile.
def mixed_rounds(fuel: Nat, +body: Code, f: Flow, +m: Nat) -> Flow:
  match fuel f:
    case k Fork{b,yes,no}:
      +k : Nat = k
      Fork{b,mixed_rounds(k,body,yes,m),mixed_rounds(k,body,no,m)}
    case 0n Jump{0n,ls,state}: Trap{}
    case 1n+n Jump{0n,ls,state}:
      start : Flow = Run{prefix(1n+highest(body,0n),ls),EmptyStack{},state}
      mixed_rounds(n,body,drive(~mixed_advance,~link_loop,body,start,m,10n,10n,allowance(body)),m)
    case _ Jump{1n+d,ls,state}: Jump{d,ls,state}
    case _ other: other

def mixed_loop(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match body:
    case Step{Get{i},Step{size,Call{index,2n,resolver,tail}}}:
      mixed_rounds(limit,Step{Get{i},Step{size,Call{index,2n,resolver,tail}}},Jump{0n,ls,state},m)
    case _: once(first)

def run_mixed(+code: Code, +ls: Locals, m: Nat, visits: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},open_stores(ls,Plain{Saved{}})}
  observe_stores(drive(~mixed_advance,~mixed_loop,code,start,m,visits,10n,allowance(code)))

# A record can own a dynamic table next to its scalar fields and one
# fixed slice. The linking state keeps the current fields, its base state
# keeps the arena of the growing table. The input layout gives them
# disjoint storage, so an instruction can touch only one of the two.
def field_address(v: Slot) -> Bool:
  match v:
    case Mutable{ptr,at,initial}: True{}
    case Existing{i,cols,at}: True{}
    case RowBase{base,stride,SliceAt{key,cols},rows}: True{}
    case _: False{}

# Only memory accesses and address arithmetic choose the record. Other
# operations, including the frame pointer, belong to the arena state.
def record_operand(i: Instr, stack: Stack) -> Bool:
  match i stack:
    case Add32{} Push{v,Push{a,s}}: field_address(a)
    case Load32{off} Push{a,s}: field_address(a)
    case Load8{} Push{a,s}: field_address(a)
    case Load64{} Push{a,s}: field_address(a)
    case LoadField{wide,off} Push{a,s}: field_address(a)
    case Store32{off} Push{v,Push{a,s}}: field_address(a)
    case Store64{} Push{v,Push{a,s}}: field_address(a)
    case StoreByte{} Push{v,Push{a,s}}: field_address(a)
    case StoreNext64{} Push{v,Push{a,s}}: field_address(a)
    case StoreField{wide,off} Push{v,Push{a,s}}: field_address(a)
    case _ _: False{}

def rejoin(flow: Flow, +st: State) -> Flow:
  match flow:
    case Run{ls,s,Editing{sp,fields}}: Run{ls,s,Linking{st,fields,Nil{},Unknown{}}}
    case Fork{b,l,r}: Fork{b,rejoin(l,st),rejoin(r,st)}
    case _: Trap{}

def append_route(mine: Bool, i: Instr, s: Stack, ls: Locals, +st: State, +fields: Slot, m: Nat, budget: Nat) -> Flow:
  match mine:
    case True{}: rejoin(step_with(i,s,ls,Editing{Saved{},fields},m,budget),st)
    case False{}: retain(step_with(i,s,ls,st,m,budget),fields,Nil{},Unknown{})

def append_step(+i: Instr, +s: Stack, +ls: Locals, +st: State, +fields: Slot, m: Nat, budget: Nat) -> Flow:
  match i s:
    case Store32{0n} Push{Offset{x},Push{Frontier{0n,4n},t}}:
      retain(store_element(B.low(32n,x),ls,t,st),fields,Nil{},Unknown{})
    case Store64{} Push{Limit{True{},0n},Push{Frame{at},t}}:
      retain(stage(at,8n,S.Ones{64n},ls,t,st),fields,Nil{},Unknown{})
    case op t: append_route(record_operand(op,t),op,t,ls,st,fields,m,budget)

def append_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Linking{st,fields,Nil{},Unknown{}}: append_step(i,s,ls,st,fields,m,budget)
    case _: Trap{}

# Exactly one observed field has a row reservation.
def append_arena(fields: Slot) -> State:
  match fields:
    case Entry{at,key,Header{h,Rows{ptr,stride,Reserved{columns},rows}},rest}: row_writer(stride,columns,rows)
    case Entry{at,key,value,rest}: append_arena(rest)
    case _: Plain{Unknown{}}

def append_start(ls: Locals, receiver: Slot) -> Flow:
  match receiver:
    case Mutable{ptr,0n,+fields}: Run{ls,EmptyStack{},Linking{append_arena(fields),fields,Nil{},Unknown{}}}
    case _: Trap{}

def append_snapshot(fields: Slot, +rows: S.Value) -> S.Value:
  match fields:
    case Entry{at,key,Header{h,Rows{ptr,stride,Reserved{columns},old}},rest}:
      S.put(key,rows,append_snapshot(rest,rows))
    case Entry{at,key,value,rest}: S.put(key,scalar(value),append_snapshot(rest,rows))
    case Unknown{}: S.blank()
    case _: S.Fault{}

def append_observe(f: Flow) -> S.Value:
  match f:
    case Run{ls,EmptyStack{},Linking{Writing{Saved{},prefix,suffix,n,pos,cap,Area{0n,mem,image}},fields,Nil{},Unknown{}}}:
      append_snapshot(fields,observe_write(image,prefix,suffix,n,pos,cap))
    case Fork{b,y,n}: S.choose(S.bit(b),append_observe(y),append_observe(n))
    case _: S.Fault{}

def run_append(+code: Code, +ls: Locals, m: Nat) -> S.Value:
  start = append_start(ls,get(ls,0n))
  append_observe(drive(~append_advance,~link_loop,code,start,m,10n,10n,allowance(code)))

# Rebuild an index of one table in two others: clear and refill the first
# array, then append rows to the second one, updating both after each row.
# The base state holds the frame and the fields hold the current rows.
# The edit slot holds the row that is being built in the frame. As for an
# embedded array, a leading Cell keeps an enlargement until it is published.
# Every array owns its pool, so no store can reach the rows of another one.
def index_state(st: State, fields: Slot, edit: Slot) -> State:
  Linking{st,fields,Nil{},edit}

def index_flow(flow: Flow, +st: State, +edit: Slot) -> Flow:
  match flow:
    case Run{ls,s,Editing{Saved{},fields}}: Run{ls,s,index_state(st,fields,edit)}
    case Jump{d,ls,Editing{Saved{},fields}}: Jump{d,ls,index_state(st,fields,edit)}
    case Fork{b,l,r}: Fork{b,index_flow(l,st,edit),index_flow(r,st,edit)}
    case _: Trap{}

# Two consecutive words make up one row in the frame.
def index_cell(+cell: S.Cell, +at: Nat, +top: Nat, ls: Locals, s: Stack, st: State, fields: Slot, edit: Slot) -> Flow:
  match edit:
    case Enlarge{Filled{+from,+used,+cells}}:
      next = Bool.pick(Slot,Nat.is_eq(at,Nat.add(from,used)),
        Enlarge{Filled{from,Nat.add(used,8n),cell <> cells}},Enlarge{Filled{at,8n,[cell]}})
      Fork{Nat.is_le(Nat.add(at,8n),top),Run{ls,s,index_state(st,fields,next)},Trap{}}
    case _: Fork{Nat.is_le(Nat.add(at,8n),top),Run{ls,s,index_state(st,fields,Enlarge{Filled{at,8n,[cell]}})},Trap{}}

# A fill loop copies the same row on every visit, so it must not write one.
def index_word(cell: S.Cell, at: Nat, ls: Locals, s: Stack, st: State, fields: Slot, edit: Slot) -> Flow:
  match st fields:
    case Copying{sp,+top,old} Entry{off,ordinal,value,rest}:
      index_cell(cell,at,top,ls,s,Copying{sp,top,old},Entry{off,ordinal,value,rest},edit)
    case _ _: Trap{}

# The complete row in the frame, or nothing for any other range.
def index_row(edit: Slot, at: Nat, n: Nat) -> List<&2,S.Cell>:
  match edit:
    case Enlarge{Filled{from,used,cells}}:
      Bool.pick(List<&2,S.Cell>,Bool.and(Nat.is_eq(at,from),Nat.is_eq(n,used)),ordered(cells,Nil{}),Nil{})
    case _: Nil{}

def index_fill(cells: List<&2,S.Cell>, key: Nat, +stride: Nat, n: Nat, fields: Slot, ls: Locals, s: Stack, st: State, edit: Slot) -> Flow:
  match cells fields:
    case c <> cs Enlarge{Filled{+owner,+width,Nil{}}}:
      Fork{Bool.and(Nat.is_eq(key,owner),Bool.and(Nat.is_eq(stride,width),Nat.is_eq(n,stride))),
        Run{ls,s,index_state(st,Enlarge{Filled{owner,width,c <> cs}},edit)},Trap{}}
    case _ _: Trap{}

# Fill in the constants of a new row once the current rows are known.
def index_behind(xs: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>) -> List<&2,List<&2,Nat>>:
  match xs:
    case Nil{}: [S.materialize(cells)]
    case x <> rest: index_behind(rest,cells)

# Copied rows consist of whole words, so every column must be one.
def word_columns(cols: Slot, +n: Nat, stride: Nat) -> Bool:
  match cols:
    case Column{at,key,Word{},more}:
      Bool.and(Bool.and(Nat.is_eq(at,Nat.mul(8n,n)),Nat.is_eq(key,n)),word_columns(more,1n+n,stride))
    case Unknown{}: Nat.is_eq(stride,Nat.mul(8n,n))
    case _: False{}

def index_words(value: Slot) -> Bool:
  match value:
    case Header{h,Rows{ptr,stride,Growable{key,cols},xs}}: word_columns(cols,0n,stride)
    case _: False{}

# One row behind the current ones, after a check of the free space.
def index_add(cells: List<&2,S.Cell>, key: Nat, stride: Nat, +at: Nat, n: Nat, fields: Slot, ls: Locals, s: Stack, st: State, edit: Slot) -> Flow:
  match cells fields:
    case c <> cs Cell{+owner,Enlarge{Room{agreed,length,count}},+rest}:
      +table = field(rest,owner)
      +xs = rows_in(table)
      same = Bool.and(index_words(table),Bool.and(Nat.is_eq(key,owner),Nat.is_eq(n,stride)))
      current = Bool.and(agreed,Bool.and(Nat.is_eq(count,1n),Bool.and(Nat.is_eq(length,at),Nat.is_eq(at,S.rows(xs)))))
      Fork{same,Run{ls,s,index_state(st,Cell{owner,Enlarge{Added{current,index_behind(xs,c <> cs),False{}}},rest},edit)},Trap{}}
    case _ _: Trap{}

def index_clear(fields: Slot, +key: Nat, ls: Locals, s: Stack, st: State, edit: Slot) -> Flow:
  match fields:
    case Entry{off,ordinal,value,rest}:
      Run{ls,s,index_state(st,Cell{key,Enlarge{Cleared{}},set_rows(Entry{off,ordinal,value,rest},key,Nil{})},edit)}
    case _: Trap{}

# The cursor of a cleared array returns to its first row. Nothing else
# can use the array before that.
def index_start(key: Nat, pool: Nat, fields: Slot, ls: Locals, s: Stack, st: State, edit: Slot) -> Flow:
  match fields:
    case Cell{+owner,Enlarge{Cleared{}},rest}:
      Fork{Bool.and(Nat.is_eq(key,owner),Nat.is_eq(pool,owner)),Run{ls,s,index_state(st,rest,edit)},Trap{}}
    case _: Trap{}

def index_length(value: Slot) -> Slot:
  match value:
    case Header{h,Rows{ptr,stride,cols,xs}}: Full32{S.rows(xs)}
    case _: Unknown{}

# Both header words as they are now.
def index_pair(value: Slot, ls: Locals, s: Stack, st: State) -> Flow:
  match value:
    case Header{h,packed}: packed_load(packed,ls,s,st)
    case _: Trap{}

# Every visit of a fill loop needs the same frame.
def index_moved(fields: Slot, flow: Flow) -> Flow:
  match fields:
    case Enlarge{x}: Trap{}
    case _: flow

def index_long(v: Slot) -> Slot:
  match v:
    case Long{x}: Long{x}
    case Shifted64{x,n}: Long{shifted_value(x,n)}
    case _: Unknown{}

def index_step(+i: Instr, +s: Stack, +ls: Locals, +st: State, +fields: Slot, +edit: Slot, m: Nat, budget: Nat) -> Flow:
  match i s:
    case ReadFrame{} t: retain(step_with(ReadFrame{},t,ls,st,m,budget),fields,Nil{},edit)
    # A moved frame has other addresses, so its row is gone.
    case WriteFrame{} t: index_moved(fields,retain(step_with(WriteFrame{},t,ls,st,m,budget),fields,Nil{},Unknown{}))
    case Store64{} Push{Limit{True{},0n},Push{Frame{at},t}}: index_word(S.Ones{64n},at,ls,t,st,fields,edit)
    case Store64{} Push{Long{x},Push{Frame{at},t}}: index_word(S.Scalar{x},at,ls,t,st,fields,edit)
    case Copy{} Push{Small{+n},Push{Frame{at},Push{Enlarge{HereCell{key,w}},t}}}:
      index_fill(index_row(edit,at,n),key,w,n,fields,ls,t,st,edit)
    case Copy{} Push{Small{+n},Push{Frame{at},Push{Enlarge{Edge{key,w,length}},t}}}:
      index_add(index_row(edit,at,n),key,w,length,n,fields,ls,t,st,edit)
    # Read the current length and cursor, never the snapshot in the pointer.
    case Load64{} Push{Header{h,Rows{p,w,Growable{key,cols},xs}},t}:
      index_pair(field(fields,key),ls,t,index_state(st,fields,edit))
    case Load32{4n} Push{Header{h,Rows{p,w,Growable{key,cols},xs}},t}:
      push(index_length(field(fields,key)),ls,t,index_state(st,fields,edit))
    case Load32{8n} Push{Header{h,Rows{p,w,Growable{key,cols},xs}},t}:
      Run{ls,Push{Enlarge{Arena{key}},t},index_state(st,fields,edit)}
    case Load32{0n} Push{Header{h,Rows{p,w,Growable{key,cols},xs}},t}:
      Run{ls,Push{Enlarge{Start{key}},t},index_state(st,fields,edit)}
    case Store32{4n} Push{Flag{False{}},Push{Header{h,Rows{p,w,Growable{key,cols},xs}},t}}:
      index_clear(fields,key,ls,t,st,edit)
    case Store32{0n} Push{Enlarge{Start{key}},Push{Enlarge{Arena{pool}},t}}:
      index_start(key,pool,fields,ls,t,st,edit)
    case Store32{4n} Push{Offset{x},Push{Header{h,Rows{p,w,Growable{key,cols},xs}},t}}:
      index_flow(publish_length(key,B.low(32n,x),fields,Saved{},ls,t),st,edit)
    case Store32{4n} Push{Enlarge{Longer{n}},Push{Header{h,Rows{p,w,Growable{key,cols},xs}},t}}:
      index_flow(publish_length(key,1n+n,fields,Saved{},ls,t),st,edit)
    # The space for a single row.
    case Add32{} Push{Flag{True{}},Push{Full32{n},t}}:
      Run{ls,Push{Enlarge{Longer{n}},t},index_state(st,fields,edit)}
    case Gt64{} Push{Enlarge{Space64{key,w,length}},Push{Long{n},t}}:
      Fork{Nat.is_eq(n,w),index_flow(reserve(fields,key,length,1n,Saved{},ls,t),st,edit),Trap{}}
    case Add32{} Push{Offset{n},Push{Enlarge{Edge{key,w,length}},t}}:
      Fork{Nat.is_eq(B.low(32n,n),w),Run{ls,Push{Enlarge{NewEdge{key,length,1n}},t},index_state(st,fields,edit)},Trap{}}
    case op t: index_flow(enlarge_step(op,t,ls,Saved{},fields,m,budget),st,edit)

def index_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Linking{st,fields,Nil{},edit}: index_step(i,s,ls,st,fields,edit,m,budget)
    case _: Trap{}

# A nested update sees only the growable arrays, at their fixed lengths,
# and runs by itself. Its result replaces the rows of both.
def index_view(fields: Slot) -> Slot:
  match fields:
    case Entry{at,ordinal,Header{h,Rows{p,w,Growable{key,cols},xs}},rest}:
      Entry{at,ordinal,Header{h,Rows{p,w,SliceAt{key,cols},xs}},index_view(rest)}
    case Entry{at,ordinal,value,rest}: index_view(rest)
    case _: Unknown{}

# The rows of the last growable array bound a search in the nested update.
def index_budget(fields: Slot, last: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  match fields:
    case Entry{at,ordinal,Header{h,Rows{p,w,Growable{key,cols},xs}},rest}: index_budget(rest,xs)
    case Entry{at,ordinal,value,rest}: index_budget(rest,last)
    case _: last

def index_tables(fields: Slot, +result: S.Value) -> Bool:
  match fields:
    case Entry{at,ordinal,Header{h,Rows{p,w,Growable{key,cols},xs}},rest}:
      Bool.and(has_table(S.member(result,ordinal)),index_tables(rest,result))
    case Entry{at,ordinal,value,rest}: index_tables(rest,result)
    case Unknown{}: True{}
    case _: False{}

def index_merged(fields: Slot, +result: S.Value) -> Slot:
  match fields:
    case Entry{at,+ordinal,Header{h,Rows{p,w,Growable{key,cols},xs}},rest}:
      Entry{at,ordinal,Header{h,Rows{p,w,Growable{key,cols},table_rows(S.member(result,ordinal))}},index_merged(rest,result)}
    case Entry{at,ordinal,value,rest}: Entry{at,ordinal,value,index_merged(rest,result)}
    case _: Unknown{}

def index_done(+result: S.Value, ls: Locals, s: Stack, st: State, +fields: Slot) -> Flow:
  Fork{index_tables(fields,result),Run{ls,s,index_state(st,index_merged(fields,result),Unknown{})},Trap{}}

# Only the tables show whether the update faulted.
def index_shown(view: Slot, done: Flow) -> Flow:
  match view:
    case Unknown{}: Trap{}
    case _: done

def index_call(body: Code, arity: Nat, stack: Stack, state: State, ls: Locals, m: Nat, normal: Flow) -> Flow:
  match arity stack state:
    case 2n Push{Long{x},Push{Mutable{r,0n,old},s}} Linking{st,Entry{at,ordinal,value,rest},Nil{},edit}:
      +fields : Slot = Entry{at,ordinal,value,rest}
      args : Locals = SetAt{1n,Long{x},SetAt{0n,Mutable{r,0n,index_view(fields)},BaseLocals{}}}
      index_shown(index_view(fields),index_done(walk(body,args,m,index_budget(fields,Nil{})),ls,s,st,fields))
    case _ _ _: normal

# One visit of the loop that copies the row in the frame to every new
# row. The locals follow the same rules as in fill_turn: the unknown
# temporary below the counter marks where the visit started, and no
# instruction can put an unknown value into a local.
type IndexFill is Data:
  FullIndex{}
  IndexRow{cells: List<&2,S.Cell>}
  BadRow{}

def index_filled(f: Flow) -> IndexFill:
  match f:
    case Fork{b,l,r}: Bool.pick(IndexFill,b,index_filled(l),index_filled(r))
    case Jump{1n,SetAt{i,Enlarge{Here{0n}},SetAt{t,Unknown{},ls}},
              Linking{st,Enlarge{Filled{key,w,Nil{}}},Nil{},edit}}: FullIndex{}
    case Jump{0n,SetAt{+i,Enlarge{Next{left}},SetAt{y,v,SetAt{x,a,SetAt{+j,Enlarge{Here{old}},SetAt{t,Unknown{},ls}}}}},
              Linking{st,Enlarge{Filled{key,w,cell <> cells}},Nil{},edit}}:
      temps = Bool.and(Nat.is_eq(x,1n+j),Nat.is_eq(y,2n+j))
      Bool.pick(IndexFill,Bool.and(Nat.is_eq(i,j),temps),IndexRow{cell <> cells},BadRow{})
    case _: BadRow{}

def index_fill_turn(left: Nat, body: Code, i: Nat, ls: Locals, key: Nat, stride: Nat, st: State, edit: Slot, m: Nat) -> IndexFill:
  frame : Locals = SetAt{i,Enlarge{Here{left}},ls}
  state : State = index_state(st,Enlarge{Filled{key,stride,Nil{}}},edit)
  index_filled(drive(~index_advance,~nested,body,Run{frame,EmptyStack{},state},m,0n,0n,0n))

def index_fill_end(step: IndexFill) -> S.Value:
  match step:
    case FullIndex{}: S.table(Nil{})
    case _: S.Fault{}

def index_fill_next(step: IndexFill, later: S.Value) -> S.Value:
  match step later:
    case IndexRow{cells} S.Good{S.Table{ys}}: S.table(S.materialize(cells) <> ys)
    case _ _: S.Fault{}

def index_fill_steps(left: Nat, +body: Code, +i: Nat, +ls: Locals, +key: Nat, +stride: Nat, +st: State, +edit: Slot, +m: Nat) -> S.Value:
  match left:
    case 0n: index_fill_end(index_fill_turn(0n,body,i,ls,key,stride,st,edit,m))
    case 1n+k:
      +k = k
      index_fill_next(index_fill_turn(1n+k,body,i,ls,key,stride,st,edit,m),index_fill_steps(k,body,i,ls,key,stride,st,edit,m))

def index_added(current: Bool, +rows: S.Value, +i: Nat, ls: Locals, key: Nat, fields: Slot, st: State, edit: Slot) -> Flow:
  done : Locals = SetAt{2n+i,Unknown{},SetAt{1n+i,Unknown{},SetAt{i,Unknown{},ls}}}
  Fork{has_table(rows),
    Jump{0n,done,index_state(st,Cell{key,Enlarge{Added{current,table_rows(rows),False{}}},fields},edit)},Trap{}}

def index_array(owner: Slot, body: Code, +i: Nat, c: Nat, b: Nat, +count: Nat, +key: Nat, at: Nat, agreed: Bool, length: Nat, size: Nat, +ls: Locals,
                fields: Slot, +st: State, +edit: Slot, m: Nat) -> Flow:
  match owner:
    case Header{h,Rows{ptr,+stride,Growable{own,cols},+xs}}:
      frame : Locals = SetAt{2n+i,Unknown{},SetAt{1n+i,Unknown{},SetAt{c,Enlarge{FillBound{}},SetAt{b,Enlarge{FillBase{key,stride}},ls}}}}
      current = Bool.and(agreed,Bool.and(Nat.is_eq(at,S.rows(xs)),Bool.and(Nat.is_eq(length,S.rows(xs)),Nat.is_eq(size,count))))
      Fork{word_columns(cols,0n,stride),
        index_added(current,index_fill_steps(count,body,i,frame,key,stride,st,edit,m),i,ls,key,fields,st,edit),Trap{}}
    case _: Trap{}

def index_fill_loop(counter: Slot, bound: Slot, base: Slot, body: Code, i: Nat, c: Nat, b: Nat, ls: Locals, state: State, m: Nat) -> Flow:
  match counter bound base state:
    case Flag{False{}} Enlarge{Missing{count}} Enlarge{Edge{+key,w,at}} Linking{st,Cell{owner,Enlarge{Room{agreed,length,size}},+fields},Nil{},edit}:
      Fork{Nat.is_eq(key,owner),index_array(field(fields,key),body,i,c,b,count,key,at,agreed,length,size,ls,fields,st,edit,m),Trap{}}
    case _ _ _ _: Trap{}

# Every other loop starts each visit from the receiver, two i64 locals
# and the frame pointer. All other locals are unknown on entry, so a
# visit cannot depend on what an earlier one left there.
type IndexTurn is Data:
  LeaveIndex{fields: Slot, x: Slot, y: Slot}
  AgainIndex{fields: Slot, x: Slot, y: Slot}
  BadIndex{}

def index_locals(receiver: Slot, x: Slot, y: Slot) -> Locals:
  SetAt{10n,Frame{0n},SetAt{4n,y,SetAt{3n,x,SetAt{0n,receiver,BaseLocals{}}}}}

# The receiver and the frame pointer still have to be in place, and the
# fields must not hold an unpublished update.
def index_kept(receiver: Slot, frame: Slot, turn: IndexTurn) -> IndexTurn:
  match receiver frame:
    case Mutable{r,0n,old} Frame{0n}: turn
    case _ _: BadIndex{}

def index_turned(f: Flow, +top: Nat) -> IndexTurn:
  match f:
    case Fork{b,l,r}: Bool.pick(IndexTurn,b,index_turned(l,top),index_turned(r,top))
    case Jump{0n,+ls,Linking{Copying{Saved{},size,Unknown{}},Entry{at,ordinal,value,rest},Nil{},edit}}:
      turn : IndexTurn = AgainIndex{Entry{at,ordinal,value,rest},index_long(get(ls,3n)),index_long(get(ls,4n))}
      Bool.pick(IndexTurn,Nat.is_eq(top,size),index_kept(get(ls,0n),get(ls,10n),turn),BadIndex{})
    case Jump{1n,+ls,Linking{Copying{Saved{},size,Unknown{}},Entry{at,ordinal,value,rest},Nil{},edit}}:
      turn : IndexTurn = LeaveIndex{Entry{at,ordinal,value,rest},index_long(get(ls,3n)),index_long(get(ls,4n))}
      Bool.pick(IndexTurn,Nat.is_eq(top,size),index_kept(get(ls,0n),get(ls,10n),turn),BadIndex{})
    case _: BadIndex{}

def index_visit(body: Code, receiver: Slot, x: Slot, y: Slot, fields: Slot, +top: Nat, m: Nat) -> IndexTurn:
  state : State = index_state(Copying{Saved{},top,Unknown{}},fields,Unknown{})
  start : Flow = Run{index_locals(receiver,x,y),EmptyStack{},state}
  index_turned(dispatch(~index_advance,~nested,~index_call,body,start,m,0n,0n,top),top)

def index_turns(fuel: Nat, turn: IndexTurn, +body: Code, +receiver: Slot, +top: Nat, +m: Nat) -> IndexTurn:
  match fuel turn:
    case k LeaveIndex{fields,x,y}: LeaveIndex{fields,x,y}
    case 1n+k AgainIndex{fields,x,y}: index_turns(k,index_visit(body,receiver,x,y,fields,top,m),body,receiver,top,m)
    case _ _: BadIndex{}

def index_left(turn: IndexTurn, receiver: Slot, top: Nat) -> Flow:
  match turn:
    case LeaveIndex{fields,x,y}:
      Jump{0n,index_locals(receiver,x,y),index_state(Copying{Saved{},top,Unknown{}},fields,Unknown{})}
    case _: Trap{}

def index_rounds(frame: Slot, limit: Nat, +body: Code, +receiver: Slot, x: Slot, y: Slot, state: State, +m: Nat) -> Flow:
  match frame limit state:
    case Frame{0n} 1n+n Linking{Copying{Saved{},+top,Unknown{}},Entry{at,ordinal,value,rest},Nil{},edit}:
      first = index_visit(body,receiver,index_long(x),index_long(y),Entry{at,ordinal,value,rest},top,m)
      index_left(index_turns(n,first,body,receiver,top,m),receiver,top)
    case _ _ _: Trap{}

def index_loop(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match body:
    case Step{Get{+i},Step{Get{+c},Step{Ge32{},Step{BrIf{1n},Step{Get{+b},tail}}}}}:
      +ls = ls
      visit : Code = Step{Get{i},Step{Get{c},Step{Ge32{},Step{BrIf{1n},Step{Get{b},tail}}}}}
      Fork{Bool.and(outside(c,i),outside(b,i)),index_fill_loop(get(ls,i),get(ls,c),get(ls,b),visit,i,c,b,ls,state,m),Trap{}}
    # The runtime helpers leave their loops at once.
    case Step{ReadAliases{},tail}: loop_result(Step{ReadAliases{},tail},ls,state,first)
    case Loop{inner,tail}: loop_result(Loop{inner,tail},ls,state,first)
    case Step{Get{2n},Step{Eqz32{},tail}}: loop_result(Step{Get{2n},Step{Eqz32{},tail}},ls,state,first)
    case other:
      +ls = ls
      index_rounds(get(ls,10n),limit,other,get(ls,0n),get(ls,3n),get(ls,4n),state,m)

def index_scalar(value: Slot) -> S.Value:
  match value:
    case Header{h,Rows{p,w,cols,xs}}: S.table(xs)
    case Long{x}: S.word(x)
    case _: S.Fault{}

def index_fields(fields: Slot) -> S.Value:
  match fields:
    case Entry{at,ordinal,value,rest}: S.put(ordinal,index_scalar(value),index_fields(rest))
    case Unknown{}: S.blank()
    case _: S.Fault{}

def index_observe(f: Flow) -> S.Value:
  match f:
    case Run{ls,EmptyStack{},Linking{Plain{Saved{}},fields,Nil{},edit}}: index_fields(fields)
    case Fork{b,y,n}: S.choose(S.bit(b),index_observe(y),index_observe(n))
    case _: S.Fault{}

def index_enter(+ls: Locals, receiver: Slot) -> Flow:
  match receiver:
    case Mutable{ptr,0n,fields}: Run{ls,EmptyStack{},index_state(Plain{Saved{}},fields,Unknown{})}
    case _: Trap{}

# The rows of the indexed table bound the visits of every loop.
def run_index(+code: Code, +ls: Locals, m: Nat, table: List<&2,List<&2,Nat>>) -> S.Value:
  +limit : Nat = 1n+S.rows(table)
  index_observe(dispatch(~index_advance,~index_loop,~index_call,code,index_enter(ls,get(ls,0n)),m,limit,limit,allowance(code)))

def rebuilt_word(value: S.Value) -> Nat:
  match value:
    case S.Good{S.Word{x}}: x
    case _: 0n

# A word of a row as it is now, whenever its address was computed.
# A rebuild can leave fewer rows than there were at that time.
def index_held(value: Slot, +i: Nat, at: Nat) -> Slot:
  match value:
    case Header{h,Rows{p,w,Growable{key,cols},+xs}}:
      Bool.pick(Slot,Nat.is_lt(i,S.rows(xs)),index_long(field(project(cols,S.row_at(xs,i)),at)),Unknown{})
    case _: Unknown{}

# The caller itself only reads.
def rebuilt_writes(i: Instr) -> Bool:
  match i:
    case WriteFrame{}: True{}
    case RestoreAliases{}: True{}
    case ResetBuckets{}: True{}
    case ResetPageEnd{}: True{}
    case ResetPageStart{}: True{}
    case RestoreMark{}: True{}
    case Store32{offset}: True{}
    case StoreByte{}: True{}
    case WriteBytes{index}: True{}
    case Grow{}: True{}
    case Copy{}: True{}
    case CopyEight{}: True{}
    case Fill{}: True{}
    case StorePair{}: True{}
    case StoreHalf{}: True{}
    case StoreBytes64{}: True{}
    case StoreNext64{}: True{}
    case StoreField{wide,offset}: True{}
    case Store64{}: True{}
    case _: False{}

def rebuilt_step(+i: Instr, s: Stack, +ls: Locals, +st: State, +fields: Slot, +edit: Slot, m: Nat, budget: Nat) -> Flow:
  match i s:
    # Read the current row, never the one behind the pointer.
    case Load64{} Push{Existing{r,RowData{w,Growable{key,cols}},at},t}:
      push(index_held(field(fields,key),r,at),ls,t,index_state(st,fields,edit))
    case op t: Bool.pick(Flow,rebuilt_writes(op),Trap{},index_step(op,t,ls,st,fields,edit,m,budget))

def rebuilt_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Linking{st,fields,Nil{},edit}: rebuilt_step(i,s,ls,st,fields,edit,m,budget)
    case _: Trap{}

# The rebuild may move the rows of every table. Only numbers and the record
# itself survive the call. The caller cannot use an older address.
def rebuilt_local(value: Slot) -> Slot:
  match value:
    case Long{x}: Long{x}
    case Mutable{r,0n,old}: Mutable{r,0n,old}
    case _: Unknown{}

def rebuilt_locals(ls: Locals) -> Locals:
  match ls:
    case SetAt{i,value,rest}: SetAt{i,rebuilt_local(value),rebuilt_locals(rest)}
    case _: BaseLocals{}

# A call of the rebuild runs the callee alone on the current fields. The
# rows and the counter that it returns replace all of them.
def rebuilt_fields(fields: Slot, +result: S.Value) -> Slot:
  match fields:
    case Entry{at,+ordinal,Header{h,Rows{p,w,cols,xs}},rest}:
      Entry{at,ordinal,Header{h,Rows{p,w,cols,table_rows(S.member(result,ordinal))}},rebuilt_fields(rest,result)}
    case Entry{at,+ordinal,Long{x},rest}:
      Entry{at,ordinal,Long{rebuilt_word(S.member(result,ordinal))},rebuilt_fields(rest,result)}
    case _: Unknown{}

def rebuilt_kept(fields: Slot, +result: S.Value) -> Bool:
  match fields:
    case Entry{at,ordinal,Header{h,Rows{p,w,cols,xs}},rest}: Bool.and(has_table(S.member(result,ordinal)),rebuilt_kept(rest,result))
    case Entry{at,ordinal,Long{x},rest}: Bool.and(has_word(S.member(result,ordinal)),rebuilt_kept(rest,result))
    case Unknown{}: True{}
    case _: False{}

def rebuilt_done(+result: S.Value, ls: Locals, +fields: Slot) -> Flow:
  Fork{rebuilt_kept(fields,result),Run{rebuilt_locals(ls),EmptyStack{},index_state(Plain{Saved{}},rebuilt_fields(fields,result),Unknown{})},Trap{}}

# The rows of the only fixed table bound the visits, as in run_index.
def rebuilt_extent(fields: Slot) -> List<&2,List<&2,Nat>>:
  match fields:
    case Entry{at,ordinal,Header{h,Rows{p,w,Growable{key,cols},xs}},rest}: rebuilt_extent(rest)
    case Entry{at,ordinal,Header{h,Rows{p,w,cols,xs}},rest}: xs
    case Entry{at,ordinal,value,rest}: rebuilt_extent(rest)
    case _: Nil{}

def rebuilt_call(body: Code, arity: Nat, stack: Stack, state: State, ls: Locals, m: Nat, normal: Flow) -> Flow:
  match arity stack state:
    case 1n Push{Mutable{+r,0n,old},EmptyStack{}} Linking{Plain{Saved{}},+fields,Nil{},edit}:
      rebuilt_done(run_index(body,SetAt{0n,Mutable{r,0n,fields},BaseLocals{}},m,rebuilt_extent(fields)),ls,fields)
    case _ _ _: normal

# A function that calls the rebuild and then returns one scalar. The
# answer comes with the record that the callee left behind.
def rebuilt_answer(f: Flow) -> S.Value:
  match f:
    case Run{ls,stack,Linking{Plain{Saved{}},fields,Nil{},edit}}: S.apply(~S.pair,result(stack),index_fields(fields))
    case Fork{b,y,n}: S.choose(S.bit(b),rebuilt_answer(y),rebuilt_answer(n))
    case _: S.Fault{}

def run_rebuilt(+code: Code, +ls: Locals, m: Nat, table: List<&2,List<&2,Nat>>) -> S.Value:
  +limit : Nat = 1n+S.rows(table)
  rebuilt_answer(dispatch(~rebuilt_advance,~nested,~rebuilt_call,code,index_enter(ls,get(ls,0n)),m,limit,limit,allowance(code)))

# A caller of proved writers borrows one record. Its own instructions run
# over the byte buffer of that record. A call named by a site runs the
# callee alone, on the record or buffer that it borrows, and hands back
# the new rows and bytes. The caller's operand stack must be empty apart
# from the arguments, so no address outlives the contents it was read with.
type Site is Data:
  # The callee borrows the listed fields and appends an event and bytes.
  Events{index: Immediate, fields: List<&2,Nat>, room: Nat}
  # The callee borrows the byte buffer alone.
  Bytes{index: Immediate, room: Nat}
  Constant{index: Immediate, room: Nat}
  NoSite{}

def site_index(site: Site) -> Immediate:
  match site:
    case Events{i,fields,room}: i
    case Bytes{i,room}: i
    case Constant{i,room}: i
    case NoSite{}: Groups{0n,0n}

def find_site(+index: Immediate, sites: List<&2,Site>) -> Site:
  match sites:
    case Nil{}: NoSite{}
    case +site <> rest: Bool.pick(Site,same_index(index,site_index(site)),site,find_site(index,rest))

def is_site(site: Site) -> Bool:
  match site:
    case NoSite{}: False{}
    case _: True{}

def has_site(code: Code, +sites: List<&2,Site>) -> Bool:
  match code:
    case End{}: False{}
    case Step{i,tail}: has_site(tail,sites)
    case Block{body,tail}: Bool.or(has_site(body,sites),has_site(tail,sites))
    case Loop{body,tail}: Bool.or(has_site(body,sites),has_site(tail,sites))
    case IfVoid{yes,tail}: Bool.or(has_site(yes,sites),has_site(tail,sites))
    case IfElse{yes,no,tail}: Bool.or(has_site(yes,sites),Bool.or(has_site(no,sites),has_site(tail,sites)))
    case If32{yes,no,tail}: Bool.or(has_site(yes,sites),Bool.or(has_site(no,sites),has_site(tail,sites)))
    case If64{yes,no,tail}: Bool.or(has_site(yes,sites),Bool.or(has_site(no,sites),has_site(tail,sites)))
    case Call{i,n,fn,tail}: Bool.or(is_site(find_site(i,sites)),has_site(tail,sites))

# Every visit consumes one node outside the callees.
def visits(code: Code) -> Nat:
  match code:
    case End{}: 1n
    case Step{i,tail}: 1n+visits(tail)
    case Block{body,tail}: 1n+Nat.add(visits(body),visits(tail))
    case Loop{body,tail}: 1n+visits(tail)
    case IfVoid{yes,tail}: 3n+Nat.add(visits(yes),visits(tail))
    case IfElse{yes,no,tail}: 1n+visits(tail)
    case If32{yes,no,tail}: 1n+visits(tail)
    case If64{yes,no,tail}: 1n+visits(tail)
    case Call{i,n,fn,tail}: 3n+visits(tail)

# The buffer is open for writing in the caller and closed in a callee
# that reads its length.
def open_fields(fields: Slot, +room: Nat) -> Slot:
  match fields:
    case Cell{off,Header{h,Packed{p,n,xs}},rest}: Cell{off,Output{h,xs,room,Unknown{}},open_fields(rest,room)}
    case Cell{off,value,rest}: Cell{off,value,open_fields(rest,room)}
    case _: Unknown{}

# Every call that records an event uses one of the reserved rows. The
# callee sees a single free row.
def one_row(layout: Slot) -> Slot:
  match layout:
    case Reserved{Batch{0n,columns}}: Unknown{}
    case Reserved{Batch{1n+n,columns}}: Reserved{columns}
    case Reserved{columns}: Reserved{columns}
    case Elastic{rest}: one_row(rest)
    case _: Unknown{}

def used_row(layout: Slot) -> Slot:
  match layout:
    case Reserved{Batch{0n,columns}}: Unknown{}
    case Reserved{Batch{1n+n,columns}}: Reserved{Batch{n,columns}}
    case Reserved{columns}: Reserved{Batch{0n,columns}}
    case Elastic{rest}: Elastic{used_row(rest)}
    case _: Unknown{}

def plain_layout(layout: Slot) -> Slot:
  match layout:
    case Reserved{Batch{n,columns}}: columns
    case Reserved{columns}: columns
    case Elastic{rest}: plain_layout(rest)
    case other: other

# A part that is not open can only be read. Without a reservation no
# instruction accepts the header as the target of an append.
def shut_field(value: Slot) -> Slot:
  match value:
    case Header{h,Rows{p,w,layout,xs}}: Header{h,Rows{p,w,plain_layout(layout),xs}}
    case Inline{Rows{p,w,layout,xs}}: Inline{Rows{p,w,plain_layout(layout),xs}}
    case other: other

def lent_field(value: Slot) -> Slot:
  match value:
    case Header{h,Rows{p,w,layout,xs}}: Header{h,Rows{p,w,one_row(layout),xs}}
    case other: other

# Only a table that the caller expects to grow keeps a free row. A push
# on another table then faults, even if its rows have the same shape.
def lent_fields(fields: Slot, want: List<&2,Nat>, grows: List<&2,Bool>) -> Slot:
  match fields want grows:
    case Cell{+off,+value,+rest} +at <> +more +grow <> +others:
      Bool.pick(Slot,Nat.is_eq(off,at),
        Cell{off,Bool.pick(Slot,grow,lent_field(value),shut_field(value)),lent_fields(rest,more,others)},
        lent_fields(rest,at <> more,grow <> others))
    case Cell{+off,+value,+rest} +at <> +more Nil{}:
      Bool.pick(Slot,Nat.is_eq(off,at),Cell{off,shut_field(value),lent_fields(rest,more,Nil{})},lent_fields(rest,at <> more,Nil{}))
    case _ _ _: Unknown{}

def new_rows(fields: Slot, +rows: List<&2,List<&2,Nat>>) -> Slot:
  match fields:
    case Cell{off,Header{h,Rows{p,w,layout,xs}},rest}: Cell{off,Header{h,Rows{p,w,used_row(layout),rows}},rest}
    case Cell{off,value,rest}: Cell{off,value,new_rows(rest,rows)}
    case _: Unknown{}

def new_bytes(fields: Slot, +xs: List<&2,Nat>) -> Slot:
  match fields:
    case Cell{off,Header{h,Packed{p,n,old}},rest}: Cell{off,Header{h,Packed{p,S.count(xs),xs}},rest}
    case Cell{off,value,rest}: Cell{off,value,new_bytes(rest,xs)}
    case _: Unknown{}

def open_buffer(fields: Slot, +room: Nat) -> Slot:
  match fields:
    case Cell{off,Header{h,Packed{p,n,xs}},rest}: Output{h,xs,room,Unknown{}}
    case Cell{off,value,rest}: open_buffer(rest,room)
    case _: Unknown{}

def buffer_bytes(fields: Slot) -> List<&2,Nat>:
  match fields:
    case Cell{off,Header{h,Packed{p,n,xs}},rest}: xs
    case Cell{off,value,rest}: buffer_bytes(rest)
    case _: Nil{}

# Scalars and the caller's frame survive a call. The record and buffer
# pointers get their new contents, and every other address is dropped.
def renewed(v: Slot, record: Slot, out: Slot) -> Slot:
  match v:
    # The address of a table row is not the record.
    case Record{_,0n,RowData{_,_}}: Unknown{}
    case Record{r,0n,ReadOnly{fields}}: Record{r,0n,ReadOnly{fields}}
    case Record{r,0n,fields}: record
    case Output{h,xs,room,image}: out
    case Long{x}: Long{x}
    case Wide{x}: Wide{x}
    case Power{x}: Power{x}
    case Small{x}: Small{x}
    case AllOnes32{}: AllOnes32{}
    case Limit{negative,k}: Limit{negative,k}
    case Flag{b}: Flag{b}
    case Frame{at}: Frame{at}
    case _: Unknown{}

def renew(ls: Locals, +record: Slot, +out: Slot) -> Locals:
  match ls:
    case SetAt{i,v,old}: SetAt{i,renewed(v,record,out),renew(old,record,out)}
    case other: other

# Module inputs stay below the bindings of each call.
def shared_inputs(ls: Locals) -> Locals:
  match ls:
    case SetAt{i,v,old}: shared_inputs(old)
    case other: other

def emitted_bytes(st: State) -> S.Value:
  match st:
    case Writing{Saved{},xs,ys,n,pos,cap,Area{top,mem,image}}:
      S.settle(observe(Run{BaseLocals{},EmptyStack{},Writing{Saved{},xs,ys,n,pos,cap,Area{0n,mem,image}}}))
    case _: S.Fault{}

def live_top(st: State) -> Nat:
  match st:
    case Copying{Saved{},top,data}: top
    case Writing{Saved{},xs,ys,n,pos,cap,Area{top,mem,image}}: top
    # A row replacement can keep a frame opened by the preceding part.
    # Its later field offsets still have to fit in that same frame.
    case Linking{Writing{Saved{},Nil{},Nil{},0n,0n,cap,Area{top,mem,Building{stride,1n,layout,cols,old,cells,False{},Nil{}}}},
                 Unknown{},rows,Unknown{}}: top
    case _: 0n

def spent(st: State) -> Nat:
  match st:
    case Writing{Saved{},xs,ys,n,pos,cap,area}: pos
    case _: 0n

def callee_word(v: Slot) -> Slot:
  match v:
    case Long{x}: Wide{x}
    case other: other

# The last operand is the last parameter. It is bound first, as in the
# input frame of the callee's own proof.
def emission_frame(+arity: Nat, stack: Stack, ls: Locals) -> Locals:
  match arity stack:
    case 0n EmptyStack{}: ls
    case 1n+n Push{v,rest}: SetAt{n,callee_word(v),emission_frame(n,rest,ls)}
    case _ _: BaseLocals{}

# The callee sees the bytes that the caller has written so far. The
# pointer on the stack still names the buffer as it was reopened.
def lent_buffer(ls: Locals, +xs: List<&2,Nat>, +room: Nat) -> Locals:
  match ls:
    case SetAt{0n,Output{h,old,free,image},rest}: SetAt{0n,Output{h,xs,room,Unknown{}},rest}
    case SetAt{1n+i,v,rest}: SetAt{1n+i,v,lent_buffer(rest,xs,room)}
    case _: BaseLocals{}

def room_left(st: State) -> Nat:
  match st:
    case Writing{Saved{},xs,ys,n,pos,cap,area}: cap
    case _: 0n

# Give the callee its own arena. Its frame starts above the caller's live
# frame, inside the stack allowance that the layout computes for all calls.
def lend(site: Site, +arity: Nat, fn: Code, stack: Stack, ls: Locals, r: Nat, +fields: Slot, m: Nat) -> S.Value:
  match site:
    case Events{i,want,+room}:
      match arity stack:
        case 2n Push{Long{x},Push{Record{_,0n,RowData{_,_}},EmptyStack{}}}: S.Fault{}
        case 2n Push{Long{x},Push{Record{_,0n,ReadOnly{RowData{_,_}}},EmptyStack{}}}: S.Fault{}
        case 2n Push{Long{x},Push{Record{at,0n,_},EmptyStack{}}}:
          emit(fn,SetAt{1n,Long{x},SetAt{0n,Record{at,0n,lent_fields(fields,want,[True{}])},BaseLocals{}}},m,room)
        case _ _: S.Fault{}
    case Bytes{i,room}: run(fn,lent_buffer(emission_frame(arity,stack,shared_inputs(ls)),buffer_bytes(fields),room),m)
    case Constant{i,room}: signed_const(fn,lent_buffer(emission_frame(arity,stack,shared_inputs(ls)),buffer_bytes(fields),room),m)
    case NoSite{}: S.Fault{}

type Emission is Data:
  Running{flow: Flow}
  # The caller's own bytes are complete before the callee starts.
  Calling{before: S.Value, site: Site, arity: Nat, body: Code, stack: Stack, locals: Locals, top: Nat, room: Nat}
  Called{result: S.Value, locals: Locals, top: Nat, room: Nat}

def reopen(ls: Locals, +r: Nat, +fields: Slot, xs: List<&2,Nat>, top: Nat, +room: Nat) -> Emission:
  record : Slot = Record{r,0n,open_fields(fields,room)}
  Running{Run{renew(ls,record,open_buffer(fields,room)),EmptyStack{},
    Writing{Saved{},xs,Nil{},0n,0n,room,Area{top,BaseLocals{},Unknown{}}}}}

def site_room(site: Site) -> Nat:
  match site:
    case Events{i,fields,room}: room
    case Bytes{i,room}: room
    case Constant{i,room}: room
    case NoSite{}: 0n

def call_site(+site: Site, arity: Nat, fn: Code, s: Stack, ls: Locals, +st: State, +room: Nat) -> Emission:
  +used = Nat.add(spent(st),site_room(site))
  Calling{S.within(Nat.is_le(used,room),emitted_bytes(st)),site,arity,fn,s,ls,live_top(st),Nat.sub(room,used)}

def emission_fields(fields: Slot, keys: List<&2,Nat>, out: S.Value) -> S.Value:
  match fields keys:
    case Cell{off,Header{h,Packed{p,n,xs}},rest} key <> more: S.put(key,out,emission_fields(rest,more,S.Fault{}))
    case Cell{off,Header{h,Rows{p,w,Reserved{layout},xs}},rest} key <> more: S.put(key,S.table(xs),emission_fields(rest,more,out))
    case Cell{off,value,rest} key <> more: S.put(key,scalar(value),emission_fields(rest,more,out))
    case Unknown{} Nil{}: S.blank()
    case _ _: S.Fault{}

# The code after the current block and the blocks around it.
type Reach is Data:
  Reach{phase: Emission, code: Code, rest: List<&2,Code>}

def visit_block(inside: Bool, body: Code, tail: Code, rest: List<&2,Code>, f: Flow, m: Nat) -> Reach:
  match inside:
    case True{}: Reach{Running{f},body,tail <> rest}
    case False{}: Reach{Running{exec(Block{body,End{}},f,m)},tail,rest}

def visit_branch(inside: Bool, yes: Code, tail: Code, rest: List<&2,Code>, f: Flow, m: Nat) -> Reach:
  match inside:
    case True{}: Reach{Running{f},Step{Eqz32{},Step{BrIf{0n},yes}},tail <> rest}
    case False{}: Reach{Running{exec(IfVoid{yes,End{}},f,m)},tail,rest}

def visit_call(site: Site, i: Immediate, arity: Nat, fn: Code, tail: Code, rest: List<&2,Code>,
               ls: Locals, s: Stack, +st: State, m: Nat) -> Reach:
  match site:
    case NoSite{}: Reach{Running{exec(Call{i,arity,fn,End{}},Run{ls,s,st},m)},tail,rest}
    case site: Reach{call_site(site,arity,fn,s,ls,st,room_left(st)),tail,rest}

def visit_code(code: Code, ls: Locals, s: Stack, st: State, rest: List<&2,Code>, +sites: List<&2,Site>, m: Nat) -> Reach:
  match code:
    case End{}:
      match rest:
        case next <> more: Reach{Running{Run{ls,s,st}},next,more}
        case Nil{}: Reach{Running{Trap{}},End{},Nil{}}
    case Step{i,tail}: Reach{Running{exec(Step{i,End{}},Run{ls,s,st},m)},tail,rest}
    case Block{+body,tail}: visit_block(has_site(body,sites),body,tail,rest,Run{ls,s,st},m)
    case IfVoid{+yes,tail}: visit_branch(has_site(yes,sites),yes,tail,rest,Run{ls,s,st},m)
    case Call{+i,arity,fn,tail}: visit_call(find_site(i,sites),i,arity,fn,tail,rest,ls,s,st,m)
    case _: Reach{Running{Trap{}},End{},Nil{}}

def leave_block(depth: Nat, ls: Locals, st: State, next: Code, more: List<&2,Code>) -> Reach:
  match depth:
    case 0n: Reach{Running{Run{ls,EmptyStack{},st}},next,more}
    case 1n+d: Reach{Running{Jump{d,ls,st}},End{},more}

def emission_run(fuel: Nat, visit: Reach, +r: Nat, +fields: Slot,
                 +sites: List<&2,Site>, +keys: List<&2,Nat>, +m: Nat) -> S.Value:
  match fuel visit:
    case 0n _: S.Fault{}
    case _ Reach{Running{Run{ls,s,st}},End{},Nil{}}:
      emission_fields(fields,keys,S.settle(observe(Run{ls,s,st})))
    case 1n+n Reach{Running{Run{ls,s,st}},code,rest}:
      emission_run(n,visit_code(code,ls,s,st,rest,sites,m),r,fields,sites,keys,m)
    case 1n+n Reach{Running{Jump{depth,ls,st}},code,next <> more}:
      emission_run(n,leave_block(depth,ls,st,next,more),r,fields,sites,keys,m)
    case 1n++n Reach{Running{Fork{b,yes,no}},+code,+rest}:
      S.choose(S.bit(b),emission_run(n,Reach{Running{yes},code,rest},r,fields,sites,keys,m),
        emission_run(n,Reach{Running{no},code,rest},r,fields,sites,keys,m))
    case 1n+n Reach{Calling{S.Good{S.Buffer{xs,Nil{}}},site,arity,fn,s,+ls,top,room},code,rest}:
      +before = new_bytes(fields,xs)
      emission_run(n,Reach{Called{lend(site,arity,fn,s,ls,r,before,m),ls,top,room},code,rest},r,before,sites,keys,m)
    case 1n+n Reach{Called{S.Good{S.Pair{S.Table{rows},S.Buffer{xs,ys}}},ls,top,room},code,rest}:
      +bytes = S.joined(xs,ys)
      +after = new_bytes(new_rows(fields,rows),bytes)
      emission_run(n,Reach{reopen(ls,r,after,bytes,top,room),code,rest},r,after,sites,keys,m)
    case 1n+n Reach{Called{S.Good{S.Buffer{xs,ys}},ls,top,room},code,rest}:
      +bytes = S.joined(xs,ys)
      +after = new_bytes(fields,bytes)
      emission_run(n,Reach{reopen(ls,r,after,bytes,top,room),code,rest},r,after,sites,keys,m)
    case _ _: S.Fault{}

def emission_open(ls: Locals, base: Slot, +room: Nat, +code: Code, +sites: List<&2,Site>, +keys: List<&2,Nat>, +m: Nat) -> S.Value:
  match base:
    case Record{+r,0n,+fields}:
      emission_run(visits(code),Reach{reopen(ls,r,fields,buffer_bytes(fields),0n,room),code,Nil{}},r,fields,sites,keys,m)
    case _: S.Fault{}

# The frame that the compiler reserves around a body: one prologue, one
# write of the raised pointer and one that restores it.
def counts_frame(code: Code, +scale: Nat) -> Nat:
  match code:
    case End{}: 0n
    case Step{ReadFrame{},tail}: Nat.add(scale,counts_frame(tail,scale))
    case Step{WriteFrame{},tail}: Nat.add(scale,counts_frame(tail,scale))
    case Step{inst,tail}: counts_frame(tail,scale)
    case Block{body,tail}: Nat.add(counts_frame(body,scale),counts_frame(tail,scale))
    # A write in a loop can run any number of times.
    case Loop{body,tail}: Nat.add(counts_frame(body,4n),counts_frame(tail,scale))
    case Call{i,n,body,tail}: counts_frame(tail,scale)
    case IfVoid{yes,tail}: Nat.add(counts_frame(yes,scale),counts_frame(tail,scale))
    case IfElse{yes,no,tail}: Nat.add(counts_frame(yes,scale),Nat.add(counts_frame(no,scale),counts_frame(tail,scale)))
    case If32{yes,no,tail}: Nat.add(counts_frame(yes,scale),Nat.add(counts_frame(no,scale),counts_frame(tail,scale)))
    case If64{yes,no,tail}: Nat.add(counts_frame(yes,scale),Nat.add(counts_frame(no,scale),counts_frame(tail,scale)))

# The first write after the prologue takes the end of the frame from the
# local that the prologue left it in. Only the limit check comes before it.
def raises(code: Code, +i: Nat) -> Bool:
  match code:
    case Step{Get{j},Step{WriteFrame{},tail}}: Nat.is_eq(i,j)
    case Step{ReadFrame{},tail}: False{}
    case Step{WriteFrame{},tail}: False{}
    case Step{Set{j},tail}: Bool.and(Bool.not(Nat.is_eq(i,j)),raises(tail,i))
    case Step{Tee{j},tail}: Bool.and(Bool.not(Nat.is_eq(i,j)),raises(tail,i))
    case Step{Ones64{j},tail}: Bool.and(Bool.not(Nat.is_eq(i,j)),raises(tail,i))
    case Step{inst,tail}: raises(tail,i)
    case IfVoid{+yes,tail}: Bool.and(Bool.not(assigns(yes,i)),Bool.and(Nat.is_eq(counts_frame(yes,1n),0n),raises(tail,i)))
    case _: False{}

def opens_frame(code: Code) -> Bool:
  match code:
    case Step{ReadFrame{},Step{Tee{i},Step{FrameAdd{size},Step{Tee{j},tail}}}}: raises(tail,j)
    case Step{ReadFrame{},Step{Tee{i},Step{Small32{n},Step{Add32{},Step{Tee{j},tail}}}}}: raises(tail,j)
    case _: False{}

# A body of that form uses exactly the frame that its prologue names. The
# final check of the pointer rules out any other third access.
def tidy_frame(+code: Code) -> Bool:
  +n = counts_frame(code,1n)
  Bool.or(Nat.is_eq(n,0n),Bool.and(Nat.is_eq(n,3n),opens_frame(code)))

def frame_use(tidy: Bool, frames: Frames) -> Nat:
  match tidy frames:
    case True{} Depth{n,child}: n
    case False{} Depth{n,child}: larger(scratch(),n)

# The stack that a body and its callees can use while they are live. The
# runner lets every other body move the pointer by the scratch size.
def framed_use(code: Code) -> Frames:
  match code:
    case End{}: Depth{0n,0n}
    case Step{inst,tail}: framed_use(tail)
    case Block{body,tail}: join_frames(framed_use(body),framed_use(tail))
    case Loop{body,tail}: join_frames(framed_use(body),framed_use(tail))
    case Call{i,n,+body,tail}:
      +inner = stack_frames(body)
      join_frames(Depth{0n,Nat.add(frame_use(tidy_frame(body),inner),peak(framed_use(body)))},framed_use(tail))
    case IfVoid{yes,tail}: join_frames(framed_use(yes),framed_use(tail))
    case IfElse{yes,no,tail}: join_frames(framed_use(yes),join_frames(framed_use(no),framed_use(tail)))
    case If32{yes,no,tail}: join_frames(framed_use(yes),join_frames(framed_use(no),framed_use(tail)))
    case If64{yes,no,tail}: join_frames(framed_use(yes),join_frames(framed_use(no),framed_use(tail)))

# Runners that give each call a frame region of its own do not compare
# their sum with a limit. The stated reservation has to cover it.
def frame_total(+code: Code) -> Nat:
  Nat.add(frame_use(tidy_frame(code),stack_frames(code)),peak(framed_use(code)))

def run_emission(+code: Code, +ls: Locals, +m: Nat, +sites: List<&2,Site>, +keys: List<&2,Nat>, +room: Nat) -> S.Value:
  emission_open(ls,get(ls,0n),room,code,sites,keys,m)

# A procedure edits several parts of one exclusive record: it appends
# rows and bytes, drops a last row and writes scalar fields, between
# calls that do the same. The parts occupy disjoint storage. A plan
# walks beside the code and opens one part at a time. Only the open part
# can be written, and opening another one first settles the contents of
# this one. The plan is not trusted: a wrong one ends in a fault.
type Section is Data:
  Buffer{}
  Growing{field: Nat}
  Dropping{field: Nat}
  # Removing every row of a table.
  Clearing{field: Nat}
  # Replacing one existing row as a whole.
  Placing{field: Nat}
  # Giving an embedded array another length, beside scalar fields.
  Fitting{field: Nat}
  # Snapshot, clear and fill an inline table, then scan its snapshot.
  Rebuilding{field: Nat}
  Scalars{}
  # The scalar fields and the existing rows of every table.
  Cells{}
  # The same, for code that kept the address of a row from an earlier part.
  Borrowing{}
  # Nothing of the record is written. A copy of a row in the frame is
  # known until the part is closed.
  Reading{}
  # One copy of a row to the frame. When the part is closed, the frame is
  # never written again, and the addresses into it lead to the copy.
  Holding{}

type Plan is Data:
  Arrived{}
  # Run the next nodes with the part that is open.
  Keep{count: Nat, rest: Plan}
  Switch{part: Section, rest: Plan}
  # The same, but the locals that hold the address of a row keep it.
  Retain{part: Section, rest: Plan}
  # The same, for code that got the address of the header of the table at
  # `at` in a parameter. The address has to be the one in the record. The
  # parameter then sees the header as the new part shows it.
  Rebind{part: Section, param: Nat, at: Nat, rest: Plan}
  Within{inside: Plan, rest: Plan}
  # Run each round of a loop by this plan. The code after the loop is never
  # reached, so nothing follows. Round is the same between two rounds.
  Turns{inside: Plan}
  Round{room: Nat, free: List<&2,Nat>, inside: Plan}
  # Both arms of a condition, each with a plan of its own.
  Between{yes: Plan, no: Plan, rest: Plan}
  # Run a callee alone, on the fields that it borrows. The room is the
  # number of bytes that it may append.
  LendEvents{want: List<&2,Nat>, room: Nat, rest: Plan}
  LendSaved{want: List<&2,Nat>, room: Nat, rest: Plan}
  LendLocal{locals: Nat, rest: Plan}
  LendBytes{room: Nat, rest: Plan}
  LendAnswer{room: Nat, rest: Plan}
  LendConstant{room: Nat, rest: Plan}
  LendChoice{rest: Plan}
  # A callee of the same kind. It also gets a number of free rows for
  # each field, and it follows a plan of its own.
  LendWhole{want: List<&2,Nat>, keys: List<&2,Nat>, free: List<&2,Nat>, room: Nat, plan: Plan, rest: Plan}
  # The callee also appends some of its slice operands, given by position
  # from the last one. Their lengths are added to its room.
  LendSlices{slices: List<&2,Nat>, call: Plan}

# The nodes that a plan runs in one go, and what follows them.
def first_nodes(n: Nat, code: Code) -> Code:
  match n code:
    case 1n+n Step{i,tail}: Step{i,first_nodes(n,tail)}
    case 1n+n Block{body,tail}: Block{body,first_nodes(n,tail)}
    case 1n+n Loop{body,tail}: Loop{body,first_nodes(n,tail)}
    case 1n+n IfVoid{yes,tail}: IfVoid{yes,first_nodes(n,tail)}
    case 1n+n IfElse{yes,no,tail}: IfElse{yes,no,first_nodes(n,tail)}
    case 1n+n If32{yes,no,tail}: If32{yes,no,first_nodes(n,tail)}
    case 1n+n If64{yes,no,tail}: If64{yes,no,first_nodes(n,tail)}
    case 1n+n Call{i,arity,fn,tail}: Call{i,arity,fn,first_nodes(n,tail)}
    case _ _: End{}

def next_nodes(n: Nat, code: Code) -> Code:
  match n code:
    case 0n code: code
    case 1n+n Step{i,tail}: next_nodes(n,tail)
    case 1n+n Block{body,tail}: next_nodes(n,tail)
    case 1n+n Loop{body,tail}: next_nodes(n,tail)
    case 1n+n IfVoid{yes,tail}: next_nodes(n,tail)
    case 1n+n IfElse{yes,no,tail}: next_nodes(n,tail)
    case 1n+n If32{yes,no,tail}: next_nodes(n,tail)
    case 1n+n If64{yes,no,tail}: next_nodes(n,tail)
    case 1n+n Call{i,arity,fn,tail}: next_nodes(n,tail)
    case _ End{}: End{}

# Free rows of a table, and a table with a given number of them.
def free_rows(layout: Slot) -> Nat:
  match layout:
    case Reserved{Batch{n,columns}}: n
    case Reserved{columns}: 1n
    case Elastic{rest}: free_rows(rest)
    case _: 0n

def with_free(n: Nat, columns: Slot) -> Slot:
  match n:
    case 0n: columns
    case 1n: Reserved{columns}
    case 2n+k: Reserved{Batch{2n+k,columns}}

# The same layout with another number of free rows.
def freed(layout: Slot, +n: Nat) -> Slot:
  match layout:
    case Elastic{rest}: Elastic{freed(rest,n)}
    case other: with_free(n,plain_layout(other))

# The free rows of each field, when a loop begins. A table that got a new
# length since then has only the rows that its new array has.
def free_field(value: Slot) -> Nat:
  match value:
    case Header{h,Rows{p,w,Elastic{layout},xs}}: 0n
    case Header{h,Rows{p,w,layout,xs}}: free_rows(layout)
    case Inline{Rows{p,w,Elastic{layout},xs}}: 0n
    case Inline{Rows{p,w,layout,xs}}: free_rows(layout)
    case _: 0n

def free_fields(fields: Slot) -> List<&2,Nat>:
  match fields:
    case Cell{off,value,rest}: free_field(value) <> free_fields(rest)
    case _: Nil{}

def restocked(value: Slot, n: Nat) -> Slot:
  match value n:
    case Header{h,Rows{p,w,Elastic{layout},xs}} _: Header{h,Rows{p,w,Elastic{layout},xs}}
    case Header{h,Rows{p,w,layout,xs}} 1n+n: Header{h,Rows{p,w,freed(layout,1n+n),xs}}
    case Inline{Rows{p,w,Elastic{layout},xs}} _: Inline{Rows{p,w,Elastic{layout},xs}}
    case Inline{Rows{p,w,layout,xs}} 1n+n: Inline{Rows{p,w,freed(layout,1n+n),xs}}
    case value _: value

# The record at the start of a round. The statement assumes that each round
# finds the free rows that were there when the loop began.
def restocked_fields(fields: Slot, free: List<&2,Nat>) -> Slot:
  match fields free:
    case Cell{off,value,rest} n <> more: Cell{off,restocked(value,n),restocked_fields(rest,more)}
    case fields _: fields

def shut_fields(fields: Slot) -> Slot:
  match fields:
    case Cell{off,value,rest}: Cell{off,shut_field(value),shut_fields(rest)}
    case _: Unknown{}

def growing_field(value: Slot) -> Slot:
  match value:
    case Header{h,Rows{p,w,Reserved{Batch{1n+n,columns}},xs}}: Header{h,Rows{p,w,Reserved{columns},xs}}
    case Header{h,Rows{p,w,Reserved{Batch{0n,columns}},xs}}: Unknown{}
    case Header{h,Rows{p,w,Reserved{columns},xs}}: Header{h,Rows{p,w,Reserved{columns},xs}}
    case Inline{Rows{p,w,Reserved{Batch{1n+n,columns}},xs}}: Inline{Rows{p,w,Reserved{columns},xs}}
    case Inline{Rows{p,w,Reserved{Batch{0n,columns}},xs}}: Unknown{}
    case Inline{Rows{p,w,Reserved{columns},xs}}: Inline{Rows{p,w,Reserved{columns},xs}}
    case _: Unknown{}

# The header of the table that loses its last row. The rows themselves
# are kept in the state, so an old copy of the header cannot supply them.
def dropping_field(value: Slot) -> Slot:
  match value:
    case Header{h,Rows{p,8n,layout,xs}}: Header{h,Pool{}}
    case _: Unknown{}

# The header of a table that loses all its rows, at the end of a pointer
# or inside the record itself.
def clearing_field(value: Slot) -> Slot:
  match value:
    case Header{h,Rows{p,w,layout,xs}}: Header{h,Pool{}}
    case Inline{Rows{p,w,layout,xs}}: Inline{Pool{}}
    case _: Unknown{}

def set_part(fields: Slot, +at: Nat, +new: Slot) -> Slot:
  match fields:
    case Cell{+off,value,rest}: Cell{off,Bool.pick(Slot,Nat.is_eq(off,at),new,value),set_part(rest,at,new)}
    case _: Unknown{}

# An append names a header inside the record by its place alone, so it is
# the first field while the table grows. No other field keeps free rows.
def growing_record(+at: Nat, new: Slot, fields: Slot) -> Slot:
  match new:
    case Inline{rows}: Cell{at,Inline{rows},fields}
    case other: set_part(fields,at,other)

# Outside the part Buffer, bytes loaded from a field differ from a slice
# argument, so that no old view of them survives a change of the part.
def viewed(value: Slot) -> Slot:
  match value:
    case Header{h,Packed{p,n,xs}}: Header{h,DirectSlice{p,n,xs}}
    case other: other

def viewed_fields(fields: Slot) -> Slot:
  match fields:
    case Cell{off,value,rest}: Cell{off,viewed(shut_field(value)),viewed_fields(rest)}
    case _: Unknown{}

# Give an embedded array another length. Its rows, their number and the end
# of the pool belong together: the array owns the pool, and the cursor is the
# end of its last row. A longer array first checks the free space, fills the
# new rows in a loop and moves the cursor. A shorter one moves the cursor
# back. The new length is stored last, and must be the one that the cursor
# stands for. The array can be resized again after that.
#
# Only one array has this layout at a time, so it needs no key to be found.
# Numbers are unary, and an offset would cost thousands of steps each time.
def fitting_array(fields: Slot) -> Slot:
  match fields:
    case Entry{off,ordinal,Inline{Rows{ptr,stride,Growable{key,cols},xs}},rest}: Inline{Rows{ptr,stride,Growable{key,cols},xs}}
    case Entry{off,ordinal,value,rest}: fitting_array(rest)
    case _: Unknown{}

def set_fitted(fields: Slot, +rows: List<&2,List<&2,Nat>>) -> Slot:
  match fields:
    case Entry{off,ordinal,Inline{Rows{ptr,stride,Growable{key,cols},xs}},rest}:
      Entry{off,ordinal,Inline{Rows{ptr,stride,Growable{key,cols},rows}},rest}
    case Entry{off,ordinal,value,rest}: keep_field(off,ordinal,value,set_fitted(rest,rows))
    case _: Unknown{}

def current_rows(fields: Slot, +length: Nat) -> Bool:
  Nat.is_eq(length,S.rows(rows_in(fitting_array(fields))))

# The new rows fit between the cursor and the end of the free space.
def check_room(+fields: Slot, +key: Nat, +length: Nat, +size: Nat, sp: Slot, ls: Locals, s: Stack) -> Flow:
  match fields:
    case Entry{off,ordinal,value,rest}:
      Fork{current_rows(fields,length),
        Run{ls,Push{Flag{False{}},s},Editing{sp,Cell{key,Enlarge{Checked{length,size,False{}}},fields}}},Trap{}}
    case _: Trap{}

# Memory is mapped up to the end of the new rows.
def check_mapped(+fields: Slot, +key: Nat, +length: Nat, +size: Nat, sp: Slot, ls: Locals, s: Stack) -> Flow:
  match fields:
    case Cell{+owner,Enlarge{Checked{+n,+t,mapped}},+rest}:
      Fork{Bool.and(Nat.is_eq(key,owner),Bool.and(Nat.is_eq(length,n),Nat.is_eq(size,t))),
        Run{ls,Push{Flag{False{}},s},Editing{sp,Cell{owner,Enlarge{Checked{n,t,True{}}},rest}}},Trap{}}
    case _: Trap{}

def move_cursor(+pool: Nat, +key: Nat, +length: Nat, +size: Nat, +fields: Slot, sp: Slot, ls: Locals, s: Stack) -> Flow:
  match fields:
    case Entry{off,ordinal,value,rest}:
      kept = S.kept_rows(size,rows_in(fitting_array(fields)))
      ok = Bool.and(Nat.is_eq(pool,key),Bool.and(current_rows(fields,length),Bool.not(Nat.is_gt(size,length))))
      Fork{ok,Run{ls,s,Editing{sp,Cell{key,Enlarge{Resized{size,kept}},fields}}},Trap{}}
    case Cell{+owner,Enlarge{Refilled{+n,+t,+cells}},+rest}:
      grown = S.join_rows(rows_in(fitting_array(rest)),S.repeated_cells(S.shortfall(n,t),cells))
      ok = Bool.and(Bool.and(Nat.is_eq(pool,key),Nat.is_eq(key,owner)),Bool.and(Nat.is_eq(length,n),Nat.is_eq(size,t)))
      Fork{ok,Run{ls,s,Editing{sp,Cell{owner,Enlarge{Resized{t,grown}},rest}}},Trap{}}
    case _: Trap{}

def is_fitting(value: Slot) -> Bool:
  match value:
    case Inline{Rows{ptr,stride,Growable{key,cols},xs}}: True{}
    case _: False{}

def store_size(+at: Nat, size: Slot, fields: Slot, sp: Slot, ls: Locals, s: Stack) -> Flow:
  match size fields:
    case Offset{x} Cell{owner,Enlarge{Resized{+t,rows}},+rest}:
      Fork{Bool.and(is_fitting(field(rest,at)),Nat.is_eq(B.low(32n,x),t)),stored(set_fitted(rest,rows),sp,ls,s),Trap{}}
    case _ _: Trap{}

# The present length is a slot of its own, so it can't be mixed up with the
# requested one, which can be any number of 32 bits.
def array_extent(value: Slot) -> Slot:
  match value:
    case Inline{Rows{ptr,stride,Growable{key,cols},xs}}: Enlarge{Extent{S.rows(xs)}}
    case _: Unknown{}

def requested_length(v: Slot) -> Slot:
  match v:
    case Offset{t}: Offset{t}
    case Full32{t}: Offset{t}
    case Small{t}: Offset{t}
    case _: Unknown{}

def fit_longer(size: Slot, n: Nat, ls: Locals, s: Stack, sp: Slot, fields: Slot) -> Flow:
  match size:
    case Offset{t}: Run{ls,Push{Flag{Nat.is_gt(B.low(32n,t),n)},s},Editing{sp,fields}}
    case _: Trap{}

def fit_gap(+more: Bool, size: Slot, +n: Nat, ls: Locals, s: Stack, sp: Slot, fields: Slot) -> Flow:
  match size:
    case Offset{t}:
      +size = B.low(32n,t)
      Fork{Bool.pick(Bool,more,Nat.is_gt(size,n),Bool.not(Nat.is_gt(size,n))),
        Run{ls,Push{Enlarge{Gap{more,n,size}},s},Editing{sp,fields}},Trap{}}
    case _: Trap{}

# The store of one new row, with the width of the instruction.
def fill_place(+width: Nat, v: Slot, +key: Nat, +stride: Nat, fields: Slot, sp: Slot, ls: Locals, s: Stack) -> Flow:
  match sp:
    case Saved{}: Fork{Nat.is_eq(width,stride),fill_store(fresh_cell(width,v),key,stride,fields,Saved{},ls,s),Trap{}}
    case _: Trap{}

# The constant row starts at the base of the active frame. Every store
# must initialize the next column, at its own width and in the frame.
def fill_column(at: Nat, +width: Width, v: Slot, sp: Slot, +fields: Slot, ls: Locals, s: Stack) -> Flow:
  cols = array_columns(fitting_array(fields))
  stage_in(cols,sp,fresh_cell(width_bytes(width),v),width,at,fields,ls,s)

# The visit sees a complete, immutable draft. The stride of the destination,
# the copy size and the width of the packed columns must all agree.
def fill_copy(+size: Nat, +key: Nat, step: Nat, sp: Slot, fields: Slot, ls: Locals, s: Stack) -> Flow:
  match sp fields:
    case Enlarge{Draft{+top,+cells}} Enlarge{Filled{+owner,+stride,Nil{}}}:
      ok = Bool.and(Nat.is_eq(key,owner),Bool.and(Nat.is_eq(step,stride),Nat.is_eq(size,stride)))
      Fork{ok,Run{ls,s,Editing{Enlarge{Draft{top,cells}},Enlarge{Filled{owner,stride,cells}}}},Trap{}}
    case _ _: Trap{}

# The first word of a header, or a number of the record.
def load_start(value: Slot, whole: Stack, s: Stack, ls: Locals, sp: Slot, fields: Slot, m: Nat, budget: Nat) -> Flow:
  match value:
    case Inline{Rows{ptr,stride,Growable{key,cols},xs}}: Run{ls,Push{Enlarge{Start{key}},s},Editing{sp,fields}}
    case _: enlarge_step(Load32{0n},whole,ls,sp,fields,m,budget)

def fit_step(+inst: Instr, +stack: Stack, +ls: Locals, +sp: Slot, +fields: Slot, m: Nat, budget: Nat) -> Flow:
  match inst stack:
    # The frame was opened before this part. Never expose the draft as a
    # value of the stack pointer or keep its contents across a frame change.
    case ReadSP{} s: Run{ls,Push{Saved{},s},Editing{sp,fields}}
    case WriteSP{} Push{Saved{},s}: Run{ls,s,Editing{sp,fields}}
    case WriteFrame{} s: Trap{}
    case Store32{off} Push{v,Push{Frame{at},s}}: fill_column(Nat.add(at,off),Dword{},v,sp,fields,ls,s)
    case Store64{} Push{v,Push{Frame{at},s}}: fill_column(at,Word{},v,sp,fields,ls,s)
    case StoreByte{} Push{v,Push{Frame{at},s}}: fill_column(at,Boolean{},v,sp,fields,ls,s)
    case Copy{} Push{Small{n},Push{Frame{0n},Push{Enlarge{HereCell{key,w}},s}}}:
      fill_copy(n,key,w,sp,fields,ls,s)
    case Load32{0n} Push{Mutable{ptr,+at,+old},+s}:
      load_start(field(fields,at),Push{Mutable{ptr,at,old},s},s,ls,sp,fields,m,budget)
    case Load32{4n} Push{Mutable{ptr,at,old},s}: run_field(array_extent(field(fields,at)),sp,fields,ls,s)
    case Load32{0n} Push{Enlarge{Arena{key}},s}: run_field(array_edge(fitting_array(fields)),sp,fields,ls,s)
    # The rows of this array are not used here. Its key names no field.
    case Load32{off} Push{Existing{i,RowData{stride,Growable{key,cols}},at},s}: Trap{}
    case Store32{off} Push{v,Push{Existing{i,RowData{stride,Growable{key,cols}},at},s}}: Trap{}
    case Gt32{} Push{Enlarge{Extent{n}},Push{t,s}}: fit_longer(requested_length(t),n,ls,s,sp,fields)
    case Sub32{} Push{t,Push{Enlarge{Extent{n}},s}}: fit_gap(False{},requested_length(t),n,ls,s,sp,fields)
    case Sub32{} Push{Enlarge{Extent{n}},Push{t,s}}: fit_gap(True{},requested_length(t),n,ls,s,sp,fields)
    case Extend32{} Push{Enlarge{Gap{more,n,t}},s}: Run{ls,Push{Enlarge{Gap64{more,n,t}},s},Editing{sp,fields}}
    case Mul64{} Push{Long{w},Push{Enlarge{Gap64{more,n,t}},s}}:
      Run{ls,Push{Enlarge{GapBytes{more,n,t,w}},s},Editing{sp,fields}}
    case Wrap64{} Push{Enlarge{GapBytes{more,n,t,w}},s}: Run{ls,Push{Enlarge{GapSize{more,n,t,w}},s},Editing{sp,fields}}
    # Longer: compare with the free space, then find the new cursor.
    case Gt64{} Push{Enlarge{Space64{+key,width,at}},Push{Enlarge{GapBytes{True{},+n,t,w}},s}}:
      Fork{Bool.and(Nat.is_eq(w,width),Nat.is_eq(at,n)),check_room(fields,key,n,t,sp,ls,s),Trap{}}
    case Add32{} Push{Enlarge{GapSize{True{},+n,t,w}},Push{Enlarge{Edge{+key,width,at}},s}}:
      Fork{Bool.and(Nat.is_eq(w,width),Nat.is_eq(at,n)),Run{ls,Push{Enlarge{NewCursor{key,n,t}},s},Editing{sp,fields}},Trap{}}
    case Gt32{} Push{Capacity{},Push{Enlarge{NewCursor{key,n,t}},s}}: check_mapped(fields,key,n,t,sp,ls,s)
    # Shorter: no more rows are lost than there are.
    case Extend32{} Push{Enlarge{Edge{key,w,n}},s}: Run{ls,Push{Enlarge{Edge64{key,w,n}},s},Editing{sp,fields}}
    case Extend32{} Push{Enlarge{Start{key}},s}: Run{ls,Push{Enlarge{Start64{key}},s},Editing{sp,fields}}
    case Add64{} Push{Enlarge{GapBytes{False{},n,t,w}},Push{Enlarge{Start64{key}},s}}:
      Run{ls,Push{Enlarge{Shed{key,w,n,t}},s},Editing{sp,fields}}
    case Lt64{} Push{Enlarge{Shed{key,w,n,t}},Push{Enlarge{Edge64{owner,width,at}},s}}:
      same = Bool.and(Nat.is_eq(key,owner),Bool.and(Nat.is_eq(w,width),Nat.is_eq(at,n)))
      Fork{same,Run{ls,Push{Flag{False{}},s},Editing{sp,fields}},Trap{}}
    case Sub32{} Push{Enlarge{GapSize{False{},+n,t,w}},Push{Enlarge{Edge{+key,width,at}},s}}:
      Fork{Bool.and(Nat.is_eq(w,width),Nat.is_eq(at,n)),Run{ls,Push{Enlarge{NewCursor{key,n,t}},s},Editing{sp,fields}},Trap{}}
    case Store32{0n} Push{Enlarge{NewCursor{key,n,t}},Push{Enlarge{Arena{pool}},s}}: move_cursor(pool,key,n,t,fields,sp,ls,s)
    case Store32{4n} Push{t,Push{Mutable{ptr,at,old},s}}: store_size(at,requested_length(t),fields,sp,ls,s)
    # A non-power-of-two stride is multiplied instead of shifted.
    # The later store checks the scaled stride against the actual row.
    case Mul32{} Push{Small{n},Push{Enlarge{Here{left}},s}}:
      Run{ls,Push{Enlarge{HereOffset{n}},s},Editing{sp,fields}}
    # The loop visits rows of one byte without a shift.
    case Add32{} Push{Enlarge{Here{left}},Push{Enlarge{FillBase{key,width}},s}}:
      Run{ls,Push{Enlarge{HereCell{key,1n}},s},Editing{sp,fields}}
    case Store32{0n} Push{v,Push{Enlarge{HereCell{key,w}},s}}: fill_place(4n,v,key,w,fields,sp,ls,s)
    case Store64{} Push{v,Push{Enlarge{HereCell{key,w}},s}}: fill_place(8n,v,key,w,fields,sp,ls,s)
    case StoreByte{} Push{v,Push{Enlarge{HereCell{key,w}},s}}: fill_place(1n,v,key,w,fields,sp,ls,s)
    case i s: enlarge_step(i,s,ls,sp,fields,m,budget)

# One turn of a part. The pointer to a held row still closes the frame. No
# address into the frame goes down, so one above a held row stays above it.
def held_step(~advance: Instr -> Stack -> Locals -> State -> Nat -> Nat -> Flow,
              i: Instr, s: Stack, +ls: Locals, +st: State, +m: Nat, +budget: Nat) -> Flow:
  match i s:
    case WriteFrame{} Push{Record{p,0n,Held{fields}},t}: advance(WriteFrame{},Push{Frame{0n},t},ls,st,m,budget)
    case Sub32{} Push{Flag{True{}},Push{Frame{at},t}}: Trap{}
    # An address behind the copy is an ordinary one again.
    case Add32{} Push{Small{+n},Push{Record{+end,+a,Held{+fields}},+t}}:
      Bool.pick(Flow,Nat.is_le(end,Nat.add(a,n)),advance(Add32{},Push{Small{n},Push{Frame{a},t}},ls,st,m,budget),
        advance(Add32{},Push{Small{n},Push{Record{end,a,Held{fields}},t}},ls,st,m,budget))
    case i s: advance(i,s,ls,st,m,budget)

def fit_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Editing{sp,fields}: fit_step(i,s,ls,sp,fields,m,budget)
    case _: Trap{}

def held_fit(i: Instr, s: Stack, ls: Locals, st: State, m: Nat, budget: Nat) -> Flow:
  held_step(~fit_advance,i,s,ls,st,m,budget)

# The locals that a loop body assigns. A called function has its own.
def forgotten(code: Code, ls: Locals) -> Locals:
  match code:
    case End{}: ls
    case Step{Set{i},tail}: SetAt{i,Unknown{},forgotten(tail,ls)}
    case Step{Tee{i},tail}: SetAt{i,Unknown{},forgotten(tail,ls)}
    case Step{inst,tail}: forgotten(tail,ls)
    case Block{body,tail}: forgotten(body,forgotten(tail,ls))
    case Loop{body,tail}: forgotten(body,forgotten(tail,ls))
    case Call{i,n,body,tail}: forgotten(tail,ls)
    case IfVoid{yes,tail}: forgotten(yes,forgotten(tail,ls))
    case IfElse{yes,no,tail}: forgotten(yes,forgotten(no,forgotten(tail,ls)))
    case If32{yes,no,tail}: forgotten(yes,forgotten(no,forgotten(tail,ls)))
    case If64{yes,no,tail}: forgotten(yes,forgotten(no,forgotten(tail,ls)))

def sets_local(+local: Nat, code: Code) -> Bool:
  match code:
    case End{}: False{}
    case Step{Set{i},tail}: Bool.or(Nat.is_eq(i,local),sets_local(local,tail))
    case Step{Tee{i},tail}: Bool.or(Nat.is_eq(i,local),sets_local(local,tail))
    case Step{inst,tail}: sets_local(local,tail)
    case Block{body,tail}: Bool.or(sets_local(local,body),sets_local(local,tail))
    case Loop{body,tail}: Bool.or(sets_local(local,body),sets_local(local,tail))
    case Call{i,n,body,tail}: sets_local(local,tail)
    case IfVoid{yes,tail}: Bool.or(sets_local(local,yes),sets_local(local,tail))
    case IfElse{yes,no,tail}: Bool.or(sets_local(local,yes),Bool.or(sets_local(local,no),sets_local(local,tail)))
    case If32{yes,no,tail}: Bool.or(sets_local(local,yes),Bool.or(sets_local(local,no),sets_local(local,tail)))
    case If64{yes,no,tail}: Bool.or(sets_local(local,yes),Bool.or(sets_local(local,no),sets_local(local,tail)))

def one_visit(counter: Slot, cells: List<&2,S.Cell>) -> FillStep:
  match counter:
    case Enlarge{Next{left}}: FillRow{cells}
    case _: BadFill{}

# What one visit of the loop does. Every local that a visit assigns is
# unknown when it starts, except the counter, so all visits do the same.
def visit_result(f: Flow, +i: Nat) -> FillStep:
  match f:
    case Fork{b,l,r}: Bool.pick(FillStep,b,visit_result(l,i),visit_result(r,i))
    case Jump{1n,ls,Editing{sp,Enlarge{Filled{key,w,Nil{}}}}}: StopFill{}
    case Jump{0n,ls,Editing{sp,Enlarge{Filled{key,w,cell <> cells}}}}:
      one_visit(get(ls,i),cell <> cells)
    case _: BadFill{}

# The counter shows a visit only whether rows are left, so a visit with one
# row left stands for every visit but the last.
def visit_loop(left: Nat, +body: Code, +i: Nat, ls: Locals, key: Nat, stride: Nat, m: Nat, draft: Slot) -> FillStep:
  state : State = Editing{draft,Enlarge{Filled{key,stride,Nil{}}}}
  visit_result(drive(~held_fit,~nested,body,Run{SetAt{i,Enlarge{Here{left}},ls},EmptyStack{},state},m,0n,0n,0n),i)

def refilled(first: FillStep, last: FillStep, +length: Nat, +size: Nat, +key: Nat, ls: Locals, sp: Slot, fields: Slot) -> Flow:
  match first last:
    case FillRow{cells} StopFill{}: Jump{0n,ls,Editing{sp,Cell{key,Enlarge{Refilled{length,size,cells}},fields}}}
    case _ _: Trap{}

# The array has one column, which fills its rows.
def one_column(value: Slot) -> Bool:
  match value:
    case Inline{Rows{ptr,stride,Growable{key,Column{at,ordinal,width,Unknown{}}},xs}}:
      Bool.and(Nat.is_eq(stride,column_size(width)),Bool.and(Nat.is_eq(at,0n),Nat.is_eq(ordinal,0n)))
    case _: False{}

def fill_draft(sp: Slot, +array: Slot) -> Slot:
  match sp:
    case Enlarge{Draft{+top,+x <> +xs}}:
      complete = packed_row(array_columns(array),0n,0n,cell_count(x <> xs),stride_of(array))
      Bool.pick(Slot,complete,Enlarge{Draft{top,x <> xs}},Unknown{})
    case _: Bool.pick(Slot,one_column(array),Saved{},Unknown{})

# The loop makes one visit for every new row. The bound is the number of
# rows whose space was checked, and the base is the cursor, seen by a visit
# only as such.
def refill(counter: Slot, bound: Slot, base: Slot, +visit: Code, +i: Nat, c: Nat, b: Nat, ls: Locals, state: State, +m: Nat) -> Flow:
  match counter bound base state:
    case Flag{False{}} Enlarge{Gap{True{},+n,+t}} Enlarge{Edge{+key,+w,+at}} Editing{+sp,Cell{+owner,Enlarge{Checked{+length,+size,True{}}},+fields}}:
      +rest = forgotten(visit,ls)
      +seen : Locals = SetAt{c,Enlarge{FillBound{}},SetAt{b,Enlarge{FillBase{key,w}},rest}}
      same = Bool.and(Nat.is_eq(n,length),Bool.and(Nat.is_eq(t,size),Nat.is_eq(at,length)))
      +array = fitting_array(fields)
      +draft = fill_draft(sp,array)
      ok = Bool.and(Nat.is_eq(key,owner),Nat.is_eq(w,stride_of(array)))
      Fork{Bool.and(ok,same),
        refilled(visit_loop(1n,visit,i,seen,key,w,m,draft),visit_loop(0n,visit,i,seen,key,w,m,draft),length,size,key,rest,sp,fields),Trap{}}
    case _ _ _ _: Trap{}

def fit_loop(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match body:
    case Step{Get{+i},Step{Get{+c},Step{Ge32{},Step{BrIf{1n},Step{Get{+b},+tail}}}}}:
      +ls = ls
      +visit : Code = Step{Get{i},Step{Get{c},Step{Ge32{},Step{BrIf{1n},Step{Get{b},tail}}}}}
      Fork{Bool.or(sets_local(c,visit),sets_local(b,visit)),Trap{},refill(get(ls,i),get(ls,c),get(ls,b),visit,i,c,b,ls,state,m)}
    # A counted loop would run apart from this state and be discarded.
    case Step{Get{i},Step{Get{c},tail}}: Trap{}
    case other: loop_result(other,ls,state,first)

def as_entries(fields: Slot) -> Slot:
  match fields:
    case Cell{+off,value,rest}: Entry{off,off,viewed(shut_field(value)),as_entries(rest)}
    case _: Unknown{}

# Only scalar fields can change while they are open. No table survives
# a store to the place of its header.
def scalar_field(old: Slot, new: Slot) -> Slot:
  match old new:
    case Header{h,value} Header{_,_}: Header{h,value}
    case Header{h,value} _: Unknown{}
    case Inline{value} Inline{_}: Inline{value}
    case Inline{value} _: Unknown{}
    case _ value: value

# The array that is resized, beside scalar fields.
def fitting_field(value: Slot) -> Slot:
  match value:
    case Inline{Rows{p,w,Elastic{layout},xs}}: Inline{Rows{p,w,Growable{0n,plain_layout(layout)},xs}}
    case _: Unknown{}

def fitting_entries(fields: Slot, +at: Nat) -> Slot:
  match fields:
    case Cell{+off,+value,rest}:
      Entry{off,off,Bool.pick(Slot,Nat.is_eq(off,at),fitting_field(value),viewed(shut_field(value))),fitting_entries(rest,at)}
    case _: Unknown{}

def fitted_field(old: Slot, new: Slot) -> Slot:
  match old new:
    case Inline{Rows{p,w,layout,xs}} Inline{Rows{_,_,Growable{_,_},ys}}: Inline{Rows{p,w,layout,ys}}
    case _ _: Unknown{}

def close_fitting(fields: Slot, entries: Slot, +at: Nat) -> Slot:
  match fields entries:
    case Cell{+off,+old,rest} Entry{place,key,+new,more}:
      Cell{off,Bool.pick(Slot,Nat.is_eq(off,at),fitted_field(old,new),scalar_field(old,new)),close_fitting(rest,more,at)}
    case _ _: Unknown{}

def from_entries(fields: Slot, entries: Slot) -> Slot:
  match fields entries:
    case Cell{off,old,rest} Entry{at,key,new,more}: Cell{off,scalar_field(old,new),from_entries(rest,more)}
    case _ _: Unknown{}

# A row store names its table by the offset of the header. The number of
# rows and their layout stay as they are.
def open_cells(fields: Slot) -> Slot:
  match fields:
    case Cell{+off,Header{h,Rows{p,w,layout,xs}},rest}:
      Entry{off,off,Header{h,Rows{p,w,SliceAt{off,plain_layout(layout)},xs}},open_cells(rest)}
    case Cell{+off,Inline{Rows{p,w,layout,xs}},rest}:
      Entry{off,off,Inline{Rows{p,w,SliceAt{off,plain_layout(layout)},xs}},open_cells(rest)}
    case Cell{+off,value,rest}: Entry{off,off,viewed(value),open_cells(rest)}
    case _: Unknown{}

def cell_field(old: Slot, new: Slot) -> Slot:
  match old new:
    case Header{h,Rows{p,w,layout,xs}} Header{_,Rows{_,_,SliceAt{_,_},ys}}: Header{h,Rows{p,w,layout,ys}}
    case Header{h,Rows{p,w,layout,xs}} _: Unknown{}
    case Inline{Rows{p,w,layout,xs}} Inline{Rows{_,_,SliceAt{_,_},ys}}: Inline{Rows{p,w,layout,ys}}
    case Inline{Rows{p,w,layout,xs}} _: Unknown{}
    case old new: scalar_field(old,new)

def close_cells(fields: Slot, entries: Slot) -> Slot:
  match fields entries:
    case Cell{off,old,rest} Entry{at,key,new,more}: Cell{off,cell_field(old,new),close_cells(rest,more)}
    case _ _: Unknown{}

def rows_after(value: Slot, rows: List<&2,List<&2,Nat>>) -> Slot:
  match value:
    case Header{h,Rows{p,w,layout,xs}}: Header{h,Rows{p,w,used_row(layout),rows}}
    case Inline{Rows{p,w,layout,xs}}: Inline{Rows{p,w,used_row(layout),rows}}
    case _: Unknown{}

def rows_dropped(value: Slot, rows: List<&2,List<&2,Nat>>) -> Slot:
  match value:
    case Header{h,Rows{p,w,layout,xs}}: Header{h,Rows{p,w,layout,rows}}
    case Inline{Rows{p,w,layout,xs}}: Inline{Rows{p,w,layout,rows}}
    case _: Unknown{}

def rows_held(value: Slot) -> List<&2,List<&2,Nat>>:
  match value:
    case Header{h,Rows{p,w,layout,xs}}: xs
    case Inline{Rows{p,w,layout,xs}}: xs
    case _: Nil{}

def row_state(value: Slot, top: Nat) -> State:
  match value:
    case Header{h,Rows{p,+w,Reserved{+columns},xs}}:
      Writing{Saved{},Nil{},Nil{},0n,0n,w,Area{top,BaseLocals{},Building{w,1n,columns,columns,xs,Nil{},False{},Nil{}}}}
    case Inline{Rows{p,+w,Reserved{+columns},xs}}:
      Writing{Saved{},Nil{},Nil{},0n,0n,w,Area{top,BaseLocals{},Building{w,1n,columns,columns,xs,Nil{},False{},Nil{}}}}
    case _: Plain{Unknown{}}

# Taking the last element of a growing array of eight-byte numbers. The
# cursor of its arena is the end of the array. Code moves the cursor back
# by one element, stores the shorter length and may load the element. The
# marks refer to the array before that, so every use of them ends there.
def drop_step(i: Instr, stack: Stack, +ls: Locals, +sp: Slot, rows: List<&2,List<&2,Nat>>, stage: Slot, m: Nat, budget: Nat) -> Flow:
  match i stack rows stage:
    case Load32{4n} Push{Header{h,Pool{}},s} xs Flag{f}:
      Run{ls,Push{Ending{Intact{}},s},Linking{Plain{sp},Unknown{},xs,Flag{f}}}
    case Load32{8n} Push{Header{h,Pool{}},s} xs Flag{f}:
      Run{ls,Push{Pool{},s},Linking{Plain{sp},Unknown{},xs,Flag{f}}}
    case Load32{0n} Push{Header{h,Pool{}},s} xs Flag{f}:
      Run{ls,Push{Ending{Origin{}},s},Linking{Plain{sp},Unknown{},xs,Flag{f}}}
    # The array ends at the cursor of its arena until that cursor moves.
    case Load32{0n} Push{Pool{},s} xs Flag{False{}}:
      Run{ls,Push{Ending{Finished{}},s},Linking{Plain{sp},Unknown{},xs,Flag{False{}}}}
    case Eqz32{} Push{Ending{Intact{}},s} Nil{} Flag{f}:
      Run{ls,Push{Flag{True{}},s},Linking{Plain{sp},Unknown{},Nil{},Flag{f}}}
    case Eqz32{} Push{Ending{Intact{}},s} x <> xs Flag{f}:
      Run{ls,Push{Flag{False{}},s},Linking{Plain{sp},Unknown{},x <> xs,Flag{f}}}
    case Extend32{} Push{Ending{mark},s} xs Flag{f}:
      Run{ls,Push{Ending{mark},s},Linking{Plain{sp},Unknown{},xs,Flag{f}}}
    case Add64{} Push{Long{8n},Push{Ending{Origin{}},s}} xs Flag{f}:
      Run{ls,Push{Ending{SecondPlace{}},s},Linking{Plain{sp},Unknown{},xs,Flag{f}}}
    # There is an element, so the array ends at or after its second one.
    case Lt64{} Push{Ending{SecondPlace{}},Push{Ending{Finished{}},s}} x <> xs Flag{f}:
      Run{ls,Push{Flag{False{}},s},Linking{Plain{sp},Unknown{},x <> xs,Flag{f}}}
    case Sub32{} Push{Offset{8n},Push{Ending{Finished{}},s}} x <> xs Flag{f}:
      Run{ls,Push{Ending{Element{}},s},Linking{Plain{sp},Unknown{},x <> xs,Flag{f}}}
    case Sub32{} Push{Flag{True{}},Push{Ending{Intact{}},s}} x <> xs Flag{f}:
      Run{ls,Push{Ending{Shorter{}},s},Linking{Plain{sp},Unknown{},x <> xs,Flag{f}}}
    case Store32{0n} Push{Ending{Element{}},Push{Pool{},s}} xs Flag{False{}}:
      Run{ls,s,Linking{Plain{sp},Unknown{},xs,Flag{True{}}}}
    case Store32{4n} Push{Ending{Shorter{}},Push{Header{h,Pool{}},s}} x <> xs Flag{True{}}:
      Run{ls,s,Linking{Plain{sp},Unknown{},S.front(xs,x),Position{}}}
    # The removed element is free memory now. Its value is not known.
    case Load64{} Push{Ending{Element{}},s} xs Position{}:
      Run{ls,Push{Unknown{},s},Linking{Plain{sp},Unknown{},xs,Position{}}}
    # The state of this part does not know how much of the frame is live.
    case ReadFrame{} s xs stage: Trap{}
    case WriteFrame{} s xs stage: Trap{}
    case ReadSP{} s xs stage: Trap{}
    case WriteSP{} s xs stage: Trap{}
    # Any other access to the header or the cursor is not modeled.
    case Load32{20n} Push{Header{h,Pool{}},s} xs stage:
      Run{ls,Push{Flag{False{}},s},Linking{Plain{sp},Unknown{},xs,stage}}
    case Load32{_} Push{Header{h,Pool{}},s} xs stage: Trap{}
    case Load32{_} Push{Pool{},s} xs stage: Trap{}
    case Load64{} Push{Header{h,Pool{}},s} xs stage: Trap{}
    case op s xs stage: retain(shared_result(step_with(op,s,ls,Plain{sp},m,budget)),Unknown{},xs,stage)

def drop_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Linking{Plain{sp},Unknown{},rows,stage}: drop_step(i,s,ls,sp,rows,stage,m,budget)
    case _: Trap{}

# Whether a value is the address of the header that is being cleared.
def cleared_table(value: Slot) -> Bool:
  match value:
    case Pool{}: True{}
    case Inline{Pool{}}: True{}
    case _: False{}

def cleared_header(value: Slot) -> Bool:
  match value:
    case Header{h,Pool{}}: True{}
    case Record{r,at,fields}: cleared_table(field(fields,at))
    case _: False{}

# The start of the array, its arena and the tag of a full length. Nothing
# else of the header is known, not even the length.
def clear_load(off: Nat, ls: Locals, s: Stack, +sp: Slot, rows: List<&2,List<&2,Nat>>, stage: Slot) -> Flow:
  match off:
    case 0n: Run{ls,Push{Ending{Origin{}},s},Linking{Plain{sp},Unknown{},rows,stage}}
    case 8n: Run{ls,Push{Pool{},s},Linking{Plain{sp},Unknown{},rows,stage}}
    case 20n: Run{ls,Push{Flag{False{}},s},Linking{Plain{sp},Unknown{},rows,stage}}
    case _: Trap{}

def cleared_cursor(stage: Slot, ls: Locals, s: Stack, sp: Slot, rows: List<&2,List<&2,Nat>>) -> Flow:
  match stage:
    case Flag{True{}}: Run{ls,s,Linking{Plain{sp},Unknown{},rows,Position{}}}
    case _: Trap{}

# Removing every row of a table. Code stores the length zero and then moves
# the cursor of the arena back to the start of the array. The part cannot
# end between the two stores.
def clear_step(i: Instr, stack: Stack, +ls: Locals, +sp: Slot, +rows: List<&2,List<&2,Nat>>, +stage: Slot, +m: Nat, +budget: Nat) -> Flow:
  match i stack:
    case Load32{+off} Push{+v,+s}:
      other = retain(shared_result(step_with(Load32{off},Push{v,s},ls,Plain{sp},m,budget)),Unknown{},rows,stage)
      Bool.pick(Flow,cleared_header(v),clear_load(off,ls,s,sp,rows,stage),other)
    case Load64{} Push{+v,+s}:
      other = retain(shared_result(step_with(Load64{},Push{v,s},ls,Plain{sp},m,budget)),Unknown{},rows,stage)
      Bool.pick(Flow,cleared_header(v),Trap{},other)
    case Store32{4n} Push{Flag{False{}},Push{v,s}}:
      Bool.pick(Flow,cleared_header(v),Run{ls,s,Linking{Plain{sp},Unknown{},Nil{},Flag{True{}}}},Trap{})
    case Store32{0n} Push{Ending{Origin{}},Push{Pool{},s}}: cleared_cursor(stage,ls,s,sp,rows)
    # The state of this part does not know how much of the frame is live.
    case ReadFrame{} s: Trap{}
    case WriteFrame{} s: Trap{}
    case ReadSP{} s: Trap{}
    case WriteSP{} s: Trap{}
    case op s: retain(shared_result(step_with(op,s,ls,Plain{sp},m,budget)),Unknown{},rows,stage)

def clear_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Linking{Plain{sp},Unknown{},rows,stage}: clear_step(i,s,ls,sp,rows,stage,m,budget)
    case _: Trap{}

# Replacing one existing row as a whole. The row is built in the frame, as
# for a new row of the same table, or it is a record passed by value. One
# copy moves it to its place, and each copy needs a part of its own.
def placing_field(value: Slot) -> Slot:
  match value:
    case Header{h,Rows{p,w,layout,xs}}: Header{h,Rows{p,w,Reserved{plain_layout(layout)},xs}}
    case Inline{Rows{p,w,layout,xs}}: Inline{Rows{p,w,Reserved{plain_layout(layout)},xs}}
    case _: Unknown{}

def placing_state(+value: Slot, top: Nat) -> State:
  Linking{row_state(value,top),Unknown{},rows_held(value),Unknown{}}

# The columns fill the whole row in the order of the declaration.
def whole_row(cols: Slot, +at: Nat, +i: Nat, stride: Nat) -> Bool:
  match cols:
    case Column{off,key,w,rest}:
      Bool.and(Bool.and(Nat.is_eq(off,at),Nat.is_eq(key,i)),whole_row(rest,Nat.add(at,column_size(w)),1n+i,stride))
    case Unknown{}: Nat.is_eq(at,stride)
    case _: False{}

# The same for a row of plain numbers, which the frame held.
def placed_numbers(values: List<&2,Nat>, +i: Nat, xs: List<&2,List<&2,Nat>>, +column: Nat) -> List<&2,List<&2,Nat>>:
  match values:
    case Nil{}: xs
    case x <> rest: placed_numbers(rest,i,S.replaced(xs,i,column,x),1n+column)

def place_frame(cols: Slot, size: Nat, at: Nat, i: Nat, ls: Locals, s: Stack, st: State, xs: List<&2,List<&2,Nat>>) -> Flow:
  +size = size
  Fork{whole_row(cols,0n,0n,size),replace_row(st,size,at,i,ls,s,Unknown{},xs,Unknown{},True{}),Trap{}}

def place_given(+cols: Slot, +size: Nat, +fields: Slot, +i: Nat, ls: Locals, s: Stack, st: State, +xs: List<&2,List<&2,Nat>>) -> Flow:
  Fork{given_fits(cols,fields,0n,0n,size),
    Run{ls,s,Linking{st,Unknown{},xs,Existing{i,Rows{0n,size,Unknown{},placed_row(given_row(cols,fields),i,xs,0n)},0n}}},Trap{}}

# The same from a row that the frame keeps.
def place_held(+cols: Slot, +size: Nat, +fields: Slot, +from: Nat, +i: Nat, ls: Locals, s: Stack, st: State, +xs: List<&2,List<&2,Nat>>) -> Flow:
  Fork{held_fits(cols,fields,from,0n,0n,size),
    Run{ls,s,Linking{st,Unknown{},xs,Existing{i,Rows{0n,size,Unknown{},placed_row(given_row(cols,fields),i,xs,0n)},0n}}},Trap{}}

# After the copy no instruction of the part may look at the memory.
def beside_memory(i: Instr) -> Bool:
  match i:
    case Get{_}: True{}
    case Set{_}: True{}
    case Tee{_}: True{}
    case Br{_}: True{}
    case Drop{}: True{}
    case True32{}: True{}
    case False32{}: True{}
    case Const64{_}: True{}
    case Small32{_}: True{}
    case Add64{}: True{}
    case _: False{}

def place_op(+i: Instr, +stack: Stack, +ls: Locals, +st: State, +xs: List<&2,List<&2,Nat>>, m: Nat, budget: Nat) -> Flow:
  match i stack:
    case CopyEight{} Push{Frame{at},Push{Existing{j,Reserved{cols},0n},s}}: place_frame(cols,8n,at,j,ls,s,st,xs)
    case Copy{} Push{Small{size},Push{Frame{at},Push{Existing{j,Reserved{cols},0n},s}}}: place_frame(cols,size,at,j,ls,s,st,xs)
    case Copy{} Push{Large{size},Push{Frame{at},Push{Existing{j,Reserved{cols},0n},s}}}: place_frame(cols,size,at,j,ls,s,st,xs)
    case Copy{} Push{Small{size},Push{Record{ptr,at,Held{fields}},Push{Existing{j,Reserved{cols},0n},s}}}:
      place_held(cols,size,fields,at,j,ls,s,st,xs)
    case Copy{} Push{Large{size},Push{Record{ptr,at,Held{fields}},Push{Existing{j,Reserved{cols},0n},s}}}:
      place_held(cols,size,fields,at,j,ls,s,st,xs)
    case Copy{} Push{Small{size},Push{Record{ptr,0n,ReadOnly{fields}},Push{Existing{j,Reserved{cols},0n},s}}}:
      place_given(cols,size,fields,j,ls,s,st,xs)
    case Copy{} Push{Large{size},Push{Record{ptr,0n,ReadOnly{fields}},Push{Existing{j,Reserved{cols},0n},s}}}:
      place_given(cols,size,fields,j,ls,s,st,xs)
    # Only the open table is marked as reserved. A row of another one is
    # read from the record, which can't change before this part closes.
    case Add32{} Push{at,Push{RowBase{base,stride,Reserved{cols},rows},s}}:
      link_step(Add32{},Push{at,Push{RowBase{base,stride,Reserved{cols},rows},s}},ls,st,Unknown{},xs,Unknown{},m,budget)
    case Add32{} Push{at,Push{RowBase{base,stride,cols,rows},s}}:
      retain(step_with(Add32{},Push{at,Push{RowBase{base,stride,cols,rows},s}},ls,st,m,budget),Unknown{},xs,Unknown{})
    # Beside another number, a length that was read is a number too.
    case op Push{SavedLength{n,j},Push{Long{x},s}}:
      link_step(op,Push{Long{n},Push{Long{x},s}},ls,st,Unknown{},xs,Unknown{},m,budget)
    case op Push{Long{x},Push{SavedLength{n,j},s}}:
      link_step(op,Push{Long{x},Push{Long{n},s}},ls,st,Unknown{},xs,Unknown{},m,budget)
    case op s: link_step(op,s,ls,st,Unknown{},xs,Unknown{},m,budget)

def place_step(edit: Slot, +i: Instr, s: Stack, ls: Locals, st: State, +xs: List<&2,List<&2,Nat>>, m: Nat, budget: Nat) -> Flow:
  match edit:
    case Unknown{}: place_op(i,s,ls,st,xs,m,budget)
    case +change: Bool.pick(Flow,beside_memory(i),retain(step_with(i,s,ls,st,m,budget),Unknown{},xs,change),Trap{})

def place_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Linking{st,Unknown{},rows,edit}: place_step(edit,i,s,ls,st,rows,m,budget)
    case _: Trap{}

# The row lies at one place of the frame that is still open. No other
# store to the frame fits beside the copy.
def hold_row(+at: Nat, +n: Nat, +stride: Nat, data: Slot, ls: Locals, s: Stack, sp: Slot, +top: Nat) -> Flow:
  Fork{Bool.and(Nat.is_eq(n,stride),Nat.is_le(Nat.add(at,n),top)),
    Run{ls,s,Copying{sp,top,Cell{at,RowData{stride,data},Unknown{}}}},Trap{}}

# A number as a column of a row holds it, by the bytes of the store.
def kept_number(v: Slot, size: Nat) -> Slot:
  match v size:
    case Long{x} 8n: Long{x}
    case Offset{x} 4n: Full32{B.low(32n,x)}
    case Full32{x} 4n: Full32{x}
    case Small{x} 4n: Full32{B.low(32n,x)}
    case Flag{b} 1n: Flag{b}
    # Minus one.
    case Limit{True{},0n} 8n: Limit{True{},0n}
    case AllOnes32{} 4n: AllOnes32{}
    case _ _: Unknown{}

def kept_size(v: Slot) -> Nat:
  match v:
    case Long{x}: 8n
    case Limit{True{},0n}: 8n
    case Full32{x}: 4n
    case AllOnes32{}: 4n
    case Half{x}: 2n
    case Small{x}: 1n
    case Flag{b}: 1n
    case _: 0n

# The bytes of a record whose fields follow each other without a gap. Zero
# is the size of no copy, so it refuses all others.
def packed_size(cells: Slot, +at: Nat) -> Nat:
  match cells:
    case Cell{place,+value,rest}:
      Bool.pick(Nat,Bool.and(Nat.is_eq(place,at),Nat.is_lt(0n,kept_size(value))),packed_size(rest,Nat.add(at,kept_size(value))),0n)
    case Unknown{}: at
    case _: 0n

# A store into the row that the frame keeps. It hits one whole column with
# its width, or else it adds the column that follows the ones so far. A row
# that is built this way has no gap, and `stride` counts its bytes.
def kept_change(cells: Slot, +off: Nat, +v: Slot) -> Slot:
  match cells:
    case Cell{+at,+old,+rest}:
      Bool.pick(Slot,Nat.is_eq(at,off),
        Bool.pick(Slot,Nat.is_eq(kept_size(old),kept_size(v)),Cell{at,v,rest},Unknown{}),
        Cell{at,old,kept_change(rest,off,v)})
    case _: Cell{off,v,Unknown{}}

def kept_has(cells: Slot, +off: Nat, +size: Nat) -> Bool:
  match cells:
    case Cell{at,old,rest}: Bool.or(Bool.and(Nat.is_eq(at,off),Nat.is_eq(kept_size(old),size)),kept_has(rest,off,size))
    case _: False{}

def kept_store(+to: Nat, +size: Nat, +v: Slot, state: State, ls: Locals, s: Stack) -> Flow:
  match state:
    case Copying{sp,+top,Unknown{}}:
      Fork{Bool.and(Nat.is_eq(kept_size(v),size),Nat.is_le(Nat.add(to,size),top)),
        Run{ls,s,Copying{sp,top,Cell{to,RowData{size,Cell{0n,v,Unknown{}}},Unknown{}}}},Trap{}}
    case Copying{sp,+top,Cell{+at,RowData{+stride,+data},Unknown{}}}:
      +off = Nat.sub(to,at)
      +old = Bool.and(Nat.is_le(at,to),kept_has(data,off,size))
      +next = Nat.is_eq(to,Nat.add(at,stride))
      fits = Bool.and(Nat.is_eq(kept_size(v),size),Nat.is_le(Nat.add(to,size),top))
      width = Bool.pick(Nat,old,stride,Nat.add(stride,size))
      Fork{Bool.and(fits,Bool.or(old,next)),
        Run{ls,s,Copying{sp,top,Cell{at,RowData{width,kept_change(data,off,v)},Unknown{}}}},Trap{}}
    case _: Trap{}

# The copy with the offsets of the frame.
def held_cells(data: Slot, +at: Nat) -> Slot:
  match data:
    case Cell{off,value,rest}: Cell{Nat.add(at,off),value,held_cells(rest,at)}
    case _: Unknown{}

# Only a complete four-byte column of the copy supplies a word. Addresses
# before the row must not become offset zero by natural subtraction.
def held32(+at: Nat, +base: Nat, stride: Nat, data: Slot) -> Slot:
  +offset = Nat.sub(at,base)
  +value = field(data,offset)
  fits = Bool.and(Nat.is_le(base,at),Nat.is_le(Nat.add(offset,4n),stride))
  Bool.pick(Slot,Bool.and(fits,Nat.is_eq(kept_size(value),4n)),value,Unknown{})

# A numeric byte can replace an existing byte of the copy. It cannot
# create a new column or turn part of a wider column into a byte.
def held_byte(old: Slot, x: Nat) -> Slot:
  match old:
    case Small{_}: Small{B.low(8n,x)}
    case _: Unknown{}

def hold_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match i s state:
    case Load32{off} Push{Frame{at},t} Copying{sp,top,Cell{+base,RowData{+stride,+data},Unknown{}}}:
      current : State = Copying{sp,top,Cell{base,RowData{stride,data},Unknown{}}}
      push(held32(Nat.add(at,off),base,stride,data),ls,t,current)
    case StoreByte{} Push{Small{x},Push{Frame{+at},t}} Copying{sp,top,Cell{+base,RowData{stride,+data},Unknown{}}}:
      current : State = Copying{sp,top,Cell{base,RowData{stride,data},Unknown{}}}
      kept_store(at,1n,held_byte(field(data,Nat.sub(at,base)),x),current,ls,t)
    case Store64{} Push{v,Push{Frame{at},t}} state: kept_store(at,8n,kept_number(v,8n),state,ls,t)
    case Store32{off} Push{v,Push{Frame{at},t}} state: kept_store(Nat.add(at,off),4n,kept_number(v,4n),state,ls,t)
    case StoreByte{} Push{v,Push{Frame{at},t}} state: kept_store(at,1n,kept_number(v,1n),state,ls,t)
    case StoreField{True{},off} Push{v,Push{Frame{at},t}} state: kept_store(Nat.add(at,number(off)),8n,kept_number(v,8n),state,ls,t)
    case StoreField{False{},off} Push{v,Push{Frame{at},t}} state: kept_store(Nat.add(at,number(off)),1n,kept_number(v,1n),state,ls,t)
    case Copy{} Push{Small{n},Push{Record{ptr,0n,RowData{stride,data}},Push{Frame{at},t}}} Copying{sp,top,Unknown{}}:
      hold_row(at,n,stride,data,ls,t,sp,top)
    case Copy{} Push{Large{n},Push{Record{ptr,0n,RowData{stride,data}},Push{Frame{at},t}}} Copying{sp,top,Unknown{}}:
      hold_row(at,n,stride,data,ls,t,sp,top)
    case Copy{} Push{Small{n},Push{Record{ptr,0n,ReadOnly{RowData{stride,data}}},Push{Frame{at},t}}} Copying{sp,top,Unknown{}}:
      hold_row(at,n,stride,data,ls,t,sp,top)
    case Copy{} Push{Large{n},Push{Record{ptr,0n,ReadOnly{RowData{stride,data}}},Push{Frame{at},t}}} Copying{sp,top,Unknown{}}:
      hold_row(at,n,stride,data,ls,t,sp,top)
    case CopyEight{} Push{Record{ptr,0n,ReadOnly{RowData{stride,data}}},Push{Frame{at},t}} Copying{sp,top,Unknown{}}:
      hold_row(at,8n,stride,data,ls,t,sp,top)
    # A row that the caller passes by value.
    case Copy{} Push{Small{n},Push{Record{ptr,0n,ReadOnly{+data}},Push{Frame{at},t}}} Copying{sp,top,Unknown{}}:
      hold_row(at,n,packed_size(data,0n),data,ls,t,sp,top)
    case Copy{} Push{Large{n},Push{Record{ptr,0n,ReadOnly{+data}},Push{Frame{at},t}}} Copying{sp,top,Unknown{}}:
      hold_row(at,n,packed_size(data,0n),data,ls,t,sp,top)
    # A packed record copied just after the row's first i64. The saved
    # frame holds exactly that word. Check all remaining bytes together.
    case Copy{} Push{Small{1n+n},Push{Record{ptr,0n,ReadOnly{+data}},Push{Frame{8n},t}}} Copying{Saved{},top,Cell{0n,RowData{8n,Cell{0n,Long{x},Unknown{}}},Unknown{}}}:
      hold_row(0n,Nat.add(8n,1n+n),Nat.add(8n,packed_size(data,0n)),
        Cell{0n,Long{x},held_cells(data,8n)},ls,t,Saved{},top)
    case CopyEight{} Push{Record{ptr,0n,RowData{stride,data}},Push{Frame{at},t}} Copying{sp,top,Unknown{}}:
      hold_row(at,8n,stride,data,ls,t,sp,top)
    case i s state: advance_step(i,s,ls,state,m,budget)

# An address into the frame that isn't above the copy becomes one that only
# reads the copy, and it keeps the place where the copy ends. Nothing lowers
# the others, see held_step.
def held_slot(v: Slot, +at: Nat, +end: Nat, +data: Slot) -> Slot:
  match v:
    case Frame{+a}: Bool.pick(Slot,Nat.is_le(end,a),Frame{a},Record{end,a,Held{held_cells(data,at)}})
    case other: other

def held_locals(ls: Locals, +at: Nat, +end: Nat, +data: Slot) -> Locals:
  match ls:
    case SetAt{i,v,old}: SetAt{i,held_slot(v,at,end,data),held_locals(old,at,end,data)}
    case VariablesAt{places,v,old}: VariablesAt{places,held_slot(v,at,end,data),held_locals(old,at,end,data)}
    case other: other

def frameless_slot(v: Slot) -> Slot:
  match v:
    case Frame{a}: Unknown{}
    case other: other

def frameless_stack(s: Stack) -> Stack:
  match s:
    case Push{v,rest}: Push{frameless_slot(v),frameless_stack(rest)}
    case EmptyStack{}: EmptyStack{}

# Whether neither the code nor a function that it calls asks for the stack
# pointer. Such code only knows the frame addresses that it is given. The
# body of a function with its own proof is not here, only how much stack it uses.
def frameless(code: Code) -> Bool:
  match code:
    case End{}: True{}
    case Step{ReadFrame{},tail}: False{}
    case Step{Known{places,shape,slot,Needed{at,keys,rows,k,use}},tail}: Bool.and(Nat.is_eq(use,0n),frameless(tail))
    case Step{inst,tail}: frameless(tail)
    case Block{body,tail}: Bool.and(frameless(body),frameless(tail))
    case Loop{body,tail}: Bool.and(frameless(body),frameless(tail))
    case Call{i,n,body,tail}: Bool.and(frameless(body),frameless(tail))
    case IfVoid{yes,tail}: Bool.and(frameless(yes),frameless(tail))
    case IfElse{yes,no,tail}: Bool.and(frameless(yes),Bool.and(frameless(no),frameless(tail)))
    case If32{yes,no,tail}: Bool.and(frameless(yes),Bool.and(frameless(no),frameless(tail)))
    case If64{yes,no,tail}: Bool.and(frameless(yes),Bool.and(frameless(no),frameless(tail)))

# A read-only function can build one growing array of its own. The array
# lies in a channel of the data stack, its header in the stack frame. No
# other memory of the run can lie there, because the channel was free. The
# record state of the pair keeps the elements, the phase of a push and the
# address of the header, the other state is that of the function.
#
# A channel ends when its memory is full, and memory can fail to grow. Both
# stop the program. The rules assume that neither happens, like the page
# check of a stack frame. A push only appends, so the elements in an earlier
# read of the header stay valid while the array is open.
def work_state(+part: ListPart, rows: List<&2,List<&2,Nat>>, pushes: Nat, home: Slot, base: State) -> State:
  Stores{Revising{Listed{part},rows,pushes,home},base}

def opened_list(+count: Nat, +size: Nat, +block: Nat, home: Slot, copied: Slot, ls: Locals, base: State) -> Flow:
  match home copied base:
    case Frame{+at} Frame{+same} Copying{sp,+top,fields}:
      locals : Locals = SetAt{size,Listed{ListInitial{}},SetAt{block,Listed{ListStart{}},ls}}
      Bool.pick(Flow,Bool.and(Nat.is_eq(at,same),room(at,24n,top)),
        Run{locals,EmptyStack{},work_state(ListSetUp{count},Nil{},0n,Frame{at},Copying{sp,top,fields})},Trap{})
    case _ _ _: Trap{}

def ready_list(home: Slot, header: Slot, size: Slot, block: Slot, count: Nat, ls: Locals, base: State) -> Flow:
  match home header size block:
    case Frame{+at} Frame{+same} Listed{ListInitial{}} Listed{ListStart{}}:
      Bool.pick(Flow,Nat.is_eq(at,same),Run{ls,EmptyStack{},work_state(ListOpen{count},Nil{},0n,Frame{at},base)},Trap{})
    case _ _ _ _: Trap{}

# The packed length and address of the elements between two pushes.
def work_rows(xs: List<&2,List<&2,Nat>>) -> Slot:
  Rows{0n,8n,Column{0n,0n,Word{},Unknown{}},xs}

def work_home(home: Slot, at: Nat) -> Bool:
  match home:
    case Frame{n}: Nat.is_eq(n,at)
    case _: False{}

def work_header(i: Instr, mine: Bool, ls: Locals, s: Stack, +part: ListPart, +xs: List<&2,List<&2,Nat>>, +pushes: Nat,
                home: Slot, base: State) -> Flow:
  match i mine part:
    case Load32{20n} True{} part: Run{ls,Push{Flag{False{}},s},work_state(part,xs,pushes,home,base)}
    case Load32{8n} True{} part: Run{ls,Push{Listed{ListBlock{}},s},work_state(part,xs,pushes,home,base)}
    case Load32{4n} True{} ListOpen{0n}: Run{ls,Push{Listed{ListTotal{pushes}},s},work_state(ListOpen{0n},xs,pushes,home,base)}
    case Load64{} True{} ListOpen{0n}: Run{ls,Push{work_rows(xs),s},work_state(ListOpen{0n},xs,pushes,home,base)}
    case _ _ _: Trap{}

# The cursor moves past the element. For a literal the length already
# includes it.
def work_moved(part: ListPart, same: Bool, ls: Locals, s: Stack, xs: List<&2,List<&2,Nat>>, pushes: Nat,
               home: Slot, base: State) -> Flow:
  match part same:
    case ListStored{0n,x} True{}: Run{ls,s,work_state(ListCounted{x},xs,pushes,home,base)}
    case ListStored{1n+k,x} True{}:
      Run{ls,s,work_state(ListOpen{k},S.extend_cells(xs,S.Scalar{x} <> Nil{}),1n+pushes,home,base)}
    case _ _: Trap{}

def work_longer(part: ListPart, mine: Bool, same: Bool, ls: Locals, s: Stack, xs: List<&2,List<&2,Nat>>, pushes: Nat,
                home: Slot, base: State) -> Flow:
  match part mine same:
    case ListCounted{x} True{} True{}:
      Run{ls,s,work_state(ListOpen{0n},S.extend_cells(xs,S.Scalar{x} <> Nil{}),1n+pushes,home,base)}
    case _ _ _: Trap{}

def work_element(part: ListPart, same: Bool, x: Nat, ls: Locals, s: Stack, xs: List<&2,List<&2,Nat>>, pushes: Nat,
                 home: Slot, base: State) -> Flow:
  match part same:
    case ListOpen{k} True{}: Run{ls,s,work_state(ListStored{k,x},xs,pushes,home,base)}
    case _ _: Trap{}

def work_close(part: ListPart, xs: List<&2,List<&2,Nat>>, ls: Locals, base: State) -> Flow:
  match part:
    case ListBefore{}: Run{ls,EmptyStack{},work_state(ListBefore{},xs,0n,Unknown{},base)}
    case ListOpen{0n}: Run{ls,EmptyStack{},work_state(ListClosed{},Nil{},0n,Unknown{},base)}
    case ListClosed{}: Run{ls,EmptyStack{},work_state(ListClosed{},Nil{},0n,Unknown{},base)}
    case _: Trap{}

# Nothing else may write memory. The frame stays as it is while the array is
# open. Afterwards an old address could lead into the free channel, so there
# is no further access to memory.
def is_load(i: Instr) -> Bool:
  match i:
    case Load8{}: True{}
    case LoadS8{}: True{}
    case LoadS16{}: True{}
    case LoadU16{}: True{}
    case LoadPair{}: True{}
    case Load32{_}: True{}
    case Load64{}: True{}
    case LoadField{_,_}: True{}
    case LoadBytes64{}: True{}
    case _: False{}

def work_allows(+i: Instr, part: ListPart) -> Bool:
  match i part:
    case ReadFrame{} ListBefore{}: True{}
    case WriteFrame{} ListBefore{}: True{}
    case ReadFrame{} ListClosed{}: True{}
    case WriteFrame{} ListClosed{}: True{}
    case op ListClosed{}: Bool.and(Bool.not(is_load(op)),reads_only(Step{op,End{}}))
    case op _: reads_only(Step{op,End{}})

def work_step(+i: Instr, +s: Stack, +ls: Locals, +part: ListPart, +xs: List<&2,List<&2,Nat>>, +pushes: Nat,
              +home: Slot, +base: State, +m: Nat, +budget: Nat) -> Flow:
  match i s part:
    case ReadChannels{} t ListBefore{}: Run{ls,Push{Listed{ListChannels{}},t},work_state(part,xs,pushes,home,base)}
    case ReadChannels{} t _: Trap{}
    case WriteChannels{} Push{Listed{ListChannels{}},EmptyStack{}} part: work_close(part,xs,ls,base)
    case OpenList{copy,header,block,low,size,none,count,line,a,b,c} EmptyStack{} ListBefore{}:
      old : Locals = SetAt{none,Unknown{},SetAt{low,Unknown{},ls}}
      opened_list(count,size,block,get(ls,header),get(ls,copy),old,base)
    case ListReady{header,size,block} EmptyStack{} ListSetUp{count}:
      ready_list(home,get(ls,header),get(ls,size),get(ls,block),count,ls,base)
    case Load32{0n} Push{Listed{ListBlock{}},t} ListOpen{k}: Run{ls,Push{Listed{ListCursor{pushes}},t},work_state(part,xs,pushes,home,base)}
    case Load32{8n} Push{Listed{ListBlock{}},t} ListOpen{k}: Run{ls,Push{Listed{ListLowEdge{}},t},work_state(part,xs,pushes,home,base)}
    case Lt32{} Push{Listed{ListLowEdge{}},Push{Listed{ListCursor{_}},t}} _: Run{ls,Push{Flag{False{}},t},work_state(part,xs,pushes,home,base)}
    case Gt32{} Push{Listed{ListBlock{}},Push{Listed{ListCursor{_}},t}} _: Run{ls,Push{Flag{False{}},t},work_state(part,xs,pushes,home,base)}
    case Sub32{} Push{Listed{ListCursor{n}},Push{Listed{ListBlock{}},t}} _: Run{ls,Push{Listed{ListSpace{n}},t},work_state(part,xs,pushes,home,base)}
    case Extend32{} Push{Listed{ListSpace{n}},t} _: Run{ls,Push{Listed{ListSpace{n}},t},work_state(part,xs,pushes,home,base)}
    case Gt64{} Push{Listed{ListSpace{n}},Push{Long{8n},t}} _: Run{ls,Push{Flag{False{}},t},work_state(part,xs,pushes,home,base)}
    case Add32{} Push{Offset{8n},Push{Listed{ListCursor{n}},t}} _: Run{ls,Push{Listed{ListBeyond{n}},t},work_state(part,xs,pushes,home,base)}
    case Gt32{} Push{Capacity{},Push{Listed{ListBeyond{_}},t}} _: Run{ls,Push{Flag{False{}},t},work_state(part,xs,pushes,home,base)}
    case Add32{} Push{Flag{True{}},Push{Listed{ListTotal{n}},t}} _: Run{ls,Push{Listed{ListLonger{n}},t},work_state(part,xs,pushes,home,base)}
    case Store64{} Push{Long{x},Push{Listed{ListCursor{n}},t}} part:
      work_element(part,Nat.is_eq(n,pushes),x,ls,t,xs,pushes,home,base)
    case Store64{} Push{Extended{x},Push{Listed{ListCursor{n}},t}} part:
      work_element(part,Nat.is_eq(n,pushes),x,ls,t,xs,pushes,home,base)
    case Store32{0n} Push{Listed{ListBeyond{n}},Push{Listed{ListBlock{}},t}} part:
      work_moved(part,Nat.is_eq(n,pushes),ls,t,xs,pushes,home,base)
    case Store32{4n} Push{Listed{ListLonger{n}},Push{Frame{at},t}} part:
      work_longer(part,work_home(home,at),Nat.is_eq(n,pushes),ls,t,xs,pushes,home,base)
    case op Push{Frame{at},t} part:
      Bool.pick(Flow,is_load(op),work_header(op,work_home(home,at),ls,t,part,xs,pushes,home,base),
        Bool.pick(Flow,work_allows(op,part),beside(Revising{Listed{part},xs,pushes,home},advance_step(op,Push{Frame{at},t},ls,base,m,budget)),Trap{}))
    case op stack part:
      Bool.pick(Flow,work_allows(op,part),beside(Revising{Listed{part},xs,pushes,home},advance_step(op,stack,ls,base,m,budget)),Trap{})

# One empty text in a 24-byte frame. Its bytes live in a fresh channel,
# disjoint from every input. An append must fit the channel and its length
# must fit a u32. Encode.append_text checks both tests, the byte stride,
# the copy from the same view and both publications. No other instruction
# can write the text. Keep the revision with every read of the header.
def text_state(buffer: S.Value, version: Nat, base: State) -> State:
  work_state(TextOpen{buffer},Nil{},version,Frame{0n},base)

def append_view(home: Slot, +value: Slot, view: Nat, length: Nat, word: Nat, size: Nat, block: Nat, low: Nat, after: Nat,
                buffer: S.Value, version: Nat, ls: Locals, base: State) -> Flow:
  piece = S.part(result(Push{value,EmptyStack{}}))
  # All scratch locals have changed. None of their old contents can
  # serve as a pointer, a length or a token after the copy.
  saved : Locals = SetAt{view,value,ls}
  temps : Locals = SetAt{word,Unknown{},SetAt{length,Unknown{},SetAt{size,Unknown{},saved}}}
  end : Locals = SetAt{block,Unknown{},SetAt{low,Unknown{},SetAt{after,Unknown{},temps}}}
  Bool.pick(Flow,work_home(home,0n),Run{end,EmptyStack{},text_state(S.apply(~S.splice,buffer,piece),1n+version,base)},Trap{})

def text_size(value: S.Value, ls: Locals, s: Stack, st: State) -> Flow:
  match value:
    case S.Good{S.Word{n}}: Run{ls,Push{Long{n},s},st}
    case _: Trap{}

def text_instr(+i: Instr,+s: Stack,+ls: Locals,+buffer: S.Value,+version: Nat,+base: State,
               m: Nat,budget: Nat,saved: State,st: State) -> Flow:
  match i s:
    case AppendText{32n,+view,h,length,word,size,block,low,after,line,segment,memory,full} EmptyStack{}:
      append_view(get(ls,h),get(ls,view),view,length,word,size,block,low,after,buffer,version,ls,base)
    case AppendText{34n,view,h,length,word,size,block,low,after,line,segment,memory,full} Push{value,EmptyStack{}}:
      append_view(get(ls,h),value,view,length,word,size,block,low,after,buffer,version,ls,base)
    case AppendText{_,_,_,_,_,_,_,_,_,_,_,_,_} _: Trap{}
    case Load32{20n} Push{Frame{0n},t}: Run{ls,Push{Flag{False{}},t},st}
    case Load32{4n} Push{Frame{0n},t}: Run{ls,Push{Listed{TextLength{version}},t},st}
    case Extend32{} Push{Listed{TextLength{when}},t}:
      Bool.pick(Flow,Nat.is_eq(when,version),text_size(S.length(S.argument(buffer)),ls,t,st),Trap{})
    case Load64{} Push{Frame{0n},t}: Run{ls,Push{Listed{TextView{version}},t},st}
    case ReadChannels{} t: Run{ls,Push{Listed{TextLive{}},t},st}
    case WriteChannels{} Push{Listed{TextLive{}},t}: Run{ls,t,st}
    case WriteChannels{} _: Trap{}
    case DeadCall{target} Push{Listed{TextView{when}},Push{token,Push{Record{ptr,0n,cells},EmptyStack{}}}}:
      pair = S.apply(~S.pair,scalar(token),S.argument(buffer))
      from : S.Value = S.Good{S.Pair{S.Word{report_target(target)},S.Word{ptr}}}
      event = S.apply(~S.pair,from,S.apply(~S.pair,pair,S.bit(True{})))
      Bool.pick(Flow,Nat.is_eq(when,version),Run{ls,EmptyStack{},FinalAppend{Listed{TextLive{}},24n,event}},Trap{})
    case DeadCall{_} _: Trap{}
    case +op stack: Bool.pick(Flow,reads_only(Step{op,End{}}),beside(saved,advance_step(op,stack,ls,base,m,budget)),Trap{})

def text_action(+i: Instr, +s: Stack, +ls: Locals, +buffer: S.Value, +version: Nat, +base: State, m: Nat, budget: Nat) -> Flow:
  +saved : State = Revising{Listed{TextOpen{buffer}},Nil{},version,Frame{0n}}
  text_instr(i,s,ls,buffer,version,base,m,budget,saved,Stores{saved,base})

# The report itself has no proof. After it only the saved channel count
# and stack pointer can be restored. The body cannot use the text again.
def text_exit(i: Instr,s: Stack,ls: Locals,part: ListPart,event: S.Value) -> Flow:
  match i s part:
    case WriteChannels{} Push{Listed{ListChannels{}},EmptyStack{}} _:
      Run{ls,EmptyStack{},FinalAppend{Listed{ListClosed{}},24n,event}}
    case WriteFrame{} Push{Frame{0n},EmptyStack{}} ListClosed{}:
      Run{ls,EmptyStack{},FinalAppend{Saved{},0n,event}}
    case op stack phase: report_exit(op,stack,ls,Listed{phase},24n,event)

def text_step(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Stores{Revising{Listed{ListBefore{}},Nil{},0n,Unknown{}},base}:
      work_step(i,s,ls,ListBefore{},Nil{},0n,Unknown{},base,m,budget)
    case Stores{Revising{Listed{ListSetUp{0n}},Nil{},0n,Frame{0n}},Copying{Saved{},24n,Unknown{}}}:
      work_step(i,s,ls,ListSetUp{0n},Nil{},0n,Frame{0n},Copying{Saved{},24n,Unknown{}},m,budget)
    case Stores{Revising{Listed{ListOpen{0n}},Nil{},0n,Frame{0n}},base}:
      text_action(i,s,ls,S.buffer(Nil{}),0n,base,m,budget)
    case Stores{Revising{Listed{TextOpen{buffer}},Nil{},version,Frame{0n}},base}:
      text_action(i,s,ls,buffer,version,base,m,budget)
    case FinalAppend{Listed{phase},24n,event}: text_exit(i,s,ls,phase,event)
    case _: Trap{}

# The only loops are in runtime helpers that return on the first pass.
def text_loop(body: Code,ls: Locals,state: State,first: Flow,m: Nat,limit: Nat) -> Flow:
  once(first)

def text_call(body: Code,arity: Nat,stack: Stack,state: State,ls: Locals,m: Nat,normal: Flow) -> Flow:
  match state:
    case FinalAppend{_,_,_}: Trap{}
    case _: normal

def run_text_report(+code: Code, +ls: Locals, m: Nat, target: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},work_state(ListBefore{},Nil{},0n,Unknown{},Plain{Saved{}})}
  after = dispatch(~text_step,~text_loop,~text_call,code,start,m,10n,10n,allowance(code))
  report_result(get(ls,0n),after,target)

# In a rebuild, keep the old table until the code has copied it into
# a fresh local array. The list setup and the tests of the control block
# use the same rules as a local push. Every write is checked here.
def rebuild_list(origin: Slot, f: Flow) -> Flow:
  match f:
    case Run{ls,s,Stores{Revising{Listed{part},Nil{},0n,Frame{0n}},base}}:
      Run{ls,s,Stores{Editing{Listed{Rebuild{Opening{part}}},origin},base}}
    case Jump{d,ls,Stores{Revising{Listed{part},Nil{},0n,Frame{0n}},base}}:
      Jump{d,ls,Stores{Editing{Listed{Rebuild{Opening{part}}},origin},base}}
    case Fork{b,yes,no}:
      +origin = origin
      Fork{b,rebuild_list(origin,yes),rebuild_list(origin,no)}
    case _: Trap{}

# The local channel header occupies 24 bytes, then one row for the
# scan and one for the fill. The only layouts here have three fields.
def rebuild_frame(width: Nat) -> Nat:
  match width:
    case 12n: 48n
    case 16n: 56n
    case _: 0n

def snapshot_stride(header: Slot) -> Nat:
  match header:
    case Inline{Rows{p,width,Elastic{columns},rows}}: width
    case _: 0n

def original_stride(origin: Slot) -> Nat:
  match origin:
    case Record{r,at,fields}: snapshot_stride(field(fields,at))
    case Rows{p,width,layout,rows}: width
    case _: 0n

def correct_frame(width: Nat, size: Nat) -> Bool:
  +n = rebuild_frame(width)
  Bool.and(Nat.is_gt(n,0n),Nat.is_eq(n,size))

def copy_stride(origin: Slot, width: Nat) -> Bool:
  +stride = original_stride(origin)
  Bool.and(Nat.is_gt(rebuild_frame(stride),0n),Nat.is_eq(width,stride))

# Only the high half of the inline header is a row count. The other
# operand and the comparison itself use the ordinary i64 rules.
def reserve_compare(header: Slot, right: Slot, t: Stack, ls: Locals,
                   saved: State, base: State, m: Nat, budget: Nat) -> Flow:
  match header:
    case Inline{Rows{p,16n,Elastic{columns},rows}}:
      beside(saved,advance_step(GtS64{},Push{right,Push{Long{S.rows(rows)},t}},ls,base,m,budget))
    case _: Trap{}

def snapshot_append(i: Instr, s: Stack, part: ListPart, +ls: Locals, +origin: Slot, +base: State,
                m: Nat, budget: Nat, saved: State, st: State) -> Flow:
  match i s part:
    case ReadChannels{} t ListBefore{}: Run{ls,Push{Listed{ListChannels{}},t},st}
    case ReadChannels{} t _: Trap{}
    # A reserve may return before opening the channel. The only possible
    # stores so far were the frame prologue. Release the saved channel
    # count, keep every original field and still require frame restoration.
    case WriteChannels{} Push{Listed{ListChannels{}},EmptyStack{}} ListBefore{}:
      match origin base:
        case Record{r,at,fields} Copying{Saved{},56n,Unknown{}}:
          Run{ls,EmptyStack{},Stores{Editing{Listed{Rebuild{Released{}}},Unknown{}},Editing{Saved{},open_cells(fields)}}}
        case _ _: Trap{}
    case WriteChannels{} t _: Trap{}
    case GtS64{} Push{right,Push{Listed{Rebuild{OriginalSize{}}},t}} ListBefore{}:
      match origin:
        case Record{r,at,fields}: reserve_compare(field(fields,at),right,t,ls,saved,base,m,budget)
        case _: Trap{}
    case OpenList{copy,header,block,low,size,none,0n,line,a,b,c} EmptyStack{} ListBefore{}:
      match base:
        case Copying{Saved{},+frame,Unknown{}}:
          old : Locals = SetAt{none,Unknown{},SetAt{low,Unknown{},ls}}
          reserved = correct_frame(original_stride(origin),frame)
          Bool.pick(Flow,reserved,
            rebuild_list(origin,opened_list(0n,size,block,get(ls,header),get(ls,copy),old,Copying{Saved{},frame,Unknown{}})),Trap{})
        case _: Trap{}
    case ListReady{header,size,block} EmptyStack{} ListSetUp{0n}:
      rebuild_list(origin,ready_list(Frame{0n},get(ls,header),get(ls,size),get(ls,block),0n,ls,base))
    case Shr64{} Push{Long{32n},Push{Listed{Rebuild{OriginalHeader{}}},t}} _: Run{ls,Push{Listed{Rebuild{OriginalSize{}}},t},st}
    case Wrap64{} Push{Listed{Rebuild{OriginalHeader{}}},t} _: Run{ls,Push{Listed{Rebuild{OriginalBase{}}},t},st}
    case Wrap64{} Push{Listed{Rebuild{OriginalSize{}}},t} _: Run{ls,Push{Listed{Rebuild{OriginalSize32{}}},t},st}
    case Extend32{} Push{Listed{Rebuild{OriginalSize32{}}},t} _: Run{ls,Push{Listed{Rebuild{OriginalSize{}}},t},st}
    case Extend32{} Push{Listed{ListTotal{0n}},t} _: Run{ls,Push{Listed{Rebuild{EmptyLength{}}},t},st}
    case Add64{} Push{Listed{Rebuild{OriginalSize{}}},Push{Listed{Rebuild{EmptyLength{}}},t}} _: Run{ls,Push{Listed{Rebuild{CopySize{}}},t},st}
    case Gt64{} Push{Limit{False{},32n},Push{Listed{Rebuild{CopySize{}}},t}} _: Run{ls,Push{Flag{False{}},t},st}
    case Wrap64{} Push{Listed{Rebuild{CopySize{}}},t} _: Run{ls,Push{Listed{Rebuild{CopySize32{}}},t},st}
    case Mul64{} Push{Long{width},Push{Listed{Rebuild{OriginalSize{}}},t}} _:
      Bool.pick(Flow,copy_stride(origin,width),Run{ls,Push{Listed{Rebuild{CopyBytes{}}},t},st},Trap{})
    case Gt64{} Push{Listed{ListSpace{0n}},Push{Listed{Rebuild{CopyBytes{}}},t}} _: Run{ls,Push{Flag{False{}},t},st}
    # work_step assumes space for an eight-byte push. A copy can
    # instead be empty, so only the exact byte count is justified.
    case Gt64{} Push{Listed{ListSpace{_}},_} _: Trap{}
    case Wrap64{} Push{Listed{Rebuild{CopyBytes{}}},t} _: Run{ls,Push{Listed{Rebuild{CopyBytes32{}}},t},st}
    case Add32{} Push{Listed{Rebuild{CopyBytes32{}}},Push{Listed{ListCursor{0n}},t}} _: Run{ls,Push{Listed{Rebuild{CopyEnd{}}},t},st}
    case Gt32{} Push{Capacity{},Push{Listed{Rebuild{CopyEnd{}}},t}} _: Run{ls,Push{Flag{False{}},t},st}
    case Shl32{} Push{Small{4n},Push{Listed{Rebuild{OriginalSize32{}}},t}} _:
      Bool.pick(Flow,copy_stride(origin,16n),Run{ls,Push{Listed{Rebuild{CopyBytes32{}}},t},st},Trap{})
    case Mul32{} Push{Small{width},Push{Listed{Rebuild{OriginalSize32{}}},t}} _:
      Bool.pick(Flow,copy_stride(origin,width),Run{ls,Push{Listed{Rebuild{CopyBytes32{}}},t},st},Trap{})
    case Copy{} Push{Listed{Rebuild{CopyBytes32{}}},Push{Listed{Rebuild{OriginalBase{}}},Push{Listed{ListCursor{0n}},t}}} ListOpen{0n}:
      Run{ls,t,Stores{Editing{Listed{Rebuild{Transferred{}}},origin},base}}
    case +op stack ListOpen{0n}:
      Bool.pick(Flow,reads_only(Step{op,End{}}),rebuild_list(origin,work_step(op,stack,ls,ListOpen{0n},Nil{},0n,Frame{0n},base,m,budget)),Trap{})
    case +op stack phase:
      Bool.pick(Flow,work_allows(op,phase),beside(saved,advance_step(op,stack,ls,base,m,budget)),Trap{})

def append_table(+i: Instr, +s: Stack, +ls: Locals, +part: ListPart, +origin: Slot, +base: State,
                 +m: Nat, +budget: Nat) -> Flow:
  +saved : State = Editing{Listed{Rebuild{Opening{part}}},origin}
  snapshot_append(i,s,part,ls,origin,base,m,budget,saved,Stores{saved,base})

# Supply every column from the copy in the frame and no other values.
def rebuild_row(+i: Nat, fields: Slot, +key: Nat, +data: Slot) -> Slot:
  match fields:
    case Entry{+offset,+ordinal,Inline{Rows{+p,+width,SliceAt{+pos,+cols},+xs}},+rest}:
      +value : Slot = Inline{Rows{p,width,SliceAt{pos,cols},xs}}
      changed : Slot = Inline{Rows{p,width,SliceAt{pos,cols},placed_row(given_row(cols,data),i,xs,0n)}}
      Bool.pick(Slot,Nat.is_eq(key,offset),
        Bool.pick(Slot,given_fits(cols,data,0n,0n,width),Entry{offset,ordinal,changed,rest},Unknown{}),
        keep_field(offset,ordinal,value,rebuild_row(i,rest,key,data)))
    case Entry{offset,ordinal,value,rest}: keep_field(offset,ordinal,value,rebuild_row(i,rest,key,data))
    case _: Unknown{}

def snapshot_scan(i: Instr, s: Stack, ls: Locals, held: Slot, +origin: Slot, entries: Slot, m: Nat, budget: Nat,
              saved: State, base: State, st: State) -> Flow:
  match i s:
    case Load32{20n} Push{Frame{0n},t}: Run{ls,Push{Flag{False{}},t},st}
    case Load64{} Push{Frame{0n},t}: Run{ls,Push{origin,t},st}
    case Copy{} Push{Small{bytes},Push{Record{p,0n,RowData{+width,data}},Push{Frame{24n},t}}}:
      valid = Bool.and(copy_stride(origin,width),Nat.is_eq(bytes,width))
      Bool.pick(Flow,valid,Run{ls,t,Stores{Editing{Listed{Rebuild{Scanning{data}}},origin},base}},Trap{})
    case Load64{} Push{Frame{24n},t}: load_field(field(held,0n),True{},ls,t,st)
    case Load32{0n} Push{Frame{24n},t}: push(loaded32(field(held,0n)),ls,t,st)
    case Load32{0n} Push{Frame{28n},t}: push(loaded32(field(held,4n)),ls,t,st)
    case Load32{0n} Push{Frame{32n},t}: push(loaded32(field(held,8n)),ls,t,st)
    case Copy{} Push{Small{bytes},Push{Frame{24n},Push{Existing{x,RowData{+width,SliceAt{key,cols}},0n},t}}}:
      valid = Bool.and(copy_stride(origin,width),Nat.is_eq(bytes,width))
      Bool.pick(Flow,valid,beside(saved,stored(rebuild_row(x,entries,key,held),Saved{},ls,t)),Trap{})
    case ReadChannels{} t: Run{ls,Push{Listed{Rebuild{LiveChannels{}}},t},st}
    case WriteChannels{} Push{Listed{Rebuild{LiveChannels{}}},t}: Run{ls,t,st}
    case WriteChannels{} Push{Listed{ListChannels{}},EmptyStack{}}:
      Run{ls,EmptyStack{},Stores{Editing{Listed{Rebuild{Released{}}},Unknown{}},base}}
    case WriteChannels{} _: Trap{}
    case +op stack: Bool.pick(Flow,reads_only(Step{op,End{}}),beside(saved,advance_step(op,stack,ls,base,m,budget)),Trap{})

def scan_copy(+i: Instr, +s: Stack, +ls: Locals, +held: Slot, +origin: Slot, +entries: Slot, m: Nat, budget: Nat) -> Flow:
  +saved : State = Editing{Listed{Rebuild{Scanning{held}}},origin}
  +base : State = Editing{Saved{},entries}
  snapshot_scan(i,s,ls,held,origin,entries,m,budget,saved,base,Stores{saved,base})

def snapshot_step(phase: RebuildPart, i: Instr, s: Stack, ls: Locals, origin: Slot, base: State, m: Nat, budget: Nat,
                  saved: State) -> Flow:
  match phase i s:
    case Opening{part} op stack: append_table(op,stack,ls,part,origin,base,m,budget)
    case Transferred{} Store32{0n} Push{Listed{Rebuild{CopyEnd{}}},Push{Listed{ListBlock{}},t}}:
      Run{ls,t,Stores{Editing{Listed{Rebuild{Advanced{}}},origin},base}}
    case Advanced{} Store32{4n} Push{Listed{Rebuild{CopySize32{}}},Push{Frame{0n},t}}:
      Run{ls,t,Stores{Editing{Listed{Rebuild{PublishedCopy{}}},origin},base}}
    case PublishedCopy{} Load32{20n} Push{Frame{0n},t}: Run{ls,Push{Flag{False{}},t},Stores{saved,base}}
    case Scanning{held} op stack:
      match base:
        case Editing{Saved{},entries}: scan_copy(op,stack,ls,held,origin,entries,m,budget)
        case _: Trap{}
    case Released{} WriteFrame{} Push{Frame{0n},EmptyStack{}}:
      Run{ls,EmptyStack{},Stores{Editing{Listed{Rebuild{Restored{}}},Unknown{}},base}}
    case Released{} Get{k} stack: beside(saved,advance_step(Get{k},stack,ls,base,m,budget))
    case Released{} _ _: Trap{}
    case Restored{} _ _: Trap{}
    case _ +op stack: Bool.pick(Flow,reads_only(Step{op,End{}}),beside(saved,advance_step(op,stack,ls,base,m,budget)),Trap{})

def rebuild_step(+i: Instr, +s: Stack, +ls: Locals, +phase: RebuildPart, +origin: Slot, +base: State, m: Nat, budget: Nat) -> Flow:
  +saved : State = Editing{Listed{Rebuild{phase}},origin}
  snapshot_step(phase,i,s,ls,origin,base,m,budget,saved)

def held_ordinary(i: Instr, s: Stack, ls: Locals, st: State, m: Nat, budget: Nat) -> Flow:
  # A left shift by one is a doubled word, never the high half of
  # a packed pointer. Keep it numeric across rounds of a sizing loop.
  match i s st:
    case Set{at} Push{Shifted64{x,1n},t} st:
      advance_step(Set{at},Push{Long{shifted_value(x,1n)},t},ls,st,m,budget)
    case op stack Stores{Editing{Listed{Rebuild{phase}},origin},base}: rebuild_step(op,stack,ls,phase,origin,base,m,budget)
    case op stack st: held_step(~advance_step,op,stack,ls,st,m,budget)

def held_drop(i: Instr, s: Stack, ls: Locals, st: State, m: Nat, budget: Nat) -> Flow:
  held_step(~drop_advance,i,s,ls,st,m,budget)

def held_clear(i: Instr, s: Stack, ls: Locals, st: State, m: Nat, budget: Nat) -> Flow:
  held_step(~clear_advance,i,s,ls,st,m,budget)

def held_place_step(i: Instr, s: Stack, ls: Locals, st: State, m: Nat, budget: Nat) -> Flow:
  held_step(~place_advance,i,s,ls,st,m,budget)

def held_hold(i: Instr, s: Stack, ls: Locals, st: State, m: Nat, budget: Nat) -> Flow:
  held_step(~hold_advance,i,s,ls,st,m,budget)

# Scalars and the caller's frame survive a change of the open part. The
# record gets the view of the new part, and other addresses are dropped.
def open_record(part: Section, +r: Nat, +fields: Slot, +room: Nat) -> Slot:
  match part:
    case Buffer{}: Record{r,0n,open_fields(shut_fields(fields),room)}
    case Growing{+at}: Record{r,0n,growing_record(at,growing_field(field(fields,at)),viewed_fields(fields))}
    case Dropping{+at}: Record{r,0n,set_part(viewed_fields(fields),at,dropping_field(field(fields,at)))}
    case Clearing{+at}: Record{r,0n,set_part(viewed_fields(fields),at,clearing_field(field(fields,at)))}
    case Placing{+at}: Record{r,0n,growing_record(at,placing_field(field(fields,at)),viewed_fields(fields))}
    case Rebuilding{at}: Unknown{}
    case Fitting{at}: Mutable{r,0n,fitting_entries(fields,at)}
    case Scalars{}: Mutable{r,0n,as_entries(fields)}
    case Cells{}: Mutable{r,0n,open_cells(fields)}
    case Borrowing{}: Mutable{r,0n,open_cells(fields)}
    case Reading{}: Record{r,0n,viewed_fields(fields)}
    case Holding{}: Record{r,0n,viewed_fields(fields)}

def reading_state(top: Nat) -> State:
  match top:
    case 0n: Plain{Saved{}}
    case 1n+n: Copying{Saved{},1n+n,Unknown{}}

def open_state(part: Section, +fields: Slot, top: Nat, +room: Nat) -> State:
  match part:
    case Buffer{}: Writing{Saved{},buffer_bytes(fields),Nil{},0n,0n,room,Area{top,BaseLocals{},Unknown{}}}
    case Growing{at}: row_state(growing_field(field(fields,at)),top)
    case Dropping{at}: Linking{Plain{Saved{}},Unknown{},rows_held(field(fields,at)),Flag{False{}}}
    case Clearing{at}: Linking{Plain{Saved{}},Unknown{},rows_held(field(fields,at)),Flag{False{}}}
    case Placing{at}: placing_state(placing_field(field(fields,at)),top)
    case Rebuilding{at}: Plain{Unknown{}}
    case Fitting{at}: Editing{Enlarge{Draft{top,Nil{}}},fitting_entries(fields,at)}
    case Scalars{}: Editing{Saved{},as_entries(fields)}
    case Cells{}: Editing{Saved{},open_cells(fields)}
    case Borrowing{}: Editing{Saved{},open_cells(fields)}
    case Reading{}: reading_state(top)
    case Holding{}: reading_state(top)

def open_output(part: Section, fields: Slot, room: Nat) -> Slot:
  match part:
    case Buffer{}: open_buffer(fields,room)
    case _: Unknown{}

# The address of a field, in the view that a part opened.
def table_place(record: Slot, at: Nat) -> Slot:
  match record:
    case Record{r,0n,fields}: Record{r,at,fields}
    case Mutable{r,0n,fields}: Mutable{r,at,fields}
    case _: Unknown{}

def opened_slot(v: Slot, +record: Slot, +out: Slot) -> Slot:
  match v:
    case Mutable{r,0n,fields}: record
    # The length of a table before it grew is a number like any other.
    case SavedLength{n,_}: Long{n}
    case Limit{sign,n}: Limit{sign,n}
    case Offset{n}: Offset{n}
    case Large{n}: Large{n}
    # A slice argument lies apart from everything that is written. A view
    # loaded from a byte field is a DirectSlice and ends here, because the
    # next part may overwrite its bytes.
    case Packed{ptr,n,data}: Packed{ptr,n,data}
    case Full32{n}: Full32{n}
    case Signed8{n}: Signed8{n}
    # The place of a header is fixed. What it holds has to be read again.
    case Header{h,_}: Header{h,Unknown{}}
    # No part writes what is held.
    case Record{p,at,Held{fields}}: Record{p,at,Held{fields}}
    # An address behind the first field, as that of a second written record.
    case Record{p,1n+at,RowData{_,_}}: Unknown{}
    case Record{p,1n+at,ReadOnly{_}}: Unknown{}
    case Record{p,1n+at,_}: table_place(record,1n+at)
    case Mutable{p,1n+at,_}: table_place(record,1n+at)
    case other: renewed(other,record,out)

def opened_locals(ls: Locals, +record: Slot, +out: Slot) -> Locals:
  match ls:
    case SetAt{i,v,old}: SetAt{i,opened_slot(v,record,out),opened_locals(old,record,out)}
    # The module variables are the record of this procedure.
    case VariablesAt{places,v,old}: VariablesAt{places,opened_slot(v,record,out),opened_locals(old,record,out)}
    case other: other

# Only locals lead to what is held.
def free_held(v: Slot) -> Slot:
  match v:
    case Record{p,at,Held{fields}}: Unknown{}
    case other: other

# The address of the written record stays an address, for a call that takes
# it later. Without fields nothing can be loaded through it.
def stacked_slot(v: Slot) -> Slot:
  match v:
    case Mutable{r,at,_}: Record{r,at,Unknown{}}
    case Record{r,at,RowData{_,_}}: Unknown{}
    case Record{r,at,ReadOnly{fields}}: opened_slot(Record{r,at,ReadOnly{fields}},Unknown{},Unknown{})
    case Record{r,at,Held{_}}: Unknown{}
    case Record{r,at,_}: Record{r,at,Unknown{}}
    case other: opened_slot(other,Unknown{},Unknown{})

def opened_stack(s: Stack) -> Stack:
  match s:
    case Push{v,rest}: Push{stacked_slot(v),opened_stack(rest)}
    case EmptyStack{}: EmptyStack{}

# The rows that a table has now, for reading through a kept address.
def seen_table(cols: Slot, table: Slot) -> Slot:
  match table:
    case Inline{Rows{base,width,_,rows}}: Rows{base,width,cols,rows}
    case Header{h,Rows{base,width,_,rows}}: Rows{base,width,cols,rows}
    case _: cols

# While the part of a push is open, no other table changes. So this part can read
# through a kept address, except for the table that it pushes to. The part that only
# reads changes no table at all. The address then carries the table until the next
# part opens.
def seen(address: Slot, +fields: Slot) -> Slot:
  match address:
    case Existing{+i,RowData{+stride,SliceAt{+key,+cols}},+at}:
      Existing{i,RowData{stride,SliceAt{key,seen_table(cols,field(fields,key))}},at}
    case other: other

def unseen(address: Slot) -> Slot:
  match address:
    case Existing{i,RowData{stride,SliceAt{key,Rows{base,width,cols,rows}}},at}: Existing{i,RowData{stride,SliceAt{key,cols}},at}
    case other: other

def seen_locals(ls: Locals, +fields: Slot) -> Locals:
  match ls:
    case SetAt{i,Lasting{address},old}: SetAt{i,Lasting{seen(address,fields)},seen_locals(old,fields)}
    case SetAt{i,v,old}: SetAt{i,v,seen_locals(old,fields)}
    case VariablesAt{places,v,old}: VariablesAt{places,v,seen_locals(old,fields)}
    case other: other

def shown_locals(part: Section, ls: Locals, fields: Slot) -> Locals:
  match part:
    case Growing{at}: seen_locals(ls,set_part(fields,at,Unknown{}))
    case Reading{}: seen_locals(ls,fields)
    case _: ls

# The same for a part that opens with Retain. Only rows of the written record
# have an address of this form.
def retained_slot(v: Slot, +record: Slot, +out: Slot) -> Slot:
  match v:
    case Existing{i,RowData{stride,SliceAt{key,cols}},at}: Lasting{Existing{i,RowData{stride,SliceAt{key,cols}},at}}
    case Lasting{address}: Lasting{unseen(address)}
    case other: opened_slot(other,record,out)

def retained_locals(ls: Locals, +record: Slot, +out: Slot) -> Locals:
  match ls:
    case SetAt{i,v,old}: SetAt{i,retained_slot(v,record,out),retained_locals(old,record,out)}
    case VariablesAt{places,v,old}: VariablesAt{places,opened_slot(v,record,out),retained_locals(old,record,out)}
    case other: other

# What the open part holds once every write is complete.
type Settled is Data:
  Contents{value: S.Value, top: Nat, room: Nat}
  Values{entries: Slot, top: Nat, room: Nat}
  Unchanged{top: Nat, room: Nat}
  HeldRow{at: Nat, end: Nat, data: Slot, top: Nat, room: Nat}
  Unsettled{}

def settled_rows(f: State, +room: Nat) -> Settled:
  match f:
    case Writing{Saved{},Nil{},Nil{},n,pos,cap,Area{top,mem,image}}:
      Contents{observe(Run{BaseLocals{},EmptyStack{},Writing{Saved{},Nil{},Nil{},n,pos,cap,Area{0n,mem,image}}}),top,room}
    case _: Unsettled{}

# A write that the entries do not describe is kept after the last one.
def only_entries(entries: Slot) -> Bool:
  match entries:
    case Entry{at,key,value,rest}: only_entries(rest)
    case Unknown{}: True{}
    case _: False{}

def settle_part(part: Section, +st: State, +top: Nat, +room: Nat) -> Settled:
  match part st:
    case Buffer{} Writing{sp,xs,ys,n,+pos,+cap,area}:
      Contents{S.within(Nat.is_le(pos,cap),emitted_bytes(st)),live_top(st),Nat.sub(cap,pos)}
    case Growing{at} _: settled_rows(st,room)
    case Dropping{at} Linking{Plain{Saved{}},Unknown{},rows,Position{}}: Contents{S.table(rows),top,room}
    case Clearing{at} Linking{Plain{Saved{}},Unknown{},rows,Position{}}: Contents{S.table(rows),top,room}
    case Placing{at} Linking{Writing{Saved{},Nil{},Nil{},0n,0n,cap,Area{now,mem,Building{stride,1n,layout,cols,old,Nil{},False{},Nil{}}}},
                             Unknown{},rows,Existing{i,Rows{0n,width,Unknown{},placed},0n}}:
      Contents{S.within(Nat.is_eq(width,stride),S.table(placed)),now,room}
    case Placing{at} Linking{Writing{Saved{},Nil{},Nil{},0n,0n,cap,Area{now,mem,Building{stride,1n,layout,cols,old,Nil{},False{},Nil{}}}},
                             Unknown{},rows,Existing{i,RowArgument{width,values},0n}}:
      Contents{S.within(Nat.is_eq(width,stride),S.table(placed_numbers(values,i,rows,0n))),now,room}
    # A branch that replaces no row leaves the table as it was.
    case Placing{at} Linking{Writing{Saved{},Nil{},Nil{},0n,0n,cap,Area{now,mem,Building{stride,1n,layout,cols,old,Nil{},False{},Nil{}}}},
                             Unknown{},rows,Unknown{}}:
      Contents{S.table(rows),now,room}
    case Rebuilding{at} Stores{Editing{Listed{Rebuild{Restored{}}},Unknown{}},Editing{Saved{},+entries}}:
      Bool.pick(Settled,only_entries(entries),Values{entries,0n,room},Unsettled{})
    case Fitting{at} Editing{Enlarge{Draft{size,cells}},+entries}: Bool.pick(Settled,only_entries(entries),Values{entries,top,room},Unsettled{})
    case Scalars{} Editing{Saved{},+entries}: Bool.pick(Settled,only_entries(entries),Values{entries,top,room},Unsettled{})
    case Cells{} Editing{Saved{},+entries}: Bool.pick(Settled,only_entries(entries),Values{entries,top,room},Unsettled{})
    case Borrowing{} Editing{Saved{},+entries}: Bool.pick(Settled,only_entries(entries),Values{entries,top,room},Unsettled{})
    # A store to anything but the frame would have left another state.
    case Reading{} Plain{Saved{}}: Unchanged{0n,room}
    case Reading{} Copying{Saved{},now,_}: Unchanged{now,room}
    # Callees use the stack from the pointer on, so the copy has to end below it.
    case Holding{} Copying{Saved{},+now,Cell{+at,RowData{width,data},Unknown{}}}:
      +end = Nat.add(at,width)
      Bool.pick(Settled,Nat.is_le(end,now),HeldRow{at,end,data,now,room},Unsettled{})
    # A branch can leave without the copy.
    case Holding{} Copying{Saved{},now,_}: Unchanged{now,room}
    case Holding{} Plain{Saved{}}: Unchanged{0n,room}
    case _ _: Unsettled{}

# The record after a part is settled. A new row uses up a free one.
def settled_fields(part: Section, +fields: Slot, value: S.Atom) -> Slot:
  match part value:
    case Buffer{} S.Buffer{xs,ys}: new_bytes(fields,S.joined(xs,ys))
    case Growing{+at} S.Table{rows}: set_part(fields,at,rows_after(field(fields,at),rows))
    case Dropping{+at} S.Table{rows}: set_part(fields,at,rows_dropped(field(fields,at),rows))
    case Clearing{+at} S.Table{rows}: set_part(fields,at,rows_dropped(field(fields,at),rows))
    case Placing{+at} S.Table{rows}: set_part(fields,at,rows_dropped(field(fields,at),rows))
    case _ _: Unknown{}

def settled_entries(part: Section, fields: Slot, entries: Slot) -> Slot:
  match part:
    case Rebuilding{at}: close_cells(fields,entries)
    case Cells{}: close_cells(fields,entries)
    case Borrowing{}: close_cells(fields,entries)
    case Fitting{at}: close_fitting(fields,entries,at)
    case _: from_entries(fields,entries)

# A change of phase forgets all derived pointers. Protect the two lower
# frame slots from the fill loop by giving its draft a separate origin.
def rebuild_local(v: Slot, record: Slot, draft: Bool) -> Slot:
  match v draft:
    case Listed{ListChannels{}} _: Listed{ListChannels{}}
    case Frame{a} True{}: Listed{Rebuild{OuterFrame{a}}}
    case Listed{Rebuild{OuterFrame{a}}} True{}: Listed{Rebuild{OuterFrame{a}}}
    case Listed{Rebuild{OuterFrame{a}}} False{}: Frame{a}
    case Frame{a} False{}: Unknown{}
    case Record{p,0n,Cell{off,x,rest}} _: record
    case Mutable{p,0n,entries} _: record
    case other _: renewed(free_held(other),Unknown{},Unknown{})

def rebuild_locals(ls: Locals, +record: Slot, +draft: Bool) -> Locals:
  match ls:
    case SetAt{i,v,old}: SetAt{i,rebuild_local(v,record,draft),rebuild_locals(old,record,draft)}
    case _: BaseLocals{}

def rebuild_fit(i: Instr, s: Stack, ls: Locals, st: State, m: Nat, budget: Nat) -> Flow:
  match i s:
    case Add32{} Push{Small{offset},Push{Listed{Rebuild{OuterFrame{0n}}},t}}:
      # The fit interpreter sees only the last row-sized area.
      Bool.pick(Flow,Nat.is_eq(offset,24n+budget),Run{ls,Push{Frame{0n},t},st},Trap{})
    case ReadFrame{} _: Trap{}
    case WriteFrame{} _: Trap{}
    case op stack: fit_advance(op,stack,ls,st,m,budget)

def begin_scan(old: Slot, code: Code, ls: Locals, +r: Nat, +at: Nat, +fields: Slot, +entries: Slot, +m: Nat) -> Flow:
  match old:
    case Inline{Rows{p,+width,Elastic{columns},rows}}:
      old : Slot = Rows{0n,width,plain_layout(columns),rows}
      edited = close_fitting(settled_fields(Clearing{at},fields,S.Table{Nil{}}),entries,at)
      +cells = open_cells(edited)
      locals = rebuild_locals(ls,Mutable{r,0n,cells},False{})
      st : State = Stores{Editing{Listed{Rebuild{Scanning{Unknown{}}}},old},Editing{Saved{},cells}}
      +frame = rebuild_frame(width)
      Bool.pick(Flow,Bool.and(Nat.is_gt(frame,0n),only_entries(entries)),
        drive(~held_ordinary,~round_start,code,Run{locals,EmptyStack{},st},m,10n,10n,frame),Trap{})
    case _: Trap{}

def snapshot_budget(f: Flow) -> Nat:
  match f:
    case Run{ls,s,Stores{Editing{Listed{Rebuild{phase}},origin},base}}: rebuild_frame(original_stride(origin))
    case _: 0n

# Clear and resize are existing interpreters with an empty operand stack
# at both ends. Neither can reach the old array or the live channel.
def rebuild_part(+code: Code, f: Flow, +m: Nat) -> Flow:
  match f:
    case Run{ls,EmptyStack{},Stores{Editing{Listed{Rebuild{PublishedCopy{}}},Record{+r,+at,+fields}},Copying{Saved{},+frame,Unknown{}}}}:
      part : Section = Clearing{at}
      locals = rebuild_locals(ls,open_record(part,r,fields,0n),True{})
      st = open_state(Clearing{at},fields,0n,0n)
      saved : State = Editing{Listed{Rebuild{Emptied{}}},Record{r,at,fields}}
      Bool.pick(Flow,correct_frame(snapshot_stride(field(fields,at)),frame),
        beside(saved,drive(~clear_advance,~link_loop,code,Run{locals,EmptyStack{},st},m,10n,10n,frame)),Trap{})
    case Run{ls,EmptyStack{},Stores{Editing{Listed{Rebuild{Emptied{}}},Record{+r,+at,+fields}},Linking{Plain{Saved{}},Unknown{},Nil{},Position{}}}}:
      +cleared = settled_fields(Clearing{at},fields,S.Table{Nil{}})
      locals = rebuild_locals(ls,open_record(Fitting{at},r,cleared,0n),True{})
      +width = snapshot_stride(field(fields,at))
      st = open_state(Fitting{at},cleared,width,0n)
      saved : State = Editing{Listed{Rebuild{RefilledTable{}}},Record{r,at,fields}}
      Bool.pick(Flow,Nat.is_gt(rebuild_frame(width),0n),
        beside(saved,drive(~rebuild_fit,~fit_loop,code,Run{locals,EmptyStack{},st},m,10n,10n,width)),Trap{})
    case Run{ls,EmptyStack{},Stores{Editing{Listed{Rebuild{RefilledTable{}}},Record{r,+at,+fields}},Editing{Enlarge{Draft{width,_}},entries}}}:
      +old = field(fields,at)
      Bool.pick(Flow,Nat.is_eq(width,snapshot_stride(old)),begin_scan(old,code,ls,r,at,fields,entries,m),Trap{})
    case +other: drive(~held_ordinary,~round_start,code,other,m,10n,10n,snapshot_budget(other))

# The receipt assumes that the base of a table stays where it is, so an address
# of a row stays the address of the row with that index. The table can have lost
# rows since then. The index is checked against its present length whenever a kept
# address is taken from a local.
def borrowed_row(v: Slot, ls: Locals, s: Stack, sp: Slot, +fields: Slot) -> Flow:
  match v:
    case Lasting{Existing{+i,RowData{stride,SliceAt{+key,cols}},at}}:
      Fork{Nat.is_lt(i,S.rows(rows_in(field(fields,key)))),
        Run{ls,Push{Existing{i,RowData{stride,SliceAt{key,cols}},at},s},Editing{sp,fields}},Trap{}}
    case v: push(v,ls,s,Editing{sp,fields})

def borrowed_local(n: Nat, s: Stack, +ls: Locals, sp: Slot, fields: Slot) -> Flow:
  borrowed_row(get(ls,n),ls,s,sp,fields)

# The same in the part of a push and in one that only reads. The index is checked here too.
def seen_row(v: Slot, ls: Locals, s: Stack, st: State) -> Flow:
  match v:
    case Lasting{Existing{+i,RowData{+stride,SliceAt{key,Rows{base,width,cols,+rows}}},at}}:
      Fork{Bool.and(Nat.is_eq(stride,width),Nat.is_lt(i,S.rows(rows))),
        Run{ls,Push{Record{Nat.add(base,Nat.mul(i,stride)),at,RowData{stride,project(cols,S.row_at(rows,i))}},s},st},Trap{}}
    case v: push(v,ls,s,st)

def seen_local(n: Nat, s: Stack, +ls: Locals, st: State) -> Flow:
  seen_row(get(ls,n),ls,s,st)

def held_seeing(i: Instr, s: Stack, ls: Locals, st: State, m: Nat, budget: Nat) -> Flow:
  match i:
    case Get{n}: seen_local(n,s,ls,st)
    case i: held_ordinary(i,s,ls,st,m,budget)

def held_borrow(i: Instr, s: Stack, ls: Locals, st: State, m: Nat, budget: Nat) -> Flow:
  match i st:
    case Get{n} Editing{sp,fields}: borrowed_local(n,s,ls,sp,fields)
    case i st: held_step(~advance_step,i,s,ls,st,m,budget)

# A frame can be larger than the scratch size if a known prologue in
# these nodes opens it. stack_use counts the same prologue. A frame that
# is already open keeps its size.
def part_exec(part: Section, +code: Code, f: Flow, m: Nat, top: Nat) -> Flow:
  match part:
    case Dropping{at}: drive(~held_drop,~link_loop,code,f,m,10n,10n,scratch())
    case Clearing{at}: drive(~held_clear,~link_loop,code,f,m,10n,10n,scratch())
    case Rebuilding{at}: rebuild_part(code,f,m)
    case Fitting{at}: drive(~held_fit,~fit_loop,code,f,m,10n,10n,scratch())
    case Placing{at}: drive(~held_place_step,~link_loop,code,f,m,10n,10n,larger(allowance(code),top))
    case Borrowing{}: drive(~held_borrow,~round_start,code,f,m,10n,10n,larger(allowance(code),top))
    case Holding{}: drive(~held_hold,~link_loop,code,f,m,10n,10n,larger(allowance(code),top))
    case Growing{at}: drive(~held_seeing,~round_start,code,f,m,10n,10n,larger(allowance(code),top))
    case Reading{}: drive(~held_seeing,~round_start,code,f,m,10n,10n,larger(allowance(code),top))
    # Outside a function with limits no loop has the form of a round mark:
    # its body would leave a value behind, which no valid module does.
    case _: drive(~held_ordinary,~round_start,code,f,m,10n,10n,larger(allowance(code),top))

# A nested procedure borrows the wanted fields. The free rows it may use
# are taken from those of its caller.
def lent_rows(value: Slot, +n: Nat) -> Slot:
  match value:
    case Header{h,Rows{p,w,+layout,xs}}:
      Bool.pick(Slot,Nat.is_le(n,free_rows(layout)),Header{h,Rows{p,w,freed(layout,n),xs}},Unknown{})
    case Inline{Rows{p,w,+layout,xs}}:
      Bool.pick(Slot,Nat.is_le(n,free_rows(layout)),Inline{Rows{p,w,freed(layout,n),xs}},Unknown{})
    case other: other

def borrowed_fields(fields: Slot, want: List<&2,Nat>, free: List<&2,Nat>) -> Slot:
  match fields want free:
    case Cell{+off,+value,+rest} +at <> +more +n <> +frees:
      Bool.pick(Slot,Nat.is_eq(off,at),Cell{off,lent_rows(value,n),borrowed_fields(rest,more,frees)},borrowed_fields(rest,at <> more,n <> frees))
    case _ _ _: Unknown{}

def taken(old: Slot, n: Nat, new: S.Atom) -> Slot:
  match old new:
    case Header{h,Packed{p,k,ys}} S.Buffer{+xs,Nil{}}: Header{h,Packed{p,S.count(xs),xs}}
    case Header{h,DirectSlice{p,k,ys}} S.View{0n,_,+xs}: Header{h,DirectSlice{p,S.count(xs),xs}}
    case Header{h,Rows{p,w,+layout,xs}} S.Table{rows}:
      Header{h,Rows{p,w,freed(layout,Nat.sub(free_rows(layout),n)),rows}}
    case Inline{Rows{p,w,+layout,xs}} S.Table{rows}:
      Inline{Rows{p,w,freed(layout,Nat.sub(free_rows(layout),n)),rows}}
    # The rows of a slice. Nothing can make it longer.
    case Rows{p,w,layout,xs} S.Table{rows}: Rows{p,w,layout,rows}
    case Long{x} S.Word{y}: Long{y}
    case Flag{a} S.Bit{b}: Flag{b}
    case _ _: Unknown{}

# The record after a nested procedure, read back field by field.
def first_field(record: S.Atom) -> S.Atom:
  match record:
    case S.Field{key,value,rest}: value
    case _: S.EmptyRecord{}

def later_fields(record: S.Atom) -> S.Atom:
  match record:
    case S.Field{key,value,rest}: rest
    case _: S.EmptyRecord{}

def absorbed(fields: Slot, want: List<&2,Nat>, free: List<&2,Nat>, result: S.Atom) -> Slot:
  match fields want free:
    case Cell{+off,+value,+rest} +at <> +more +n <> +frees:
      +result = result
      Bool.pick(Slot,Nat.is_eq(off,at),Cell{off,taken(value,n,first_field(result)),absorbed(rest,more,frees,later_fields(result))},
        Cell{off,value,absorbed(rest,at <> more,n <> frees,result)})
    case rest Nil{} Nil{}: rest
    case _ _ _: Unknown{}

def procedure_fields(fields: Slot, keys: List<&2,Nat>) -> S.Value:
  match fields keys:
    case Cell{off,Header{h,Packed{p,n,xs}},rest} key <> more: S.put(key,S.buffer(xs),procedure_fields(rest,more))
    # A byte field that the procedure only reads.
    case Cell{off,Header{h,DirectSlice{p,n,xs}},rest} key <> more: S.put(key,S.view(xs),procedure_fields(rest,more))
    case Cell{off,Inline{DirectSlice{p,n,xs}},rest} key <> more: S.put(key,S.view(xs),procedure_fields(rest,more))
    case Cell{off,Header{h,Rows{p,w,layout,xs}},rest} key <> more: S.put(key,S.table(xs),procedure_fields(rest,more))
    case Cell{off,Inline{Rows{p,w,layout,xs}},rest} key <> more: S.put(key,S.table(xs),procedure_fields(rest,more))
    # A slice of rows that the procedure only reads.
    case Cell{off,Rows{p,w,Column{at,k,kind,columns},xs},rest} key <> more: S.put(key,S.table(xs),procedure_fields(rest,more))
    case Cell{off,Rows{p,w,ReadOnly{Column{at,k,kind,columns}},xs},rest} key <> more: S.put(key,S.table(xs),procedure_fields(rest,more))
    case Cell{off,value,rest} key <> more: S.put(key,scalar(value),procedure_fields(rest,more))
    case Unknown{} Nil{}: S.blank()
    case _ _: S.Fault{}

def procedure_result(stack: Stack, fields: Slot, keys: List<&2,Nat>) -> S.Value:
  match stack:
    case EmptyStack{}: procedure_fields(fields,keys)
    # A table in a field describes its rows. Returning its header address
    # or its packed pointer and length as an integer exposes the address,
    # which the row contents alone cannot determine.
    case Push{Header{_,_},EmptyStack{}}: S.Fault{}
    case Push{Inline{_},EmptyStack{}}: S.Fault{}
    case Push{Rows{_,_,_,_},EmptyStack{}}: S.Fault{}
    case Push{v,EmptyStack{}}: S.apply(~S.pair,scalar(v),procedure_fields(fields,keys))
    case _: S.Fault{}

# The operands of a call, and the operands below them.
def operands(n: Nat, stack: Stack) -> Stack:
  match n stack:
    case 1n+n Push{v,rest}: Push{v,operands(n,rest)}
    case _ _: EmptyStack{}

def below(n: Nat, stack: Stack) -> Stack:
  match n stack:
    case 0n s: s
    case 1n+n Push{v,rest}: below(n,rest)
    case _ EmptyStack{}: EmptyStack{}

type Landing is Data:
  Landed{fields: Slot, stack: Stack}
  NoLanding{}

type Phase is Data:
  Active{flow: Flow, part: Section, top: Nat, room: Nat}
  # The code and the plan of the walk are those of the first arm.
  Deciding{test: Bool, no: Code, other: Plan, locals: Locals, state: State, part: Section, top: Nat, room: Nat}
  Settling{result: Settled, part: Section, stack: Stack, locals: Locals}
  # No part is open.
  Resting{stack: Stack, locals: Locals, top: Nat, room: Nat}
  Starting{call: Plan, body: Code, input: Locals, stack: Stack, locals: Locals, top: Nat, room: Nat}
  Back{landing: Landing, locals: Locals, top: Nat, room: Nat}
  Broken{}

type Route is Data:
  # The operands below a block come back when it is left.
  Route{code: Code, plan: Plan, below: Stack}
  # The same behind arms that leave one value. No branch leads there.
  Answer{code: Code, plan: Plan, below: Stack}

type Walk is Data:
  Walk{phase: Phase, code: Code, plan: Plan, rest: List<&2,Route>}

def frameless_routes(rest: List<&2,Route>) -> List<&2,Route>:
  match rest:
    case Nil{}: Nil{}
    case Route{code,plan,under} <> more: Route{code,plan,frameless_stack(under)} <> frameless_routes(more)
    case Answer{code,plan,under} <> more: Answer{code,plan,frameless_stack(under)} <> frameless_routes(more)

def routes_frameless(rest: List<&2,Route>) -> Bool:
  match rest:
    case Nil{}: True{}
    case Route{code,plan,under} <> more: Bool.and(frameless(code),routes_frameless(more))
    case Answer{code,plan,under} <> more: Bool.and(frameless(code),routes_frameless(more))

def broken() -> Walk:
  Walk{Broken{},End{},Arrived{},Nil{}}

def pops(code: Code) -> Bool:
  match code:
    case End{}: False{}
    case Step{WriteFrame{},tail}: True{}
    case Step{inst,tail}: pops(tail)
    case Block{body,tail}: Bool.or(pops(body),pops(tail))
    case Loop{body,tail}: Bool.or(pops(body),pops(tail))
    case Call{i,n,body,tail}: Bool.or(pops(body),pops(tail))
    case IfVoid{yes,tail}: Bool.or(pops(yes),pops(tail))
    case IfElse{yes,no,tail}: Bool.or(pops(yes),Bool.or(pops(no),pops(tail)))
    case If32{yes,no,tail}: Bool.or(pops(yes),Bool.or(pops(no),pops(tail)))
    case If64{yes,no,tail}: Bool.or(pops(yes),Bool.or(pops(no),pops(tail)))

# Whether code with a plan leaves the bytes below the stack pointer alone. It
# doesn't ask for the pointer itself. A callee that the plan runs on its own
# may, as long as the pointer is where it was: its frames lie above. `calm`
# says that nothing after this code has a frame, so that the pointer may go
# back here.
def spares(plan: Plan, +code: Code, +calm: Bool) -> Bool:
  match plan code:
    case Switch{part,rest} code: spares(rest,code,calm)
    case Retain{part,rest} code: spares(rest,code,calm)
    case Rebind{part,i,at,rest} code: spares(rest,code,calm)
    case Keep{+n,rest} code:
      +now = first_nodes(n,code)
      +next = next_nodes(n,code)
      Bool.and(Bool.and(frameless(now),Bool.or(Bool.not(pops(now)),Bool.and(calm,frameless(next)))),spares(rest,next,calm))
    case Within{inside,rest} Block{+body,+tail}:
      Bool.and(spares(inside,body,Bool.and(calm,frameless(tail))),spares(rest,tail,calm))
    case Within{inside,rest} IfVoid{+yes,+tail}:
      Bool.and(spares(inside,yes,Bool.and(calm,frameless(tail))),spares(rest,tail,calm))
    case Between{yes,no,rest} IfElse{+a,+b,+tail}:
      +still = Bool.and(calm,frameless(tail))
      Bool.and(Bool.and(spares(yes,a,still),spares(no,b,still)),spares(rest,tail,calm))
    case Between{yes,no,rest} If32{+a,+b,+tail}:
      +still = Bool.and(calm,frameless(tail))
      Bool.and(Bool.and(spares(yes,a,still),spares(no,b,still)),spares(rest,tail,calm))
    case LendWhole{want,keys,free,k,own,rest} Call{i,n,fn,+tail}: spares(rest,tail,calm)
    case LendSlices{slices,LendWhole{want,keys,free,k,own,rest}} Call{i,n,fn,+tail}: spares(rest,tail,calm)
    case LendAnswer{k,rest} Call{i,n,fn,+tail}: spares(rest,tail,calm)
    case LendBytes{k,rest} Call{i,n,fn,+tail}: spares(rest,tail,calm)
    case LendConstant{k,rest} Call{i,n,fn,+tail}: spares(rest,tail,calm)
    # Each round of a loop is looked at when it starts.
    case Turns{inside} code: True{}
    case _ code: Bool.and(frameless(code),Bool.or(calm,Bool.not(pops(code))))

def routes_spare(rest: List<&2,Route>) -> Bool:
  match rest:
    case Nil{}: True{}
    case Route{+code,plan,under} <> +more: Bool.and(spares(plan,code,routes_frameless(more)),routes_spare(more))
    case Answer{+code,plan,under} <> +more: Bool.and(spares(plan,code,routes_frameless(more)),routes_spare(more))

# From here on no address of the copy is left that a store accepts, and none can
# be made, because nothing that follows asks for the stack pointer, except
# callees that run above the frame. So the frame keeps its bytes until the
# end, also after the pointer goes back.
def hold_frame(+at: Nat, +end: Nat, data: Slot, top: Nat, room: Nat, s: Stack, ls: Locals, +code: Code, +plan: Plan, +rest: List<&2,Route>) -> Walk:
  Bool.pick(Walk,Bool.and(spares(plan,code,routes_frameless(rest)),routes_spare(rest)),
    Walk{Resting{frameless_stack(s),held_locals(ls,at,end,data),top,room},code,plan,frameless_routes(rest)},broken())

# Read the effect of a callee back into the fields of its caller.
def land_events(result: S.Value, +fields: Slot, +events: Nat, stack: Stack) -> Landing:
  match result:
    case S.Good{S.Pair{S.Table{rows},S.Buffer{xs,ys}}}:
      Landed{new_bytes(set_part(fields,events,rows_after(field(fields,events),rows)),S.joined(xs,ys)),stack}
    case _: NoLanding{}

def land_saved(result: S.Value, +fields: Slot, +events: Nat, +locals: Nat, stack: Stack) -> Landing:
  match result:
    case S.Good{S.Pair{S.Pair{S.Word{i},S.Table{+slots}},+rest}}:
      +added = set_part(fields,locals,rows_after(field(fields,locals),slots))
      land_events(S.Good{rest},added,events,Push{Long{i},stack})
    case _: NoLanding{}

def land_local(result: S.Value, +fields: Slot, +locals: Nat, stack: Stack) -> Landing:
  match result:
    case S.Good{S.Pair{S.Word{i},S.Table{slots}}}:
      Landed{set_part(fields,locals,rows_after(field(fields,locals),slots)),Push{Long{i},stack}}
    case _: NoLanding{}

def land_bytes(result: S.Value, +fields: Slot, stack: Stack) -> Landing:
  match result:
    case S.Good{S.Buffer{xs,ys}}: Landed{new_bytes(fields,S.joined(xs,ys)),stack}
    case _: NoLanding{}

def land_whole(result: S.Value, fields: Slot, want: List<&2,Nat>, free: List<&2,Nat>, stack: Stack) -> Landing:
  match result:
    case S.Good{S.Pair{S.Word{i},out}}: Landed{absorbed(fields,want,free,out),Push{Long{i},stack}}
    case S.Good{S.Pair{S.Bit{b},out}}: Landed{absorbed(fields,want,free,out),Push{Flag{b},stack}}
    case S.Good{S.Pair{_,_}}: NoLanding{}
    case S.Good{out}: Landed{absorbed(fields,want,free,out),stack}
    case S.Fault{}: NoLanding{}

# The same for a function with its own proof. Its answer has only the fields
# that it can change.
def taken_part(+value: Slot, n: Nat, part: S.Atom) -> Slot:
  match part:
    case S.EmptyRecord{}: value
    case other: taken(value,n,other)

# The plan only guides the machine, so it has to lend all that the proof of
# the function assumes. Rows that are missing show in the arguments.
def lends(needs: Needs, want: List<&2,Nat>, keys: List<&2,Nat>, free: List<&2,Nat>, k: Nat) -> Bool:
  match needs:
    case Needed{at,named,rows,room,stack}:
      Bool.and(Bool.and(S.same_numbers(at,want),S.same_numbers(named,keys)),Bool.and(S.same_numbers(rows,free),Nat.is_le(room,k)))

def recorded(fields: Slot, want: List<&2,Nat>, keys: List<&2,Nat>, free: List<&2,Nat>, +result: S.Atom) -> Slot:
  match fields want keys free:
    case Cell{+off,+value,+rest} +at <> +more +key <> +others +n <> +frees:
      Bool.pick(Slot,Nat.is_eq(off,at),Cell{off,taken_part(value,n,S.part_at(result,key)),recorded(rest,more,others,frees,result)},
        Cell{off,value,recorded(rest,at <> more,key <> others,n <> frees,result)})
    case rest Nil{} Nil{} Nil{}: rest
    case _ _ _ _: Unknown{}

def land_known(result: S.Value, fields: Slot, want: List<&2,Nat>, keys: List<&2,Nat>, free: List<&2,Nat>, stack: Stack) -> Landing:
  match result:
    case S.Good{S.Pair{S.Word{i},out}}: Landed{recorded(fields,want,keys,free,out),Push{Long{i},stack}}
    case S.Good{S.Pair{S.Bit{b},out}}: Landed{recorded(fields,want,keys,free,out),Push{Flag{b},stack}}
    case S.Good{S.Pair{_,_}}: NoLanding{}
    case S.Good{out}: Landed{recorded(fields,want,keys,free,out),stack}
    case S.Fault{}: NoLanding{}

# Only the code buffer of the record is passed on, as in the callee's own proof.
def buffer_only(r: Nat, fields: Slot) -> Slot:
  match fields:
    case Cell{off,Header{h,Packed{p,n,xs}},rest}: Record{r,0n,Cell{off,Header{h,Packed{p,n,xs}},Unknown{}}}
    case Cell{off,value,rest}: buffer_only(r,rest)
    case _: Unknown{}

def event_input(args: Stack, r: Nat, fields: Slot) -> Locals:
  match args:
    case Push{Long{x},Push{Record{_,0n,RowData{_,_}},EmptyStack{}}}: BaseLocals{}
    case Push{Long{x},Push{Record{_,0n,ReadOnly{_}},EmptyStack{}}}: BaseLocals{}
    case Push{Long{x},Push{Record{_,0n,Held{_}},EmptyStack{}}}: BaseLocals{}
    case Push{Long{x},Push{Record{_,0n,_},EmptyStack{}}}: SetAt{1n,Long{x},SetAt{0n,Record{r,0n,fields},BaseLocals{}}}
    case _: BaseLocals{}

def choice_input(args: Stack, record: Slot) -> Locals:
  match args:
    case Push{Long{x},Push{Long{w},Push{Record{_,0n,RowData{_,_}},EmptyStack{}}}}: BaseLocals{}
    case Push{Long{x},Push{Long{w},Push{Record{_,0n,ReadOnly{_}},EmptyStack{}}}}: BaseLocals{}
    case Push{Long{x},Push{Long{w},Push{Record{_,0n,Held{_}},EmptyStack{}}}}: BaseLocals{}
    case Push{Long{x},Push{Long{w},Push{Record{_,0n,_},EmptyStack{}}}}:
      SetAt{2n,Long{x},SetAt{1n,Long{w},SetAt{0n,record,BaseLocals{}}}}
    case _: BaseLocals{}

# A later one of several joined records lies behind the first one. The lent
# fields keep their places, so the callee gets the address as it is.
def lent_at(at: Nat, record: Slot) -> Slot:
  match record:
    case Record{r,0n,fields}: Record{r,at,fields}
    case _: Unknown{}

def whole_slot(v: Slot, record: Slot) -> Slot:
  match v:
    case Record{_,0n,RowData{_,_}}: Unknown{}
    case Record{_,0n,ReadOnly{RowData{_,_}}}: Unknown{}
    case Record{q,0n,ReadOnly{fields}}: Record{q,0n,ReadOnly{fields}}
    case Record{_,0n,Held{_}}: Unknown{}
    case Record{_,0n,_}: record
    case Record{_,1n+at,RowData{_,_}}: Unknown{}
    case Record{_,1n+at,ReadOnly{_}}: Unknown{}
    case Record{_,1n+at,Held{_}}: Unknown{}
    case Record{_,1n+at,_}: lent_at(1n+at,record)
    # The same address, left behind by a part that opened single fields.
    case Mutable{_,0n,_}: record
    case Mutable{_,1n+at,_}: lent_at(1n+at,record)
    case Packed{ptr,n,data}: Packed{ptr,n,data}
    case Limit{negative,k}: Limit{negative,k}
    # Only the address counts. The callee has to bind it to a field.
    case Header{h,_}: Header{h,Unknown{}}
    case Long{x}: Long{x}
    case Full32{x}: Full32{x}
    case Signed8{x}: Signed8{x}
    case Small{x}: Small{x}
    case Flag{b}: Flag{b}
    case _: Unknown{}

def whole_input(n: Nat, args: Stack, +record: Slot, base: Locals) -> Locals:
  match n args:
    case 1n++n Push{v,rest}: SetAt{n,whole_slot(v,record),whole_input(n,rest,record,base)}
    case 0n EmptyStack{}: base
    case _ _: BaseLocals{}

# A frame address of the caller means nothing in the callee.
def buffer_slot(v: Slot, out: Slot) -> Slot:
  match v:
    case Output{h,xs,room,image}: out
    case Long{x}: Wide{x}
    case Wide{x}: Wide{x}
    case Small{x}: Small{x}
    case Flag{b}: Flag{b}
    case Limit{sign,n}: Limit{sign,n}
    case Power{n}: Power{n}
    case Pattern{bits}: Pattern{bits}
    case _: Unknown{}

def buffer_input(n: Nat, args: Stack, +out: Slot, base: Locals) -> Locals:
  match n args:
    case 1n++n Push{v,rest}: SetAt{n,buffer_slot(v,out),buffer_input(n,rest,out,base)}
    case 0n EmptyStack{}: base
    case _ _: BaseLocals{}

# A writer with its own proof answers with the whole buffer, so it only
# gets the buffer and numbers.
def known_buffer_input(n: Nat, args: Stack, +out: Slot, base: Locals) -> Locals:
  match n args:
    case 1n++n Push{Output{h,xs,room,image},rest}: SetAt{n,out,known_buffer_input(n,rest,out,base)}
    case 1n++n Push{v,rest}: SetAt{n,whole_slot(v,Unknown{}),known_buffer_input(n,rest,out,base)}
    case 0n EmptyStack{}: base
    case _ _: BaseLocals{}

# Its proof assumes these free bytes, and that it lends no record.
def only_room(needs: Needs, k: Nat) -> Bool:
  match needs:
    case Needed{Nil{},Nil{},Nil{},room,stack}: Nat.is_le(room,k)
    case _: False{}

# The event table comes first in every callee that records an event. A
# table of locals follows the event table, its flag and the code.
def wanted(n: Nat, fields: List<&2,Nat>) -> Nat:
  match n fields:
    case 0n at <> rest: at
    case 1n+n at <> rest: wanted(n,rest)
    case _ Nil{}: 0n

# An i64 argument is a pattern of 64 bits, as in subframe. A writer of
# all its bits has no proof for a larger number.
def patterns(ls: Locals) -> Locals:
  match ls:
    case SetAt{i,Wide{x},rest}: SetAt{i,Wide{B.low(64n,x)},patterns(rest)}
    case SetAt{i,v,rest}: SetAt{i,v,patterns(rest)}
    case ls: ls

def slice_length(stack: Stack, n: Nat) -> Nat:
  match stack n:
    case Push{Packed{ptr,size,data},rest} 0n: size
    case Push{v,rest} 1n+n: slice_length(rest,n)
    case _ _: 0n

def slice_lengths(slices: List<&2,Nat>, +stack: Stack) -> Nat:
  match slices:
    case Nil{}: 0n
    case n <> Nil{}: slice_length(stack,n)
    case n <> rest: Nat.add(slice_length(stack,n),slice_lengths(rest,stack))

def with_room(plan: Plan, more: Nat) -> Plan:
  match plan:
    case LendWhole{want,keys,free,0n,inner,rest}: LendWhole{want,keys,free,more,inner,rest}
    case LendWhole{want,keys,free,k,inner,rest}: LendWhole{want,keys,free,Nat.add(k,more),inner,rest}
    case _: Arrived{}

# Resolve the lengths of appended slices first.
def sized(plan: Plan, stack: Stack) -> Plan:
  match plan:
    case LendSlices{slices,call}: with_room(call,slice_lengths(slices,stack))
    case other: other

def same_header(v: Slot, field: Slot) -> Bool:
  match v field:
    case Header{h,_} Header{k,_}: Nat.is_eq(h,k)
    case _ _: False{}

def lend_to(plan: Plan, code: Code, more: List<&2,Route>, +s: Stack, +ls: Locals, top: Nat, +room: Nat,
            +r: Nat, +fields: Slot, +m: Nat) -> Walk:
  match plan code:
    case LendEvents{+want,+k,rest} Call{i,+n,fn,tail}:
      result = emit(fn,event_input(operands(n,s),r,lent_fields(fields,want,[True{}])),m,k)
      Walk{Back{land_events(result,fields,wanted(0n,want),opened_stack(below(n,s))),ls,top,Nat.sub(room,k)},tail,rest,more}
    case LendSaved{+want,+k,rest} Call{i,+n,fn,tail}:
      result = emit(fn,event_input(operands(n,s),r,lent_fields(fields,want,[True{},False{},False{},True{}])),m,k)
      Walk{Back{land_saved(result,fields,wanted(0n,want),wanted(3n,want),opened_stack(below(n,s))),ls,top,Nat.sub(room,k)},tail,rest,more}
    case LendLocal{+locals,rest} Call{i,+n,fn,tail}:
      result = run(fn,event_input(operands(n,s),r,lent_fields(fields,[locals],[True{}])),m)
      Walk{Back{land_local(result,fields,locals,opened_stack(below(n,s))),ls,top,room},tail,rest,more}
    case LendAnswer{+k,rest} Call{i,+n,Step{Known{places,S.Octets{},slot,needs},End{}},tail}:
      input = known_buffer_input(n,operands(n,s),open_buffer(fields,k),shared_inputs(ls))
      result = S.within(only_room(needs,k),known_result(places,S.Octets{},slot,input))
      Walk{Back{land_bytes(result,fields,opened_stack(below(n,s))),ls,top,Nat.sub(room,k)},tail,rest,more}
    case LendBytes{+k,rest} Call{i,+n,fn,tail}:
      result = run(fn,patterns(buffer_input(n,operands(n,s),open_buffer(fields,k),shared_inputs(ls))),m)
      Walk{Back{land_bytes(result,fields,opened_stack(below(n,s))),ls,top,Nat.sub(room,k)},tail,rest,more}
    case LendConstant{+k,rest} Call{i,+n,fn,tail}:
      result = signed_const(fn,buffer_input(n,operands(n,s),open_buffer(fields,k),shared_inputs(ls)),m)
      Walk{Back{land_bytes(result,fields,opened_stack(below(n,s))),ls,top,Nat.sub(room,k)},tail,rest,more}
    case LendChoice{rest} Call{i,+n,fn,tail}:
      result = field_const(fn,choice_input(operands(n,s),buffer_only(r,fields)),m)
      Walk{Back{land_bytes(result,fields,opened_stack(below(n,s))),ls,top,Nat.sub(room,11n)},tail,rest,more}
    case LendWhole{+want,keys,+free,+k,plan,+rest} Call{i,+n,fn,tail}:
      input = whole_input(n,operands(n,s),Record{r,0n,borrowed_fields(fields,want,free)},shared_inputs(ls))
      call : Plan = LendWhole{want,keys,free,k,plan,rest}
      Walk{Starting{call,fn,input,opened_stack(below(n,s)),ls,top,Nat.sub(room,k)},tail,rest,more}
    case _ _: broken()

# Inside a block other parts may open, so the operands below it keep
# only their numbers and the written record's address. A block leaves nothing of its own on the stack.
def numbers(s: Stack) -> Stack:
  opened_stack(s)

def left_empty(s: Stack, walk: Walk) -> Walk:
  match s:
    case EmptyStack{}: walk
    case Push{v,rest}: broken()

# The bytes of stack that a function may use on its own or through its
# callees. The runner lets any body with a frame move the pointer by the
# scratch size, whether or not it starts with a known prologue. The rounds
# of a loop are copies of one body, so the first one stands for all.
def stack_use(code: Code) -> Frames:
  match code:
    case End{}: Depth{0n,0n}
    case Step{ReadFrame{},Step{Tee{i},Step{FrameAdd{size},tail}}}:
      join_frames(Depth{larger(scratch(),frame_amount(size)),0n},stack_use(tail))
    case Step{ReadFrame{},Step{Tee{i},Step{Small32{n},Step{Add32{},tail}}}}:
      join_frames(Depth{larger(scratch(),n),0n},stack_use(tail))
    case Step{Known{places,shape,slot,Needed{at,keys,rows,k,use}},tail}: join_frames(Depth{use,0n},stack_use(tail))
    case Step{ReadFrame{},tail}: join_frames(Depth{scratch(),0n},stack_use(tail))
    case Step{WriteFrame{},tail}: join_frames(Depth{scratch(),0n},stack_use(tail))
    case Step{inst,tail}: stack_use(tail)
    case Block{body,tail}: join_frames(stack_use(body),stack_use(tail))
    case Loop{Step{Get{width},End{}},Block{body,Loop{Step{Get{again},End{}},copies}}}: stack_use(body)
    case Loop{body,tail}: join_frames(stack_use(body),stack_use(tail))
    case Call{i,n,body,tail}: join_frames(Depth{0n,peak(stack_use(body))},stack_use(tail))
    case IfVoid{yes,tail}: join_frames(stack_use(yes),stack_use(tail))
    case IfElse{yes,no,tail}: join_frames(stack_use(yes),join_frames(stack_use(no),stack_use(tail)))
    case If32{yes,no,tail}: join_frames(stack_use(yes),join_frames(stack_use(no),stack_use(tail)))
    case If64{yes,no,tail}: join_frames(stack_use(yes),join_frames(stack_use(no),stack_use(tail)))

def stack_need(code: Code) -> Nat:
  peak(stack_use(code))

def lent_room(plan: Plan) -> Nat:
  match plan:
    case LendEvents{want,k,rest}: k
    case LendSaved{want,k,rest}: k
    case LendBytes{k,rest}: k
    case LendAnswer{k,rest}: k
    case LendConstant{k,rest}: k
    case LendChoice{rest}: 11n
    case LendWhole{want,keys,free,k,plan,rest}: k
    case _: 0n

def lend_fits(plan: Plan, code: Code, top: Nat, room: Nat, limit: Nat) -> Bool:
  match code:
    case Call{i,n,fn,tail}: Bool.and(Nat.is_le(lent_room(plan),room),Nat.is_le(Nat.add(top,stack_need(fn)),limit))
    case _: False{}

# An arm of a condition with a result leaves one value.
def left_resting(s: Stack, under: Stack, ls: Locals, top: Nat, room: Nat, code: Code, plan: Plan, rest: List<&2,Route>) -> Walk:
  match s:
    case Push{v,EmptyStack{}}: Walk{Resting{Push{v,under},ls,top,room},code,plan,rest}
    case _: broken()

def left_active(s: Stack, under: Stack, ls: Locals, st: State, part: Section, top: Nat, room: Nat,
                code: Code, plan: Plan, rest: List<&2,Route>) -> Walk:
  match s:
    case Push{v,EmptyStack{}}: Walk{Active{Run{ls,Push{v,under},st},part,top,room},code,plan,rest}
    case _: broken()

def decide(s: Stack, no: Code, other: Plan, ls: Locals, st: State, part: Section, top: Nat, room: Nat,
           yes: Code, plan: Plan, rest: List<&2,Route>) -> Walk:
  match s:
    case Push{Flag{b},under}: Walk{Deciding{b,no,other,ls,st,part,top,room},yes,plan,rest}
    case _: broken()

# Nothing is open, and every write so far is part of the fields.
def resting_step(+plan: Plan, +code: Code, +more: List<&2,Route>, +s: Stack, +ls: Locals, +top: Nat, +room: Nat,
                 +r: Nat, +fields: Slot, +m: Nat, limit: Nat) -> Walk:
  match plan code more:
    case Arrived{} End{} Route{next,then,under} <> others: left_empty(s,Walk{Resting{under,ls,top,room},next,then,others})
    case Arrived{} End{} Answer{next,then,under} <> others: left_resting(s,under,ls,top,room,next,then,others)
    case Switch{Rebuilding{+at},rest} code Nil{}:
      match s top:
        case EmptyStack{} 0n:
          record : Slot = Record{r,0n,set_part(viewed_fields(fields),at,Inline{Listed{Rebuild{OriginalHeader{}}}})}
          saved : State = Editing{Listed{Rebuild{Opening{ListBefore{}}}},Record{r,at,fields}}
          locals = rebuild_locals(ls,record,False{})
          f : Flow = Run{locals,EmptyStack{},Stores{saved,Plain{Saved{}}}}
          +frame = rebuild_frame(snapshot_stride(field(fields,at)))
          Bool.pick(Walk,Bool.and(Nat.is_gt(frame,0n),Nat.is_le(frame,limit)),
            Walk{Active{f,Rebuilding{at},0n,room},code,rest,Nil{}},broken())
        case _ _: broken()
    case Switch{Rebuilding{_},rest} code more: broken()
    case Rebind{Rebuilding{_},i,at,rest} code more: broken()
    case Switch{+part,rest} code more:
      record = open_record(part,r,fields,room)
      f : Flow = Run{opened_locals(ls,record,open_output(part,fields,room)),opened_stack(s),open_state(part,fields,top,room)}
      Walk{Active{f,part,top,room},code,rest,more}
    case Retain{+part,rest} code more:
      record = open_record(part,r,fields,room)
      f : Flow = Run{shown_locals(part,retained_locals(ls,record,open_output(part,fields,room)),fields),opened_stack(s),open_state(part,fields,top,room)}
      Walk{Active{f,part,top,room},code,rest,more}
    case Rebind{+part,+i,+at,rest} code more:
      +record = open_record(part,r,fields,room)
      +st = open_state(part,fields,top,room)
      bound : Locals = SetAt{i,load32(0n,table_place(record,at),st),opened_locals(ls,record,open_output(part,fields,room))}
      f : Flow = Fork{same_header(get(ls,i),field(fields,at)),Run{bound,opened_stack(s),st},Trap{}}
      Walk{Active{f,part,top,room},code,rest,more}
    case Within{inside,rest} Block{body,tail} more:
      Walk{Resting{EmptyStack{},ls,top,room},body,inside,Route{tail,rest,numbers(s)} <> more}
    case plan code more:
      +call = sized(plan,s)
      Bool.pick(Walk,lend_fits(call,code,top,room,limit),lend_to(call,code,more,s,ls,top,room,r,fields,m),broken())

# A rebuild is the last part. No stale header or frame address can
# be read after its channel and frame have been released.
def after_rebuild(part: Section, plan: Plan, code: Code, more: List<&2,Route>, normal: Walk) -> Walk:
  match part plan code more:
    case Rebuilding{_} Arrived{} End{} Nil{}: normal
    case Rebuilding{_} _ _ _: broken()
    case _ _ _ _: normal

def active_step(plan: Plan, +code: Code, more: List<&2,Route>, +part: Section, +ls: Locals, +s: Stack, +st: State,
                +top: Nat, +room: Nat, +m: Nat) -> Walk:
  match plan code more:
    case Keep{+n,rest} code more:
      Walk{Active{part_exec(part,first_nodes(n,code),Run{ls,s,st},m,live_top(st)),part,top,room},next_nodes(n,code),rest,more}
    case Arrived{} End{} Route{next,then,under} <> others:
      left_empty(s,Walk{Active{Run{ls,under,st},part,top,room},next,then,others})
    case Arrived{} End{} Answer{next,then,under} <> others: left_active(s,under,ls,st,part,top,room,next,then,others)
    case Between{a,b,rest} IfElse{yes,no,tail} more:
      decide(s,no,b,ls,st,part,top,room,yes,a,Route{tail,rest,numbers(below(1n,s))} <> more)
    case Between{a,b,rest} If32{yes,no,tail} more:
      decide(s,no,b,ls,st,part,top,room,yes,a,Answer{tail,rest,numbers(below(1n,s))} <> more)
    case Within{inside,rest} Block{body,tail} more:
      Walk{Active{Run{ls,EmptyStack{},st},part,top,room},body,inside,Route{tail,rest,numbers(s)} <> more}
    case Within{inside,rest} IfVoid{yes,tail} more:
      Walk{Active{Run{ls,operands(1n,s),st},part,top,room},Step{Eqz32{},Step{BrIf{0n},yes}},inside,
        Route{tail,rest,numbers(below(1n,s))} <> more}
    case +plan +code +more:
      after_rebuild(part,plan,code,more,Walk{Settling{settle_part(part,st,top,room),part,s,ls},code,plan,more})

def active_jump(depth: Nat, more: List<&2,Route>, part: Section, ls: Locals, st: State, top: Nat, room: Nat) -> Walk:
  match depth more:
    case 0n Route{next,then,under} <> others: Walk{Active{Run{ls,under,st},part,top,room},next,then,others}
    case 1n+d Route{next,then,under} <> others: Walk{Active{Jump{d,ls,st},part,top,room},End{},Arrived{},others}
    case 0n Answer{next,then,under} <> others: broken()
    case 1n+d Answer{next,then,under} <> others: Walk{Active{Jump{d,ls,st},part,top,room},End{},Arrived{},others}
    case _ Nil{}: broken()

# An upper bound of the visits. Every instruction can fork at most once.
def code_size(code: Code) -> Nat:
  match code:
    case End{}: 1n
    case Step{i,tail}: 1n+code_size(tail)
    case Block{body,tail}: 4n+Nat.add(code_size(body),code_size(tail))
    case Loop{body,tail}: 1n+code_size(tail)
    case IfVoid{yes,tail}: 4n+Nat.add(code_size(yes),code_size(tail))
    case IfElse{yes,no,tail}: 1n+Nat.add(code_size(yes),Nat.add(code_size(no),code_size(tail)))
    case If32{yes,no,tail}: 1n+Nat.add(code_size(yes),Nat.add(code_size(no),code_size(tail)))
    case If64{yes,no,tail}: 1n+Nat.add(code_size(yes),Nat.add(code_size(no),code_size(tail)))
    case Call{i,n,fn,tail}: 4n+code_size(tail)

def plan_size(plan: Plan) -> Nat:
  match plan:
    case Arrived{}: 4n
    case Keep{n,rest}: 1n+plan_size(rest)
    case Switch{part,rest}: 3n+plan_size(rest)
    case Retain{part,rest}: 3n+plan_size(rest)
    case Rebind{part,i,at,rest}: 4n+plan_size(rest)
    case LendSlices{slices,call}: plan_size(call)
    case Within{inside,rest}: 1n+Nat.add(plan_size(inside),plan_size(rest))
    case Turns{inside}: 4n+plan_size(inside)
    case Round{room,free,inside}: 4n+plan_size(inside)
    case Between{yes,no,rest}: 4n+Nat.add(plan_size(yes),Nat.add(plan_size(no),plan_size(rest)))
    case LendEvents{want,k,rest}: 4n+plan_size(rest)
    case LendSaved{want,k,rest}: 4n+plan_size(rest)
    case LendLocal{locals,rest}: 4n+plan_size(rest)
    case LendBytes{k,rest}: 4n+plan_size(rest)
    case LendAnswer{k,rest}: 4n+plan_size(rest)
    case LendConstant{k,rest}: 4n+plan_size(rest)
    case LendChoice{rest}: 4n+plan_size(rest)
    case LendWhole{want,keys,free,k,plan,rest}: 4n+plan_size(rest)

def procedure_run(depth: Nat, fuel: Nat, walk: Walk, +r: Nat, +fields: Slot, +keys: List<&2,Nat>, +m: Nat, +limit: Nat) -> S.Value:
  match depth fuel walk:
    case _ _ Walk{Resting{s,ls,0n,room},End{},Arrived{},Nil{}}: procedure_result(s,fields,keys)
    case +depth 1n++n Walk{Active{Fork{b,yes,no},+part,+top,+room},+code,+plan,+rest}:
      S.choose(S.bit(b),procedure_run(depth,n,Walk{Active{yes,part,top,room},code,plan,rest},r,fields,keys,m,limit),
        procedure_run(depth,n,Walk{Active{no,part,top,room},code,plan,rest},r,fields,keys,m,limit))
    case +depth 1n++n Walk{Deciding{b,no,other,+ls,+st,+part,+top,+room},yes,plan,+rest}:
      S.choose(S.bit(b),procedure_run(depth,n,Walk{Active{Run{ls,EmptyStack{},st},part,top,room},yes,plan,rest},r,fields,keys,m,limit),
        procedure_run(depth,n,Walk{Active{Run{ls,EmptyStack{},st},part,top,room},no,other,rest},r,fields,keys,m,limit))
    case depth 1n+n Walk{Active{Run{ls,s,st},part,top,room},code,plan,rest}:
      procedure_run(depth,n,active_step(plan,code,rest,part,ls,s,st,top,room,m),r,fields,keys,m,limit)
    case depth 1n+n Walk{Active{Jump{d,ls,st},part,top,room},code,plan,rest}:
      procedure_run(depth,n,active_jump(d,rest,part,ls,st,top,room),r,fields,keys,m,limit)
    case depth 1n+n Walk{Settling{Contents{S.Good{a},top,room},part,s,ls},code,plan,rest}:
      procedure_run(depth,n,Walk{Resting{s,ls,top,room},code,plan,rest},r,settled_fields(part,fields,a),keys,m,limit)
    case depth 1n+n Walk{Settling{Values{entries,top,room},part,s,ls},code,plan,rest}:
      procedure_run(depth,n,Walk{Resting{s,ls,top,room},code,plan,rest},r,settled_entries(part,fields,entries),keys,m,limit)
    case depth 1n+n Walk{Settling{Unchanged{top,room},part,s,ls},code,plan,rest}:
      procedure_run(depth,n,Walk{Resting{s,ls,top,room},code,plan,rest},r,fields,keys,m,limit)
    case depth 1n+n Walk{Settling{HeldRow{at,end,data,top,room},part,s,ls},code,plan,rest}:
      procedure_run(depth,n,hold_frame(at,end,data,top,room,s,ls,code,plan,rest),r,fields,keys,m,limit)
    case depth 1n+n Walk{Resting{s,ls,top,room},code,plan,rest}:
      procedure_run(depth,n,resting_step(plan,code,rest,s,ls,top,room,r,fields,m,limit),r,fields,keys,m,limit)
    case depth 1n+n Walk{Back{Landed{new,s},ls,top,room},code,plan,rest}:
      procedure_run(depth,n,Walk{Resting{s,ls,top,room},code,plan,rest},r,new,keys,m,limit)
    case depth 1n+n Walk{Starting{LendWhole{+want,+inner,+free,+k,Arrived{},_},Step{Known{places,shape,slot,needs},End{}},input,s,ls,top,room},code,after,rest}:
      result = S.within(lends(needs,want,inner,free,k),known_result(places,shape,slot,input))
      procedure_run(depth,n,Walk{Back{land_known(result,fields,want,inner,free,s),ls,top,room},code,after,rest},r,fields,keys,m,limit)
    case 1n++depth 1n+n Walk{Starting{LendWhole{+want,inner,+free,k,+plan,_},+fn,input,s,ls,+top,room},code,after,rest}:
      result = procedure_run(depth,Nat.add(code_size(fn),plan_size(plan)),
        Walk{Resting{EmptyStack{},input,0n,k},fn,plan,Nil{}},r,borrowed_fields(fields,want,free),inner,m,Nat.sub(limit,top))
      procedure_run(1n+depth,n,Walk{Back{land_whole(result,fields,want,free,s),ls,top,room},code,after,rest},r,fields,keys,m,limit)
    case _ _ _: S.Fault{}

# The turns of a callee with loops. Its code already holds the copies, so its
# size would depend on the inputs. A turn only takes a step of the plan, and a
# number that is too small only loses the answer.
def plan_turns(+plan: Plan) -> Nat:
  Nat.mul(4n,plan_size(plan))

# Round marks a place that only the machine can reach, between two rounds. In a
# given plan it would run a copy of the body where the code does something else.
def without_rounds(plan: Plan) -> Bool:
  match plan:
    case Arrived{}: True{}
    case Round{room,free,inside}: False{}
    case Keep{n,rest}: without_rounds(rest)
    case Switch{part,rest}: without_rounds(rest)
    case Retain{part,rest}: without_rounds(rest)
    case Rebind{part,i,at,rest}: without_rounds(rest)
    case Within{inside,rest}: Bool.and(without_rounds(inside),without_rounds(rest))
    case Turns{inside}: without_rounds(inside)
    case Between{yes,no,rest}: Bool.and(without_rounds(yes),Bool.and(without_rounds(no),without_rounds(rest)))
    case LendEvents{want,k,rest}: without_rounds(rest)
    case LendSaved{want,k,rest}: without_rounds(rest)
    case LendLocal{locals,rest}: without_rounds(rest)
    case LendBytes{k,rest}: without_rounds(rest)
    case LendAnswer{k,rest}: without_rounds(rest)
    case LendConstant{k,rest}: without_rounds(rest)
    case LendChoice{rest}: without_rounds(rest)
    case LendWhole{want,keys,free,k,own,rest}: Bool.and(without_rounds(own),without_rounds(rest))
    case LendSlices{slices,call}: without_rounds(call)

# Whether a loop that runs by a plan is still open.
def between_rounds(more: List<&2,Route>) -> Bool:
  match more:
    case Nil{}: False{}
    case Route{_,Round{_,_,_},_} <> rest: True{}
    case _ <> rest: between_rounds(rest)

# A round that can open the frame again could write over a row that is held
# there, so no local leads to it any more.
def without_held(ls: Locals) -> Locals:
  match ls:
    case SetAt{i,v,old}: SetAt{i,free_held(v),without_held(old)}
    case VariablesAt{places,v,old}: VariablesAt{places,v,without_held(old)}
    case GlobalView{x,y,z,xs,old}: GlobalView{x,y,z,xs,without_held(old)}
    case ImageAt{x,y,z,ptr,xs,old}: ImageAt{x,y,z,ptr,xs,without_held(old)}
    case FlagAt{x,y,z,bit,old}: FlagAt{x,y,z,bit,without_held(old)}
    case AnswersAt{i,answers,old}: AnswersAt{i,answers,without_held(old)}
    case BaseLocals{}: BaseLocals{}
    case EmptyPages{}: EmptyPages{}

def round_locals(still: Bool, ls: Locals) -> Locals:
  match still:
    case True{}: ls
    case False{}: without_held(ls)

# Whether the plan of a round can copy a row to this frame. All three
# ways of opening a part can open Holding. A callee uses its own frame,
# so follow the continuation of a call and leave its inner plan alone.
def holds_again(plan: Plan) -> Bool:
  match plan:
    case Switch{Holding{},rest}: True{}
    case Switch{part,rest}: holds_again(rest)
    case Retain{Holding{},rest}: True{}
    case Retain{part,rest}: holds_again(rest)
    case Rebind{Holding{},i,at,rest}: True{}
    case Rebind{part,i,at,rest}: holds_again(rest)
    case Keep{n,rest}: holds_again(rest)
    case Within{inside,rest}: Bool.or(holds_again(inside),holds_again(rest))
    case Between{yes,no,rest}: Bool.or(holds_again(yes),Bool.or(holds_again(no),holds_again(rest)))
    case LendWhole{want,keys,free,k,own,rest}: holds_again(rest)
    case LendSlices{slices,LendWhole{want,keys,free,k,own,rest}}: holds_again(rest)
    case LendEvents{want,k,rest}: holds_again(rest)
    case LendSaved{want,k,rest}: holds_again(rest)
    case LendLocal{locals,rest}: holds_again(rest)
    case LendChoice{rest}: holds_again(rest)
    case LendAnswer{k,rest}: holds_again(rest)
    case LendBytes{k,rest}: holds_again(rest)
    case LendConstant{k,rest}: holds_again(rest)
    case other: False{}

# Such a round can store a new copy over the old one. The address of the old copy
# is an ordinary address into the frame again, which shows nothing of the bytes.
# Behind the copy nothing says how far an address may lie from the frame.
def written_again(v: Slot) -> Slot:
  match v:
    case Record{+end,+at,Held{fields}}: Bool.pick(Slot,Nat.is_lt(at,end),Frame{at},Unknown{})
    case other: other

def frames_again(ls: Locals) -> Locals:
  match ls:
    case SetAt{i,v,old}: SetAt{i,written_again(v),frames_again(old)}
    case VariablesAt{places,v,old}: VariablesAt{places,v,frames_again(old)}
    case GlobalView{x,y,z,xs,old}: GlobalView{x,y,z,xs,frames_again(old)}
    case ImageAt{x,y,z,ptr,xs,old}: ImageAt{x,y,z,ptr,xs,frames_again(old)}
    case FlagAt{x,y,z,bit,old}: FlagAt{x,y,z,bit,frames_again(old)}
    case AnswersAt{i,answers,old}: AnswersAt{i,answers,frames_again(old)}
    case BaseLocals{}: BaseLocals{}
    case EmptyPages{}: EmptyPages{}

# No operand below the loop may show the old copy either.
def without_copies(s: Stack) -> Stack:
  match s:
    case Push{v,rest}: Push{free_held(v),without_copies(rest)}
    case EmptyStack{}: EmptyStack{}

def copies_gone(again: Bool, rest: List<&2,Route>) -> List<&2,Route>:
  match again rest:
    case False{} rest: rest
    case True{} Nil{}: Nil{}
    case True{} Route{code,plan,under} <> more: Route{code,plan,without_copies(under)} <> copies_gone(True{},more)
    case True{} Answer{code,plan,under} <> more: Answer{code,plan,without_copies(under)} <> copies_gone(True{},more)

# The locals between two rounds. Which part ran last must not matter to the
# next round, so they lose what that part showed of the record.
def settled_round(r: Nat, +width: Nat, again: Bool, +ls: Locals) -> Locals:
  opened_locals(new_round(width,Bool.pick(Locals,again,frames_again(ls),ls)),Record{r,0n,Unknown{}},Unknown{})

# The same for a function with loops. A choice inside a part costs no turn
# here: a loop can make one in each round, and no number of turns that
# follows from the code covers them all.
# A loop that needs several parts in a round follows a plan, Turns. The
# copies of its body are then taken apart one by one: `copies` holds the ones
# that are left, and each round starts with all turns again. The mark before a
# copy goes first, so only the start of a round waits for the copies. Only one such
# loop is open at a time, because an inner one would replace the copies.
# Each round finds the free bytes and rows that were there when the loop
# began. That is an assumption of the statement, like the number of them.
def looped_run(depth: Nat, turns: Nat, copies: Code, fuel: Nat, walk: Walk, +full: Nat, +r: Nat, +fields: Slot, +keys: List<&2,Nat>, +m: Nat, +limit: Nat) -> S.Value:
  match depth turns copies fuel walk:
    case _ _ _ _ Walk{Resting{s,ls,0n,room},End{},Arrived{},Nil{}}: procedure_result(s,fields,keys)
    case +depth +turns +copies +n Walk{Active{Fork{b,yes,no},+part,+top,+room},+code,+plan,+rest}:
      S.choose(S.bit(b),looped_run(depth,turns,copies,n,Walk{Active{yes,part,top,room},code,plan,rest},full,r,fields,keys,m,limit),
        looped_run(depth,turns,copies,n,Walk{Active{no,part,top,room},code,plan,rest},full,r,fields,keys,m,limit))
    case +depth +turns +copies 1n++n Walk{Deciding{b,no,other,+ls,+st,+part,+top,+room},yes,plan,+rest}:
      S.choose(S.bit(b),looped_run(depth,turns,copies,n,Walk{Active{Run{ls,EmptyStack{},st},part,top,room},yes,plan,rest},full,r,fields,keys,m,limit),
        looped_run(depth,turns,copies,n,Walk{Active{Run{ls,EmptyStack{},st},part,top,room},no,other,rest},full,r,fields,keys,m,limit))
    case depth turns copies 1n+n Walk{Active{Run{ls,s,st},part,top,room},code,plan,rest}:
      looped_run(depth,turns,copies,n,active_step(plan,code,rest,part,ls,s,st,top,room,m),full,r,fields,keys,m,limit)
    case depth turns copies 1n+n Walk{Active{Jump{d,ls,st},part,top,room},code,plan,rest}:
      looped_run(depth,turns,copies,n,active_jump(d,rest,part,ls,st,top,room),full,r,fields,keys,m,limit)
    case depth turns copies 1n+n Walk{Settling{Contents{S.Good{a},top,room},part,s,ls},code,plan,rest}:
      looped_run(depth,turns,copies,n,Walk{Resting{s,ls,top,room},code,plan,rest},full,r,settled_fields(part,fields,a),keys,m,limit)
    case depth turns copies 1n+n Walk{Settling{Values{entries,top,room},part,s,ls},code,plan,rest}:
      looped_run(depth,turns,copies,n,Walk{Resting{s,ls,top,room},code,plan,rest},full,r,settled_entries(part,fields,entries),keys,m,limit)
    case depth turns copies 1n+n Walk{Settling{Unchanged{top,room},part,s,ls},code,plan,rest}:
      looped_run(depth,turns,copies,n,Walk{Resting{s,ls,top,room},code,plan,rest},full,r,fields,keys,m,limit)
    case depth turns copies 1n+n Walk{Settling{HeldRow{at,end,data,top,room},part,s,ls},code,plan,rest}:
      looped_run(depth,turns,copies,n,hold_frame(at,end,data,top,room,s,ls,code,plan,rest),full,r,fields,keys,m,limit)
    case depth 1n+turns _ 1n+n Walk{Resting{EmptyStack{},ls,top,+room},+code,Turns{inside},+rest}:
      Bool.pick(S.Value,between_rounds(rest),S.Fault{},
        looped_run(depth,turns,code,n,Walk{Resting{EmptyStack{},ls,top,room},End{},Round{room,free_fields(fields),inside},rest},full,r,fields,keys,m,limit))
    case depth turns Loop{Step{Get{width},End{}},next} _ Walk{Resting{EmptyStack{},ls,top,_},End{},Round{+room,+free,+inside},rest}:
      +again = holds_again(inside)
      looped_run(depth,turns,next,full,
        Walk{Resting{EmptyStack{},settled_round(r,width,again,ls),top,room},End{},Round{room,free,inside},copies_gone(again,rest)},
        full,r,restocked_fields(fields,free),keys,m,limit)
    case depth turns Block{+body,next} _ Walk{Resting{EmptyStack{},ls,top,room},End{},Round{+full_room,+free,+inside},rest}:
      looped_run(depth,turns,next,full,
        Walk{Resting{EmptyStack{},round_locals(spares(inside,body,False{}),ls),top,room},body,inside,Route{End{},Round{full_room,free,inside},EmptyStack{}} <> rest},
        full,r,fields,keys,m,limit)
    case depth turns copies 1n+n Walk{Resting{s,ls,top,room},code,plan,rest}:
      looped_run(depth,turns,copies,n,resting_step(plan,code,rest,s,ls,top,room,r,fields,m,limit),full,r,fields,keys,m,limit)
    case depth turns copies 1n+n Walk{Back{Landed{new,s},ls,top,room},code,plan,rest}:
      looped_run(depth,turns,copies,n,Walk{Resting{s,ls,top,room},code,plan,rest},full,r,new,keys,m,limit)
    case depth turns copies 1n+n Walk{Starting{LendWhole{+want,+inner,+free,+k,Arrived{},_},Step{Known{places,shape,slot,needs},End{}},input,s,ls,top,room},code,after,rest}:
      result = S.within(lends(needs,want,inner,free,k),known_result(places,shape,slot,input))
      looped_run(depth,turns,copies,n,Walk{Back{land_known(result,fields,want,inner,free,s),ls,top,room},code,after,rest},full,r,fields,keys,m,limit)
    case 1n++depth +turns +copies 1n+n Walk{Starting{LendWhole{+want,inner,+free,k,+plan,_},+fn,input,s,ls,+top,room},code,after,rest}:
      result = looped_run(depth,plan_size(plan),End{},plan_turns(plan),
        Walk{Resting{EmptyStack{},input,0n,k},fn,plan,Nil{}},plan_turns(plan),r,borrowed_fields(fields,want,free),inner,m,Nat.sub(limit,top))
      looped_run(1n+depth,turns,copies,n,Walk{Back{land_whole(result,fields,want,free,s),ls,top,room},code,after,rest},full,r,fields,keys,m,limit)
    case _ _ _ _ _: S.Fault{}

# Loops that only read run inside one part, copied as often as their limits
# say. The stack and the number of turns are those of the original code,
# since a turn never enters a loop.
def procedure_looped(+depth: Nat, +code: Code, +ls: Locals, base: Slot, +m: Nat, +plan: Plan, +keys: List<&2,Nat>,
                     room: Nat, +limit: Nat, copies: Code) -> S.Value:
  match base:
    case Record{_,0n,RowData{_,_}}: S.Fault{}
    case Record{_,0n,ReadOnly{_}}: S.Fault{}
    case Record{r,0n,fields}:
      +size = Nat.add(code_size(code),plan_size(plan))
      S.within(Bool.and(without_rounds(plan),Nat.is_le(stack_need(code),limit)),
        looped_run(depth,plan_size(plan),End{},size,Walk{Resting{EmptyStack{},ls,0n,room},copies,plan,Nil{}},size,r,fields,keys,m,limit))
    case _: S.Fault{}

def run_looped(+at: Nat, +depth: Nat, +code: Code, +ls: Locals, +m: Nat, +plan: Plan, +keys: List<&2,Nat>, +room: Nat, +limit: Nat,
               +width: Nat, +trips: Trips, +callees: Callees) -> S.Value:
  procedure_looped(depth,code,ls,get(ls,at),m,plan,keys,room,limit,with_trips(code,width,trips,callees))

def procedure_open(+depth: Nat, +code: Code, +ls: Locals, base: Slot, +m: Nat, +plan: Plan, +keys: List<&2,Nat>,
                   room: Nat, +limit: Nat) -> S.Value:
  match base:
    case Record{_,0n,RowData{_,_}}: S.Fault{}
    case Record{_,0n,ReadOnly{_}}: S.Fault{}
    case Record{r,0n,fields}:
      S.within(Nat.is_le(stack_need(code),limit),
        procedure_run(depth,Nat.add(code_size(code),plan_size(plan)),Walk{Resting{EmptyStack{},ls,0n,room},code,plan,Nil{}},r,fields,keys,m,limit))
    case _: S.Fault{}

# The room and the limit are assumptions of the statement: free bytes in
# the buffer, and bytes of stack for the function and all its callees.
def run_procedure(+depth: Nat, +code: Code, +ls: Locals, +m: Nat, +plan: Plan, +keys: List<&2,Nat>, +room: Nat, +limit: Nat) -> S.Value:
  procedure_open(depth,code,ls,get(ls,0n),m,plan,keys,room,limit)

# The same for the record of all module variables. No local holds it.
def run_module(+depth: Nat, +code: Code, +ls: Locals, +m: Nat, +plan: Plan, +keys: List<&2,Nat>, +room: Nat, +limit: Nat) -> S.Value:
  procedure_open(depth,code,ls,module_record(ls),m,plan,keys,room,limit)

# The same with records beside the written one, which has the given place.
# The others are marked as read only, and stay as they are.
def run_beside(+at: Nat, +depth: Nat, +code: Code, +ls: Locals, +m: Nat, +plan: Plan, +keys: List<&2,Nat>, +room: Nat, +limit: Nat) -> S.Value:
  procedure_open(depth,code,ls,get(ls,at),m,plan,keys,room,limit)

# The same for several written records. The list of fields holds them one
# after the other, each from an offset that no address of an earlier one
# reaches, and the keys of a later one follow all fields of the ones before
# it. The result takes them apart again.
def lower_fields(+n: Nat, a: S.Atom) -> S.Atom:
  match a:
    case S.Field{+k,v,+rest}: Bool.pick(S.Atom,Nat.is_lt(k,n),S.Field{k,v,lower_fields(n,rest)},lower_fields(n,rest))
    case _: S.EmptyRecord{}

def upper_fields(+n: Nat, a: S.Atom) -> S.Atom:
  match a:
    case S.Field{+k,v,+rest}: Bool.pick(S.Atom,Nat.is_lt(k,n),upper_fields(n,rest),S.Field{Nat.sub(k,n),v,upper_fields(n,rest)})
    case _: S.EmptyRecord{}

def split_fields(sizes: List<&2,Nat>, +a: S.Atom) -> S.Atom:
  match sizes:
    case Nil{}: a
    case +n <> rest: S.Pair{lower_fields(n,a),split_fields(rest,upper_fields(n,a))}

def split_records(+sizes: List<&2,Nat>, result: S.Value) -> S.Value:
  match result:
    case S.Good{S.Pair{number,record}}: S.Good{S.Pair{number,split_fields(sizes,record)}}
    case S.Good{record}: S.Good{split_fields(sizes,record)}
    case S.Fault{}: S.Fault{}

def run_joined(+sizes: List<&2,Nat>, +at: Nat, +depth: Nat, +code: Code, +ls: Locals, +m: Nat, +plan: Plan, +keys: List<&2,Nat>,
               +room: Nat, +limit: Nat) -> S.Value:
  split_records(sizes,run_beside(at,depth,code,ls,m,plan,keys,room,limit))

# The same with a limit for each loop.
def run_joined_looped(+sizes: List<&2,Nat>, +at: Nat, +depth: Nat, +code: Code, +ls: Locals, +m: Nat, +plan: Plan, +keys: List<&2,Nat>,
                      +room: Nat, +limit: Nat, +width: Nat, +trips: Trips, +callees: Callees) -> S.Value:
  split_records(sizes,run_looped(at,depth,code,ls,m,plan,keys,room,limit,width,trips,callees))

# A function can store a floating-point value in its own stack frame and
# read the bytes back. The frame starts empty and lies above every record,
# so each instruction reaches either the frame or the record. The bytes
# of a value are the low-order digits of its bit pattern.
def frame_word(i: Instr, v: Slot) -> Slot:
  match i v:
    case StoreF32{} Float32{x}: Parcel{S.byte_image(4n,x)}
    case StoreF64{} Float64{x}: Parcel{S.byte_image(8n,x)}
    case StoreBytes32{} Flag{False{}}: Parcel{S.byte_image(4n,0n)}
    case StoreBytes32{} Parcel{+xs}: Bool.pick(Slot,Nat.is_eq(S.count(xs),4n),Parcel{xs},Unknown{})
    case StoreBytes64{} Long{x}: Parcel{S.byte_image(8n,x)}
    case StoreBytes64{} Parcel{+xs}: Bool.pick(Slot,Nat.is_eq(S.count(xs),8n),Parcel{xs},Unknown{})
    case _ _: Unknown{}

def frame_byte(v: Slot) -> Slot:
  match v:
    case Parcel{x <> Nil{}}: Small{x}
    case _: Unknown{}

# A writer keeps its frame and its output in one state. It copies the
# bytes from the frame to the output without reading them one by one.
def image_step(i: Instr, s: Stack, ls: Locals, +frame: State, m: Nat, budget: Nat) -> Flow:
  match i s:
    case StoreF32{} Push{v,Push{Frame{at},rest}}: write_bytes(frame_word(StoreF32{},v),Frame{at},ls,rest,frame)
    case StoreF64{} Push{v,Push{Frame{at},rest}}: write_bytes(frame_word(StoreF64{},v),Frame{at},ls,rest,frame)
    case StoreBytes32{} Push{v,Push{Frame{at},rest}}: write_bytes(frame_word(StoreBytes32{},v),Frame{at},ls,rest,frame)
    case StoreBytes64{} Push{v,Push{Frame{at},rest}}: write_bytes(frame_word(StoreBytes64{},v),Frame{at},ls,rest,frame)
    case LoadBytes32{} Push{Frame{at},rest}: push(block_load(4n,Frame{at},frame),ls,rest,frame)
    case Add32{} Push{Offset{n},Push{Frame{at},rest}}: literal_address(Nat.add(at,n),ls,rest,frame)
    # The array has one element and its index is a constant.
    case Gt32{} Push{Flag{b},Push{Flag{a},rest}}: Run{ls,Push{Flag{Bool.and(a,Bool.not(b))},rest},frame}
    case op stack: advance_step(op,stack,ls,frame,m,budget)

def writer_step(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  image_step(i,s,ls,state,m,budget)

def write_values(+code: Code, +ls: Locals, m: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},prepare(ls,initial(get(ls,0n)))}
  observe(drive(~writer_step,~nested,code,start,m,10n,10n,allowance(code)))

# The trip counter and its byte offset are constants. Settle them, so that
# a later use does not repeat the arithmetic behind them.
def value_step(i: Instr, s: Stack, ls: Locals, +frame: State, m: Nat, budget: Nat) -> Flow:
  match i s:
    case Load8{} Push{Frame{at},rest}: push(frame_byte(block_load(1n,Frame{at},frame)),ls,rest,frame)
    case Mul64{} Push{Long{8n},Push{Long{x},rest}}: settle_byte(S.multiply(64n,x,8n),k => Run{ls,Push{Long{k},rest},frame})
    case Add64{} Push{Long{1n},Push{Long{x},rest}}: settle_byte(S.sum(64n,x,1n),k => Run{ls,Push{Long{k},rest},frame})
    case Or64{} Push{Shifted64{x,n},Push{Long{a},rest}}:
      settle_byte(B.low(6n,n),k => Run{ls,Push{Long{B.word_or(64n,a,B.low(64n,B.shift(k,x)))},rest},frame})
    # There is no output buffer that bounds a 32-bit count.
    case Extend32{} Push{Offset{n},rest}: Run{ls,Push{Long{B.low(32n,n)},rest},frame}
    case op stack: image_step(op,stack,ls,frame,m,budget)

def beside_record(mine: Bool, i: Instr, s: Stack, ls: Locals, record: State, frame: State, m: Nat, budget: Nat) -> Flow:
  match mine:
    case True{}: ahead(frame,advance_step(i,s,ls,record,m,budget))
    case False{}: beside(record,value_step(i,s,ls,frame,m,budget))

def beside_values(+i: Instr, +s: Stack, ls: Locals, record: State, frame: State, m: Nat, budget: Nat) -> Flow:
  beside_record(record_operand(i,s),i,s,ls,record,frame,m,budget)

def values_step(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Stores{record,frame}: beside_values(i,s,ls,record,frame,m,budget)
    case _: Trap{}

# A loop over the bytes of one value takes at most sixteen trips and a
# final test. No trip can allocate another frame.
def values_turn(remaining: Nat, body: Code, ls: Locals, state: State, m: Nat) -> Flow:
  drive(~values_step,~nested,body,Run{ls,EmptyStack{},state},m,0n,0n,0n)

def values_loop(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match body:
    case Step{Get{i},Step{Get{j},Step{GeS64{},rest}}}:
      rounds_by(~values_turn,17n,Step{Get{i},Step{Get{j},Step{GeS64{},rest}}},Jump{0n,ls,state},m)
    case other: loop_result(other,ls,state,first)

# The frame has to be released on every path to the end.
def observe_values(f: Flow) -> S.Value:
  match f:
    case Run{ls,s,Stores{record,Writing{Saved{},Nil{},Nil{},0n,0n,0n,Area{0n,mem,Unknown{}}}}}: observe(Run{ls,s,record})
    case Fork{b,yes,no}: S.choose(S.bit(b),observe_values(yes),observe_values(no))
    case _: S.Fault{}

def run_values(+code: Code, +ls: Locals, m: Nat) -> S.Value:
  frame : State = Writing{Saved{},Nil{},Nil{},0n,0n,0n,Area{0n,BaseLocals{},Unknown{}}}
  start : Flow = Run{ls,EmptyStack{},Stores{prepare(ls,initial(get(ls,0n))),frame}}
  observe_values(drive(~values_step,~values_loop,code,start,m,10n,10n,allowance(code)))

# A function can keep the row numbers of a table in several index arrays,
# enlarge or refill them and append a row to the table. All of them are
# dynamic arrays of one exclusive record, and their rows never move.
# The frame holds at most one area with a known content: bytes that are
# zero, a copied row, or the leading words of a new row.
def frame_top(st: State) -> Nat:
  match st:
    case Copying{sp,top,old}: top
    case _: 0n

# The words of a new row, the last one first. Each one is followed by the
# next address, so the row has no gaps.
def noted_cell(+width: Nat, value: Slot) -> List<&2,S.Cell>:
  match value:
    case AllOnes32{}: Bool.pick(List<&2,S.Cell>,Nat.is_eq(width,4n),[S.Ones{32n}],Nil{})
    case Offset{x}: Bool.pick(List<&2,S.Cell>,Nat.is_eq(width,4n),[S.Scalar{B.low(32n,x)}],Nil{})
    case Flag{False{}}: [S.Scalar{0n}]
    case Long{x}: Bool.pick(List<&2,S.Cell>,Nat.is_eq(width,8n),[S.Scalar{x}],Nil{})
    case Limit{True{},0n}: Bool.pick(List<&2,S.Cell>,Nat.is_eq(width,8n),[S.Ones{64n}],Nil{})
    case _: Nil{}

def noted_before(edit: Slot, +at: Nat) -> Slot:
  match edit:
    case Entry{+off,+width,value,rest}:
      Bool.pick(Slot,Nat.is_eq(Nat.add(off,width),at),Entry{off,width,value,rest},Unknown{})
    case _: Unknown{}

def note_word(cells: List<&2,S.Cell>, +at: Nat, +width: Nat, value: Slot, ls: Locals, s: Stack, +st: State, fields: Slot, edit: Slot) -> Flow:
  match cells:
    case c <> Nil{}:
      Fork{Nat.is_le(Nat.add(at,width),frame_top(st)),
        Run{ls,s,index_state(st,fields,Entry{at,width,value,noted_before(edit,at)})},Trap{}}
    case _: Trap{}

def noted_words(edit: Slot) -> Nat:
  match edit:
    case Entry{off,width,value,rest}: 1n+noted_words(rest)
    case _: 0n

def column_count(cols: Slot) -> Nat:
  match cols:
    case Column{off,key,kind,more}: 1n+column_count(more)
    case _: 0n

def has_column(cols: Slot, +base: Nat, +at: Nat, +width: Nat, +ordinal: Nat) -> Bool:
  match cols:
    case Column{off,+key,+kind,more}:
      here = Bool.and(Nat.is_eq(Nat.add(base,off),at),Bool.and(Nat.is_eq(column_size(kind),width),Nat.is_eq(key,ordinal)))
      Bool.or(here,has_column(more,base,at,width,ordinal))
    case _: False{}

# The words fill the row from its base to its end, and each one is the
# whole column with the same place in declaration order.
def fills_row(edit: Slot, +cols: Slot, +base: Nat, +end: Nat) -> Bool:
  match edit:
    case Entry{+off,+width,value,+rest}:
      last = Bool.and(Nat.is_eq(Nat.add(off,width),end),has_column(cols,base,off,width,noted_words(rest)))
      Bool.and(last,fills_row(rest,cols,base,off))
    case _: Nat.is_eq(base,end)

def note_front(word: List<&2,S.Cell>, cells: List<&2,S.Cell>) -> List<&2,S.Cell>:
  match word:
    case c <> more: c <> cells
    case Nil{}: cells

def noted_cells(edit: Slot, cells: List<&2,S.Cell>) -> List<&2,S.Cell>:
  match edit:
    case Entry{off,width,value,rest}: noted_cells(rest,note_front(noted_cell(width,value),cells))
    case _: cells

def growing_stride(value: Slot) -> Nat:
  match value:
    case Header{h,Rows{p,w,Growable{key,cols},xs}}: w
    case _: 0n

def growing_columns(value: Slot) -> Slot:
  match value:
    case Header{h,Rows{p,w,Growable{key,cols},xs}}: cols
    case _: Unknown{}

# One row behind the current ones. The space was checked for its bytes.
def note_row(+edit: Slot, key: Nat, +stride: Nat, +at: Nat, +length: Nat, +n: Nat, fields: Slot, ls: Locals, s: Stack, st: State) -> Flow:
  match fields:
    case Cell{+owner,Enlarge{Room{agreed,seen,bytes}},+rest}:
      +cols = growing_columns(field(rest,owner))
      whole = Bool.and(fills_row(edit,cols,at,Nat.add(at,n)),Nat.is_eq(column_count(cols),noted_words(edit)))
      same = Bool.and(Bool.and(Nat.is_eq(key,owner),Nat.is_eq(n,stride)),whole)
      rows = S.rows(rows_in(field(rest,owner)))
      current = Bool.and(agreed,Bool.and(Nat.is_eq(bytes,stride),Bool.and(Nat.is_eq(seen,length),Nat.is_eq(length,rows))))
      Fork{same,Run{ls,s,index_state(st,Cell{owner,Enlarge{Copied{current,noted_cells(edit,Nil{}),False{}}},rest},Unknown{})},Trap{}}
    case _: Trap{}

# The same for a single word that is stored at the cursor itself.
def note_number(cells: List<&2,S.Cell>, key: Nat, +stride: Nat, +length: Nat, fields: Slot, ls: Locals, s: Stack, st: State, edit: Slot) -> Flow:
  match cells fields:
    case c <> Nil{} Cell{+owner,Enlarge{Room{agreed,seen,bytes}},+rest}:
      whole = dword_columns(growing_columns(field(rest,owner)),0n,1n)
      same = Bool.and(Bool.and(Nat.is_eq(key,owner),Nat.is_eq(stride,4n)),whole)
      rows = S.rows(rows_in(field(rest,owner)))
      current = Bool.and(agreed,Bool.and(Nat.is_eq(bytes,stride),Bool.and(Nat.is_eq(seen,length),Nat.is_eq(length,rows))))
      Fork{same,Run{ls,s,index_state(st,Cell{owner,Enlarge{Copied{current,[c],False{}}},rest},edit)},Trap{}}
    case _ _: Trap{}

# Several zero words from an area of the frame that holds only zeros.
def note_zeros(edit: Slot, +at: Nat, +n: Nat, factor: Nat, key: Nat, +stride: Nat, +length: Nat, fields: Slot, ls: Locals, s: Stack, st: State) -> Flow:
  match edit fields:
    case FrameView{+from,+size} Cell{+owner,Enlarge{Room{agreed,seen,bytes}},+rest}:
      held = Bool.and(Nat.is_eq(at,from),Nat.is_le(Nat.mul(n,4n),size))
      whole = Bool.and(dword_columns(growing_columns(field(rest,owner)),0n,1n),held)
      same = Bool.and(Bool.and(Nat.is_eq(key,owner),Bool.and(Nat.is_eq(stride,4n),Nat.is_eq(factor,4n))),whole)
      rows = S.rows(rows_in(field(rest,owner)))
      current = Bool.and(agreed,Bool.and(Nat.is_eq(bytes,Nat.mul(n,4n)),Bool.and(Nat.is_eq(seen,length),Nat.is_eq(length,rows))))
      Fork{same,
        Run{ls,s,index_state(st,Cell{owner,Enlarge{Added{current,S.repeated_rows(n,[0n]),False{}}},rest},FrameView{from,size})},Trap{}}
    case _ _: Trap{}

# The cursor moves behind the bytes that were just initialized.
def note_edge(+key: Nat, pool: Nat, +length: Nat, +bytes: Nat, fields: Slot, ls: Locals, s: Stack, st: State, edit: Slot) -> Flow:
  match fields:
    case Cell{+owner,Enlarge{Added{+current,+added,False{}}},+rest}:
      same = Bool.and(Nat.is_eq(key,pool),Nat.is_eq(key,owner))
      moved = Bool.and(Nat.is_eq(length,S.rows(rows_in(field(rest,key)))),
        Nat.is_eq(bytes,Nat.mul(S.rows(added),growing_stride(field(rest,key)))))
      Fork{Bool.and(same,Bool.and(current,moved)),
        Run{ls,s,index_state(st,Cell{owner,Enlarge{Added{current,added,True{}}},rest},edit)},Trap{}}
    case Cell{+owner,Enlarge{Copied{+current,+cells,False{}}},+rest}:
      same = Bool.and(Nat.is_eq(key,pool),Nat.is_eq(key,owner))
      moved = Bool.and(Nat.is_eq(length,S.rows(rows_in(field(rest,key)))),
        Nat.is_eq(bytes,growing_stride(field(rest,key))))
      Fork{Bool.and(same,Bool.and(current,moved)),
        Run{ls,s,index_state(st,Cell{owner,Enlarge{Copied{current,cells,True{}}},rest},edit)},Trap{}}
    case _: Trap{}

# A word of a row as it is now, whenever its address was computed.
def note_read(value: Slot, +i: Nat, +at: Nat, ls: Locals, s: Stack, st: State) -> Flow:
  match value:
    case Header{h,Rows{p,w,Growable{key,cols},+xs}}:
      Fork{Nat.is_lt(i,S.rows(xs)),push(loaded32(field(project(cols,S.row_at(xs,i)),at)),ls,s,st),Trap{}}
    case _: Trap{}

# An assignment needs the record without an unfinished push.
def note_entry(change: Slot, fields: Slot, +key: Nat, ls: Locals, s: Stack, st: State, edit: Slot) -> Flow:
  match change fields:
    case Changed{+i,+k,+x} Entry{+off,+ordinal,+value,+rest}:
      +all : Slot = Entry{off,ordinal,value,rest}
      +xs = rows_in(field(all,key))
      Fork{Nat.is_lt(i,S.rows(xs)),
        Run{ls,s,index_state(st,set_rows(all,key,S.replaced(xs,i,k,x)),edit)},Trap{}}
    case _ _: Trap{}

def note_copy(value: Slot, +i: Nat, +n: Nat, +stride: Nat, +to: Nat, ls: Locals, s: Stack, +st: State, fields: Slot) -> Flow:
  match value:
    case Header{h,Rows{p,+w,Growable{key,cols},+xs}}:
      whole = Bool.and(Nat.is_eq(n,stride),Nat.is_eq(n,w))
      inside = Bool.and(Nat.is_lt(i,S.rows(xs)),Nat.is_le(Nat.add(to,n),frame_top(st)))
      Fork{Bool.and(whole,inside),Run{ls,s,index_state(st,fields,Cell{to,RowArgument{n,S.row_at(xs,i)},cols})},Trap{}}
    case _: Trap{}

def copied_word(edit: Slot, +at: Nat) -> Slot:
  match edit:
    case Cell{+from,RowArgument{size,+row},cols}:
      Bool.pick(Slot,Nat.is_le(from,at),loaded32(field(project(cols,row),Nat.sub(at,from))),Unknown{})
    case _: Unknown{}

def zero_area(+at: Nat, +n: Nat, ls: Locals, s: Stack, +st: State, fields: Slot) -> Flow:
  Fork{Nat.is_le(Nat.add(at,n),frame_top(st)),Run{ls,s,index_state(st,fields,FrameView{at,n})},Trap{}}

def move_zeros(edit: Slot, +n: Nat, +from: Nat, +to: Nat, ls: Locals, s: Stack, +st: State, fields: Slot) -> Flow:
  match edit:
    case FrameView{+at,+size}:
      Fork{Bool.and(Nat.is_eq(at,from),Nat.is_le(n,size)),zero_area(to,n,ls,s,st,fields),Trap{}}
    case _: Trap{}

# Zeros over zeros. The address is an element of the loop below.
def same_zeros(edit: Slot, at: Nat, stride: Nat, ls: Locals, s: Stack, st: State, fields: Slot) -> Flow:
  match edit:
    case FrameView{+from,+size}:
      Fork{Bool.and(Nat.is_eq(at,from),Nat.is_eq(stride,4n)),Run{ls,s,index_state(st,fields,FrameView{from,size})},Trap{}}
    case _: Trap{}

def note_step(+i: Instr, +s: Stack, +ls: Locals, +st: State, +fields: Slot, +edit: Slot, m: Nat, budget: Nat) -> Flow:
  match i s:
    case Add32{} Push{Large{+n},Push{Frame{at},t}}:
      +end = Nat.add(at,n)
      Fork{Nat.is_le(end,budget),Run{ls,Push{Frame{end},t},index_state(st,fields,edit)},Trap{}}
    case Fill{} Push{Large{+n},Push{Flag{False{}},Push{Frame{at},t}}}: zero_area(at,n,ls,t,st,fields)
    case Copy{} Push{Large{+n},Push{Frame{from},Push{Frame{to},t}}}:
      move_zeros(edit,n,from,to,ls,t,st,fields)
    case Copy{} Push{Scaled{n,w},Push{Frame{at},Push{Enlarge{Edge{key,stride,length}},t}}}:
      note_zeros(edit,at,n,w,key,stride,length,fields,ls,t,st)
    case Copy{} Push{Small{n},Push{Frame{at},Push{Enlarge{Edge{key,stride,length}},t}}}:
      note_row(edit,key,stride,at,length,n,fields,ls,t,st)
    case Copy{} Push{Small{n},Push{Existing{row,RowData{stride,Growable{key,cols}},0n},Push{Frame{to},t}}}:
      note_copy(field(fields,key),row,n,stride,to,ls,t,st,fields)
    case Load32{off} Push{Frame{at},t}: push(copied_word(edit,Nat.add(at,off)),ls,t,index_state(st,fields,edit))
    case Store32{0n} Push{+v,Push{Frame{at},t}}: note_word(noted_cell(4n,v),at,4n,v,ls,t,st,fields,edit)
    case Store64{} Push{+v,Push{Frame{at},t}}: note_word(noted_cell(8n,v),at,8n,v,ls,t,st,fields,edit)
    case Load32{off} Push{Existing{row,RowData{w,Growable{key,cols}},at},t}:
      note_read(field(fields,key),row,Nat.add(at,off),ls,t,index_state(st,fields,edit))
    case Store32{off} Push{v,Push{Existing{row,RowData{w,Growable{key,cols}},at},t}}:
      note_entry(edit32(v,cols,Nat.add(at,off),row),fields,key,ls,t,st,edit)
    case Store32{0n} Push{+v,Push{Enlarge{Edge{key,stride,length}},t}}:
      note_number(noted_cell(4n,v),key,stride,length,fields,ls,t,st,edit)
    # The space is counted in bytes here.
    case Gt64{} Push{Enlarge{Space64{key,w,length}},Push{Long{n},t}}:
      index_flow(reserve(fields,key,length,n,Saved{},ls,t),st,edit)
    case Add32{} Push{Offset{n},Push{Enlarge{Edge{key,w,length}},t}}:
      Run{ls,Push{Enlarge{NewEdge{key,length,B.low(32n,n)}},t},index_state(st,fields,edit)}
    case Store32{0n} Push{Enlarge{NewEdge{key,length,n}},Push{Enlarge{Arena{pool}},t}}:
      note_edge(key,pool,length,n,fields,ls,t,st,edit)
    # A count that is known to be small.
    case Gt32{} Push{Large{n},Push{Offset{x},t}}:
      Run{ls,Push{Flag{Nat.is_gt(B.low(32n,x),n)},t},index_state(st,fields,edit)}
    # Take a slice of the zero area apart and put it together again. The
    # area ends within the frame, so its length fits the upper word.
    case Extend32{} Push{Offset{n},t}: Run{ls,Push{Long{B.low(32n,n)},t},index_state(st,fields,edit)}
    case Extend32{} Push{Full32{n},t}: Run{ls,Push{Long{n},t},index_state(st,fields,edit)}
    case Or64{} Push{Shifted64{+n,32n},Push{SliceBase{at},t}}:
      Fork{Nat.is_le(n,frame_top(st)),Run{ls,Push{FrameView{at,n},t},index_state(st,fields,edit)},Trap{}}
    # An element of the zero area.
    case Mul32{} Push{Small{n},Push{Enlarge{Here{left}},t}}: Run{ls,Push{Enlarge{HereOffset{n}},t},index_state(st,fields,edit)}
    case Add32{} Push{Enlarge{HereOffset{w}},Push{Frame{at},t}}: Run{ls,Push{Enlarge{HereCell{at,w}},t},index_state(st,fields,edit)}
    case Store32{0n} Push{Flag{False{}},Push{Enlarge{HereCell{at,w}},t}}: same_zeros(edit,at,w,ls,t,st,fields)
    case op t: index_step(op,t,ls,st,fields,edit,m,budget)

def note_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Linking{st,fields,Nil{},edit}: note_step(i,s,ls,st,fields,edit,m,budget)
    case _: Trap{}

# A query with a number runs alone on a read-only view of the record.
def note_view(fields: Slot) -> Slot:
  match fields:
    case Entry{at,ordinal,Header{h,Rows{p,w,Growable{key,cols},xs}},rest}: Cell{at,Header{h,Rows{p,w,cols,xs}},note_view(rest)}
    case Entry{at,ordinal,value,rest}: Cell{at,value,note_view(rest)}
    case _: Unknown{}

# The first field that the query reads bounds its visits.
def queried_field(code: Code) -> Nat:
  match code:
    case Step{Small32{k},Step{Add32{},_}}: k
    case Step{_,tail}: queried_field(tail)
    case Call{_,_,_,tail}: queried_field(tail)
    case Block{body,_}: queried_field(body)
    case _: 0n

def note_query(+value: S.Value, ls: Locals, s: Stack, state: State) -> Flow:
  Fork{is_word(value),Run{ls,Push{Long{number_of(value)},s},state},Trap{}}

# What a call asks for, if it is a query with a number on the record.
type Question is Data:
  Inquired{key: Nat, ptr: Nat, stack: Stack, state: State, fields: Slot, edit: Slot}
  Uninquired{}

def note_question(arity: Nat, stack: Stack, state: State) -> Question:
  match arity stack state:
    case 2n Push{Long{x},Push{Mutable{r,0n,old},s}} Linking{st,Entry{at,ordinal,value,rest},Nil{},edit}:
      Inquired{x,r,s,st,Entry{at,ordinal,value,rest},edit}
    case _ _ _: Uninquired{}

def note_called(question: Question, +body: Code, ls: Locals, m: Nat, normal: Flow) -> Flow:
  match question:
    case Inquired{x,r,s,st,+fields,edit}:
      +record : Slot = Record{r,0n,note_view(fields)}
      visits = record_visits(record,queried_field(body))
      note_query(run_with(body,SetAt{1n,Long{x},SetAt{0n,record,BaseLocals{}}},m,visits),ls,s,index_state(st,fields,edit))
    case Uninquired{}: normal

def note_call(body: Code, arity: Nat, stack: Stack, state: State, ls: Locals, m: Nat, normal: Flow) -> Flow:
  note_called(note_question(arity,stack,state),body,ls,m,normal)

# The counters of a loop keep their value from one visit to the next.
# Every other local that the loop assigns is unknown at each visit.
def note_counters(code: Code) -> List<&2,Nat>:
  match code:
    case Step{Get{+i},Step{Const64{1n},Step{Add64{},Step{Set{j},next}}}}:
      Bool.pick(List<&2,Nat>,Nat.is_eq(i,j),i <> Nil{},note_counters(next))
    case Step{Get{+i},Step{Const64{1n},Step{Add64{},Step{Get{k},Step{And64{},Step{Set{j},next}}}}}}:
      Bool.pick(List<&2,Nat>,Nat.is_eq(i,j),i <> Nil{},note_counters(next))
    case Step{i,next}: note_counters(next)
    case Block{body,next}: note_counters(next)
    case Loop{body,next}: note_counters(next)
    case If32{yes,no,next}: note_counters(next)
    case If64{yes,no,next}: note_counters(next)
    case IfVoid{yes,next}: note_counters(next)
    case IfElse{yes,no,next}: note_counters(next)
    case Call{i,n,body,next}: note_counters(next)
    case End{}: Nil{}

def note_carry(counters: List<&2,Nat>, +ls: Locals, scope: Locals) -> Locals:
  match counters:
    case +i <> more: SetAt{i,index_long(get(ls,i)),note_carry(more,ls,scope)}
    case Nil{}: scope

type Lap is Data:
  Onto{locals: Locals, state: State}
  Off{flow: Flow}
  Strayed{}

def note_lap(f: Flow) -> Lap:
  match f:
    case Fork{b,l,r}: Bool.pick(Lap,b,note_lap(l),note_lap(r))
    case Jump{0n,ls,st}: Onto{ls,st}
    case Jump{1n+d,ls,st}: Off{Jump{d,ls,st}}
    case _: Strayed{}

# Running out of visits is a fault, so the bound needs no proof here.
def note_laps(~handle: Code -> Locals -> State -> Flow -> Nat -> Nat -> Flow,
               fuel: Nat, lap: Lap, +body: Code, +counters: List<&2,Nat>, +scope: Locals, +m: Nat, +budget: Nat) -> Flow:
  match fuel lap:
    case k Off{f}: f
    case 1n+k Onto{ls,st}:
      start : Flow = Run{note_carry(counters,ls,scope),EmptyStack{},st}
      next = note_lap(dispatch(~note_advance,~handle,~note_call,body,start,m,0n,0n,budget))
      note_laps(~handle,k,next,body,counters,scope,m,budget)
    case _ _: Trap{}

def note_number_of(value: Slot) -> Nat:
  match value:
    case Long{x}: x
    case _: 0n

def note_limit(code: Code, +ls: Locals) -> Nat:
  match code:
    case Step{Get{i},Step{LtS64{},Step{Eqz32{},Step{BrIf{1n},tail}}}}: note_number_of(get(ls,i))
    case Step{i,next}: note_limit(next,ls)
    case Block{body,next}: note_limit(next,ls)
    case If64{yes,no,next}: note_limit(next,ls)
    case Call{i,n,body,next}: note_limit(next,ls)
    case _: 0n

def note_rows(fields: Slot) -> Nat:
  match fields:
    case Entry{at,ordinal,Header{h,Rows{p,w,cols,xs}},rest}: Nat.add(S.rows(xs),note_rows(rest))
    case Entry{at,ordinal,value,rest}: note_rows(rest)
    case _: 0n

def note_top(state: State) -> Nat:
  match state:
    case Linking{st,fields,xs,edit}: frame_top(st)
    case _: 0n

def note_fuel(body: Code, ls: Locals, state: State) -> Nat:
  match state:
    case Linking{st,fields,Nil{},edit}: 2n+Nat.add(note_limit(body,ls),note_rows(fields))
    case _: 0n

# The first locals as they are, without the writes before them. So a loop
# does not depend on the way to it. Any later local is unknown.
def note_window(n: Nat, +ls: Locals) -> Locals:
  match n:
    case 0n: BaseLocals{}
    case 1n+i:
      +i = i
      SetAt{i,get(ls,i),note_window(i,ls)}

def note_rounds(~handle: Code -> Locals -> State -> Flow -> Nat -> Nat -> Flow,
                 +body: Code, +ls: Locals, +state: State, m: Nat) -> Flow:
  scope : Locals = note_window(32n,forget(body,200n,ls))
  note_laps(~handle,note_fuel(body,ls,state),Onto{ls,state},body,note_counters(body),scope,m,note_top(state))

# The compiler clears a zeroed area once more, word by word. A visit may
# only store a zero into that area and count on. The rules see whether the
# counter is at its end and nothing else about it, so one visit stands for
# all and the last one for the exit.
def note_cleared(f: Flow, last: Bool) -> Bool:
  match f last:
    case Fork{b,l,r} +e: Bool.pick(Bool,b,note_cleared(l,e),note_cleared(r,e))
    case Jump{1n,SetAt{i,Enlarge{Here{0n}},SetAt{t,Unknown{},ls}},
              Linking{Copying{Saved{},top,Unknown{}},Enlarge{FillBound{}},Nil{},FrameView{at,n}}} True{}: True{}
    case Jump{0n,SetAt{+i,Enlarge{Next{left}},SetAt{y,v,SetAt{x,a,SetAt{+j,Enlarge{Here{old}},SetAt{t,Unknown{},ls}}}}},
              Linking{Copying{Saved{},top,Unknown{}},Enlarge{FillBound{}},Nil{},FrameView{at,n}}} False{}:
      Bool.and(Nat.is_eq(i,j),Bool.and(Nat.is_eq(x,1n+j),Nat.is_eq(y,2n+j)))
    case _ e: False{}

def note_clear(left: Nat, body: Code, i: Nat, ls: Locals, top: Nat, at: Nat, n: Nat, m: Nat, budget: Nat) -> Flow:
  state : State = index_state(Copying{Saved{},top,Unknown{}},Enlarge{FillBound{}},FrameView{at,n})
  drive(~note_advance,~nested,body,Run{SetAt{i,Enlarge{Here{left}},ls},EmptyStack{},state},m,0n,0n,budget)

def note_count(value: Slot) -> Nat:
  match value:
    case Offset{x}: B.low(32n,x)
    case _: 0n

# A bound that is not a known number says nothing about the turns.
def note_counted(value: Slot) -> Bool:
  match value:
    case Offset{x}: True{}
    case _: False{}

def note_zero_loop(counter: Slot, base: Slot, +count: Nat, +body: Code, +i: Nat, c: Nat, +ls: Locals, state: State, +m: Nat, +budget: Nat) -> Flow:
  match counter base state:
    case Flag{False{}} Frame{+at} Linking{Copying{Saved{},+top,Unknown{}},+fields,Nil{},FrameView{+from,+size}}:
      +frame : Locals = SetAt{2n+i,Unknown{},SetAt{1n+i,Unknown{},SetAt{c,Enlarge{FillBound{}},ls}}}
      again = note_cleared(note_clear(1n,body,i,frame,top,from,size,m,budget),False{})
      ends = note_cleared(note_clear(0n,body,i,frame,top,from,size,m,budget),True{})
      inside = Bool.and(Nat.is_eq(at,from),Nat.is_le(Nat.mul(count,4n),size))
      done : Locals = SetAt{2n+i,Unknown{},SetAt{1n+i,Unknown{},SetAt{i,Unknown{},ls}}}
      Fork{Bool.and(inside,Bool.and(again,ends)),
        Jump{0n,done,index_state(Copying{Saved{},top,Unknown{}},fields,FrameView{from,size})},Trap{}}
    case _ _ _: Trap{}

def note_inner(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match body:
    # The runtime helpers leave their loops at once.
    case Step{ReadAliases{},tail}: loop_result(Step{ReadAliases{},tail},ls,state,first)
    case Loop{inner,tail}: loop_result(Loop{inner,tail},ls,state,first)
    case Step{Get{2n},Step{Eqz32{},tail}}: loop_result(Step{Get{2n},Step{Eqz32{},tail}},ls,state,first)
    case other: note_rounds(~nested,other,ls,state,m)

def note_loop(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match body:
    case Step{Get{+i},Step{Get{+c},Step{Ge32{},Step{BrIf{1n},Step{Get{+b},tail}}}}}:
      +ls = ls
      visit : Code = Step{Get{i},Step{Get{c},Step{Ge32{},Step{BrIf{1n},Step{Get{b},tail}}}}}
      Fork{Bool.and(note_counted(get(ls,c)),Bool.and(outside(c,i),outside(b,i))),note_zero_loop(get(ls,i),get(ls,b),note_count(get(ls,c)),visit,i,c,ls,state,m,limit),Trap{}}
    case Step{ReadAliases{},tail}: loop_result(Step{ReadAliases{},tail},ls,state,first)
    case Loop{inner,tail}: loop_result(Loop{inner,tail},ls,state,first)
    case Step{Get{2n},Step{Eqz32{},tail}}: loop_result(Step{Get{2n},Step{Eqz32{},tail}},ls,state,first)
    case other: note_rounds(~note_inner,other,ls,state,m)

def run_placed(+code: Code, +ls: Locals, m: Nat) -> S.Value:
  +room = allowance(code)
  rebuilt_answer(dispatch(~note_advance,~note_loop,~note_call,code,index_enter(ls,get(ls,0n)),m,room,room,room))

# A function can first build its result as a local record. The result
# address and the stack frame are disjoint. The frame starts with that
# record, so its bytes get the same fields, all unset at first.
def unset_width(value: Slot) -> Nat:
  match value:
    case Column{0n,0n,width,Unknown{}}: column_size(width)
    case _: 0n

# The number of bytes in a packed record without any stored field.
def unset_bytes(layout: Slot, +at: Nat) -> Maybe<&2,Nat>:
  match layout:
    case Entry{off,ordinal,value,rest}:
      +size = unset_width(value)
      Bool.pick(Maybe<&2,Nat>,Bool.and(Nat.is_eq(off,at),Nat.is_lt(0n,size)),unset_bytes(rest,Nat.add(at,size)),None{})
    case Unknown{}: Some{at}
    case _: None{}

def exactly(size: Maybe<&2,Nat>, n: Nat) -> Bool:
  match size:
    case Some{k}: Nat.is_eq(k,n)
    case None{}: False{}

def within_frame(size: Maybe<&2,Nat>, top: Nat) -> Bool:
  match size:
    case Some{k}: Nat.is_le(k,top)
    case None{}: False{}

# Four copied bytes need a source field of four bytes. A flag or a byte
# there has other bytes behind it, unlike the operand of a store.
def copied_dword(value: Slot) -> Slot:
  match value:
    case Full32{x}: Full32{x}
    case AllOnes32{}: AllOnes32{}
    case _: Unknown{}

# A copy moves each field at its own offset and width. One missing field
# or one with another type makes the whole copy unknown.
def copy_value(layout: Slot, value: Slot, at: Nat, ordinal: Nat, rest: Slot) -> Slot:
  match layout value:
    case _ Unknown{}: Unknown{}
    case Column{0n,0n,Dword{},Unknown{}} v: fill_field(copied_dword(v),at,ordinal,rest)
    case Column{0n,0n,Word{},Unknown{}} v: fill_field(first_value(Word{},v,True{}),at,ordinal,rest)
    case Column{0n,0n,width,Unknown{}} v: fill_field(first_value(width,v,False{}),at,ordinal,rest)
    case _ _: Unknown{}

def copy_fields(layout: Slot, +source: Slot, done: Slot) -> Slot:
  match layout:
    case Entry{+off,ordinal,value,rest}:
      copy_value(value,field(source,off),off,ordinal,copy_fields(rest,source,done))
    case Unknown{}: done
    case _: Unknown{}

def drafted(result: State, sp: Slot, top: Nat, fields: Slot, ls: Locals, s: Stack) -> Flow:
  match fields:
    case Unknown{}: Trap{}
    case cells: Run{ls,s,Stores{result,Copying{sp,top,cells}}}

def delivered(fields: Slot, frame: State, ls: Locals, s: Stack) -> Flow:
  match fields:
    case Unknown{}: Trap{}
    case cells: Run{ls,s,Stores{Editing{Saved{},cells},frame}}

# Entering the frame lays out the record. Leaving it drops every field.
def framed(+result: Slot, f: Flow) -> Flow:
  match f:
    case Run{ls,s,Copying{sp,+top,Unknown{}}}:
      Bool.pick(Flow,within_frame(unset_bytes(result,0n),top),Run{ls,s,Stores{Editing{Saved{},result},Copying{sp,top,result}}},Trap{})
    case Run{ls,s,Plain{sp}}: Run{ls,s,Stores{Editing{Saved{},result},Plain{sp}}}
    case Fork{b,yes,no}: Fork{b,framed(result,yes),framed(result,no)}
    case _: Trap{}

def beside_draft(mine: Bool, i: Instr, s: Stack, ls: Locals, result: Slot, frame: State, m: Nat, budget: Nat) -> Flow:
  match mine:
    case True{}: ahead(frame,step_with(i,s,ls,Editing{Saved{},result},m,budget))
    case False{}: beside(Editing{Saved{},result},step_with(i,s,ls,frame,m,budget))

def other_step(+i: Instr, +s: Stack, ls: Locals, result: Slot, frame: State, m: Nat, budget: Nat) -> Flow:
  beside_draft(record_operand(i,s),i,s,ls,result,frame,m,budget)

# Assign a local in place. The list of locals then has the same shape
# after both arms of a branch, whichever of them assigned one.
def assigned(ls: Locals, +n: Nat, +value: Slot) -> Locals:
  match ls:
    case SetAt{+k,old,+rest}:
      Bool.pick(Locals,Nat.is_eq(k,n),SetAt{k,value,rest},SetAt{k,old,assigned(rest,n,value)})
    case other: SetAt{n,value,other}

def draft_step(i: Instr, s: Stack, +ls: Locals, +result: Slot, +frame: State, m: Nat, budget: Nat) -> Flow:
  match i s frame:
    case Set{n} Push{v,rest} fr: Run{assigned(ls,n,v),rest,Stores{Editing{Saved{},result},fr}}
    case Tee{n} Push{+v,rest} fr: Run{assigned(ls,n,v),Push{v,rest},Stores{Editing{Saved{},result},fr}}
    case WriteFrame{} st fr: framed(result,step_with(WriteFrame{},st,ls,fr,m,budget))
    case Copy{} Push{Small{+n},Push{Record{ptr,0n,+cells},Push{Frame{0n},rest}}} Copying{sp,top,old}:
      Bool.pick(Flow,exactly(unset_bytes(result,0n),n),drafted(Editing{Saved{},result},sp,top,copy_fields(result,cells,Unknown{}),ls,rest),Trap{})
    case Copy{} Push{Small{+n},Push{Record{ptr,0n,+cells},Push{Mutable{dest,0n,initial},rest}}} fr:
      Bool.pick(Flow,exactly(unset_bytes(result,0n),n),delivered(copy_fields(result,cells,Unknown{}),fr,ls,rest),Trap{})
    case Copy{} Push{Small{+n},Push{Frame{0n},Push{Mutable{dest,0n,initial},rest}}} Copying{sp,top,+cells}:
      Bool.pick(Flow,exactly(unset_bytes(result,0n),n),delivered(cells,Copying{sp,top,cells},ls,rest),Trap{})
    case Copy{} _ _: Trap{}
    case Store32{off} Push{v,Push{Frame{at},rest}} Copying{sp,top,cells}:
      drafted(Editing{Saved{},result},sp,top,overwrite32(cells,Nat.add(at,off),v),ls,rest)
    case StoreByte{} Push{v,Push{Frame{at},rest}} Copying{sp,top,cells}:
      drafted(Editing{Saved{},result},sp,top,overwrite(cells,at,v,False{}),ls,rest)
    case Store64{} Push{v,Push{Frame{at},rest}} Copying{sp,top,cells}:
      drafted(Editing{Saved{},result},sp,top,overwrite(cells,at,v,True{}),ls,rest)
    case LoadField{wide,off} Push{Frame{at},rest} Copying{sp,top,+cells}:
      load_field(field(cells,Nat.add(at,number(off))),wide,ls,rest,Stores{Editing{Saved{},result},Copying{sp,top,cells}})
    case StoreNext64{} Push{v,Push{Frame{at},rest}} Copying{sp,top,cells}:
      drafted(Editing{Saved{},result},sp,top,overwrite(cells,Nat.add(at,8n),v,True{}),ls,rest)
    case StoreField{wide,off} Push{v,Push{Frame{at},rest}} Copying{sp,top,cells}:
      drafted(Editing{Saved{},result},sp,top,overwrite(cells,Nat.add(at,number(off)),v,wide),ls,rest)
    case op st fr:
      other_step(op,st,ls,result,fr,m,budget)

def draft_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Stores{Editing{Saved{},result},frame}: draft_step(i,s,ls,result,frame,m,budget)
    case _: Trap{}

# The frame has to be released, and the result has to be the record itself.
def observe_draft(f: Flow) -> S.Value:
  match f:
    case Run{ls,stack,Stores{Editing{Saved{},fields},Plain{Saved{}}}}: built(stack,Editing{Saved{},fields})
    case Fork{b,yes,no}: S.choose(S.bit(b),observe_draft(yes),observe_draft(no))
    case _: S.Fault{}

def declare_local(ls: Locals, +n: Nat) -> Locals:
  match ls:
    case SetAt{+k,+old,+rest}:
      Bool.pick(Locals,Nat.is_eq(k,n),SetAt{k,old,rest},SetAt{k,old,declare_local(rest,n)})
    case other: SetAt{n,Unknown{},other}

# Every local that the code assigns exists from the start, with an unknown
# value. A branch that skips an assignment then leaves the same locals.
def declared(code: Code, ls: Locals) -> Locals:
  match code:
    case Step{Set{n},tail}: declared(tail,declare_local(ls,n))
    case Step{Tee{n},tail}: declared(tail,declare_local(ls,n))
    case Step{Ones64{n},tail}: declared(tail,declare_local(ls,n))
    case Step{i,tail}: declared(tail,ls)
    case Block{body,tail}: declared(tail,declared(body,ls))
    case Loop{body,tail}: declared(tail,declared(body,ls))
    case IfVoid{body,tail}: declared(tail,declared(body,ls))
    case IfElse{yes,no,tail}: declared(tail,declared(no,declared(yes,ls)))
    case If32{yes,no,tail}: declared(tail,declared(no,declared(yes,ls)))
    case If64{yes,no,tail}: declared(tail,declared(no,declared(yes,ls)))
    case Call{index,arity,body,tail}: declared(tail,ls)
    case End{}: ls

def draft_run(+code: Code, f: Flow, m: Nat, budget: Nat) -> Flow:
  drive(~draft_advance,~link_loop,code,f,m,10n,10n,budget)

def run_drafted(+code: Code, +ls: Locals, m: Nat) -> S.Value:
  start : Flow = Run{declared(code,ls),EmptyStack{},Stores{prepare(ls,Plain{Saved{}}),Plain{Saved{}}}}
  observe_draft(draft_run(code,start,m,allowance(code)))

def work_advance(i: Instr, s: Stack, ls: Locals, state: State, m: Nat, budget: Nat) -> Flow:
  match state:
    case Stores{Revising{Listed{part},xs,pushes,home},base}: work_step(i,s,ls,part,xs,pushes,home,base,m,budget)
    case _: Trap{}

# Forget what a local knows about a push. The count of pushes then starts
# again in every round, so that all rounds start from states of one form.
# Such knowledge may not wait anywhere else while a loop runs. The loop
# itself starts without operands. The operands below a block that contains
# it are checked when the block ends. A loop in an arm of a guard or in a
# callee with limits is refused, because the code around keeps operands and
# locals. A callee without limits keeps its loops, and the count goes on.
def work_local(value: Slot) -> Slot:
  match value:
    case Listed{ListChannels{}}: Listed{ListChannels{}}
    case Listed{_}: Unknown{}
    case other: other

def work_recent(n: Nat, +ls: Locals, base: Locals) -> Locals:
  match n:
    case 0n: base
    case 1n+ +i: SetAt{i,work_local(get(ls,i)),work_recent(i,ls,base)}

def work_round(+width: Nat, +ls: Locals, state: State) -> Flow:
  match state:
    case Stores{Revising{part,xs,pushes,home},base}:
      Run{work_recent(width,ls,shared(ls)),EmptyStack{},Stores{Revising{part,xs,0n,home},base}}
    case _: Trap{}

def work_loop(body: Code, ls: Locals, state: State, first: Flow, m: Nat, limit: Nat) -> Flow:
  match body:
    case Step{Get{width},End{}}: work_round(width,ls,state)
    case other: bounded(other,ls,state,first,m,limit)

def no_rounds(c: Code, +callees: Callees) -> Bool:
  match c:
    case End{}: True{}
    case Step{op,t}: no_rounds(t,callees)
    case Block{b,t}: Bool.and(no_rounds(b,callees),no_rounds(t,callees))
    case Loop{b,t}: False{}
    case Call{i,n,b,t}: Bool.and(Bool.not(has_trips(i,callees)),no_rounds(t,callees))
    case IfVoid{b,t}: Bool.and(no_rounds(b,callees),no_rounds(t,callees))
    case IfElse{x,y,t}: Bool.and(no_rounds(x,callees),Bool.and(no_rounds(y,callees),no_rounds(t,callees)))
    case If32{x,y,t}: Bool.and(no_rounds(x,callees),Bool.and(no_rounds(y,callees),no_rounds(t,callees)))
    case If64{x,y,t}: Bool.and(no_rounds(x,callees),Bool.and(no_rounds(y,callees),no_rounds(t,callees)))

def work_shape(c: Code, +callees: Callees) -> Bool:
  match c:
    case End{}: True{}
    case Step{op,t}: work_shape(t,callees)
    case Block{b,t}: Bool.and(work_shape(b,callees),work_shape(t,callees))
    case Loop{b,t}: Bool.and(work_shape(b,callees),work_shape(t,callees))
    case Call{i,n,b,t}: Bool.and(Bool.not(has_trips(i,callees)),work_shape(t,callees))
    case IfVoid{b,t}: Bool.and(no_rounds(b,callees),work_shape(t,callees))
    case IfElse{x,y,t}: Bool.and(no_rounds(x,callees),Bool.and(no_rounds(y,callees),work_shape(t,callees)))
    case If32{x,y,t}: Bool.and(no_rounds(x,callees),Bool.and(no_rounds(y,callees),work_shape(t,callees)))
    case If64{x,y,t}: Bool.and(no_rounds(x,callees),Bool.and(no_rounds(y,callees),work_shape(t,callees)))

def knows_push(s: Stack) -> Bool:
  match s:
    case Push{Listed{_},t}: True{}
    case Push{_,t}: knows_push(t)
    case EmptyStack{}: False{}

# The copies of a loop start with the marks of the rounds, which are loops.
def work_block(body: Code, tail: Code, ls: Locals, saved: Stack, state: State, normal: Flow) -> Flow:
  Bool.pick(Flow,Bool.and(knows_push(saved),has_loop(body)),Trap{},normal)

# The array is closed and the frame released on every path to the end. The
# answer is a number or a flag, never a view into the array.
def work_answer(stack: Stack) -> Bool:
  match stack:
    case Push{Flag{_},EmptyStack{}}: True{}
    case Push{Small{_},EmptyStack{}}: True{}
    case Push{Full32{_},EmptyStack{}}: True{}
    case Push{Long{_},EmptyStack{}}: True{}
    case Push{Extended{_},EmptyStack{}}: True{}
    case _: False{}

def observe_list(f: Flow) -> S.Value:
  match f:
    case Run{ls,+s,Stores{Revising{Listed{ListBefore{}},xs,pushes,home},Plain{Saved{}}}}:
      S.choose(S.bit(work_answer(s)),result(s),S.Fault{})
    case Run{ls,+s,Stores{Revising{Listed{ListClosed{}},xs,pushes,home},Plain{Saved{}}}}:
      S.choose(S.bit(work_answer(s)),result(s),S.Fault{})
    case Fork{b,yes,no}: S.choose(S.bit(b),observe_list(yes),observe_list(no))
    case _: S.Fault{}

def listed_within(code: Code, f: Flow, m: Nat, budget: Nat) -> Flow:
  dispatch_by(~work_block,~work_advance,~work_loop,~ordinary_call,code,f,m,10n,10n,budget)

def listing(+code: Code, +ls: Locals, +m: Nat, width: Nat, trips: Trips, callees: Callees) -> S.Value:
  +callees = callees
  start : Flow = Run{ls,EmptyStack{},work_state(ListBefore{},Nil{},0n,Unknown{},prepare(ls,initial(get(ls,0n))))}
  Bool.pick(S.Value,work_shape(code,callees),observe_list(listed_within(with_trips(code,width,trips,callees),start,m,allowance(code))),S.Fault{})

# One output buffer stands beside the read-only records. A proved byte
# writer can change its length and allocation. It cannot change a record
# or an input view. Forget addresses into the old buffer and its counters.
def current_output(ls: Locals, +out: Slot) -> Locals:
  match ls:
    case SetAt{i,Output{_,_,_,_},old}: SetAt{i,out,current_output(old,out)}
    case SetAt{i,v,old}: SetAt{i,lasting(v),current_output(old,out)}
    case other: other

def printed(result: S.Value, +h: Nat, +free: Nat, ls: Locals) -> Flow:
  match result:
    case S.Good{S.Buffer{+bytes,Nil{}}}:
      +out : Slot = Output{h,bytes,free,Unknown{}}
      Run{current_output(ls,out),EmptyStack{},initial(out)}
    case _: Trap{}

# A direct call takes exactly the output and a word. Read the actual
# bytes at the call site, after the last inlined append has published
# both counts. Charge the known callee's full reservation.
def print_word(+ls: Locals, +h: Nat, x: Slot, places: Passed, slot: Nat, needs: Needs, state: State) -> Flow:
  match needs state:
    case Needed{Nil{},Nil{},Nil{},+k,_} Writing{Saved{},xs,+ys,i,j,+cap,Area{0n,BaseLocals{},Unknown{}}}:
      +n = S.count(ys)
      +end = Nat.add(n,k)
      ok = Bool.and(Nat.is_eq(i,n),Bool.and(Nat.is_eq(j,n),Nat.is_le(end,cap)))
      out : Slot = Output{h,S.joined(xs,ys),k,Unknown{}}
      args : Locals = SetAt{1n,x,SetAt{0n,out,shared_inputs(ls)}}
      Fork{ok,printed(known_result(places,S.Octets{},slot,args),h,Nat.sub(cap,end),ls),Trap{}}
    case _ _: Trap{}

def print_call(body: Code, arity: Nat, stack: Stack, state: State, ls: Locals, m: Nat, normal: Flow) -> Flow:
  match body arity stack:
    case Step{Known{places,S.Octets{},slot,needs},End{}} 2n Push{Long{x},Push{Output{h,_,_,Unknown{}},EmptyStack{}}}:
      print_word(ls,h,Long{x},places,slot,needs,state)
    # The search returns a compact -1 when it reaches the end. Keep
    # the same literal as the source in the argument to the writer.
    case Step{Known{places,S.Octets{},slot,needs},End{}} 2n Push{Limit{True{},0n},Push{Output{h,_,_,Unknown{}},EmptyStack{}}}:
      print_word(ls,h,Limit{True{},0n},places,slot,needs,state)
    case Step{Known{_,_,_,_},End{}} _ _: Trap{}
    case _ _ _: normal

# A caller cannot save an operand across a call that moves the end
# of the buffer. Calls in a conditional arm, loop or helper may only
# run the ordinary machine, with no known byte writer inside them.
def print_sites(code: Code, +inside: Bool) -> Bool:
  match code:
    case End{}: True{}
    case Step{Known{_,_,_,_},_}: False{}
    case Step{_,tail}: print_sites(tail,inside)
    case Block{body,tail}: Bool.and(print_sites(body,inside),print_sites(tail,inside))
    case Loop{body,tail}: Bool.and(print_sites(body,True{}),print_sites(tail,inside))
    case Call{_,2n,Step{Known{_,S.Octets{},_,_},End{}},tail}:
      Bool.and(Bool.not(inside),print_sites(tail,inside))
    case Call{_,_,body,tail}: Bool.and(print_sites(body,True{}),print_sites(tail,inside))
    case IfVoid{yes,tail}: Bool.and(print_sites(yes,True{}),print_sites(tail,inside))
    case IfElse{yes,no,tail}: Bool.and(print_sites(yes,True{}),Bool.and(print_sites(no,True{}),print_sites(tail,inside)))
    case If32{yes,no,tail}: Bool.and(print_sites(yes,True{}),Bool.and(print_sites(no,True{}),print_sites(tail,inside)))
    case If64{yes,no,tail}: Bool.and(print_sites(yes,True{}),Bool.and(print_sites(no,True{}),print_sites(tail,inside)))

def print_run(+code: Code, +ls: Locals, m: Nat, position: Nat) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},initial(get(ls,position))}
  S.within(print_sites(code,False{}),
    observe(dispatch_by(~field_block,~advance_step,~round_start,~print_call,code,start,m,10n,10n,reservation(code))))

# The caller can compute the word with a bounded query before writing it.
# Check the original sites before unrolling. A loop over a read-only
# table cannot lend the byte buffer or save an address across such a call.
def print_looped(+code: Code, +ls: Locals, m: Nat, position: Nat, width: Nat, trips: Trips, callees: Callees) -> S.Value:
  start : Flow = Run{ls,EmptyStack{},initial(get(ls,position))}
  copies = with_trips(code,width,trips,callees)
  S.within(print_sites(code,False{}),
    observe(dispatch_by(~field_block,~advance_step,~round_start,~print_call,copies,start,m,10n,10n,reservation(code))))
