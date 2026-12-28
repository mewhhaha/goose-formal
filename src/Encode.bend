import Base
import ./Bits.bend as B
import ./Wasm.bend as W

# Encode a function index from its low and high seven-bit groups.
# The same digits are checked against the callee in the linkage law.
def target(index: W.Immediate, tail: List<&2, Nat>) -> List<&2, Nat>:
  match index:
    case W.Groups{low, 0n}:
      low <> tail
    case W.Groups{low, 1n+h}:
      (128n+low) <> (1n+h) <> tail

# A positive two-group constant needs a third, zero group if the
# second group has its sign bit set. Source line numbers can exceed
# 8191 even when all function indices fit in two unsigned groups.
def positive(n: W.Immediate, tail: List<&2,Nat>) -> List<&2,Nat>:
  match n:
    case W.Groups{low,64n+high}:
      (128n+low) <> (192n+high) <> 0n <> tail
    case pair:
      target(pair,tail)

# Positive signed LEB from a list of unsigned seven-bit payloads.
# Extend a top payload of 64..127 by one zero sign group.
def magnitude(groups: List<&2,Nat>, +tail: List<&2,Nat>) -> List<&2,Nat>:
  match groups:
    case Nil{}:
      0n <> tail
    case +x <> Nil{}:
      Bool.pick(List<&2,Nat>,Nat.is_lt(x,64n),x <> tail,(128n+x) <> 0n <> tail)
    case x <> y <> rest:
      (128n+x) <> magnitude(y <> rest,tail)

def negative32(low: List<&2,Nat>, top: Nat, tail: List<&2,Nat>) -> List<&2,Nat>:
  match low:
    case Nil{}: (64n+top) <> tail
    case x <> rest: (128n+x) <> negative32(rest,top,tail)

# A signed five-group i32 immediate has four value bits in its
# final payload. Replicate bit 31 into its three sign extension bits.
def literal32(groups: List<&2,Nat>, tail: List<&2,Nat>) -> List<&2,Nat>:
  match groups:
    case a <> b <> c <> d <> (8n+e) <> Nil{}:
      (128n+a) <> (128n+b) <> (128n+c) <> (128n+d) <> (120n+e) <> tail
    case other:
      magnitude(other,tail)

# A negative bit pattern has a tenth group containing only bit 63.
# Fill the unused top bits with ones. A suffix of all ones can be
# dropped exactly when the preceding payload already carries the sign.
def ones(groups: List<&2,Nat>) -> Bool:
  match groups:
    case Nil{}:
      True{}
    case x <> xs:
      Bool.and(Nat.is_eq(x,127n),ones(xs))

def negative(groups: List<&2,Nat>, +tail: List<&2,Nat>) -> List<&2,Nat>:
  match groups:
    case Nil{}:
      127n <> tail
    case +x <> +xs:
      Bool.pick(List<&2,Nat>, Bool.and(Nat.is_ge(x,64n),ones(xs)),
        x <> tail, (128n+x) <> negative(xs,tail))

def literal64(groups: List<&2,Nat>, tail: List<&2,Nat>) -> List<&2,Nat>:
  match groups:
    case a <> b <> c <> d <> e <> f <> g <> h <> i <> 1n <> Nil{}:
      negative([a,b,c,d,e,f,g,h,i],tail)
    case other:
      magnitude(other,tail)

# Signed LEB for -2^bits and 2^bits - 1. Each full group consumes
# seven zeros or seven ones respectively. The final group reserves
# its top bit for the sign.
def boundary(+negative: Bool, bits: Nat, tail: List<&2, Nat>) -> List<&2, Nat>:
  match bits:
    case 0n:
      Bool.pick(Nat, negative, 127n, 0n) <> tail
    case 1n:
      Bool.pick(Nat, negative, 126n, 1n) <> tail
    case 2n:
      Bool.pick(Nat, negative, 124n, 3n) <> tail
    case 3n:
      Bool.pick(Nat, negative, 120n, 7n) <> tail
    case 4n:
      Bool.pick(Nat, negative, 112n, 15n) <> tail
    case 5n:
      Bool.pick(Nat, negative, 96n, 31n) <> tail
    case 6n:
      Bool.pick(Nat, negative, 64n, 63n) <> tail
    case 7n+k:
      Bool.pick(Nat, negative, 128n, 255n) <> boundary(negative, k, tail)

# Positive 2^bits in signed LEB. Bit six would make a one-byte
# immediate negative, so that case takes a zero extension byte.
def power(bits: Nat, tail: List<&2, Nat>) -> List<&2, Nat>:
  match bits:
    case 0n:
      1n <> tail
    case 1n:
      2n <> tail
    case 2n:
      4n <> tail
    case 3n:
      8n <> tail
    case 4n:
      16n <> tail
    case 5n:
      32n <> tail
    case 6n:
      192n <> 0n <> tail
    case 7n+k:
      128n <> power(k, tail)

# Canonical Wasm encoding for the supported instruction subset. Local
# and label indices are single-byte LEBs (<128) in the accepted profile.
# The list of bytes will be compared to the original code section.
def raw(bytes: List<&2,Nat>, tail: List<&2,Nat>) -> List<&2,Nat>:
  match bytes:
    case Nil{}: tail
    case b <> rest: b <> raw(rest,tail)

# A call to a failure handler with the source line, which does not return.
def failure(handler: W.Immediate, line: List<&2,Nat>, tail: List<&2,Nat>) -> List<&2,Nat>:
  65n <> magnitude(line,16n <> target(handler,0n <> tail))

# Enlarge the memory when an address that was just saved in local x lies
# behind its end.
def enlarge(+x: Nat, line: List<&2,Nat>, memory: W.Immediate, tail: List<&2,Nat>) -> List<&2,Nat>:
  missing : List<&2,Nat> = failure(memory,line,11n <> 11n <> tail)
  raw([63n,0n,65n,16n,116n,75n,4n,64n,32n,x,65n,16n,118n,32n,x,65n,255n,255n,3n,113n,69n,69n,106n],
    raw([63n,0n,107n,64n,0n,65n,127n,70n,4n,64n],missing))

# The code that opens a local array: take a channel, load its bounds, clear
# the header, write the control block and set the length.
def open_list(+copy: Nat, +header: Nat, +block: Nat, +low: Nat, +size: Nat, +none: Nat, count: Nat,
              +line: List<&2,Nat>, channels: W.Immediate, +memory: W.Immediate, full: W.Immediate,
              tail: List<&2,Nat>) -> List<&2,Nat>:
  sized : List<&2,Nat> = raw([32n,header,65n,0n,54n,2n,16n,32n,header,32n,block,54n,2n,0n,32n,header,32n,size,54n,2n,4n],tail)
  empty : List<&2,Nat> = raw([32n,low,32n,none,167n,106n,34n,block],enlarge(block,line,memory,sized))
  room : List<&2,Nat> = raw([32n,header,40n,2n,8n,40n,2n,0n,26n,65n,0n,173n,33n,none,32n,header,40n,2n,8n,34n,block,40n,2n,0n,34n,low],
    raw([32n,block,40n,2n,8n,73n,32n,low,32n,block,75n,114n,32n,none,32n,block,32n,low,107n,173n,86n,114n,4n,64n],
      failure(full,line,11n <> empty)))
  length : List<&2,Nat> = 65n <> count <> 33n <> size <> room
  cleared : List<&2,Nat> = raw([32n,block,65n,16n,107n,33n,block,32n,copy,65n,0n,65n,24n,252n,11n,0n],
    raw([32n,copy,32n,low,54n,2n,0n,32n,copy,32n,block,54n,2n,8n,32n,block,65n,0n,54n,2n,4n,32n,block,32n,low,54n,2n,8n],
      raw([32n,copy,40n,2n,8n,32n,low,54n,2n,0n,32n,copy,40n,2n,8n,40n,2n,0n,26n],length)))
  bounds : List<&2,Nat> = raw([32n,block,65n,1n,106n,36n,3n,35n,9n,32n,block,65n,4n,108n,106n,34n,block,40n,2n,0n,33n,low],
    raw([32n,block,40n,2n,4n,34n,block],enlarge(block,line,memory,cleared)))
  raw([35n,3n,34n,block,35n,8n,79n,4n,64n],failure(channels,line,11n <> bounds))

# Copy the bytes of a view into an open, contiguous local text. The
# checked failure paths stay in the encoding, as they do for open_list.
def append_text(source: Nat, +view: Nat, +header: Nat, +length: Nat, +word: Nat, +size: Nat,
                +block: Nat, +low: Nat, +after: Nat, +line: List<&2,Nat>, segment: W.Immediate,
                memory: W.Immediate, +full: W.Immediate, tail: List<&2,Nat>) -> List<&2,Nat>:
  done = raw([32n,low,32n,view,167n,32n,length,252n,10n,0n,0n,32n,block,32n,after,54n,2n,0n,32n,header,32n,size,54n,2n,4n],tail)
  move = raw([32n,low,32n,word,167n,106n,34n,after],enlarge(after,line,memory,done))
  room = raw([32n,header,40n,2n,8n,34n,block,40n,2n,0n,34n,low,32n,block,40n,2n,8n,73n,32n,low,32n,block,75n,114n],
    raw([32n,word,32n,block,32n,low,107n,173n,86n,114n,4n,64n],failure(full,line,11n <> move)))
  bytes = raw([32n,word,167n,33n,size,32n,length,173n,66n,1n,126n,33n,word],room)
  sum = raw([66n,32n,136n,167n,11n,173n,32n,length,173n,124n,34n,word,66n,255n,255n,255n,255n,15n,86n,4n,64n],
    failure(full,line,11n <> bytes))
  raw([source,view,66n,32n,136n,167n,33n,length,32n,header,40n,2n,20n,69n,4n,127n,32n,header,40n,2n,4n,5n,32n,header,65n],
    magnitude(line,16n <> target(segment,sum)))

def instr(i: W.Instr, +tail: List<&2, Nat>) -> List<&2, Nat>:
  match i:
    case W.Get{n}:
      32n <> n <> tail
    case W.Set{n}:
      33n <> n <> tail
    case W.Ones64{n}:
      66n <> 0n <> 34n <> n <> 66n <> 127n <> 133n <> tail
    case W.Tee{n}:
      34n <> n <> tail
    case W.ReadSP{}:
      35n <> 1n <> tail
    case W.WriteSP{}:
      36n <> 1n <> tail
    case W.ReadFrame{}:
      35n <> 0n <> tail
    case W.WriteFrame{}:
      36n <> 0n <> tail
    # Not a byte, so no compiled code can be the same as this instruction.
    case W.Known{places,shape,slot,stack}:
      256n <> tail
    case W.ReadLimit{}:
      35n <> 10n <> tail
    case W.ReadBuckets{}:
      35n <> 5n <> tail
    case W.ReadPageEnd{}:
      35n <> 6n <> tail
    case W.ReadPageStart{}:
      35n <> 7n <> tail
    case W.ReadMark{}:
      35n <> 8n <> tail
    case W.ResetBuckets{}:
      36n <> 5n <> tail
    case W.ResetPageEnd{}:
      36n <> 6n <> tail
    case W.ResetPageStart{}:
      36n <> 7n <> tail
    case W.RestoreMark{}:
      36n <> 8n <> tail
    case W.ReturnOne{}:
      15n <> tail
    case W.ReadChannels{}:
      35n <> 3n <> tail
    case W.WriteChannels{}:
      36n <> 3n <> tail
    case W.OpenList{copy,header,block,low,size,none,count,line,channels,memory,full}:
      open_list(copy,header,block,low,size,none,count,line,channels,memory,full,tail)
    case W.AppendText{source,view,header,length,word,size,block,low,after,line,segment,memory,full}:
      append_text(source,view,header,length,word,size,block,low,after,line,segment,memory,full,tail)
    case W.ListReady{+header,size,block}:
      raw([32n,header,32n,size,54n,2n,12n,32n,header,65n,0n,54n,2n,20n,32n,header,40n,2n,8n,32n,block,54n,2n,0n],tail)
    case W.ReadAliases{}:
      35n <> 11n <> tail
    case W.RestoreAliases{}:
      36n <> 11n <> tail
    case W.Load32{offset}:
      40n <> 2n <> offset <> tail
    case W.Unread{offset}:
      40n <> 0n <> offset <> tail
    case W.Store32{offset}:
      54n <> 2n <> offset <> tail
    case W.StoreByte{}:
      58n <> 0n <> 0n <> tail
    case W.DeadCall{index}:
      16n <> target(index, tail)
    case W.WriteBytes{index}:
      16n <> target(index, tail)
    case W.Pages{}:
      63n <> 0n <> tail
    case W.Grow{}:
      64n <> 0n <> tail
    case W.Copy{}:
      252n <> 10n <> 0n <> 0n <> tail
    case W.CopyEight{}:
      41n <> 0n <> 0n <> 55n <> 0n <> 0n <> tail
    case W.Fill{}:
      252n <> 11n <> 0n <> tail
    case W.LoadPair{}:
      47n <> 0n <> 0n <> tail
    case W.StoreHalf{}:
      59n <> 1n <> 0n <> tail
    case W.LoadBytes64{}:
      41n <> 0n <> 0n <> tail
    case W.StoreBytes64{}:
      55n <> 0n <> 0n <> tail
    case W.LoadBytes32{}:
      40n <> 0n <> 0n <> tail
    case W.StoreBytes32{}:
      54n <> 0n <> 0n <> tail
    case W.StoreF32{}:
      56n <> 2n <> 0n <> tail
    case W.StoreF64{}:
      57n <> 3n <> 0n <> tail
    case W.StorePair{}:
      59n <> 0n <> 0n <> tail
    case W.Static32{a, b, 0n}:
      65n <> positive(W.Groups{a, b}, tail)
    case W.Static32{a, b, c}:
      65n <> Nat.add(128n,a) <> Nat.add(128n,b) <> c <> tail
    case W.Variable32{a, b, 0n}:
      65n <> positive(W.Groups{a, b}, tail)
    case W.Variable32{a, b, c}:
      65n <> Nat.add(128n,a) <> Nat.add(128n,b) <> c <> tail
    case W.Double64{}:
      126n <> tail
    case W.Product64{}:
      126n <> tail
    case W.Mul64{}:
      126n <> tail
    case W.Mul32{}:
      108n <> tail
    case W.LoadField{True{}, offset}:
      41n <> 3n <> target(offset, tail)
    case W.LoadField{False{}, offset}:
      45n <> 0n <> target(offset, tail)
    case W.StoreField{True{}, offset}:
      55n <> 3n <> target(offset, tail)
    case W.StoreField{False{}, offset}:
      58n <> 0n <> target(offset, tail)
    case W.StoreNext64{}:
      55n <> 3n <> 8n <> tail
    case W.Shr32{}:
      118n <> tail
    case W.Sub32{}:
      107n <> tail
    case W.MinusOne{}:
      65n <> 127n <> tail
    case W.Br{d}:
      12n <> d <> tail
    case W.BrIf{d}:
      13n <> d <> tail
    case W.False32{}:
      65n <> 0n <> tail
    case W.True32{}:
      65n <> 1n <> tail
    case W.Literal32{groups}:
      65n <> literal32(groups,tail)
    case W.Negative32{low,top}:
      65n <> negative32(low,top,tail)
    case W.Xor64{}:
      133n <> tail
    case W.AndNot64{}:
      66n <> 127n <> 133n <> 131n <> tail
    case W.Xor32{}:
      115n <> tail
    case W.FrameAdd{size}:
      65n <> positive(size,106n <> tail)
    case W.Large32{n}:
      65n <> positive(n, tail)
    case W.Small32{+n}:
      # Positive signed LEB128 needs a zero sign byte for 64..127.
      65n <> Bool.pick(List<&2, Nat>, Nat.is_lt(n, 64n), n <> tail,
        Bool.pick(List<&2, Nat>, Nat.is_lt(n, 128n), Nat.add(n, 128n) <> 0n <> tail, n <> 1n <> tail))
    case W.Mask16{}:
      65n <> 255n <> 255n <> 3n <> tail
    case W.Shl32{}:
      116n <> tail
    case W.From32{}:
      190n <> tail
    case W.From64{}:
      191n <> tail
    case W.To32{}:
      188n <> tail
    case W.To64{}:
      189n <> tail
    case W.Demote{}:
      182n <> tail
    case W.Promote{}:
      187n <> tail
    case W.Extend16{}:
      193n <> tail
    case W.Mask32{}:
      65n <> 255n <> 1n <> tail
    case W.EmptyView{low, mid, high}:
      66n <> literal64([low,mid,high],tail)
    # A packed i64 slice stores its length at bit 32, four bits into
    # the fifth seven-bit payload. literal64 handles the final sign bit.
    case W.StaticView{low, mid, high, +width}:
      lo = Nat.mul(16n,B.low(3n,width))
      +hi = B.half(B.half(B.half(width)))
      upper = Bool.pick(List<&2,Nat>,Nat.is_lt(hi,128n),[hi],[B.low(7n,hi),B.high(7n,hi)])
      groups = Bool.pick(List<&2,Nat>,Nat.is_eq(hi,0n),Nil{},upper)
      66n <> literal64(low <> mid <> high <> 0n <> lo <> groups,tail)
    case W.Magnitude64{groups}:
      66n <> literal64(groups,tail)
    case W.Extended64{value}:
      66n <> target(value, tail)
    case W.Power64{bits}:
      66n <> power(bits, tail)
    case W.Boundary64{sign, bits}:
      66n <> boundary(sign, bits, tail)
    case W.Const64{+n}:
      66n <> Bool.pick(List<&2, Nat>, Nat.is_lt(n, 64n), n <> tail, Nat.add(n, 128n) <> 0n <> tail)
    case W.Wrap64{}:
      167n <> tail
    case W.ExtendS32{}:
      172n <> tail
    case W.Extend32{}:
      173n <> tail
    case W.Shl64{}:
      134n <> tail
    case W.Or64{}:
      132n <> tail
    case W.Or32{}:
      114n <> tail
    case W.ByteOr{}:
      114n <> 65n <> 255n <> 1n <> 113n <> tail
    case W.Add32{}:
      106n <> tail
    case W.Extend8{}:
      192n <> tail
    case W.Drop{}:
      26n <> tail
    case W.Load64{}:
      41n <> 3n <> 0n <> tail
    case W.Store64{}:
      55n <> 3n <> 0n <> tail
    case W.Add64{}:
      124n <> tail
    case W.LoadS8{}:
      44n <> 0n <> 0n <> tail
    case W.LoadS16{}:
      46n <> 1n <> 0n <> tail
    case W.LoadU16{}:
      47n <> 1n <> 0n <> tail
    case W.Load8{}:
      45n <> 0n <> 0n <> tail
    case W.Unentered{bytes}:
      raw(bytes, tail)
    case W.Abort{i}:
      16n <> target(i, 0n <> tail)
    case W.Count64{}:
      66n <> 32n <> tail
    case W.And64{}:
      131n <> tail
    case W.And32{}:
      113n <> tail
    case W.Select{}:
      27n <> tail
    case W.DivU64{}:
      128n <> tail
    case W.RemU64{}:
      130n <> tail
    case W.RemS64{}:
      129n <> tail
    case W.DivS64{}:
      127n <> tail
    case W.Ctz64{}:
      122n <> tail
    case W.Eqz64{}:
      80n <> tail
    case W.Eqz32{}:
      69n <> tail
    case W.Unreachable{}:
      0n <> tail
    case W.ShrS64{}:
      135n <> tail
    case W.ShrS32{}:
      117n <> tail
    case W.Shr64{}:
      136n <> tail
    case W.Sub64{}:
      125n <> tail
    case W.FEq32{}:
      91n <> tail
    case W.FNe32{}:
      92n <> tail
    case W.FLt32{}:
      93n <> tail
    case W.FGt32{}:
      94n <> tail
    case W.FLe32{}:
      95n <> tail
    case W.FGe32{}:
      96n <> tail
    case W.FEq64{}:
      97n <> tail
    case W.FNe64{}:
      98n <> tail
    case W.FLt64{}:
      99n <> tail
    case W.FGt64{}:
      100n <> tail
    case W.FLe64{}:
      101n <> tail
    case W.FGe64{}:
      102n <> tail
    case W.Eq32{}:
      70n <> tail
    case W.Ne32{}:
      71n <> tail
    case W.Lt32{}:
      73n <> tail
    case W.Gt32{}:
      75n <> tail
    case W.Le32{}:
      77n <> tail
    case W.Ge32{}:
      79n <> tail
    case W.Eq64{}:
      81n <> tail
    case W.Ne64{}:
      82n <> tail
    case W.Lt64{}:
      84n <> tail
    case W.Gt64{}:
      86n <> tail
    case W.Le64{}:
      88n <> tail
    case W.Ge64{}:
      90n <> tail
    case W.LtS32{}:
      72n <> tail
    case W.GtS32{}:
      74n <> tail
    case W.LeS32{}:
      76n <> tail
    case W.GeS32{}:
      78n <> tail
    case W.LtS64{}:
      83n <> tail
    case W.GtS64{}:
      85n <> tail
    case W.LeS64{}:
      87n <> tail
    case W.GeS64{}:
      89n <> tail

def emit(code: W.Code, after: List<&2, Nat>) -> List<&2, Nat>:
  match code:
    case W.End{}:
      after
    case W.Step{i, next}:
      instr(i, emit(next, after))
    case W.Block{body, next}:
      2n <> 64n <> emit(body, 11n <> emit(next, after))
    case W.Loop{body, next}:
      3n <> 64n <> emit(body, 11n <> emit(next, after))
    case W.Call{i, arity, body, next}:
      16n <> target(i, emit(next, after))
    case W.IfVoid{yes, next}:
      4n <> 64n <> emit(yes, 11n <> emit(next, after))
    case W.IfElse{yes, no, next}:
      4n <> 64n <> emit(yes, 5n <> emit(no, 11n <> emit(next, after)))
    case W.If64{yes, no, next}:
      4n <> 126n <> emit(yes, 5n <> emit(no, 11n <> emit(next, after)))
    case W.If32{yes, no, next}:
      4n <> 127n <> emit(yes, 5n <> emit(no, 11n <> emit(next, after)))

def bytes(code: W.Code) -> List<&2, Nat>:
  emit(code, [11n])

# In addition to encoding each body, bind every direct call's index
# and arity to the exact code executed in that call's fresh frame.
type Binding is Data:
  Link{index: W.Immediate, arity: Nat, body: W.Code}

def links(code: W.Code, after: List<&2, Binding>) -> List<&2, Binding>:
  match code:
    case W.End{}:
      after
    case W.Step{instr, next}:
      links(next, after)
    case W.Block{body, next}:
      links(body, links(next, after))
    case W.Loop{body, next}:
      links(body, links(next, after))
    case W.If64{yes, no, next}:
      links(yes, links(no, links(next, after)))
    case W.IfElse{yes, no, next}:
      links(yes, links(no, links(next, after)))
    case W.If32{yes, no, next}:
      links(yes, links(no, links(next, after)))
    case W.IfVoid{yes, next}:
      links(yes, links(next, after))
    case W.Call{i, arity, +body, next}:
      Link{i, arity, body} <> links(body, links(next, after))

# Restrict the search to this body. The recursive leaf carries the
# encoded index and its own arity, never the body of another callee.
def site_as(c: W.Code, +idx: W.Immediate, +arity: Nat, +inside: Bool, +loops: Bool) -> Bool:
  match c:
    case W.End{}: False{}
    case W.Step{op,tail}: site_as(tail,idx,arity,inside,loops)
    case W.Block{body,tail}:
      Bool.or(site_as(body,idx,arity,inside,loops),site_as(tail,idx,arity,inside,loops))
    case W.Loop{+body,tail}:
      Bool.or(site_as(body,idx,arity,Bool.and(loops,W.single_edge(body,0n)),loops),site_as(tail,idx,arity,inside,loops))
    case W.Call{i,n,W.End{},tail}:
      Bool.or(Bool.and(Bool.and(inside,Nat.is_eq(n,arity)),W.same_index(i,idx)),site_as(tail,idx,arity,inside,loops))
    case W.Call{i,n,body,tail}: site_as(tail,idx,arity,inside,loops)
    case W.IfVoid{yes,tail}:
      Bool.or(site_as(yes,idx,arity,inside,loops),site_as(tail,idx,arity,inside,loops))
    case W.IfElse{yes,no,tail}:
      Bool.or(site_as(yes,idx,arity,inside,loops),Bool.or(site_as(no,idx,arity,inside,loops),site_as(tail,idx,arity,inside,loops)))
    case W.If32{yes,no,tail}:
      Bool.or(site_as(yes,idx,arity,inside,loops),Bool.or(site_as(no,idx,arity,inside,loops),site_as(tail,idx,arity,inside,loops)))
    case W.If64{yes,no,tail}:
      Bool.or(site_as(yes,idx,arity,inside,loops),Bool.or(site_as(no,idx,arity,inside,loops),site_as(tail,idx,arity,inside,loops)))

def site(c: W.Code, +idx: W.Immediate, +inside: Bool, +loops: Bool) -> Bool:
  site_as(c,idx,2n,inside,loops)

def depth_edge(c: W.Code, +idx: W.Immediate) -> Bool:
  site_as(c,idx,3n,False{},True{})

def depth_child(c: W.Code, +idx: W.Immediate) -> Bool:
  site_as(c,idx,3n,True{},False{})

def self_call(c: W.Code, +idx: W.Immediate, +inside: Bool) -> Bool:
  site(c,idx,inside,True{})

def direct_child(c: W.Code, +idx: W.Immediate) -> Bool:
  site(c,idx,True{},False{})

def calls(code: W.Code) -> List<&2, Binding>:
  links(code, [])

# A scratch frame used by an inlined or linked helper is still a
# requirement on the entry to the root. Count even unreachable uses.
type Access is Data:
  FramePointer{}
  GlobalLimit{}
  FixedLimit{}

def uses(code: W.Code, +kind: Access) -> Bool:
  match code:
    case W.End{}: False{}
    case W.Step{W.ReadFrame{},tail}:
      match kind:
        case FramePointer{}: True{}
        case other: uses(tail,other)
    case W.Step{W.WriteFrame{},tail}:
      match kind:
        case FramePointer{}: True{}
        case other: uses(tail,other)
    case W.Step{W.Known{places,shape,slot,W.Needed{at,keys,rows,k,n}},tail}:
      match kind:
        case FramePointer{}: Bool.or(Nat.is_gt(n,0n),uses(tail,FramePointer{}))
        case other: uses(tail,other)
    case W.Step{W.ReadLimit{},tail}:
      match kind:
        case GlobalLimit{}: True{}
        case other: uses(tail,other)
    case W.Step{W.Literal32{0n <> 0n <> 0n <> 4n <> Nil{}},tail}:
      match kind:
        case FixedLimit{}: True{}
        case other: uses(tail,other)
    case W.Step{i,tail}:
      uses(tail,kind)
    case W.Block{body,tail}:
      Bool.or(uses(body,kind),uses(tail,kind))
    case W.Loop{body,tail}:
      Bool.or(uses(body,kind),uses(tail,kind))
    case W.Call{i,arity,body,tail}:
      Bool.or(uses(body,kind),uses(tail,kind))
    case W.IfVoid{yes,tail}:
      Bool.or(uses(yes,kind),uses(tail,kind))
    case W.IfElse{yes,no,tail}:
      Bool.or(uses(yes,kind),Bool.or(uses(no,kind),uses(tail,kind)))
    case W.If32{yes,no,tail}:
      Bool.or(uses(yes,kind),Bool.or(uses(no,kind),uses(tail,kind)))
    case W.If64{yes,no,tail}:
      Bool.or(uses(yes,kind),Bool.or(uses(no,kind),uses(tail,kind)))

# Bit 0 binds global 10, bit 1 the literal 8 MiB upper bound.
def limits(+code: W.Code) -> Nat:
  Nat.add(Bool.pick(Nat,uses(code,GlobalLimit{}),1n,0n),Bool.pick(Nat,uses(code,FixedLimit{}),2n,0n))

def scratch(code: W.Code) -> Nat:
  +code = code
  Bool.pick(Nat,uses(code,FramePointer{}),W.larger(W.reservation(code),W.frame_total(code)),0n)
