import Base
import ./Encode.bend as E
import ./Wasm.bend as W
import ./Semantics.bend as S

# Rebuild the loop from the element width, source line and linked helper
# indices. Only the record initializer is separately projected.
# For scalars the two sections cover the entire function.
type Sections is Data:
  LoopBytes{guard: List<&2,Nat>, body: List<&2,Nat>}
  Invalid{}

def ops(xs: List<&2,W.Instr>, tail: List<&2,Nat>) -> List<&2,Nat>:
  match xs:
    case Nil{}: tail
    case h <> t: E.instr(h,ops(t,tail))

def call(id: W.Immediate, tail: List<&2,Nat>) -> List<&2,Nat>:
  16n <> E.target(id,tail)

# Signed LEB needs the extra zero byte for one-group payloads 64..127.
def literal(x: W.Immediate) -> W.Instr:
  match x:
    case W.Groups{low,0n}: W.Small32{low}
    case pair: W.Large32{pair}

# Two blocks enclose the loop. The high word of the packed header is an
# unsigned length and the request in local 1 is signed.
def guard(+h: Nat, +resolve: W.Immediate, read: W.Immediate, line: W.Immediate,
          init: List<&2,Nat>) -> List<&2,Nat>:
  body = ops([W.Set{h}],init)
  reload = ops([W.Get{0n},W.Small32{24n}],call(resolve,body))
  stop = ops([W.Count64{},W.Shr64{},W.Get{1n},W.LtS64{},W.Eqz32{},W.BrIf{1n}],reload)
  alt = ops([W.Get{h},literal(line)],call(read,11n <> stop))
  fast = ops([W.Get{h},W.Load64{}],5n <> alt)
  header = ops([W.Tee{h},W.Load32{20n},W.Eqz32{}],4n <> 126n <> fast)
  2n <> 64n <> 2n <> 64n <> 3n <> 64n <>
    ops([W.Get{0n},W.Small32{24n}],call(resolve,header))

# Publish the new cursor before the length. The mirror and optional
# extension update precede the back edge. Restore the frame on exit.
def publish(+h: Nat, +len: Nat, pool: Nat, cur: Nat, end: Nat, mirror: W.Immediate,
            write: W.Immediate, line: W.Immediate, restore: List<&2,Nat>) -> List<&2,Nat>:
  back = ops([W.Get{cur},W.Drop{},W.Br{0n}],11n <> 11n <> 12n <> 0n <> 11n <> restore)
  update = ops([W.Get{h},W.Get{len},literal(line)],call(write,11n <> back))
  branch = ops([W.Get{h},W.Load32{20n},W.Eqz32{},W.BrIf{0n}],update)
  ops([W.Get{pool},W.Get{end},W.Store32{0n},W.Get{h},W.Get{len},W.Store32{4n},
       W.Get{h},W.Small32{4n}],call(mirror,2n <> 64n <> branch))

def pages(+end: Nat, line: W.Immediate, fail: W.Immediate, tail: List<&2,Nat>) -> List<&2,Nat>:
  abort = E.instr(literal(line),call(fail,0n <> 11n <> 11n <> tail))
  grow = ops([W.Get{end},W.Small32{16n},W.Shr32{},W.Get{end},W.Mask16{},W.And32{},
              W.Eqz32{},W.Eqz32{},W.Add32{},W.Pages{},W.Sub32{},W.Grow{},W.MinusOne{},
              W.Eq32{}],4n <> 64n <> abort)
  ops([W.Pages{},W.Small32{16n},W.Shl32{},W.Gt32{}],4n <> 64n <> grow)

def reserve(+h: Nat, len: Nat, +pool: Nat, +cur: Nat, +end: Nat, +size: Nat, width: Nat,
            +line: W.Immediate, read: W.Immediate, full: W.Immediate, fail: W.Immediate,
            store: List<&2,Nat>) -> List<&2,Nat>:
  next = ops([W.Get{cur},W.Get{size},W.Wrap64{},W.Add32{},W.Tee{end}],pages(end,line,fail,store))
  abort = E.instr(literal(line),call(full,0n <> 11n <> next))
  check = ops([W.True32{},W.Add32{},W.Set{len},W.Const64{width},W.Set{size},
               W.Get{h},W.Load32{8n},W.Tee{pool},W.Load32{0n},W.Tee{cur},W.Get{pool},
               W.Load32{8n},W.Lt32{},W.Get{cur},W.Get{pool},W.Gt32{},W.Or32{},
               W.Get{size},W.Get{pool},W.Get{cur},W.Sub32{},W.Extend32{},W.Gt64{},W.Or32{}],
              4n <> 64n <> abort)
  alt = ops([W.Get{h},literal(line)],call(read,ops([W.Count64{},W.Shr64{},W.Wrap64{}],11n <> check)))
  fast = ops([W.Get{h},W.Load32{4n}],5n <> alt)
  ops([W.Get{h},W.Load32{20n},W.Eqz32{}],4n <> 127n <> fast)

type Layout is Data:
  Locals{header: Nat, value: Nat, length: Nat, pool: Nat, cursor: Nat, end: Nat, size: Nat}

type Links is Data:
  Calls{line: W.Immediate, resolve: W.Immediate, read: W.Immediate, full: W.Immediate,
        fail: W.Immediate, mirror: W.Immediate, write: W.Immediate}

def assemble(locals: Layout, links: Links, +width: Nat, init: List<&2,Nat>,
             store: List<&2,Nat>, restore: List<&2,Nat>) -> Sections:
  match locals links:
    case Locals{+h,value,+len,+pool,+cur,+end,size} Calls{+line,+resolve,+read,full,fail,mirror,write}:
      tail = publish(h,len,pool,cur,end,mirror,write,line,restore)
      put = ops([W.Get{cur},W.Small32{width}],call(resolve,E.instr(W.Get{value},S.concat(store,tail))))
      LoopBytes{guard(h,resolve,read,line,init),reserve(h,len,pool,cur,end,size,width,line,read,full,fail,put)}

def record(+links: Links, +width: Nat, copy: List<&2,Nat>) -> Sections:
  match links:
    case Calls{line,resolve,read,full,fail,mirror,write}:
      put = E.instr(W.Small32{width},call(resolve,copy))
      assemble(Locals{3n,4n,5n,6n,7n,8n,9n},links,width,Nil{},put,ops([W.Get{2n},W.WriteFrame{}],[11n]))

# Mode 0 is a scalar zero, 1 is memory.copy and 2 is the optimized
# eight-byte copy with explicitly unaligned load and store hints.
def layout(mode: Nat, p: List<&2,Nat>, links: Links) -> Sections:
  match mode p:
    case 0n 0n <> Nil{}:
      assemble(Locals{2n,3n,4n,5n,6n,7n,8n},links,1n,ops([W.False32{},W.Set{3n}],Nil{}),
               E.instr(W.StoreByte{},Nil{}),[11n])
    case 0n 0n <> 0n <> 0n <> 0n <> Nil{}:
      assemble(Locals{2n,3n,4n,5n,6n,7n,8n},links,4n,ops([W.False32{},W.Set{3n}],Nil{}),
               E.instr(W.Store32{0n},Nil{}),[11n])
    case 0n 0n <> 0n <> 0n <> 0n <> 0n <> 0n <> 0n <> 0n <> Nil{}:
      assemble(Locals{2n,7n,3n,4n,5n,6n,8n},links,8n,ops([W.Const64{0n},W.Set{7n}],Nil{}),
               E.instr(W.Store64{},Nil{}),[11n])
    case 1n +bytes:
      +width = S.count(bytes)
      record(links,width,ops([W.Small32{width},W.Copy{}],Nil{}))
    case 2n _ <> _ <> _ <> _ <> _ <> _ <> _ <> _ <> Nil{}:
      record(links,8n,[41n,0n,0n,55n,0n,0n])
    case _ _: Invalid{}

def frame(+size: W.Immediate, +line: W.Immediate, stack: W.Immediate,
          fail: W.Immediate, tail: List<&2,Nat>) -> List<&2,Nat>:
  save = ops([W.Get{3n},W.WriteFrame{}],tail)
  room = E.instr(W.Get{3n},pages(3n,line,fail,save))
  abort = E.instr(literal(line),call(stack,0n <> 11n <> room))
  ops([W.ReadFrame{},W.Tee{2n},literal(size),W.Add32{},W.Tee{3n},W.Get{2n},W.Lt32{},
       W.Get{3n},W.ReadLimit{},W.Gt32{},W.Or32{}],4n <> 64n <> abort)

def enter(mode: Nat, info: List<&2,Nat>, fail: W.Immediate, code: Sections) -> Sections:
  match mode info code:
    case 0n Nil{} result: result
    case 1n+_ a <> b <> c <> d <> e <> f <> Nil{} LoopBytes{head,tail}:
      LoopBytes{frame(W.Groups{a,b},W.Groups{c,d},W.Groups{e,f},fail,head),tail}
    case _ _ _: Invalid{}

def expected(p: List<&2,Nat>, meta: List<&2,Nat>) -> Sections:
  match meta:
    case +mode <> a <> b <> c <> d <> e <> f <> g <> h <> i <> j <> k <> l <> m <> n <> info:
      +fail : W.Immediate = W.Groups{i,j}
      links : Links = Calls{W.Groups{a,b},W.Groups{c,d},W.Groups{e,f},W.Groups{g,h},
                            fail,W.Groups{k,l},W.Groups{m,n}}
      enter(mode,info,fail,layout(mode,p,links))
    case _: Invalid{}

def Encoding(p: List<&2,Nat>, meta: List<&2,Nat>, before: List<&2,Nat>, after: List<&2,Nat>) -> Type:
  {expected(p,meta) == LoopBytes{before,after} : Sections}

# The constructor is straight-line code interspersed with calls to
# the same two-argument resolver. Link each site before both encoding
# and execution so the bytes and the observed stores use one tree.
type Action is Data:
  Op{instruction: W.Instr}
  Resolve{}

def link(actions: List<&2,Action>, +index: W.Immediate, +resolver: W.Code) -> W.Code:
  match actions:
    case Nil{}: W.End{}
    case Op{i} <> rest: W.Step{i,link(rest,index,resolver)}
    case Resolve{} <> rest: W.Call{index,2n,resolver,link(rest,index,resolver)}

# Local 4 supplies the copy source. The initializer may only build a
# contiguous row in the frame and must leave the stack empty.
def from_base(address: W.Slot, bytes: List<&2,Nat>, top: Nat, size: Nat) -> W.Slot:
  match address:
    case W.Frame{0n}: Bool.pick(W.Slot,Nat.is_eq(top,size),W.Parcel{bytes},W.Unknown{})
    case _: W.Unknown{}

def staged(f: W.Flow, +top: Nat) -> W.Slot:
  match f:
    case W.Fork{b,l,r}: Bool.pick(W.Slot,b,staged(l,top),staged(r,top))
    case W.Run{ls,W.EmptyStack{},W.Writing{W.Saved{},Nil{},Nil{},0n,0n,_,
               W.Area{size,W.BaseLocals{},W.Packing{_,bytes}}}}:
      from_base(W.get(ls,4n),bytes,top,size)
    case _: W.Unknown{}

type Fragment is Data:
  Made{instructions: List<&2,Nat>, helper: List<&2,Nat>, payload: W.Slot}

def inspect(+code: W.Code, resolver: W.Code, +top: Nat, width: Nat, images: W.Slot) -> Fragment:
  ls : W.Locals = W.SetAt{2n,W.Frame{0n},W.BaseLocals{}}
  area : W.Workspace = W.Area{top,W.BaseLocals{},W.Packing{images,Nil{}}}
  st : W.State = W.Writing{W.Saved{},Nil{},Nil{},0n,0n,width,area}
  out = W.limited_in(code,W.Run{ls,W.EmptyStack{},st},0n,10n,top)
  Made{E.emit(code,Nil{}),E.bytes(resolver),staged(out,top)}

def Initializer(+row: List<&2,Nat>, frame: Nat, index: W.Immediate, +resolver: W.Code,
                images: W.Slot, actions: List<&2,Action>, raw: List<&2,Nat>, helper: List<&2,Nat>) -> Type:
  {inspect(link(actions,index,resolver),resolver,frame,S.count(row),images) ==
   Made{raw,helper,W.Parcel{row}} : Fragment}
