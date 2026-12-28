import Base
import ./Bits.bend as B
import ./Endian.bend as E
import ./FlatMemory.bend as F
import ./Guards.bend as G
import ./RecordMemory.bend as M
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Write.bend as T

# A function that builds text keeps bytes in its stack frame. The model
# records them as a chain of writes, newest first, at offsets from the
# stack pointer that the outermost function was entered with.
type Trail is Data:
  Fresh{}
  Wrote{at: Nat, byte: Nat, before: Trail}

def locals(t: Trail) -> W.Locals:
  match t:
    case Fresh{}: W.BaseLocals{}
    case Wrote{at,x,rest}: W.SetAt{at,W.Small{x},locals(rest)}

# Memory after the same writes, for a stack pointer of base.
def replay(t: Trail, +base: Nat, +memory: List<&2,Nat>) -> List<&2,Nat>:
  match t:
    case Fresh{}: memory
    case Wrote{at,x,rest}: F.put(Nat.add(base,at),[x],replay(rest,base,memory))

def log(xs: List<&2,Nat>, +at: Nat, +t: Trail) -> Trail:
  match xs:
    case Nil{}: t
    case x <> rest: log(rest,1n+at,Wrote{at,x,t})

def logged(xs: List<&2,Nat>, +at: Nat, +t: Trail) -> {W.put_bytes(xs,at,locals(t)) == locals(log(xs,at,t)) : W.Locals}:
  match xs:
    case Nil{}: {==}
    case +x <> +rest: logged(rest,1n+at,Wrote{at,x,t})

# Writing bytes one by one is one store of all of them.
def chained(p: Nat, +x: Nat, +xs: List<&2,Nat>, memory: List<&2,Nat>) ->
  {F.put(1n+p,xs,F.put(p,[x],memory)) == F.put(p,x <> xs,memory) : List<&2,Nat>}:
  match p memory:
    case 0n Nil{}: {==}
    case 0n _ <> _: {==}
    case 1n+_ Nil{}: {==}
    case 1n+ +k +y <> +rest:
      %chained(k,x,xs,rest) : {y <> F.put(1n+k,xs,F.put(k,[x],rest)) == y <> _ : List<&2,Nat>}
      {==}

def after(base: Nat, +at: Nat) -> {Nat.add(base,1n+at) == 1n+Nat.add(base,at) : Nat}:
  match base:
    case 0n: {==}
    case 1n+ +k:
      %after(k,at) : {1n+Nat.add(k,1n+at) == 1n+_ : Nat}
      {==}

def nothing(p: Nat, memory: List<&2,Nat>) -> {F.put(p,[],memory) == memory : List<&2,Nat>}:
  match p memory:
    case 0n _: {==}
    case 1n+_ Nil{}: {==}
    case 1n+k +x <> +rest:
      %Equal.sym(List<&2,Nat>,F.put(k,[],rest),rest,nothing(k,rest)) : {x <> _ == x <> rest : List<&2,Nat>}
      {==}

# The model's new frame describes the memory after the store.
def replayed(xs: List<&2,Nat>, +at: Nat, +t: Trail, +base: Nat, +memory: List<&2,Nat>) ->
  {replay(log(xs,at,t),base,memory) == F.put(Nat.add(base,at),xs,replay(t,base,memory)) : List<&2,Nat>}:
  match xs:
    case Nil{}: Equal.sym(List<&2,Nat>,F.put(Nat.add(base,at),[],replay(t,base,memory)),replay(t,base,memory),
                  nothing(Nat.add(base,at),replay(t,base,memory)))
    case +x <> +rest:
      +p = Nat.add(base,at)
      +old = replay(t,base,memory)
      %chained(p,x,rest,old) : {replay(log(rest,1n+at,Wrote{at,x,t}),base,memory) == _ : List<&2,Nat>}
      %after(base,at) : {replay(log(rest,1n+at,Wrote{at,x,t}),base,memory) == F.put(_,rest,F.put(p,[x],old)) : List<&2,Nat>}
      replayed(rest,1n+at,Wrote{at,x,t},base,memory)

def replay_size(t: Trail, +base: Nat, +memory: List<&2,Nat>) ->
  {S.count(replay(t,base,memory)) == S.count(memory) : Nat}:
  match t:
    case Fresh{}: {==}
    case Wrote{+at,+x,+rest}:
      %replay_size(rest,base,memory) : {S.count(F.put(Nat.add(base,at),[x],replay(rest,base,memory))) == _ : Nat}
      F.size(Nat.add(base,at),[x],replay(rest,base,memory))

# The last byte written at an offset. Without one the byte is unknown,
# and a load of it is a fault in the model.
def newer(b: Bool, x: Nat, more: Maybe<&2,Nat>) -> Maybe<&2,Nat>:
  match b:
    case True{}: Some{x}
    case False{}: more

def last(t: Trail, +at: Nat) -> Maybe<&2,Nat>:
  match t:
    case Fresh{}: None{}
    case Wrote{i,x,rest}: newer(Nat.is_eq(at,i),x,last(rest,at))

def cell(x: Maybe<&2,Nat>) -> W.Slot:
  match x:
    case None{}: W.Unknown{}
    case Some{v}: W.Small{v}

def newest(b: Bool, +x: Nat, +more: Maybe<&2,Nat>) ->
  {Bool.pick(W.Slot,b,W.Small{x},cell(more)) == cell(newer(b,x,more)) : W.Slot}:
  match b:
    case True{}: {==}
    case False{}: {==}

def looked(t: Trail, +at: Nat) -> {W.get(locals(t),at) == cell(last(t,at)) : W.Slot}:
  match t:
    case Fresh{}: {==}
    case Wrote{+i,+x,+rest}:
      %Equal.sym(W.Slot,W.get(locals(rest),at),cell(last(rest,at)),looked(rest,at)) :
        {Bool.pick(W.Slot,Nat.is_eq(at,i),W.Small{x},_) == cell(newer(Nat.is_eq(at,i),x,last(rest,at))) : W.Slot}
      newest(Nat.is_eq(at,i),x,last(rest,at))

def add(x: Maybe<&2,Nat>, xs: Maybe<&2,List<&2,Nat>>) -> Maybe<&2,List<&2,Nat>>:
  match x xs:
    case Some{y} Some{ys}: Some{y <> ys}
    case _ _: None{}

def reads(n: Nat, +at: Nat, +t: Trail) -> Maybe<&2,List<&2,Nat>>:
  match n:
    case 0n: Some{[]}
    case 1n+k: add(last(t,at),reads(k,1n+at,t))

def parcel(xs: Maybe<&2,List<&2,Nat>>) -> W.Slot:
  match xs:
    case None{}: W.Unknown{}
    case Some{ys}: W.Parcel{ys}

def added(x: Maybe<&2,Nat>, xs: Maybe<&2,List<&2,Nat>>) -> {W.cons_byte(cell(x),parcel(xs)) == parcel(add(x,xs)) : W.Slot}:
  match x xs:
    case None{} None{}: {==}
    case None{} Some{_}: {==}
    case Some{_} None{}: {==}
    case Some{_} Some{_}: {==}

def fetched(n: Nat, +at: Nat, +t: Trail) -> {W.fetch(n,at,locals(t)) == parcel(reads(n,at,t)) : W.Slot}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %Equal.sym(W.Slot,W.get(locals(t),at),cell(last(t,at)),looked(t,at)) :
        {W.cons_byte(_,W.fetch(k,1n+at,locals(t))) == parcel(add(last(t,at),reads(k,1n+at,t))) : W.Slot}
      %Equal.sym(W.Slot,W.fetch(k,1n+at,locals(t)),parcel(reads(k,1n+at,t)),fetched(k,1n+at,t)) :
        {W.cons_byte(cell(last(t,at)),_) == parcel(add(last(t,at),reads(k,1n+at,t))) : W.Slot}
      added(last(t,at),reads(k,1n+at,t))

# Memory has exactly the bytes that the model read.
def Byte(x: Maybe<&2,Nat>, +p: Nat, +memory: List<&2,Nat>) -> Type:
  match x:
    case None{}: Unit
    case Some{+v}: {F.bytes(p,1n,memory) == [v] : List<&2,Nat>}

def Bytes(xs: Maybe<&2,List<&2,Nat>>, +p: Nat, +n: Nat, +memory: List<&2,Nat>) -> Type:
  match xs:
    case None{}: Unit
    case Some{+ys}: {F.bytes(p,n,memory) == ys : List<&2,Nat>}

def first_byte(y: Nat) -> {F.apart(1n+y,1n,0n,1n) == True{} : Bool}:
  match y:
    case 0n: {==}
    case 1n+_: {==}

def second_byte(x: Nat) -> {F.apart(0n,1n,1n+x,1n) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+_: {==}

def distinct(a: Nat, b: Nat, no: {Nat.is_eq(a,b) == False{} : Bool}) -> {F.apart(b,1n,a,1n) == True{} : Bool}:
  match a b:
    case 0n 0n: Empty.absurd({F.apart(0n,1n,0n,1n) == True{} : Bool},F.no(Equal.sym(Bool,True{},False{},no)))
    case 0n 1n+ +y: first_byte(y)
    case 1n+ +x 0n: second_byte(x)
    case 1n+ +x 1n+ +y: distinct(x,y,no)

def placed(+base: Nat, +a: Nat, +b: Nat, no: {Nat.is_eq(a,b) == False{} : Bool}) ->
  {F.apart(Nat.add(base,b),1n,Nat.add(base,a),1n) == True{} : Bool}:
  %Equal.sym(Bool,F.apart(Nat.add(base,b),1n,Nat.add(base,a),1n),F.apart(b,1n,a,1n),M.moved(base,b,1n,a,1n)) :
    {_ == True{} : Bool}
  distinct(a,b,no)

def kept(x: Maybe<&2,Nat>, +base: Nat, +at: Nat, +i: Nat, +v: Nat, +memory: List<&2,Nat>,
         no: {Nat.is_eq(at,i) == False{} : Bool}, ok: Byte(x,Nat.add(base,at),memory)) ->
  Byte(x,Nat.add(base,at),F.put(Nat.add(base,i),[v],memory)):
  match x:
    case None{}: Unit{}
    case Some{+w}:
      %Equal.sym(List<&2,Nat>,F.bytes(Nat.add(base,at),1n,F.put(Nat.add(base,i),[v],memory)),F.bytes(Nat.add(base,at),1n,memory),
          F.frame(Nat.add(base,at),1n,Nat.add(base,i),[v],memory,placed(base,at,i,no))) : {_ == [w] : List<&2,Nat>}
      ok

def chosen(b: Bool, +base: Nat, +at: Nat, +i: Nat, +v: Nat, +more: Maybe<&2,Nat>, +memory: List<&2,Nat>,
           test: {Nat.is_eq(at,i) == b : Bool}, fits: {F.fits(Nat.add(base,at),1n,memory) == True{} : Bool},
           ok: Byte(more,Nat.add(base,at),memory)) ->
  Byte(newer(b,v,more),Nat.add(base,at),F.put(Nat.add(base,i),[v],memory)):
  match b:
    case True{}:
      %M.equal(at,i,test) : {F.bytes(Nat.add(base,at),1n,F.put(Nat.add(base,_),[v],memory)) == [v] : List<&2,Nat>}
      F.same(Nat.add(base,at),[v],memory,fits)
    case False{}: kept(more,base,at,i,v,memory,test,ok)

def single(t: Trail, +at: Nat, +base: Nat, +memory: List<&2,Nat>,
           +fits: {F.fits(Nat.add(base,at),1n,memory) == True{} : Bool}) ->
  Byte(last(t,at),Nat.add(base,at),replay(t,base,memory)):
  match t:
    case Fresh{}: Unit{}
    case Wrote{+i,+v,+rest}:
      chosen(Nat.is_eq(at,i),base,at,i,v,last(rest,at),replay(rest,base,memory),{==},
        %Equal.sym(Nat,S.count(replay(rest,base,memory)),S.count(memory),replay_size(rest,base,memory)) :
          {Nat.is_le(Nat.add(Nat.add(base,at),1n),_) == True{} : Bool}
        fits,
        single(rest,at,base,memory,fits))

def empty(xs: List<&2,Nat>) -> Type:
  match xs:
    case Nil{}: Unit
    case _ <> _: Empty

def narrower(p: Nat, +k: Nat, size: Nat, ok: {Nat.is_le(Nat.add(p,1n+k),size) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(p,1n),size) == True{} : Bool}:
  match p size:
    case 0n 0n: Empty.absurd({False{} == True{} : Bool},F.no(ok))
    case 0n 1n+m: Equal.sym(Bool,True{},Nat.is_le(0n,m),G.zero(m))
    case 1n+ +q 0n: Empty.absurd({False{} == True{} : Bool},F.no(ok))
    case 1n+q 1n+m: narrower(q,k,m,ok)

def split(p: Nat, +n: Nat, +x: Nat, memory: List<&2,Nat>, one: {F.bytes(p,1n,memory) == [x] : List<&2,Nat>}) ->
  {F.bytes(p,1n+n,memory) == x <> F.bytes(1n+p,n,memory) : List<&2,Nat>}:
  match p memory:
    case 0n Nil{}: Empty.absurd({[] == x <> F.bytes(1n,n,[]) : List<&2,Nat>},%one : empty(_) Unit{})
    case 0n +y <> +rest:
      %one : {y <> E.prefix(n,rest) == S.concat(_,E.prefix(n,rest)) : List<&2,Nat>}
      {==}
    case 1n+_ Nil{}: Empty.absurd({[] == x <> E.prefix(n,[]) : List<&2,Nat>},%one : empty(_) Unit{})
    case 1n+k _ <> rest: split(k,n,x,rest,one)

def joined(x: Maybe<&2,Nat>, xs: Maybe<&2,List<&2,Nat>>, +p: Nat, +n: Nat, +memory: List<&2,Nat>,
           one: Byte(x,p,memory), more: Bytes(xs,1n+p,n,memory)) -> Bytes(add(x,xs),p,1n+n,memory):
  match x xs:
    case None{} None{}: Unit{}
    case None{} Some{_}: Unit{}
    case Some{_} None{}: Unit{}
    case Some{+y} Some{+ys}:
      %more : {F.bytes(p,1n+n,memory) == y <> _ : List<&2,Nat>}
      split(p,n,y,memory,one)

# A load that succeeds in the model returns the bytes in memory.
def loaded(n: Nat, +at: Nat, +t: Trail, +base: Nat, +memory: List<&2,Nat>,
           +fits: {F.fits(Nat.add(base,at),n,memory) == True{} : Bool}) ->
  Bytes(reads(n,at,t),Nat.add(base,at),n,replay(t,base,memory)):
  match n:
    case 0n: {==}
    case 1n+ +k:
      +p = Nat.add(base,at)
      joined(last(t,at),reads(k,1n+at,t),p,k,replay(t,base,memory),
        single(t,at,base,memory,narrower(p,k,S.count(memory),fits)),
        %after(base,at) : Bytes(reads(k,1n+at,t),_,k,replay(t,base,memory))
        loaded(k,1n+at,t,base,memory,
          %Equal.sym(Nat,Nat.add(base,1n+at),1n+p,after(base,at)) : {F.fits(_,k,memory) == True{} : Bool}
          %after(p,k) : {Nat.is_le(_,S.count(memory)) == True{} : Bool}
          fits))

# The part of the machine state that the frame rules use. The output
# buffer is not described. A string constant may be known besides it.
type Text is Data:
  Bare{}
  Constant{lo: Nat, mid: Nat, hi: Nat, bytes: List<&2,Nat>}

def text(c: Text) -> W.Slot:
  match c:
    case Bare{}: W.Unknown{}
    case Constant{a,b,c,xs}: W.Image{a,b,c,xs}

type Rest is Data:
  Rest{pointer: W.Slot, prefix: List<&2,Nat>, suffix: List<&2,Nat>, length: Nat, cursor: Nat, spare: Nat, text: Text}

def state(r: Rest, top: Nat, t: Trail) -> W.State:
  match r:
    case Rest{sp,buf,ys,n,pos,cap,c}: W.Writing{sp,buf,ys,n,pos,cap,W.Area{top,locals(t),text(c)}}

# The bytes are inside the frame of top bytes and are written, or the
# model faults.
def put(xs: List<&2,Nat>, +at: Nat, r: Rest, +top: Nat, +t: Trail, +ls: W.Locals, +s: W.Stack) -> W.Flow:
  +ys = xs
  W.Fork{Nat.is_le(Nat.add(at,S.count(ys)),top),W.Run{ls,s,state(r,top,log(ys,at,t))},W.Trap{}}

def stored(+xs: List<&2,Nat>, +at: Nat, r: Rest, +top: Nat, +t: Trail, +ls: W.Locals, +s: W.Stack) ->
  {W.write_frame(state(r,top,t),xs,at,ls,s) == put(xs,at,r,top,t,ls,s) : W.Flow}:
  match r:
    case Rest{+sp,+buf,+ys,+n,+pos,+cap,Bare{}}:
      %logged(xs,at,t) :
        {W.write_frame(state(Rest{sp,buf,ys,n,pos,cap,Bare{}},top,t),xs,at,ls,s) ==
         W.Fork{Nat.is_le(Nat.add(at,S.count(xs)),top),
           W.Run{ls,s,W.Writing{sp,buf,ys,n,pos,cap,W.Area{top,_,W.Unknown{}}}},W.Trap{}} : W.Flow}
      {==}
    case Rest{+sp,+buf,+ys,+n,+pos,+cap,Constant{+a,+b,+c,+zs}}:
      %logged(xs,at,t) :
        {W.write_frame(state(Rest{sp,buf,ys,n,pos,cap,Constant{a,b,c,zs}},top,t),xs,at,ls,s) ==
         W.Fork{Nat.is_le(Nat.add(at,S.count(xs)),top),
           W.Run{ls,s,W.Writing{sp,buf,ys,n,pos,cap,W.Area{top,_,W.Image{a,b,c,zs}}}},W.Trap{}} : W.Flow}
      {==}

# No column of flags waits for this byte.
def stored_byte(+x: Nat, +at: Nat, r: Rest, +top: Nat, +t: Trail, +ls: W.Locals, +s: W.Stack) ->
  {W.write_byte(x,at,ls,s,state(r,top,t)) == put([x],at,r,top,t,ls,s) : W.Flow}:
  match r:
    case Rest{+sp,+buf,+ys,+n,+pos,+cap,Bare{}}: stored([x],at,Rest{sp,buf,ys,n,pos,cap,Bare{}},top,t,ls,s)
    case Rest{+sp,+buf,+ys,+n,+pos,+cap,Constant{+a,+b,+c,+zs}}:
      stored([x],at,Rest{sp,buf,ys,n,pos,cap,Constant{a,b,c,zs}},top,t,ls,s)

# The stores into a frame, and the bytes that each one writes.
type Save is Data:
  Byte{value: Nat}
  Bit{value: Bool}
  Low{value: Nat}
  Pair{low: Nat, high: Nat}
  Zeros{}
  WideBit{value: Bool}
  Clear{size: Nat}

def data(k: Save) -> List<&2,Nat>:
  match k:
    case Byte{x}: [x]
    case Bit{b}: [Bool.pick(Nat,b,1n,0n)]
    case Low{x}: [B.low(8n,B.low(32n,x))]
    case Pair{x,y}: [x,y]
    case Zeros{}: [0n,0n]
    case WideBit{b}: [Bool.pick(Nat,b,1n,0n),0n]
    case Clear{n}: W.zeros(n)

def save(k: Save) -> W.Instr:
  match k:
    case Byte{_}: W.StoreByte{}
    case Bit{_}: W.StoreByte{}
    case Low{_}: W.StoreByte{}
    case Pair{_,_}: W.StorePair{}
    case Zeros{}: W.StorePair{}
    case WideBit{_}: W.StoreHalf{}
    case Clear{_}: W.Fill{}

def operands(k: Save, at: Nat, s: W.Stack) -> W.Stack:
  match k:
    case Byte{x}: W.Push{W.Small{x},W.Push{W.Frame{at},s}}
    case Bit{b}: W.Push{W.Flag{b},W.Push{W.Frame{at},s}}
    case Low{x}: W.Push{W.Offset{x},W.Push{W.Frame{at},s}}
    case Pair{x,y}: W.Push{W.Parcel{[x,y]},W.Push{W.Frame{at},s}}
    case Zeros{}: W.Push{W.Flag{False{}},W.Push{W.Frame{at},s}}
    case WideBit{b}: W.Push{W.Flag{b},W.Push{W.Frame{at},s}}
    case Clear{n}: W.Push{W.Small{n},W.Push{W.Flag{False{}},W.Push{W.Frame{at},s}}}

# The actual step of the model for a store into the frame.
def write(k: Save, +at: Nat, +r: Rest, +top: Nat, +t: Trail, +ls: W.Locals, +s: W.Stack, +m: Nat) ->
  {W.step(save(k),operands(k,at,s),ls,state(r,top,t),m) == put(data(k),at,r,top,t,ls,s) : W.Flow}:
  match k:
    case Byte{+x}: stored_byte(x,at,r,top,t,ls,s)
    case Bit{+b}: stored([Bool.pick(Nat,b,1n,0n)],at,r,top,t,ls,s)
    case Low{+x}: stored_byte(B.low(8n,B.low(32n,x)),at,r,top,t,ls,s)
    case Pair{+x,+y}: stored([x,y],at,r,top,t,ls,s)
    case Zeros{}: stored([0n,0n],at,r,top,t,ls,s)
    case WideBit{+b}: stored([Bool.pick(Nat,b,1n,0n),0n],at,r,top,t,ls,s)
    case Clear{+n}: stored(W.zeros(n),at,r,top,t,ls,s)

# The reserved stack is inside memory, so an access inside the frame
# doesn't trap in an engine either.
def reserved(+base: Nat, +at: Nat, +n: Nat, +top: Nat, +t: Trail, +memory: List<&2,Nat>,
             ok: {Nat.is_le(Nat.add(at,n),top) == True{} : Bool},
             room: {Nat.is_le(Nat.add(base,top),S.count(memory)) == True{} : Bool}) ->
  {F.fits(Nat.add(base,at),n,replay(t,base,memory)) == True{} : Bool}:
  %Equal.sym(Nat,S.count(replay(t,base,memory)),S.count(memory),replay_size(t,base,memory)) :
    {Nat.is_le(Nat.add(Nat.add(base,at),n),_) == True{} : Bool}
  %Equal.sym(Nat,Nat.add(Nat.add(base,at),n),Nat.add(base,Nat.add(at,n)),B.associate(base,at,n)) :
    {Nat.is_le(_,S.count(memory)) == True{} : Bool}
  M.bound(Nat.add(base,Nat.add(at,n)),Nat.add(base,top),S.count(memory),
    %Equal.sym(Bool,Nat.is_le(Nat.add(base,Nat.add(at,n)),Nat.add(base,top)),Nat.is_le(Nat.add(at,n),top),
        M.cancel(base,Nat.add(at,n),top)) : {_ == True{} : Bool}
    ok,room)

# Two or eight bytes are loaded together. The model keeps them as a list.
def count(wide: Bool) -> Nat:
  match wide:
    case True{}: 8n
    case False{}: 2n

def fetch(wide: Bool) -> W.Instr:
  match wide:
    case True{}: W.LoadBytes64{}
    case False{}: W.LoadPair{}

def taken(xs: Maybe<&2,List<&2,Nat>>, ok: Bool, ls: W.Locals, s: W.Stack, st: W.State) -> W.Flow:
  match xs ok:
    case Some{ys} True{}: W.Run{ls,W.Push{W.Parcel{ys},s},st}
    case _ _: W.Trap{}

def pushed(xs: Maybe<&2,List<&2,Nat>>, ok: Bool, +ls: W.Locals, +s: W.Stack, +st: W.State) ->
  {W.push(Bool.pick(W.Slot,ok,parcel(xs),W.Unknown{}),ls,s,st) == taken(xs,ok,ls,s,st) : W.Flow}:
  match xs ok:
    case None{} True{}: {==}
    case None{} False{}: {==}
    case Some{_} True{}: {==}
    case Some{_} False{}: {==}

# The actual step of the model for a load from the frame. By loaded,
# memory holds the same bytes.
def Read(wide: Bool, +at: Nat, +r: Rest, +top: Nat, +t: Trail, +ls: W.Locals, +s: W.Stack, +m: Nat) -> Type:
  +w = wide
  {W.step(fetch(w),W.Push{W.Frame{at},s},ls,state(r,top,t),m) ==
   taken(reads(count(w),at,t),Nat.is_le(Nat.add(at,count(w)),top),ls,s,state(r,top,t)) : W.Flow}

def snapped(+n: Nat, at: Nat, c: Text, +top: Nat, +t: Trail) ->
  {W.snapshot_bytes(n,W.Frame{at},W.Area{top,locals(t),text(c)}) ==
   Bool.pick(W.Slot,Nat.is_le(Nat.add(at,n),top),W.fetch(n,at,locals(t)),W.Unknown{}) : W.Slot}:
  match at c:
    case 0n Bare{}: {==}
    case 0n Constant{_,_,_,_}: {==}
    case 1n+_ Bare{}: {==}
    case 1n+_ Constant{_,_,_,_}: {==}

def got(+n: Nat, +at: Nat, +c: Text, +top: Nat, +t: Trail, +ls: W.Locals, +s: W.Stack, +st: W.State) ->
  {W.push(W.snapshot_bytes(n,W.Frame{at},W.Area{top,locals(t),text(c)}),ls,s,st) ==
   taken(reads(n,at,t),Nat.is_le(Nat.add(at,n),top),ls,s,st) : W.Flow}:
  %Equal.sym(W.Slot,W.snapshot_bytes(n,W.Frame{at},W.Area{top,locals(t),text(c)}),
      Bool.pick(W.Slot,Nat.is_le(Nat.add(at,n),top),W.fetch(n,at,locals(t)),W.Unknown{}),snapped(n,at,c,top,t)) :
    {W.push(_,ls,s,st) == taken(reads(n,at,t),Nat.is_le(Nat.add(at,n),top),ls,s,st) : W.Flow}
  %Equal.sym(W.Slot,W.fetch(n,at,locals(t)),parcel(reads(n,at,t)),fetched(n,at,t)) :
    {W.push(Bool.pick(W.Slot,Nat.is_le(Nat.add(at,n),top),_,W.Unknown{}),ls,s,st) ==
     taken(reads(n,at,t),Nat.is_le(Nat.add(at,n),top),ls,s,st) : W.Flow}
  pushed(reads(n,at,t),Nat.is_le(Nat.add(at,n),top),ls,s,st)

def read(wide: Bool, +at: Nat, r: Rest, +top: Nat, +t: Trail, +ls: W.Locals, +s: W.Stack, +m: Nat) ->
  Read(wide,at,r,top,t,ls,s,m):
  match wide r:
    case True{} Rest{+sp,+buf,+ys,+n,+pos,+cap,+c}:
      got(8n,at,c,top,t,ls,s,state(Rest{sp,buf,ys,n,pos,cap,c},top,t))
    case False{} Rest{+sp,+buf,+ys,+n,+pos,+cap,+c}:
      got(2n,at,c,top,t,ls,s,state(Rest{sp,buf,ys,n,pos,cap,c},top,t))

# An engine stores a number as its digits. If these are the bytes that
# the model writes, so each is below 256, both write the same memory.
def engine(+w: T.Width, +x: Nat, +xs: List<&2,Nat>, +p: Nat, +memory: List<&2,Nat>, same: {F.digits(w,x) == xs : List<&2,Nat>},
           fits: {F.fits(p,T.bytes(w),memory) == True{} : Bool}) ->
  {F.store(w,p,x,memory) == F.Stored{F.put(p,xs,memory)} : F.Access}:
  %same : {F.store(w,p,x,memory) == F.Stored{F.put(p,_,memory)} : F.Access}
  F.choose(F.Stored{F.put(p,F.digits(w,x),memory)},F.fits(p,T.bytes(w),memory),fits)

# Copies within the frame. The model reads every byte before it writes the
# first, so the two ranges can overlap.
def moved(xs: Maybe<&2,List<&2,Nat>>, ok: Bool, +at: Nat, +r: Rest, +top: Nat, +t: Trail, +ls: W.Locals, +s: W.Stack) -> W.Flow:
  match xs ok:
    case Some{ys} True{}: put(ys,at,r,top,t,ls,s)
    case _ _: W.Trap{}

def wrote(xs: Maybe<&2,List<&2,Nat>>, ok: Bool, +at: Nat, +r: Rest, +top: Nat, +t: Trail, +ls: W.Locals, +s: W.Stack) ->
  {W.write_bytes(Bool.pick(W.Slot,ok,parcel(xs),W.Unknown{}),W.Frame{at},ls,s,state(r,top,t)) ==
   moved(xs,ok,at,r,top,t,ls,s) : W.Flow}:
  match xs ok:
    case None{} True{}: {==}
    case None{} False{}: {==}
    case Some{+ys} True{}: stored(ys,at,r,top,t,ls,s)
    case Some{_} False{}: {==}

def copied(+n: Nat, +src: Nat, +at: Nat, +c: Text, +r: Rest, +top: Nat, +t: Trail, +ls: W.Locals, +s: W.Stack) ->
  {W.write_bytes(W.snapshot_bytes(n,W.Frame{src},W.Area{top,locals(t),text(c)}),W.Frame{at},ls,s,state(r,top,t)) ==
   moved(reads(n,src,t),Nat.is_le(Nat.add(src,n),top),at,r,top,t,ls,s) : W.Flow}:
  %Equal.sym(W.Slot,W.snapshot_bytes(n,W.Frame{src},W.Area{top,locals(t),text(c)}),
      Bool.pick(W.Slot,Nat.is_le(Nat.add(src,n),top),W.fetch(n,src,locals(t)),W.Unknown{}),snapped(n,src,c,top,t)) :
    {W.write_bytes(_,W.Frame{at},ls,s,state(r,top,t)) ==
     moved(reads(n,src,t),Nat.is_le(Nat.add(src,n),top),at,r,top,t,ls,s) : W.Flow}
  %Equal.sym(W.Slot,W.fetch(n,src,locals(t)),parcel(reads(n,src,t)),fetched(n,src,t)) :
    {W.write_bytes(Bool.pick(W.Slot,Nat.is_le(Nat.add(src,n),top),_,W.Unknown{}),W.Frame{at},ls,s,state(r,top,t)) ==
     moved(reads(n,src,t),Nat.is_le(Nat.add(src,n),top),at,r,top,t,ls,s) : W.Flow}
  wrote(reads(n,src,t),Nat.is_le(Nat.add(src,n),top),at,r,top,t,ls,s)

def copy(+n: Nat, +src: Nat, +at: Nat, r: Rest, +top: Nat, +t: Trail, +ls: W.Locals, +s: W.Stack, +m: Nat) ->
  {W.step(W.Copy{},W.Push{W.Small{n},W.Push{W.Frame{src},W.Push{W.Frame{at},s}}},ls,state(r,top,t),m) ==
   moved(reads(n,src,t),Nat.is_le(Nat.add(src,n),top),at,r,top,t,ls,s) : W.Flow}:
  match r:
    case Rest{+sp,+buf,+ys,+k,+pos,+cap,Bare{}}:
      copied(n,src,at,Bare{},Rest{sp,buf,ys,k,pos,cap,Bare{}},top,t,ls,s)
    case Rest{+sp,+buf,+ys,+k,+pos,+cap,Constant{+a,+b,+c,+zs}}:
      copied(n,src,at,Constant{a,b,c,zs},Rest{sp,buf,ys,k,pos,cap,Constant{a,b,c,zs}},top,t,ls,s)

# Moving the stack pointer changes the size of the frame and no byte.
def resized(r: Rest, +size: Nat, +top: Nat, +t: Trail, +ls: W.Locals, +s: W.Stack, +m: Nat, +budget: Nat) ->
  {W.step_with(W.WriteFrame{},W.Push{W.Frame{size},s},ls,state(r,top,t),m,budget) ==
   W.Fork{Nat.is_le(size,budget),W.Run{ls,s,state(r,size,t)},W.Trap{}} : W.Flow}:
  match r:
    case Rest{_,_,_,_,_,_,Bare{}}: {==}
    case Rest{_,_,_,_,_,_,Constant{_,_,_,_}}: {==}
