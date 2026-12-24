import Base
import ./NodeExtraMachine.bend as N
import ./Wasm.bend as W

# The bodies of the loops in the compiled function, counted from the
# start. A loop inside another one is not counted. The proof of the whole
# body compares each of them with the loop that runs there.
type Found is Data:
  Body{code: W.Code}
  Left{count: Nat}

def then(f: Found, next: @+n: Nat -> Found) -> Found:
  match f:
    case Body{c}: Body{c}
    case Left{+n}: next(n)

def loop(code: W.Code, n: Nat) -> Found:
  match code n:
    case W.End{} n: Left{n}
    case W.Step{i,tail} n: loop(tail,n)
    case W.Call{i,arity,callee,tail} n: loop(tail,n)
    case W.Block{inner,tail} n: then(loop(inner,n),+k => loop(tail,k))
    case W.Loop{inner,tail} 0n: Body{inner}
    case W.Loop{inner,tail} 1n+k: loop(tail,k)
    case W.IfElse{yes,no,tail} n: then(then(loop(yes,n),+k => loop(no,k)),+k => loop(tail,k))
    case W.If32{yes,no,tail} n: then(then(loop(yes,n),+k => loop(no,k)),+k => loop(tail,k))
    case W.If64{yes,no,tail} n: then(then(loop(yes,n),+k => loop(no,k)),+k => loop(tail,k))
    case W.IfVoid{yes,tail} n: then(loop(yes,n),+k => loop(tail,k))

def body(f: Found) -> W.Code:
  match f:
    case Body{c}: c
    case Left{n}: W.End{}

# The loop that adds up to 1024 entries at a time to the direct index.
def enlarge() -> W.Code:
  body(loop(N.code(),1n))

# The locals at the start of a visit. The frame has 4096 bytes. The first
# local is the record as it was when the function started.
def scope(+size: Nat, +id: Nat, +p: N.Place, +fs: W.Slot) -> W.Locals:
  W.SetAt{31n,W.Unknown{},W.SetAt{30n,W.Unknown{},W.SetAt{29n,W.Unknown{},W.SetAt{28n,W.Unknown{},W.SetAt{27n,W.Unknown{},W.SetAt{26n,W.Unknown{},W.SetAt{25n,W.Unknown{},W.SetAt{24n,W.Unknown{},W.SetAt{23n,W.Unknown{},W.SetAt{22n,W.Unknown{},W.SetAt{21n,W.Unknown{},W.SetAt{20n,W.Unknown{},W.SetAt{19n,W.Unknown{},W.SetAt{18n,W.Unknown{},W.SetAt{17n,W.Frame{4096n},W.SetAt{16n,W.Frame{0n},W.SetAt{15n,W.Frame{0n},W.SetAt{14n,W.Unknown{},W.SetAt{13n,W.Unknown{},W.SetAt{12n,W.Unknown{},W.SetAt{11n,W.Unknown{},W.SetAt{10n,W.Unknown{},W.SetAt{9n,W.Unknown{},W.SetAt{8n,W.Unknown{},W.SetAt{7n,W.Unknown{},W.SetAt{6n,W.Long{size},W.SetAt{5n,W.Unknown{},W.SetAt{4n,W.Unknown{},W.SetAt{3n,W.Unknown{},W.SetAt{2n,W.Unknown{},W.SetAt{1n,W.Long{id},W.SetAt{0n,W.Mutable{N.record(p),0n,fs},W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def state(+fs: W.Slot) -> W.State:
  W.Linking{W.Copying{W.Saved{},8288n,W.Unknown{}},fs,Nil{},W.FrameView{0n,4096n}}

# The code behind the index of a block, loop or test in every level. The
# list starts at the outer one.
def pick(code: W.Code, n: Nat) -> W.Code:
  match code n:
    case W.End{} n: W.End{}
    case W.Step{i,tail} n: pick(tail,n)
    case W.Call{i,arity,callee,tail} n: pick(tail,n)
    case W.Block{inner,tail} 0n: inner
    case W.Loop{inner,tail} 0n: inner
    case W.IfElse{yes,no,tail} 0n: yes
    case W.If32{yes,no,tail} 0n: yes
    case W.If64{yes,no,tail} 0n: yes
    case W.IfVoid{yes,tail} 0n: yes
    case W.Block{inner,tail} 1n+k: pick(tail,k)
    case W.Loop{inner,tail} 1n+k: pick(tail,k)
    case W.IfElse{yes,no,tail} 1n+k: pick(tail,k)
    case W.If32{yes,no,tail} 1n+k: pick(tail,k)
    case W.If64{yes,no,tail} 1n+k: pick(tail,k)
    case W.IfVoid{yes,tail} 1n+k: pick(tail,k)

def part(at: List<&2,Nat>, code: W.Code) -> W.Code:
  match at:
    case Nil{}: code
    case n <> rest: part(rest,pick(code,n))

# The part that looks an id up in the direct index and enlarges the index.
def direct() -> W.Code:
  part([2n,0n,0n],N.code())

# The state behind the loop that enlarges the direct index.
def behind(+size: Nat, +id: Nat, +p: N.Place, +fs: W.Slot, +direct: List<&2,List<&2,Nat>>) -> W.Locals:
  W.SetAt{18n,W.Header{N.head(p,2n),W.Rows{N.data(p,2n),4n,W.Growable{28n,N.number_columns()},direct}},scope(size,id,p,fs)}

# The state at the first block. The program has made room for its frame.
def opened(+id: Nat, +p: N.Place, +fs: W.Slot) -> W.Flow:
  W.Run{W.SetAt{17n,W.Frame{4096n},W.SetAt{16n,W.Frame{0n},W.SetAt{16n,W.Frame{8288n},W.SetAt{15n,W.Frame{0n},N.entry(id,p,fs)}}}},W.EmptyStack{},
    W.Linking{W.Copying{W.Saved{},8288n,W.Unknown{}},fs,Nil{},W.Unknown{}}}

# The same code with another block at that place. A proof about the code
# around a block does not depend on the block.
def put(code: W.Code, n: Nat, change: W.Code -> W.Code) -> W.Code:
  match code n:
    case W.End{} n: W.End{}
    case W.Step{i,tail} n: W.Step{i,put(tail,n,change)}
    case W.Call{i,arity,callee,tail} n: W.Call{i,arity,callee,put(tail,n,change)}
    case W.Block{inner,tail} 0n: W.Block{change(inner),tail}
    case W.Block{inner,tail} 1n+k: W.Block{inner,put(tail,k,change)}
    case W.Loop{inner,tail} 0n: W.Loop{change(inner),tail}
    case W.Loop{inner,tail} 1n+k: W.Loop{inner,put(tail,k,change)}
    case W.IfElse{yes,no,tail} 0n: W.IfElse{change(yes),no,tail}
    case W.IfElse{yes,no,tail} 1n+k: W.IfElse{yes,no,put(tail,k,change)}
    case W.If32{yes,no,tail} 0n: W.If32{change(yes),no,tail}
    case W.If32{yes,no,tail} 1n+k: W.If32{yes,no,put(tail,k,change)}
    case W.If64{yes,no,tail} 0n: W.If64{change(yes),no,tail}
    case W.If64{yes,no,tail} 1n+k: W.If64{yes,no,put(tail,k,change)}
    case W.IfVoid{yes,tail} 0n: W.IfVoid{change(yes),tail}
    case W.IfVoid{yes,tail} 1n+k: W.IfVoid{yes,put(tail,k,change)}

def swap(inner: W.Code) -> W.Code:
  put(N.code(),2n,a => put(a,0n,b => put(b,0n,c => inner)))

def swapped() -> {swap(direct()) == N.code() : W.Code}:
  {==}

# The same code with another body for the search, so that a proof about the
# code around a search does not run it.
def asks(i: W.Immediate, +query: W.Code, +body: W.Code) -> W.Code:
  match i:
    case W.Groups{19n,1n}: query
    case _: body

def ask(code: W.Code, +query: W.Code) -> W.Code:
  match code:
    case W.End{}: W.End{}
    case W.Step{i,tail}: W.Step{i,ask(tail,query)}
    case W.Call{+i,arity,callee,tail}: W.Call{i,arity,asks(i,query,callee),ask(tail,query)}
    case W.Block{inner,tail}: W.Block{ask(inner,query),ask(tail,query)}
    case W.Loop{inner,tail}: W.Loop{ask(inner,query),ask(tail,query)}
    case W.IfElse{yes,no,tail}: W.IfElse{ask(yes,query),ask(no,query),ask(tail,query)}
    case W.If32{yes,no,tail}: W.If32{ask(yes,query),ask(no,query),ask(tail,query)}
    case W.If64{yes,no,tail}: W.If64{ask(yes,query),ask(no,query),ask(tail,query)}
    case W.IfVoid{yes,tail}: W.IfVoid{ask(yes,query),ask(tail,query)}

def asked() -> {ask(N.code(),N.search()) == N.code() : W.Code}:
  {==}

def slot_rows(+p: N.Place, +slots: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Rows{N.data(p,1n),4n,W.Growable{24n,N.number_columns()},slots}

# The locals of the first block, and what the first search leaves behind.
def ready(+id: Nat, +p: N.Place, +fs: W.Slot) -> W.Locals:
  W.SetAt{17n,W.Frame{4096n},W.SetAt{16n,W.Frame{0n},W.SetAt{16n,W.Frame{8288n},W.SetAt{15n,W.Frame{0n},N.entry(id,p,fs)}}}}

def replied(+id: Nat, +p: N.Place, +fs: W.Slot, +slots: List<&2,List<&2,Nat>>, +j: Nat) -> W.Flow:
  +table : W.Slot = W.Header{N.head(p,1n),slot_rows(p,slots)}
  W.Run{W.SetAt{6n,slot_rows(p,slots),W.SetAt{16n,table,W.SetAt{16n,table,ready(id,p,fs)}}},W.Push{W.Long{j},W.EmptyStack{}},
    W.Linking{W.Copying{W.Saved{},8288n,W.Unknown{}},fs,Nil{},W.Unknown{}}}

# The loops that rebuild the hash table. The first one stores a zero in every
# old slot, the second one adds slots, and the third one enters the rows.
def clear() -> W.Code:
  body(loop(N.code(),2n))

def widen() -> W.Code:
  body(loop(N.code(),3n))

def enter() -> W.Code:
  body(loop(N.code(),4n))

# The locals that no visit changes.
def held(+size: W.Slot, +length: W.Slot, +top: W.Slot, +id: Nat, +p: N.Place, +fs: W.Slot) -> W.Locals:
  W.SetAt{31n,W.Unknown{},W.SetAt{30n,W.Unknown{},W.SetAt{29n,W.Unknown{},W.SetAt{28n,W.Unknown{},W.SetAt{27n,W.Unknown{},W.SetAt{26n,W.Unknown{},W.SetAt{25n,W.Unknown{},W.SetAt{24n,W.Unknown{},W.SetAt{23n,W.Unknown{},W.SetAt{22n,W.Unknown{},W.SetAt{21n,W.Unknown{},W.SetAt{20n,W.Unknown{},W.SetAt{19n,W.Unknown{},W.SetAt{18n,W.Unknown{},W.SetAt{17n,W.Frame{4096n},W.SetAt{16n,top,W.SetAt{15n,W.Frame{0n},W.SetAt{14n,W.Unknown{},W.SetAt{13n,W.Unknown{},W.SetAt{12n,W.Unknown{},W.SetAt{11n,W.Unknown{},W.SetAt{10n,W.Unknown{},W.SetAt{9n,W.Unknown{},W.SetAt{8n,W.Unknown{},W.SetAt{7n,length,W.SetAt{6n,W.Unknown{},W.SetAt{5n,W.Unknown{},W.SetAt{4n,W.Unknown{},W.SetAt{3n,size,W.SetAt{2n,W.Unknown{},W.SetAt{1n,W.Long{id},W.SetAt{0n,W.Mutable{N.record(p),0n,fs},W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def fixed(+size: W.Slot, +length: W.Slot, +id: Nat, +p: N.Place, +fs: W.Slot) -> W.Locals:
  held(size,length,W.Unknown{},id,p,fs)

def working(+fs: W.Slot) -> W.State:
  W.Linking{W.Copying{W.Saved{},8288n,W.Unknown{}},fs,Nil{},W.Unknown{}}

# The search inside the third loop. It looks for a free slot.
def seek() -> W.Code:
  body(loop(enter(),0n))

def extra_rows(+p: N.Place, +extras: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Rows{N.data(p,3n),32n,W.Growable{32n,N.row_columns()},extras}
