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
