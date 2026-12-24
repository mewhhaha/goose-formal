import Base
import ./Backedge.bend as Edge
import ./CacheFrame.bend as A
import ./CacheInline.bend as I
import ./Semantics.bend as S
import ./SpongeBody.bend as T
import ./Wasm.bend as W

# Parts of the linked body of the byte absorber. Every instruction comes
# from the actual quote.
def front(k: Nat, c: W.Code, next: W.Code) -> W.Code:
  match k c:
    case 0n _: next
    case 1n+n W.Step{i,t}: W.Step{i,front(n,t,next)}
    case 1n+n W.Call{i,a,b,t}: W.Call{i,a,b,front(n,t,next)}
    case 1n+n W.Block{b,t}: W.Block{b,front(n,t,next)}
    case 1n+n W.IfVoid{b,t}: W.IfVoid{b,front(n,t,next)}
    case _ _: W.End{}

def back(k: Nat, c: W.Code) -> W.Code:
  match k c:
    case 0n rest: rest
    case 1n+n W.Step{_,t}: back(n,t)
    case 1n+n W.Call{_,_,_,t}: back(n,t)
    case 1n+n W.Block{_,t}: back(n,t)
    case 1n+n W.IfVoid{_,t}: back(n,t)
    case _ _: W.End{}

def root() -> W.Code: A.body(T.code())

# One trip of the loop that absorbs whole blocks.
def ops() -> W.Code: Edge.body(A.body(back(76n,root())))

def editing(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat) -> W.State:
  W.Editing{W.Saved{},I.fields(a,b,c,d,k)}

# The values in the locals at the head of the block loop. A trip reads
# them anew, so the older ones stay in ls.
def ready(+r: Nat,+h: W.Slot,+xs: List<&2,Nat>,+ptr: Nat,+lim: Nat,
          +a: Nat,+b: Nat,+c: Nat,+d: Nat,+w: Nat,+pos: Nat,+ls: W.Locals) -> W.Locals:
  W.SetAt{24n,W.Pointer{ptr,xs},
    W.SetAt{23n,W.get(ls,23n),W.SetAt{22n,W.get(ls,22n),W.SetAt{21n,W.Long{S.count(xs)},W.SetAt{20n,W.Long{lim},
    W.SetAt{19n,W.get(ls,19n),W.SetAt{18n,W.get(ls,18n),W.SetAt{17n,W.get(ls,17n),W.SetAt{16n,W.get(ls,16n),
    W.SetAt{15n,W.get(ls,15n),W.SetAt{14n,W.get(ls,14n),W.SetAt{13n,W.get(ls,13n),W.SetAt{12n,W.get(ls,12n),
    W.SetAt{11n,W.get(ls,11n),W.SetAt{10n,W.get(ls,10n),W.SetAt{9n,W.get(ls,9n),W.SetAt{8n,W.get(ls,8n),
    W.SetAt{7n,W.Long{pos},W.SetAt{6n,W.Long{w},W.SetAt{5n,W.Long{d},W.SetAt{4n,W.Long{c},
    W.SetAt{3n,W.Long{b},W.SetAt{2n,W.Long{a},W.SetAt{1n,W.Packed{ptr,S.count(xs),xs},W.SetAt{0n,W.Mutable{r,0n,h},
    ls}}}}}}}}}}}}}}}}}}}}}}}}}
