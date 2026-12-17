import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./CacheRound.bend as C
import ./Wasm.bend as W

# Locate the inlined round at a structured instruction boundary. Each
# instruction in the two halves comes from the actual linked quote.
def after(k: Nat, c: W.Code) -> W.Code:
  match k c:
    case 0n rest: rest
    case 1n+n W.Step{_,t}: after(n,t)
    case 1n+n W.Call{_,_,_,t}: after(n,t)
    case 1n+n W.Block{_,t}: after(n,t)
    case _ _: W.End{}

def take(k: Nat, c: W.Code, next: W.Code) -> W.Code:
  match k c:
    case 0n _ : next
    case 1n+n W.Step{i,t}: W.Step{i,take(n,t,next)}
    case 1n+n W.Call{idx,a,b,t}: W.Call{idx,a,b,take(n,t,next)}
    case 1n+n W.Block{b,t}: W.Block{b,take(n,t,next)}
    case _ _ : W.End{}

def body(c: W.Code) -> W.Code:
  match c:
    case W.Block{b,t}: b
    case _: W.End{}

def frame(a: Nat,b: Nat,c: Nat,d: Nat,extra: W.Slot) -> W.Slot:
  W.Entry{0n,0n,W.Long{a},W.Entry{8n,1n,W.Long{b},W.Entry{16n,2n,W.Long{c},W.Entry{24n,3n,W.Long{d},extra}}}}

def step(ls: W.Locals,fields: W.Slot) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Editing{W.Saved{},fields}}

def put(ls: W.Locals,k: Nat,v: Nat) -> W.Locals:
  W.SetAt{k,W.Long{v},ls}

def address(ls: W.Locals,k: Nat,r: Nat,at: Nat,init: W.Slot) -> W.Locals:
  W.SetAt{k,W.Mutable{r,at,init},ls}

def mark(+ptr: Nat,+temp: Nat,+rot: Nat,+a: Nat,+b: Nat,c: Nat,+d: Nat,+r: Nat,+init: W.Slot,ls: W.Locals) -> W.Locals:
  +ab = S.sum(64n,a,b)
  +cd = S.sum(64n,c,d)
  +rb = C.rotate(b,13n,51n)
  +ra = C.rotate(ab,32n,32n)
  +rd = C.rotate(d,16n,48n)
  l1 = put(address(ls,ptr,r,0n,init),temp,ab)
  l2 = put(put(put(address(l1,ptr,r,8n,init),temp,b),rot,rb),rot,B.exclusive(64n,rb,ab))
  l3 = put(put(put(address(l2,ptr,r,0n,init),rot,ab),1n+rot,ra),rot,ra)
  l4 = put(address(l3,ptr,r,16n,init),rot,cd)
  put(put(put(address(l4,ptr,r,24n,init),rot,d),1n+1n+rot,rd),rot,B.exclusive(64n,rd,cd))

def halfway(a: Nat,+b: Nat,c: Nat,+d: Nat,extra: W.Slot) -> W.Slot:
  +ab = S.sum(64n,a,b)
  +cd = S.sum(64n,c,d)
  frame(C.rotate(ab,32n,32n),B.exclusive(64n,C.rotate(b,13n,51n),ab),
    cd,B.exclusive(64n,C.rotate(d,16n,48n),cd),extra)

def initial(+a: Nat,+b: Nat,+c: Nat,+d: Nat,r: Nat) -> W.Flow:
  +h = frame(a,b,c,d,W.Unknown{})
  step(address(W.BaseLocals{},0n,r,0n,h),h)

def mid(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+r: Nat) -> W.Flow:
  +h = frame(a,b,c,d,W.Unknown{})
  step(mark(8n,7n,1n,a,b,c,d,r,h,address(W.BaseLocals{},0n,r,0n,h)),halfway(a,b,c,d,W.Unknown{}))
