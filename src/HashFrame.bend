import Base
import ./Bits.bend as B
import ./CacheFrame.bend as A
import ./CacheRound.bend as C
import ./HashWords.bend as H
import ./Semantics.bend as S
import ./Wasm.bend as W

# One hash word inlined into a caller. The address locals keep the
# field layout from entry, while each load and store uses the current
# fields. Sites differ only in the locals chosen for temporaries.
type Site is Data:
  Uses{first: Nat, next: Nat, spill: Nat}

def cells(h: H.State) -> W.Slot:
  match h:
    case H.Hash{a,b,c,d,k}: A.frame(a,b,c,d,W.Entry{32n,4n,W.Long{k},W.Unknown{}})

def flow(ls: W.Locals,h: H.State) -> W.Flow:
  A.step(ls,cells(h))

def last(k: Nat) -> W.Slot:
  W.Entry{32n,4n,W.Long{k},W.Unknown{}}

# The value is XORed into the last lane before the round starts.
def ready(s: Site,+r: Nat,+old: W.Slot,mixed: Nat,ls: W.Locals) -> W.Locals:
  match s:
    case Uses{first,next,spill}:
      A.address(A.put(A.address(ls,23n,r,24n,old),first,mixed),23n,r,0n,old)

def low(s: Site,+r: Nat,+old: W.Slot,+a: Nat,+b: Nat,c: Nat,+d: Nat,ls: W.Locals) -> W.Locals:
  match s:
    case Uses{+first,+next,+spill}:
      +ab = S.sum(64n,a,b)
      +cd = S.sum(64n,c,d)
      +rb = C.rotate(b,13n,51n)
      +ra = C.rotate(ab,32n,32n)
      +rd = C.rotate(d,16n,48n)
      l1 = A.put(A.address(ls,24n,r,0n,old),first,ab)
      l2 = A.put(A.put(A.put(A.address(l1,24n,r,8n,old),first,b),spill,rb),next,B.exclusive(64n,rb,ab))
      l3 = A.put(A.put(A.put(A.address(l2,24n,r,0n,old),next,ab),1n+spill,ra),next,ra)
      l4 = A.put(A.address(l3,24n,r,16n,old),next,cd)
      A.put(A.put(A.put(A.address(l4,24n,r,24n,old),next,d),2n+spill,rd),next,B.exclusive(64n,rd,cd))

def high(s: Site,+r: Nat,+old: W.Slot,a: Nat,+b: Nat,c: Nat,+d: Nat,ls: W.Locals) -> W.Locals:
  match s:
    case Uses{+first,+next,+spill}:
      +ad = S.sum(64n,a,d)
      +cb = S.sum(64n,c,b)
      +rd = C.rotate(d,21n,43n)
      +rb = C.rotate(b,17n,47n)
      +rc = C.rotate(cb,32n,32n)
      l1 = A.put(A.address(ls,24n,r,0n,old),next,ad)
      l2 = A.put(A.put(A.put(A.address(l1,24n,r,24n,old),next,d),3n+spill,rd),next,B.exclusive(64n,rd,ad))
      l3 = A.put(A.address(l2,24n,r,16n,old),next,cb)
      l4 = A.put(A.put(A.put(A.address(l3,24n,r,8n,old),next,b),4n+spill,rb),next,B.exclusive(64n,rb,cb))
      A.put(A.put(A.put(A.address(l4,24n,r,16n,old),next,cb),5n+spill,rc),next,rc)

# The first lane is XORed with the same value, then the count advances.
def closed(+r: Nat,+old: W.Slot,mixed: Nat,count: Nat,ls: W.Locals) -> W.Locals:
  A.put(A.address(A.put(A.address(ls,23n,r,0n,old),3n,mixed),22n,r,32n,old),3n,count)

def halfway(+s: Site,+r: Nat,+old: W.Slot,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,ls: W.Locals) -> W.Flow:
  A.step(low(s,r,old,a,b,c,d,ls),A.halfway(a,b,c,d,last(k)))

# Locals after both halves, before the caller's last two stores.
def rounded(+s: Site,+r: Nat,+old: W.Slot,+a: Nat,+b: Nat,+c: Nat,+d: Nat,ls: W.Locals) -> W.Locals:
  +ab = S.sum(64n,a,b)
  +cd = S.sum(64n,c,d)
  high(s,r,old,C.rotate(ab,32n,32n),B.exclusive(64n,C.rotate(b,13n,51n),ab),
    cd,B.exclusive(64n,C.rotate(d,16n,48n),cd),low(s,r,old,a,b,c,d,ls))

def lanes(state: C.Lanes,k: Nat,ls: W.Locals) -> W.Flow:
  match state:
    case C.Four{a,b,c,d}: flow(ls,H.Hash{a,b,c,d,k})

def finished(state: C.Lanes,+r: Nat,+old: W.Slot,+k: Nat,+t: H.Item,ls: W.Locals) -> W.Locals:
  match state:
    case C.Four{a,b,c,d}: closed(r,old,H.mix(a,t),S.sum(64n,k,1n),ls)

def turned(+s: Site,+r: Nat,+old: W.Slot,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,ls: W.Locals) -> W.Flow:
  lanes(C.round(a,b,c,d),k,rounded(s,r,old,a,b,c,d,ls))

def complete(+s: Site,+r: Nat,+old: W.Slot,h: H.State,+t: H.Item,ls: W.Locals) -> W.Locals:
  match h:
    case H.Hash{+a,+b,+c,+d,+k}:
      +z = H.mix(d,t)
      finished(C.round(a,b,c,z),r,old,k,t,rounded(s,r,old,a,b,c,z,ready(s,r,old,z,ls)))

# The caller regains its locals and the updated hash.
def done(+s: Site,+r: Nat,+old: W.Slot,+h: H.State,+t: H.Item,+ls: W.Locals) -> W.Flow:
  flow(complete(s,r,old,h,t,ls),H.absorb(h,t))
