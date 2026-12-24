import Base
import ./Bits.bend as B
import ./CacheFrame.bend as A
import ./CacheRound.bend as C
import ./HashWords.bend as H
import ./Semantics.bend as S
import ./Wasm.bend as W

# One hash word inlined into a caller. The address locals keep the
# field layout from entry, while each load and store uses the current
# fields. Sites differ only in the locals: three addresses from at on,
# the temporaries, and the one that holds the last two stored values.
type Site is Data:
  Uses{at: Nat, first: Nat, next: Nat, spill: Nat, hold: Nat}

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
    case Uses{+at,first,next,spill,hold}:
      A.address(A.put(A.address(ls,1n+at,r,24n,old),first,mixed),1n+at,r,0n,old)

# The temporaries of the first half of a round. Their values are
# parameters here, so a proof about the code never expands a rotation.
def low_at(s: Site,+r: Nat,+old: W.Slot,ab: Nat,b: Nat,rb: Nat,x: Nat,again: Nat,ra: Nat,turned: Nat,cd: Nat,d: Nat,rd: Nat,y: Nat,ls: W.Locals) -> W.Locals:
  match s:
    case Uses{+at,+first,+next,+spill,hold}:
      l1 = A.put(A.address(ls,2n+at,r,0n,old),first,ab)
      l2 = A.put(A.put(A.put(A.address(l1,2n+at,r,8n,old),first,b),spill,rb),next,x)
      l3 = A.put(A.put(A.put(A.address(l2,2n+at,r,0n,old),next,again),1n+spill,ra),next,turned)
      l4 = A.put(A.address(l3,2n+at,r,16n,old),next,cd)
      A.put(A.put(A.put(A.address(l4,2n+at,r,24n,old),next,d),2n+spill,rd),next,y)

def low(s: Site,+r: Nat,+old: W.Slot,+a: Nat,+b: Nat,c: Nat,+d: Nat,ls: W.Locals) -> W.Locals:
  +ab = S.sum(64n,a,b)
  +cd = S.sum(64n,c,d)
  +rb = C.rotate(b,13n,51n)
  +ra = C.rotate(ab,32n,32n)
  +rd = C.rotate(d,16n,48n)
  low_at(s,r,old,ab,b,rb,B.exclusive(64n,rb,ab),ab,ra,ra,cd,d,rd,B.exclusive(64n,rd,cd),ls)

def high_at(s: Site,+r: Nat,+old: W.Slot,ad: Nat,d: Nat,rd: Nat,x: Nat,cb: Nat,b: Nat,rb: Nat,y: Nat,again: Nat,rc: Nat,turned: Nat,ls: W.Locals) -> W.Locals:
  match s:
    case Uses{+at,+first,+next,+spill,hold}:
      l1 = A.put(A.address(ls,2n+at,r,0n,old),next,ad)
      l2 = A.put(A.put(A.put(A.address(l1,2n+at,r,24n,old),next,d),3n+spill,rd),next,x)
      l3 = A.put(A.address(l2,2n+at,r,16n,old),next,cb)
      l4 = A.put(A.put(A.put(A.address(l3,2n+at,r,8n,old),next,b),4n+spill,rb),next,y)
      A.put(A.put(A.put(A.address(l4,2n+at,r,16n,old),next,again),5n+spill,rc),next,turned)

def high(s: Site,+r: Nat,+old: W.Slot,a: Nat,+b: Nat,c: Nat,+d: Nat,ls: W.Locals) -> W.Locals:
  +ad = S.sum(64n,a,d)
  +cb = S.sum(64n,c,b)
  +rd = C.rotate(d,21n,43n)
  +rb = C.rotate(b,17n,47n)
  +rc = C.rotate(cb,32n,32n)
  high_at(s,r,old,ad,d,rd,B.exclusive(64n,rd,ad),cb,b,rb,B.exclusive(64n,rb,cb),cb,rc,rc,ls)

# The first lane is XORed with the same value, then the count advances.
def closed(s: Site,+r: Nat,+old: W.Slot,mixed: Nat,count: Nat,ls: W.Locals) -> W.Locals:
  match s:
    case Uses{+at,first,next,spill,+hold}:
      A.put(A.address(A.put(A.address(ls,1n+at,r,0n,old),hold,mixed),at,r,32n,old),hold,count)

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

def finished(s: Site,state: C.Lanes,+r: Nat,+old: W.Slot,+k: Nat,+t: H.Item,ls: W.Locals) -> W.Locals:
  match state:
    case C.Four{a,b,c,d}: closed(s,r,old,H.mix(a,t),S.sum(64n,k,1n),ls)

def turned(+s: Site,+r: Nat,+old: W.Slot,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,ls: W.Locals) -> W.Flow:
  lanes(C.round(a,b,c,d),k,rounded(s,r,old,a,b,c,d,ls))

def complete(+s: Site,+r: Nat,+old: W.Slot,h: H.State,+t: H.Item,ls: W.Locals) -> W.Locals:
  match h:
    case H.Hash{+a,+b,+c,+d,+k}:
      +z = H.mix(d,t)
      finished(s,C.round(a,b,c,z),r,old,k,t,rounded(s,r,old,a,b,c,z,ready(s,r,old,z,ls)))

# The caller regains its locals and the updated hash.
def done(+s: Site,+r: Nat,+old: W.Slot,+h: H.State,+t: H.Item,+ls: W.Locals) -> W.Flow:
  flow(complete(s,r,old,h,t,ls),H.absorb(h,t))
