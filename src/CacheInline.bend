import Base
import ./SelectedFlow.bend as F
import ./CallPath.bend as H
import ./CacheFrame.bend as A
import ./Bits.bend as B
import ./Wasm.bend as W
import ./Semantics.bend as S

def count(k: Nat) -> W.Slot:
  W.Entry{32n,4n,W.Long{k},W.Unknown{}}

def fields(a: Nat,b: Nat,c: Nat,d: Nat,k: Nat) -> W.Slot:
  A.frame(a,b,c,d,count(k))

# The locals holding addresses retain the original layout. Reads go
# through the changing field list in Editing.
def saved(+r: Nat,init: W.Slot,ls: W.Locals,z: Nat) -> W.Locals:
  +layout = init
  A.address(A.put(A.address(ls,10n,r,24n,layout),9n,z),10n,r,0n,layout)

def ready(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,v: Nat,r: Nat,ls: W.Locals) -> W.Flow:
  +z = B.exclusive(64n,d,v)
  A.step(saved(r,fields(a,b,c,d,k),ls,z),fields(a,b,c,z,k))

def mid(ptr: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,v: Nat,+r: Nat,ls: W.Locals) -> W.Flow:
  +h = fields(a,b,c,d,k)
  +z = B.exclusive(64n,d,v)
  A.step(A.mark(ptr,9n,2n,a,b,c,z,r,h,saved(r,h,ls,z)),A.halfway(a,b,c,z,count(k)))

def outside(tail: W.Code, f: W.Flow, m: Nat) -> W.Flow:
  W.exec(tail,W.leave(f),m)

def end(f: W.Flow,m: Nat) -> S.Value:
  W.observe(outside(W.End{},f,m))

# Both prologues end at a nested block. Transport the chosen path
# through the block boundary and its continuation exactly once.
def glue(+post: W.Code,+f: W.Flow,+g: W.Flow,+h: W.Flow,+m: Nat,
    entry: {F.path(f) == F.path(outside(post,g,m)) : W.Flow},
    body: {F.path(g) == F.path(h) : W.Flow}) ->
  {F.path(f) == F.path(outside(post,h,m)) : W.Flow}:
  Equal.trans(W.Flow,F.path(f),F.path(outside(post,g,m)),F.path(outside(post,h,m)),
    entry,H.block(post,g,h,m,body))
