import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Req

# The entry condition of the fact collector on small tables. The test in
# collect_fact.py names the answers. Entries are
# rows [symbol, flags, calls]. A slot of 4294967295 holds -1 and is free.
def entry(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat, +a: Nat) -> S.Value:
  G.eval(Req.entry(),C.inputs(xs,ys,zs,n,False{},a,1n,1n),S.Exact{})

def free() -> List<&2,Nat>:
  [S.difference(32n,0n,1n)]

def fact() -> List<&2,Nat>:
  [0n,0n]

def row(+a: Nat) -> List<&2,Nat>:
  [a,0n,0n]

# Without slots the symbol needs a fact.
def listed() -> S.Value: entry([fact(),fact()],Nil{},Nil{},0n,1n)
def unlisted() -> S.Value: entry([fact(),fact()],Nil{},Nil{},0n,2n)

# A free home slot, a free slot after a collision, and one round the end.
def first() -> S.Value: entry(Nil{},[row(0n)],[free(),free()],0n,1n)
def after() -> S.Value: entry(Nil{},[row(2n),row(0n)],[[0n],free()],1n,0n)
def around() -> S.Value: entry(Nil{},[row(3n),row(0n)],[free(),[0n]],1n,1n)

# Full entries are fine at a free slot. A count past them is not.
def full() -> S.Value: entry(Nil{},[row(2n)],[[0n],free()],1n,0n)
def past() -> S.Value: entry(Nil{},[row(2n)],[[0n],free()],2n,0n)

# Full slots are fine for a known symbol. The probe of another never ends.
def known() -> S.Value: entry(Nil{},[row(2n),row(4n)],[[0n],[1n]],2n,4n)
def endless() -> S.Value: entry(Nil{},[row(2n),row(4n)],[[0n],[1n]],2n,6n)

# A slot must name an entry when the probe reads it, and only then.
def outside() -> S.Value: entry(Nil{},[row(2n)],[[5n],free()],0n,0n)
def unread() -> S.Value: entry(Nil{},[row(2n)],[free(),[5n]],0n,0n)

# With three slots the mask is 2, so slot 1 is never read.
def uneven() -> S.Value: entry(Nil{},[row(2n)],[[0n],free(),[0n]],0n,2n)
def skipped() -> S.Value: entry(Nil{},[row(2n)],[[0n],free(),[0n]],0n,4n)

# A sum that leaves i32.
def overflow() -> S.Value: entry(Nil{},[[2n,0n,S.difference(31n,0n,1n)]],[[0n]],1n,2n)
