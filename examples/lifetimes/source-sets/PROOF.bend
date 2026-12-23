import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as M
import ./PagedEntry.bend as Y
import ./PagedLaws.bend as N
import ./PagedMap.bend as P
import ./Requires.bend as Req
import ./RootTables.bend as T
import ./Safety.bend as Safety
import ./Semantics.bend as S

def shape(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +key: Nat, +value: Nat) ->
  {M.run(xs,ys,key,value) == Y.started(1024n,False{},xs,ys,B.low(64n,key),B.low(64n,value)) : S.Value}:
  {==}

def test(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +key: Nat, +value: Nat) ->
  {G.eval(Req.entry(),C.inputs(xs,ys,key,value),S.Exact{}) == Y.permitted(xs,ys,B.low(64n,key),B.low(64n,value)) : S.Value}:
  {==}

def facts(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +key: Nat, +value: Nat, allowed: L.Allowed(xs,ys,key,value)) ->
  Y.Known(xs,ys,B.low(64n,key),B.low(64n,value)):
  Y.known(xs,ys,B.low(64n,key),B.low(64n,value),%test(xs,ys,key,value) : {_ == S.bit(True{}) : S.Value} allowed)

def L.stored(xs,ys,key,value,none,allowed):
  +xs = xs
  +ys = ys
  +key = key
  +value = value
  +none = none
  +i = B.low(64n,key)
  Y.answer(none,1024n,False{},xs,ys,i,B.low(64n,value),{==},N.grows(S.rows(ys),1023n),Y.small(i),M.run(xs,ys,key,value),
    shape(xs,ys,key,value),facts(xs,ys,key,value,allowed))

def L.others(xs,ys,key,value,other,none,fill,allowed,distinct,clear):
  +xs = xs
  +ys = ys
  +key = key
  +value = value
  +other = other
  +none = none
  +fill = fill
  +allowed = allowed
  +i = B.low(64n,key)
  +r = B.low(64n,value)
  Y.joined(1024n,none,False{},xs,ys,i,r,other,M.run(xs,ys,key,value),L.stored(xs,ys,key,value,none,allowed),
    Y.kept(none,fill,1024n,xs,ys,i,other,r,Y.small(other),distinct,clear,facts(xs,ys,key,value,allowed)))

def successful(+size: Nat, +none: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +run: S.Value,
               both: Y.Answer(size,none,False{},xs,ys,i,r,run)) -> (&answer:S.Atom -> {run == S.Good{answer} : S.Value}):
  (done,_) = both
  +as = Y.directory(xs,ys,i)
  +bs = Y.pool(size,xs,ys,i,r)
  (S.Field{4n,S.Table{as},S.Field{5n,S.Table{bs},S.EmptyRecord{}}},done)

def Safety.total(xs,ys,key,value,allowed):
  +xs = xs
  +ys = ys
  +key = key
  +value = value
  successful(1024n,S.Fault{},xs,ys,B.low(64n,key),B.low(64n,value),M.run(xs,ys,key,value),L.stored(xs,ys,key,value,S.Fault{},allowed))

# Key 0 has page 0, whose only slot is overwritten.
def Safety.satisfiable():
  ([[0n]],[[0n]],0n,0n,{==})
