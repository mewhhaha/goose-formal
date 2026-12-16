import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Safety.bend as Safety

def owner(xs: List<&2,List<&2,Nat>>, row: List<&2,S.Cell>) -> S.Value:
  S.put(1n,S.table(S.extend_cells(xs,row)),S.blank())

def finish(+xs: List<&2,List<&2,Nat>>, v: Nat, first: S.Value) -> S.Value:
  S.chain(S.update(first,owner(xs,L.row(S.Scalar{0n},0n)),1n),+p =>
    S.chain(S.update(S.apply(~S.revise,S.member(p,1n),
      S.apply(~S.pair,S.word(S.rows(xs)),S.apply(~S.pair,S.word(1n),S.word(v)))),p,1n),
      +q => S.apply(~S.pair,S.word(S.rows(xs)),S.member(q,1n))))

def change(+xs: List<&2,List<&2,Nat>>, k: S.Value, v: Nat) -> S.Value:
  table = S.table(S.extend_cells(xs,L.row(S.Scalar{0n},0n)))
  finish(xs,v,S.apply(~S.revise,table,S.apply(~S.pair,S.word(S.rows(xs)),S.apply(~S.pair,S.word(2n),k))))

def updated(+xs: List<&2,List<&2,Nat>>, +k: Nat, +v: Nat) ->
  {change(xs,S.word(B.low(32n,k)),v) == N.result(xs,L.row(N.low(k),v)) : S.Value}:
  +old = L.row(S.Scalar{0n},0n)
  +first = L.row(N.low(k),0n)
  +last = L.row(N.low(k),v)
  +key = B.low(32n,k)
  %Equal.sym(S.Value,S.set_row(S.extend_cells(xs,old),S.rows(xs),2n,key),S.table(S.extend_cells(xs,first)),
    N.revised(xs,old,first,2n,key,N.stored(old,2n,key))) :
    {finish(xs,v,_) == N.result(xs,last) : S.Value}
  %Equal.sym(S.Value,S.set_row(S.extend_cells(xs,first),S.rows(xs),1n,v),S.table(S.extend_cells(xs,last)),
    N.revised(xs,first,last,1n,v,N.stored(first,1n,v))) :
    {S.chain(S.update(_,owner(xs,first),1n),+q => S.apply(~S.pair,S.word(S.rows(xs)),S.member(q,1n))) ==
     N.result(xs,last) : S.Value}
  {==}

def L.inserted(xs,k,v,ok):
  +xs = xs
  +k = k
  +v = v
  %Equal.sym(S.Value,N.narrow(k),S.word(B.low(32n,k)),N.cast(k,ok)) :
    {change(xs,_,v) == N.result(xs,L.row(N.low(k),v)) : S.Value}
  updated(xs,k,v)

def Safety.total(xs,k,v,ok):
  +xs = xs
  +k = k
  +v = v
  (N.answer(xs,L.row(N.low(k),v)),L.inserted(xs,k,v,ok))

def Safety.satisfiable():
  (Nil{},(3n,(5n,{==})))
