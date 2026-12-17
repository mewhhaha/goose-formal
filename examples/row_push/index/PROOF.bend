import Base
import ./Semantics.bend as S
import ./OperandRows.bend as O
import ./NodeWrites.bend as N
import ./NodeLinks.bend as A
import ./Model.bend as M
import ./LAWS.bend as L
import ./Safety.bend as Safety

def checked(+xs: List<&2,List<&2,Nat>>, +base: Nat, +key: Nat,
            bounds: N.fits(base) & N.fits(key) & N.fits(1n+S.rows(xs)) & N.fits(2n+S.rows(xs))) ->
  {M.run(xs,base,key) == S.Good{L.answer(xs,base,key)} : S.Value}:
  (bv,rest) = bounds
  (kv,last) = rest
  (iv,jv) = last
  O.compute(S.EmptyRecord{},34n,xs,base,key,S.Exact{},N.cast(base,bv),N.cast(key,kv),N.cast(1n+S.rows(xs),iv),N.cast(2n+S.rows(xs),jv))

def L.index(xs,base,key,ok):
  +xs = xs
  +base = base
  +key = key
  checked(xs,base,key,A.bounds(base,key,1n+S.rows(xs),2n+S.rows(xs),ok))

def Safety.total(xs,base,key,ok):
  +xs = xs
  +base = base
  +key = key
  (L.answer(xs,base,key),L.index(xs,base,key,ok))

def Safety.satisfiable():
  (Nil{},(3n,(5n,{==})))

def calls(+xs: List<&2,List<&2,Nat>>, +base: Nat, +key: Nat,
          bounds: N.fits(base) & N.fits(key) & N.fits(1n+S.rows(xs)) & N.fits(2n+S.rows(xs))) ->
  {O.run(S.EmptyRecord{},34n,xs,N.narrow(base),N.narrow(key),S.Exact{},S.bit(N.valid(base)),S.bit(N.valid(key))) == M.run(xs,base,key) : S.Value}:
  (bv,rest) = bounds
  (kv,last) = rest
  +yes = S.bit(True{})
  %Equal.sym(S.Value,S.bit(N.valid(base)),yes,bv) :
    {O.run(S.EmptyRecord{},34n,xs,N.narrow(base),N.narrow(key),S.Exact{},_,S.bit(N.valid(key))) == M.run(xs,base,key) : S.Value}
  %Equal.sym(S.Value,S.bit(N.valid(key)),yes,kv) :
    {O.run(S.EmptyRecord{},34n,xs,N.narrow(base),N.narrow(key),S.Exact{},yes,_) == M.run(xs,base,key) : S.Value}
  {==}

def Safety.calls(xs,base,key,ok):
  +xs = xs
  +base = base
  +key = key
  calls(xs,base,key,A.bounds(base,key,1n+S.rows(xs),2n+S.rows(xs),ok))
