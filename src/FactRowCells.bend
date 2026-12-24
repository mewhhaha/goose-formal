import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Arithmetic.bend as D
import ./Bucket.bend as K
import ./Residue.bend as N
import ./RowSlot.bend as R
import ./ListLinks.bend as L
import ./FactRow.bend as Q

# A stored word keeps its low 32 bits. The combined flags and the wrapped
# sum already fit.
def small(n: Nat, +x: Nat, +f: Nat) -> Z.Below(B.value(B.union(B.digits(n,x),B.digits(n,f))),Z.weight(n)):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      +b = Bool.or(B.odd(x),B.odd(f))
      +t = B.union(B.digits(k,B.half(x)),B.digits(k,B.half(f)))
      %Equal.sym(Nat,B.value(b <> t),B.push(b,B.value(t)),B.prepend(b,t)) : Z.Below(_,Z.weight(1n+k))
      K.push_fits(b,k,B.value(t),small(k,B.half(x),B.half(f)))

def word(n: Nat, +x: Nat) -> Z.Below(B.low(n,x),Z.weight(n)):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      +b = B.odd(x)
      +t = B.digits(k,B.half(x))
      %Equal.sym(Nat,B.value(b <> t),B.push(b,B.value(t)),B.prepend(b,t)) : Z.Below(_,Z.weight(1n+k))
      K.push_fits(b,k,B.value(t),word(k,B.half(x)))

def total(+k: Nat, +a: Nat, +b: Nat) -> Z.Below(S.sum(k,a,b),Z.weight(k)):
  %Equal.sym(Nat,S.sum(k,a,b),Nat.mod(Nat.add(a,b),Z.weight(k)),D.addition(k,a,b)) : Z.Below(_,Z.weight(k))
  N.fits(Z.mask(k),Nat.add(a,b))

# The width stays symbolic here, so no bound is ever expanded.
def kept_at(+n: Nat, +x: Nat, +f: Nat) -> {B.low(n,B.value(B.union(B.digits(n,x),B.digits(n,f)))) == B.value(B.union(B.digits(n,x),B.digits(n,f))) : Nat}:
  B.recover(n,B.value(B.union(B.digits(n,x),B.digits(n,f))),small(n,x,f))

def summed_at(+n: Nat, +a: Nat, +b: Nat) -> {B.low(n,S.sum(n,a,b)) == S.sum(n,a,b) : Nat}:
  B.recover(n,S.sum(n,a,b),total(n,a,b))

def again_at(+n: Nat, +x: Nat) -> {B.low(n,B.low(n,x)) == B.low(n,x) : Nat}:
  B.recover(n,B.low(n,x),word(n,x))

def kept(+x: Nat, +f: Nat) -> {B.low(32n,Q.either(x,f)) == Q.either(x,f) : Nat}:
  kept_at(32n,x,f)

def summed(+a: Nat, +b: Nat) -> {B.low(32n,S.sum(32n,a,b)) == S.sum(32n,a,b) : Nat}:
  summed_at(32n,a,b)

def again(+x: Nat) -> {B.low(32n,B.low(32n,x)) == B.low(32n,x) : Nat}:
  again_at(32n,x)

# The compiled code checks the index again for each store.
def checked(b: Bool, v: S.Value) -> S.Value:
  S.choose(S.bit(b),v,S.Fault{})

def same(b: Bool, +v: S.Value) -> {checked(b,v) == S.within(b,v) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def counted(+ts: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, +d: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(ts,i,1n+c,B.low(32n,S.sum(32n,S.cell(S.row_at(ts,i),1n+c),d)))

def marked(+ys: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, +f: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(ys,i,c,B.low(32n,Q.either(S.cell(S.row_at(ys,i),c),f)))

def written(+ys: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, +f: Nat, +d: Nat) -> S.Value:
  +ts = marked(ys,i,c,f)
  checked(Nat.is_lt(i,S.rows(ys)),checked(Nat.is_lt(i,S.rows(ts)),S.table(counted(ts,i,c,d))))

def edit(+ts: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, +d: Nat, +m: Nat) ->
  {checked(Nat.is_lt(i,S.rows(ts)),S.table(counted(ts,i,c,d))) == Q.stored(ts,i,1n+c,Q.added(ts,i,1n+c,d,S.Modulo{m})) : S.Value}:
  +s = S.sum(32n,S.cell(S.row_at(ts,i),1n+c),d)
  +end = Q.stored(ts,i,1n+c,Q.added(ts,i,1n+c,d,S.Modulo{m}))
  %Equal.sym(Nat,B.low(32n,s),s,summed(S.cell(S.row_at(ts,i),1n+c),d)) : {checked(Nat.is_lt(i,S.rows(ts)),S.table(S.replaced(ts,i,1n+c,_))) == end : S.Value}
  %Equal.sym(S.Value,checked(Nat.is_lt(i,S.rows(ts)),S.table(S.replaced(ts,i,1n+c,s))),S.within(Nat.is_lt(i,S.rows(ts)),S.table(S.replaced(ts,i,1n+c,s))),
      same(Nat.is_lt(i,S.rows(ts)),S.table(S.replaced(ts,i,1n+c,s)))) : {_ == end : S.Value}
  Equal.sym(S.Value,S.set_row(ts,i,1n+c,s),S.within(Nat.is_lt(i,S.rows(ts)),S.table(S.replaced(ts,i,1n+c,s))),L.edit(ts,i,1n+c,s))

def merged(+ys: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, +f: Nat, +d: Nat, +m: Nat) ->
  {written(ys,i,c,f,d) == Q.merged(ys,i,c,f,d,S.Modulo{m}) : S.Value}:
  +x = S.cell(S.row_at(ys,i),c)
  +ok = Nat.is_lt(i,S.rows(ys))
  +ts = marked(ys,i,c,f)
  +us = Q.flagged(ys,i,c,f)
  +end = Q.merged(ys,i,c,f,d,S.Modulo{m})
  %Equal.sym(S.Value,checked(Nat.is_lt(i,S.rows(ts)),S.table(counted(ts,i,c,d))),Q.stored(ts,i,1n+c,Q.added(ts,i,1n+c,d,S.Modulo{m})),edit(ts,i,c,d,m)) :
    {checked(ok,_) == end : S.Value}
  %Equal.sym(Nat,B.low(32n,Q.either(x,f)),Q.either(x,f),kept(x,f)) :
    {checked(ok,(+vs => Q.stored(vs,i,1n+c,Q.added(vs,i,1n+c,d,S.Modulo{m})))(S.replaced(ys,i,c,_))) == end : S.Value}
  same(ok,Q.stored(us,i,1n+c,Q.added(us,i,1n+c,d,S.Modulo{m})))

# Storing a checked table in the record.
def lifted(b: Bool, c: Bool, +v: S.Value, +r: S.Value, +key: Nat) ->
  {checked(b,checked(c,S.update(v,r,key))) == S.update(checked(b,checked(c,v)),r,key) : S.Value}:
  match b c:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}
