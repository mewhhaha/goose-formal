import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./WideCast.bend as L
import ./IndexKey.bend as K

# The returned flag and the three path fields. A failed query clears
# only path_sym, so the two other fields keep their values on entry.
def record(sym: S.Value, field: S.Value, imm: S.Value) -> S.Value:
  S.put(36n,sym,S.put(37n,field,S.put(38n,imm,S.blank())))

def miss(b: Nat, c: Bool) -> S.Value:
  S.apply(~S.pair,S.bit(False{}),record(S.boundary(True{},0n),S.word(b),S.bit(c)))

def hit(s: Nat, field: S.Value, imm: Bool) -> S.Value:
  S.apply(~S.pair,S.bit(True{}),record(S.word(s),field,S.bit(imm)))

def whole(s: Nat, imm: Bool) -> S.Value:
  hit(s,S.boundary(True{},0n),imm)

# A symbol past the last fact is not proved immutable. A symbol with a
# fact must be neither written directly (2) nor addressed (4).
def constant(slice: Bool, below: Bool, fact: Bool, stable: Bool, +s: Nat) -> S.Value:
  Bool.pick(S.Value,Bool.and(slice,below),S.within(fact,whole(s,stable)),whole(s,False{}))

# Only a slice (kind 6) that is neither mutable (2) nor global (8)
# can be immutable. A symbol without a type has no type row to read.
def typed(fixed: Bool, neg: Bool, inside: Bool, slice: Bool, below: Bool, fact: Bool, stable: Bool, +s: Nat) -> S.Value:
  Bool.pick(S.Value,Bool.and(fixed,Bool.not(neg)),S.within(inside,constant(slice,below,fact,stable,s)),whole(s,False{}))

def name(+ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +s: Nat) -> S.Value:
  +u = D.value(zs,s,1n)
  S.within(Nat.is_lt(s,S.rows(zs)),
    typed(K.clear(64n,D.value(zs,s,5n),10n),Cmp.is_lt(Z.compare(u,0n)),Nat.is_lt(u,S.rows(ys)),Nat.is_eq(D.value(ys,u,0n),6n),
      Cmp.is_lt(Z.compare(s,S.rows(fs))),Nat.is_lt(s,S.rows(fs)),K.clear(32n,D.value(fs,s,0n),6n),s))

# The base of a member must have a fact, be stable, not global and
# typed. The path then names its symbol and the member's field.
def owned(local: Bool, neg: Bool, +s: Nat, +f: Nat, +b: Nat, +c: Bool) -> S.Value:
  Bool.pick(S.Value,Bool.and(local,Bool.not(neg)),hit(s,S.word(f),False{}),miss(b,c))

def owner(below: Bool, fact: Bool, stable: Bool, inside: Bool, local: Bool, neg: Bool, +s: Nat, +f: Nat, +b: Nat, +c: Bool) -> S.Value:
  Bool.pick(S.Value,below,S.within(fact,Bool.pick(S.Value,stable,S.within(inside,owned(local,neg,s,f,b,c)),miss(b,c))),miss(b,c))

def symbol(+zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +s: Nat, +f: Nat, +b: Nat, +c: Bool) -> S.Value:
  owner(Cmp.is_lt(Z.compare(s,S.rows(fs))),Nat.is_lt(s,S.rows(fs)),K.clear(32n,D.value(fs,s,0n),6n),
    Nat.is_lt(s,S.rows(zs)),K.clear(64n,D.value(zs,s,5n),2n),Cmp.is_lt(Z.compare(D.value(zs,s,1n),0n)),s,f,b,c)

def named(kind: Bool, sym: Cmp) -> Bool:
  Bool.and(kind,Bool.not(Cmp.is_lt(sym)))

def base(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +f: Nat, +b: Nat, +c: Bool, +t: Nat) -> S.Value:
  +sym = D.value(xs,t,11n)
  Bool.pick(S.Value,Cmp.is_lt(Z.compare(t,0n)),miss(b,c),S.within(Nat.is_lt(t,S.rows(xs)),
    Bool.pick(S.Value,named(Nat.is_eq(D.wide(D.value(xs,t,2n)),17n),Z.compare32(sym,0n)),symbol(zs,fs,D.wide(sym),f,b,c),miss(b,c))))

# A name (17) is a path without a field. A member (21) keeps its field
# and continues at the unwrapped base. All else is a miss.
def path(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +b: Nat, +c: Bool, +j: Nat) -> S.Value:
  +kind = D.wide(D.value(xs,j,2n))
  +sym = Z.compare32(D.value(xs,j,11n),0n)
  +s = D.wide(D.value(xs,j,11n))
  +child = Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,7n),0n)))
  Bool.pick(S.Value,Cmp.is_lt(Z.compare(j,0n)),miss(b,c),S.within(Nat.is_lt(j,S.rows(xs)),
    Bool.pick(S.Value,named(Nat.is_eq(kind,17n),sym),name(ys,zs,fs,s),
      Bool.pick(S.Value,Bool.and(named(Nat.is_eq(kind,21n),sym),child),
        K.then(K.unwrap(1n+S.rows(xs),xs,L.link(xs,j)),+t => base(xs,zs,fs,s,b,c,t)),miss(b,c)))))

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +b: Nat, +c: Bool, +i: Nat) -> S.Value:
  K.then(K.unwrap(1n+S.rows(xs),xs,i),+j => path(xs,ys,zs,fs,b,c,j))
