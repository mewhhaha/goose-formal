import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as Bit
import ./Cursor32.bend as D
import ./WideCast.bend as L

# The returned flag and the three key fields. A failed query clears
# only key_sym, so the two other fields keep their values on entry.
def record(key: S.Value, field: S.Value, ref: S.Value) -> S.Value:
  S.put(41n,key,S.put(42n,field,S.put(43n,ref,S.blank())))

def miss(b: Nat, c: Bool) -> S.Value:
  S.apply(~S.pair,S.bit(False{}),record(S.boundary(True{},0n),S.word(b),S.bit(c)))

def hit(key: Nat, field: S.Value, ref: S.Value) -> S.Value:
  S.apply(~S.pair,S.bit(True{}),record(S.word(key),field,ref))

# An i64 symbol inside both tables that is not global (2), captured
# (128) or addressed (4). This is the condition in opt_index_safe.
def accepted(neg: Bool, past: Bool, local: Bool, below: Bool, stable: Bool) -> Bool:
  Bool.and(Bool.not(neg),Bool.and(Bool.not(past),Bool.and(local,Bool.and(below,stable))))

def clear(+bits: Nat, +flags: Nat, +mask: Nat) -> Bool:
  Nat.is_eq(Bit.masked(bits,flags,mask),0n)

def safe(+zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +s: Nat) -> Bool:
  accepted(Cmp.is_lt(Z.compare(s,0n)),Cmp.is_ge(Z.compare(s,S.rows(zs))),clear(64n,D.value(zs,s,5n),130n),
    Cmp.is_lt(Z.compare(s,S.rows(fs))),clear(32n,D.value(fs,s,0n),4n))

# Skip explicit dereferences (kind 18, operator 23).
def unwrap(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      Bool.pick(S.Value,Cmp.is_lt(Z.compare(i,0n)),S.word(i),S.within(Nat.is_lt(i,S.rows(xs)),
        Bool.pick(S.Value,Bool.and(Nat.is_eq(D.wide(D.value(xs,i,2n)),18n),Nat.is_eq(D.value(xs,i,0n),23n)),
          unwrap(k,xs,L.link(xs,i)),S.word(i))))

# The key records whether the type of the base symbol is a reference
# (kind 7). A negative type has no row and is not a reference.
def reference(neg: Bool, inside: Bool, ref: Bool, +s: Nat, +f: Nat) -> S.Value:
  Bool.pick(S.Value,neg,hit(s,S.word(f),S.bit(False{})),S.within(inside,hit(s,S.word(f),S.bit(ref))))

def typed(+ys: List<&2,List<&2,Nat>>, +u: Nat, +s: Nat, +f: Nat) -> S.Value:
  reference(Cmp.is_lt(Z.compare(u,0n)),Nat.is_lt(u,S.rows(ys)),Nat.is_eq(D.value(ys,u,0n),7n),s,f)

# The base of a member access must be a safe name that is never
# written directly (2). A name with a negative symbol cannot match.
def base(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
         +b: Nat, +c: Bool, +f: Nat, +t: Nat) -> S.Value:
  +sym = D.value(xs,t,11n)
  +s = D.wide(sym)
  name = Bool.and(Nat.is_eq(D.wide(D.value(xs,t,2n)),17n),Bool.not(Cmp.is_lt(Z.compare32(sym,0n))))
  fixed = Bool.and(safe(zs,fs,s),clear(32n,D.value(fs,s,0n),2n))
  Bool.pick(S.Value,Cmp.is_lt(Z.compare(t,0n)),miss(b,c),S.within(Nat.is_lt(t,S.rows(xs)),
    Bool.pick(S.Value,Bool.and(name,fixed),typed(ys,D.value(zs,s,1n),s,f),miss(b,c))))

def then(v: S.Value, f: @+i:Nat -> S.Value) -> S.Value:
  match v:
    case S.Good{S.Word{i}}: f(i)
    case _: S.Fault{}

# A safe name (17) is a key without a field. A member (21) keeps its
# field and continues at the unwrapped base. All else is a miss.
def key(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
        +b: Nat, +c: Bool, +j: Nat) -> S.Value:
  +kind = D.wide(D.value(xs,j,2n))
  +sym = D.value(xs,j,11n)
  +s = D.wide(sym)
  +symbol = Bool.not(Cmp.is_lt(Z.compare32(sym,0n)))
  +child = Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,7n),0n)))
  Bool.pick(S.Value,Cmp.is_lt(Z.compare(j,0n)),miss(b,c),S.within(Nat.is_lt(j,S.rows(xs)),
    Bool.pick(S.Value,Bool.and(Nat.is_eq(kind,17n),Bool.and(symbol,safe(zs,fs,s))),hit(s,S.boundary(True{},0n),S.bit(False{})),
      Bool.pick(S.Value,Bool.and(Nat.is_eq(kind,21n),Bool.and(symbol,child)),
        then(unwrap(1n+S.rows(xs),xs,L.link(xs,j)),+t => base(xs,ys,zs,fs,b,c,s,t)),miss(b,c)))))

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
           +b: Nat, +c: Bool, +i: Nat) -> S.Value:
  then(L.result(xs,ys,i),+j => key(xs,ys,zs,fs,b,c,j))
