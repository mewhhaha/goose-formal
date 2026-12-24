import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./TokenWindow.bend as X
import ./IndexKey.bend as K
import ./ArrayPath.bend as A

# An array length is written as the call len(a) or as the member a.len.
# The result is the path of the array a. Any other node is a miss.

# A call (20) of the builtin (64) with index 21 and exactly one argument.
def called(kind: Bool, sym: Bool, inside: Bool, builtin: Bool, index: Bool, first: Bool, stored: Bool, single: Bool, go: S.Value, +no: S.Value) -> S.Value:
  one = Bool.pick(S.Value,first,S.within(stored,Bool.pick(S.Value,single,go,no)),no)
  Bool.pick(S.Value,Bool.and(kind,sym),S.within(inside,Bool.pick(S.Value,Bool.and(builtin,index),one,no)),no)

# A member (21) without a field symbol whose token is the name len.
def member(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>,
           zs: List<&2,List<&2,Nat>>, fs: List<&2,List<&2,Nat>>, +b: Nat, +c: Bool, +i: Nat) -> S.Value:
  Bool.pick(S.Value,Bool.and(Nat.is_eq(D.wide(D.value(xs,i,2n)),21n),Cmp.is_lt(Z.compare32(D.value(xs,i,11n),0n))),
    S.choose(X.same(text,tokens,D.wide(D.value(xs,i,3n)),[108n,101n,110n]),A.result(xs,ys,zs,fs,b,c,D.wide(D.value(xs,i,7n))),A.miss(b,c)),A.miss(b,c))

def call(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat, go: S.Value, no: S.Value) -> S.Value:
  +s = D.wide(D.value(xs,i,11n))
  +arg = D.wide(D.value(xs,i,4n))
  called(Nat.is_eq(D.wide(D.value(xs,i,2n)),20n),Cmp.is_ge(Z.compare32(D.value(xs,i,11n),0n)),Nat.is_lt(s,S.rows(zs)),
    Bool.not(K.clear(64n,D.value(zs,s,5n),64n)),Nat.is_eq(D.value(zs,s,9n),21n),Cmp.is_ge(Z.compare32(D.value(xs,i,4n),0n)),
    Nat.is_lt(arg,S.rows(xs)),Cmp.is_lt(Z.compare32(D.value(xs,arg,6n),0n)),go,no)

def result(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
           +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +b: Nat, +c: Bool, +i: Nat) -> S.Value:
  Bool.pick(S.Value,Cmp.is_lt(Z.compare(i,0n)),A.miss(b,c),S.within(Nat.is_lt(i,S.rows(xs)),
    call(xs,zs,i,A.result(xs,ys,zs,fs,b,c,D.wide(D.value(xs,i,4n))),member(text,tokens,xs,ys,zs,fs,b,c,i))))
