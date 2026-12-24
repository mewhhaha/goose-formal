import Base
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./NodeExtraCapacity.bend as C
import ./NodeExtraDirect.bend as D
import ./NodeExtraHashed.bend as H
import ./NodeExtraInsert.bend as I
import ./NodeExtras.bend as X
import ./NodeExtraSearch.bend as Q
import ./NodeExtraSteps.bend as P
import ./NodeExtraTable.bend as N
import ./ProbeTable.bend as T
import ./RootKeys.bend as K
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeLinkResult.bend as L
import ./TypeSyncTotal.bend as F

# The entry condition over the fields of the record. Each part has the form
# that the condition takes after it is evaluated.
def short(+n: Nat) -> Bool:
  Nat.is_eq(S.signed_shift(n,30n),0n)

def reused(+direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  S.binary(S.Le{},S.Exact{},S.within(Nat.is_lt(id,S.rows(direct)),S.word(T.get(direct,id))),S.word(S.rows(extras)))

def direct(+nodes: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(short(id)),
    S.choose(S.bit(Cmp.is_lt(Z.compare(id,S.rows(direct)))),reused(direct,extras,id),
      S.binary(S.And{},S.Exact{},S.bit(short(S.rows(nodes))),S.bit(short(S.rows(direct))))))

def twice(+a: S.Value) -> S.Value:
  S.binary(S.SignedMul{False{}},S.Exact{},a,S.word(2n))

def space(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},twice(S.word(count)),S.word(S.rows(slots))),S.binary(S.SignedGt{},S.Exact{},S.word(S.rows(slots)),S.word(0n)),
    S.choose(S.bit(Nat.is_eq(S.rows(slots),0n)),S.binary(S.SignedLt{},S.Exact{},S.word(S.negative_rows(extras,0n)),S.word(32n)),
      S.binary(S.SignedLt{},S.Exact{},S.word(S.negative_rows(extras,0n)),twice(S.word(S.rows(slots))))))

def hashed(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(K.fit(id)),
    S.binary(S.And{},S.Exact{},S.bit(short(count)),
      S.binary(S.And{},S.Exact{},S.bit(short(S.rows(slots))),
        S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(Nat.is_eq(S.rows(slots),0n)),S.bit(S.ready(slots,S.rows(extras)))),
          space(slots,extras,count)))))

def allowed(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(short(S.rows(extras))),
    S.choose(S.bit(Cmp.is_ge(Z.compare(id,0n))),direct(nodes,index,extras,id),hashed(slots,extras,count,id)))

# A comparison that is true for a number that is not negative.
def counted(n: Nat) -> {Cmp.is_lt(Nat.cmp(n,0n)) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def bounded(high: Bool, +x: Nat, +y: Nat, +low: P.Low(x), +same: {Z.high(63n,y) == high : Bool}, +b: Bool, +eq: {Cmp.is_lt(Z.compare(x,y)) == b : Bool}) -> D.Signed(b,x,y):
  D.signed(high,b,x,y,low,same,eq)

def few(+n: Nat, +ok: {short(n) == True{} : Bool}) -> P.Few(n):
  F.short(n,ok)

def narrowed(+id: Nat, +ok: {K.fit(id) == True{} : Bool}) -> I.Narrow(id):
  K.cast(id,ok)

# No more rows are negative than there are rows.
def fewer(xs: List<&2,List<&2,Nat>>) -> {Nat.is_le(S.negative_rows(xs,0n),S.rows(xs)) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case +h <> +t: one_more(Z.high(31n,S.cell(h,0n)),S.negative_rows(t,0n),S.rows(t),fewer(t))
