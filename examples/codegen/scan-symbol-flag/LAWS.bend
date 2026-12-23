import Base
import ./ScanFlags.bend as F
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as Model

# The symbol exists and belongs to another function. Negative and
# out-of-range symbols never read a row here.
def foreign(+xs: List<&2,List<&2,Nat>>,+symbol: Nat,cur: Nat) -> Bool:
  Bool.and(Cmp.is_ge(Z.compare(symbol,0n)),Bool.and(Cmp.is_lt(Z.compare(symbol,S.rows(xs))),
    Bool.not(Nat.is_eq(S.cell(S.row_at(xs,symbol),7n),cur))))

def raised(foreign: Bool,tag: Bool,old: Bool) -> Bool:
  Bool.pick(Bool,Bool.and(foreign,tag),True{},old)

def result(+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,cap: Nat,at: Nat,b: Bool,worker: Bool,
           address: Bool,sroa: Bool,+cur: Nat,+symbol: Nat,+tag: Nat,flag: Nat) -> S.Atom:
  F.update(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,
    F.limits(raised(foreign(xs,symbol,cur),Nat.is_eq(tag,4n),address),
             raised(foreign(xs,symbol,cur),Nat.is_eq(tag,5n),sroa),cur))

law symbol_flag:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +cap: Nat
  for +at: Nat
  for +b: Bool
  for +worker: Bool
  for +address: Bool
  for +sroa: Bool
  for +cur: Nat
  for +symbol: Nat
  for +tag: Nat
  for +flag: Nat
  for ok: {F.requires(worker,xs,S.bits64(symbol),ys,cap,at) == S.bit(True{}) : S.Value}
  {Model.run(xs,ys,cap,at,b,worker,address,sroa,cur,symbol,tag,flag) ==
    S.Good{result(xs,ys,cap,at,b,worker,address,sroa,cur,S.bits64(symbol),S.bits64(tag),S.bits64(flag))} : S.Value}
