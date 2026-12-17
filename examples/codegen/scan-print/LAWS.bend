import Base
import ./ScanPatch.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as Model

def tail(worker: Bool) -> S.Atom:
  S.Field{15n,S.Bit{worker},S.EmptyRecord{}}

def gate(worker: Bool,on: Bool) -> S.Value:
  S.choose(S.bit(worker),S.bit(on),S.bit(False{}))

def require(worker: Bool,on: Bool,pre: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.invert(gate(worker,on)),pre)

def nonnegative(x: Nat) -> Bool:
  Cmp.is_ge(Z.compare(x,0n))

def result(+worker: Bool,on: Bool,+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,node: Nat) -> S.Atom:
  Bool.pick(S.Atom,Bool.and(worker,on),
    P.result(xs,cap,at,b,tail(worker),10n,node),P.state(xs,cap,at,b,tail(worker)))

law print_root:
  for +xs: List<&2,List<&2,Nat>>
  for +cap: Nat
  for +at: Nat
  for +b: Bool
  for +worker: Bool
  for +node: Nat
  for ok: {require(worker,nonnegative(S.bits64(node)),P.requires(xs,cap,at)) == S.bit(True{}) : S.Value}
  {Model.run(xs,cap,at,b,worker,node) ==
    S.Good{result(worker,nonnegative(S.bits64(node)),xs,cap,at,b,S.bits64(node))} : S.Value}
