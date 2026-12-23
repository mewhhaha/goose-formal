import Base
import ./LAWS.bend as L
import ./ScanFlags.bend as F
import ./ScanPatch.bend as P
import ./Token.bend as T
import ./Safety.bend as Safety
import ./Semantics.bend as S

def state(ys: List<&2,List<&2,Nat>>,cap: Nat,at: Nat,b: Bool,worker: Bool,address: Bool,sroa: Bool,cur: Nat) -> S.Value:
  S.Good{P.state(ys,cap,at,b,F.role(worker,F.limits(address,sroa,cur)))}

# One tag cannot select both flags.
def alone(tag: Nat) -> T.Active(S.bit(Bool.not(Bool.and(Nat.is_eq(tag,4n),Nat.is_eq(tag,5n))))):
  match tag:
    case 0n: Unit{}
    case 1n: Unit{}
    case 2n: Unit{}
    case 3n: Unit{}
    case 4n: Unit{}
    case 5n+n: Unit{}

def decided(+on: Bool,+four: Bool,+five: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+worker: Bool,
            +address: Bool,+sroa: Bool,+cur: Nat,+symbol: Nat,+tag: Nat,+flag: Nat,
            alone: T.Active(S.bit(Bool.not(Bool.and(four,five)))),
            ok: {F.requires(worker,xs,symbol,ys,cap,at) == S.bit(True{}) : S.Value}) ->
  {F.source(F.marks(S.bit(on),four,five,state(ys,cap,at,b,worker,address,sroa,cur),
       state(ys,cap,at,b,worker,True{},sroa,cur),state(ys,cap,at,b,worker,address,True{},cur)),
     11n,xs,5n,symbol,tag,flag,S.Exact{}) ==
   S.Good{F.update(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(L.raised(on,four,address),L.raised(on,five,sroa),cur))} : S.Value}:
  match on four five:
    case False{} _ _: F.correct(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,sroa,cur),ok)
    case True{} True{} True{}: match alone:
    case True{} True{} False{}: F.correct(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(True{},sroa,cur),ok)
    case True{} False{} True{}: F.correct(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,True{},cur),ok)
    case True{} False{} False{}: F.correct(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,sroa,cur),ok)

def words(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+worker: Bool,
            +address: Bool,+sroa: Bool,+cur: Nat,+symbol: Nat,+tag: Nat,+flag: Nat,
          ok: {F.requires(worker,xs,symbol,ys,cap,at) == S.bit(True{}) : S.Value}) ->
  {F.source(F.marks(F.test(xs,symbol,cur),Nat.is_eq(tag,4n),Nat.is_eq(tag,5n),state(ys,cap,at,b,worker,address,sroa,cur),
       state(ys,cap,at,b,worker,True{},sroa,cur),state(ys,cap,at,b,worker,address,True{},cur)),
     11n,xs,5n,symbol,tag,flag,S.Exact{}) ==
   S.Good{L.result(xs,ys,cap,at,b,worker,address,sroa,cur,symbol,tag,flag)} : S.Value}:
  %Equal.sym(S.Value,F.test(xs,symbol,cur),S.bit(L.foreign(xs,symbol,cur)),F.tests(xs,symbol,cur)) :
    {F.source(F.marks(_,Nat.is_eq(tag,4n),Nat.is_eq(tag,5n),state(ys,cap,at,b,worker,address,sroa,cur),
       state(ys,cap,at,b,worker,True{},sroa,cur),state(ys,cap,at,b,worker,address,True{},cur)),
     11n,xs,5n,symbol,tag,flag,S.Exact{}) ==
     S.Good{L.result(xs,ys,cap,at,b,worker,address,sroa,cur,symbol,tag,flag)} : S.Value}
  decided(L.foreign(xs,symbol,cur),Nat.is_eq(tag,4n),Nat.is_eq(tag,5n),xs,ys,cap,at,b,worker,address,sroa,cur,symbol,tag,flag,alone(tag),ok)

def L.symbol_flag(xs,ys,cap,at,b,worker,address,sroa,cur,symbol,tag,flag,ok):
  words(xs,ys,cap,at,b,worker,address,sroa,cur,S.bits64(symbol),S.bits64(tag),S.bits64(flag),ok)

def Safety.total(xs,ys,cap,at,b,worker,address,sroa,cur,symbol,tag,flag,ok):
  (L.result(xs,ys,cap,at,b,worker,address,sroa,cur,S.bits64(symbol),S.bits64(tag),S.bits64(flag)),L.symbol_flag(xs,ys,cap,at,b,worker,address,sroa,cur,symbol,tag,flag,ok))

def Safety.satisfiable():
  ([[0n,0n,0n,0n,0n,0n,0n,3n]],[[0n]],1n,0n,False{},True{},False{},False{},2n,0n,4n,1n,{==})

def tested(+on: Bool,+four: Bool,+five: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+worker: Bool,
            +address: Bool,+sroa: Bool,+cur: Nat,+symbol: Nat,+tag: Nat,+flag: Nat,
           ok: {F.requires(worker,xs,symbol,ys,cap,at) == S.bit(True{}) : S.Value}) ->
  {S.bind(F.marks(S.bit(on),four,five,state(ys,cap,at,b,worker,address,sroa,cur),
       state(ys,cap,at,b,worker,True{},sroa,cur),state(ys,cap,at,b,worker,address,True{},cur)),+ps =>
     F.tested(ps,11n,xs,5n,symbol,tag,flag)) ==
   F.source(F.marks(S.bit(on),four,five,state(ys,cap,at,b,worker,address,sroa,cur),
       state(ys,cap,at,b,worker,True{},sroa,cur),state(ys,cap,at,b,worker,address,True{},cur)),
     11n,xs,5n,symbol,tag,flag,S.Exact{}) : S.Value}:
  match on four five:
    case False{} _ _: F.calls(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,sroa,cur),ok)
    case True{} True{} _: F.calls(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(True{},sroa,cur),ok)
    case True{} False{} True{}: F.calls(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,True{},cur),ok)
    case True{} False{} False{}: F.calls(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,sroa,cur),ok)

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+worker: Bool,
            +address: Bool,+sroa: Bool,+cur: Nat,+symbol: Nat,+tag: Nat,+flag: Nat,
            ok: {F.requires(worker,xs,symbol,ys,cap,at) == S.bit(True{}) : S.Value}) ->
  {S.bind(F.marks(F.test(xs,symbol,cur),Nat.is_eq(tag,4n),Nat.is_eq(tag,5n),state(ys,cap,at,b,worker,address,sroa,cur),
       state(ys,cap,at,b,worker,True{},sroa,cur),state(ys,cap,at,b,worker,address,True{},cur)),+ps =>
     F.tested(ps,11n,xs,5n,symbol,tag,flag)) ==
   F.source(F.marks(F.test(xs,symbol,cur),Nat.is_eq(tag,4n),Nat.is_eq(tag,5n),state(ys,cap,at,b,worker,address,sroa,cur),
       state(ys,cap,at,b,worker,True{},sroa,cur),state(ys,cap,at,b,worker,address,True{},cur)),
     11n,xs,5n,symbol,tag,flag,S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,F.test(xs,symbol,cur),S.bit(L.foreign(xs,symbol,cur)),F.tests(xs,symbol,cur)) :
    {S.bind(F.marks(_,Nat.is_eq(tag,4n),Nat.is_eq(tag,5n),state(ys,cap,at,b,worker,address,sroa,cur),
       state(ys,cap,at,b,worker,True{},sroa,cur),state(ys,cap,at,b,worker,address,True{},cur)),+ps =>
     F.tested(ps,11n,xs,5n,symbol,tag,flag)) ==
     F.source(F.marks(_,Nat.is_eq(tag,4n),Nat.is_eq(tag,5n),state(ys,cap,at,b,worker,address,sroa,cur),
       state(ys,cap,at,b,worker,True{},sroa,cur),state(ys,cap,at,b,worker,address,True{},cur)),
     11n,xs,5n,symbol,tag,flag,S.Exact{}) : S.Value}
  tested(L.foreign(xs,symbol,cur),Nat.is_eq(tag,4n),Nat.is_eq(tag,5n),xs,ys,cap,at,b,worker,address,sroa,cur,symbol,tag,flag,ok)

def Safety.calls(xs,ys,cap,at,b,worker,address,sroa,cur,symbol,tag,flag,ok):
  checked(xs,ys,cap,at,b,worker,address,sroa,cur,S.bits64(symbol),S.bits64(tag),S.bits64(flag),ok)
