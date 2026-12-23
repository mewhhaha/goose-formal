import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W
import ./ScanPatch.bend as P
import ./ScanFlags.bend as F
import ./LAWS.bend as L

def state(ys: List<&2,List<&2,Nat>>,cap: Nat,at: Nat,b: Bool,worker: Bool,address: Bool,sroa: Bool,cur: Nat) -> S.Value:
  S.Good{P.state(ys,cap,at,b,F.role(worker,F.limits(address,sroa,cur)))}

def leaves(+on: Bool,+four: Bool,+five: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+worker: Bool,
            +address: Bool,+sroa: Bool,+cur: Nat,+symbol: Nat,+tag: Nat,+flag: Nat,+m: Nat) ->
  {F.marks(S.bit(on),four,five,F.machine(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,sroa,cur)),
     F.machine(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(True{},sroa,cur)),
     F.machine(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,True{},cur))) ==
   F.source(F.marks(S.bit(on),four,five,state(ys,cap,at,b,worker,address,sroa,cur),
       state(ys,cap,at,b,worker,True{},sroa,cur),state(ys,cap,at,b,worker,address,True{},cur)),
     11n,xs,5n,symbol,tag,flag,S.Modulo{m}) : S.Value}:
  match on four five:
    case False{} _ _: F.same(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,sroa,cur),m)
    case True{} True{} _: F.same(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(True{},sroa,cur),m)
    case True{} False{} True{}: F.same(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,True{},cur),m)
    case True{} False{} False{}: F.same(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,sroa,cur),m)

# The signed length has its high bit set, so no index is in range.
def outside(+ge: Bool,+four: Bool,+five: Bool,+plain: S.Value,+address: S.Value,+sroa: S.Value) ->
  {S.choose(S.bit(ge),plain,plain) == F.marks(S.bit(Bool.and(ge,False{})),four,five,plain,address,sroa) : S.Value}:
  match ge:
    case True{}: {==}
    case False{}: {==}

def inside(+ge: Bool,+lt: Bool,+same: Bool,+four: Bool,+five: Bool,+plain: S.Value,+address: S.Value,+sroa: S.Value) ->
  {S.choose(S.bit(ge),S.choose(S.bit(lt),S.choose(S.bit(lt),S.choose(S.bit(Bool.not(Bool.not(same))),plain,
     S.choose(S.bit(Bool.not(four)),S.choose(S.bit(Bool.not(five)),plain,sroa),address)),S.Fault{}),plain),plain) ==
   F.marks(S.bit(Bool.and(ge,Bool.and(lt,Bool.not(same)))),four,five,plain,address,sroa) : S.Value}:
  match ge lt same four five:
    case False{} _ _ _ _: {==}
    case True{} False{} _ _ _: {==}
    case True{} True{} True{} _ _: {==}
    case True{} True{} False{} True{} _: {==}
    case True{} True{} False{} False{} True{}: {==}
    case True{} True{} False{} False{} False{}: {==}

def jumps(+x: Bool,+y: Bool,+a: Nat,+n: Nat,+same: Bool,+four: Bool,+five: Bool,+plain: S.Value,+address: S.Value,+sroa: S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(Z.order(x,False{},a,0n))),S.choose(S.bit(Cmp.is_lt(Z.order(x,y,a,n))),
     S.choose(S.bit(Cmp.is_lt(Nat.cmp(a,n))),S.choose(S.bit(Bool.not(Bool.not(same))),plain,
       S.choose(S.bit(Bool.not(four)),S.choose(S.bit(Bool.not(five)),plain,sroa),address)),S.Fault{}),plain),plain) ==
   F.marks(S.bit(Bool.and(Cmp.is_ge(Z.order(x,False{},a,0n)),Bool.and(Cmp.is_lt(Z.order(x,y,a,n)),Bool.not(same)))),
     four,five,plain,address,sroa) : S.Value}:
  match x y:
    case True{} _: {==}
    case False{} True{}: outside(Cmp.is_ge(Nat.cmp(a,0n)),four,five,plain,address,sroa)
    case False{} False{}: inside(Cmp.is_ge(Nat.cmp(a,0n)),Cmp.is_lt(Nat.cmp(a,n)),same,four,five,plain,address,sroa)

def branches(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+worker: Bool,
            +address: Bool,+sroa: Bool,+cur: Nat,+symbol: Nat,+tag: Nat,+flag: Nat,
             r0: Nat,r1: Nat,d0: Nat,h0: Nat,d1: Nat,+m: Nat) ->
  {W.run_stores(Target.code(),Target.word_inputs(xs,ys,cap,at,b,worker,address,sroa,cur,symbol,tag,flag,r0,r1,d0,h0,d1),m) ==
   F.marks(S.bit(L.foreign(xs,symbol,cur)),Nat.is_eq(tag,4n),Nat.is_eq(tag,5n),F.machine(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,sroa,cur)),
     F.machine(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(True{},sroa,cur)),
     F.machine(worker,11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,True{},cur))) : S.Value}:
  match worker:
    case True{}: jumps(Z.high(63n,symbol),Z.high(63n,S.rows(xs)),symbol,S.rows(xs),
      Nat.is_eq(S.cell(S.row_at(xs,symbol),7n),cur),Nat.is_eq(tag,4n),Nat.is_eq(tag,5n),
      F.machine(True{},11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,sroa,cur)),
      F.machine(True{},11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(True{},sroa,cur)),
      F.machine(True{},11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,True{},cur)))
    case False{}: jumps(Z.high(63n,symbol),Z.high(63n,S.rows(xs)),symbol,S.rows(xs),
      Nat.is_eq(S.cell(S.row_at(xs,symbol),7n),cur),Nat.is_eq(tag,4n),Nat.is_eq(tag,5n),
      F.machine(False{},11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,sroa,cur)),
      F.machine(False{},11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(True{},sroa,cur)),
      F.machine(False{},11n,xs,5n,symbol,tag,flag,ys,cap,at,b,F.limits(address,True{},cur)))

def words(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+worker: Bool,
            +address: Bool,+sroa: Bool,+cur: Nat,+symbol: Nat,+tag: Nat,+flag: Nat,
          r0: Nat,r1: Nat,d0: Nat,h0: Nat,d1: Nat,+m: Nat) ->
  {W.run_stores(Target.code(),Target.word_inputs(xs,ys,cap,at,b,worker,address,sroa,cur,symbol,tag,flag,r0,r1,d0,h0,d1),m) ==
   F.source(F.marks(F.test(xs,symbol,cur),Nat.is_eq(tag,4n),Nat.is_eq(tag,5n),state(ys,cap,at,b,worker,address,sroa,cur),
       state(ys,cap,at,b,worker,True{},sroa,cur),state(ys,cap,at,b,worker,address,True{},cur)),
     11n,xs,5n,symbol,tag,flag,S.Modulo{m}) : S.Value}:
  %Equal.sym(S.Value,F.test(xs,symbol,cur),S.bit(L.foreign(xs,symbol,cur)),F.tests(xs,symbol,cur)) :
    {W.run_stores(Target.code(),Target.word_inputs(xs,ys,cap,at,b,worker,address,sroa,cur,symbol,tag,flag,r0,r1,d0,h0,d1),m) ==
     F.source(F.marks(_,Nat.is_eq(tag,4n),Nat.is_eq(tag,5n),state(ys,cap,at,b,worker,address,sroa,cur),
       state(ys,cap,at,b,worker,True{},sroa,cur),state(ys,cap,at,b,worker,address,True{},cur)),
     11n,xs,5n,symbol,tag,flag,S.Modulo{m}) : S.Value}
  %leaves(L.foreign(xs,symbol,cur),Nat.is_eq(tag,4n),Nat.is_eq(tag,5n),xs,ys,cap,at,b,worker,address,sroa,cur,symbol,tag,flag,m) :
    {W.run_stores(Target.code(),Target.word_inputs(xs,ys,cap,at,b,worker,address,sroa,cur,symbol,tag,flag,r0,r1,d0,h0,d1),m) == _ : S.Value}
  branches(xs,ys,cap,at,b,worker,address,sroa,cur,symbol,tag,flag,r0,r1,d0,h0,d1,m)

def Target.execution(xs,ys,cap,at,b,worker,address,sroa,cur,symbol,tag,flag,r0,r1,d0,h0,d1,m):
  words(xs,ys,cap,at,b,worker,address,sroa,cur,S.bits64(symbol),S.bits64(tag),S.bits64(flag),r0,r1,d0,h0,d1,m)
