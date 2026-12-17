import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W
import ./ScanPatch.bend as P
import ./ScanMachine.bend as M
import ./LAWS.bend as L

def branch(+worker: Bool,+sign: Cmp,+yes: S.Value,+no: S.Value,+source: S.Value,
           same: {yes == source : S.Value}) ->
  {S.choose(S.bit(Bool.not(worker)),no,S.choose(S.bit(Cmp.is_lt(sign)),no,yes)) ==
   S.choose(L.gate(worker,Cmp.is_ge(sign)),source,no) : S.Value}:
  match worker sign:
    case True{} LT{}: {==}
    case True{} EQ{}: same
    case True{} GT{}: same
    case False{} _: {==}

def words(+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+w: Bool,+node: Nat,r: Nat,d: Nat,+m: Nat) ->
  {W.run(Target.code(),Target.word_inputs(xs,cap,at,b,w,node,r,d),m) ==
   S.choose(L.gate(w,L.nonnegative(node)),P.source(xs,cap,at,b,L.tail(w),10n,node,S.Modulo{m}),
     S.Good{P.state(xs,cap,at,b,L.tail(w))}) : S.Value}:
  +tail = L.tail(w)
  branch(w,Z.compare(node,0n),M.machine(xs,cap,at,b,tail,10n,node),S.Good{P.state(xs,cap,at,b,tail)},
    P.source(xs,cap,at,b,tail,10n,node,S.Modulo{m}),M.same(xs,cap,at,b,tail,10n,node,m))

def Target.execution(xs,cap,at,b,w,node,r,d,m):
  words(xs,cap,at,b,w,S.bits64(node),r,d,m)
