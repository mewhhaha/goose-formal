import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./PagedMachine.bend as N
import ./PagedMap.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def machine(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +r: Nat, +p: Nat, +q: Nat, +m: Nat) ->
  {W.run_resizes(Target.code(),N.inputs(False{},xs,ys,i,v,r,p,q),m) ==
   N.machine(False{},xs,ys,S.signed_shift(i,10n),B.masked(64n,i,1023n),B.low(32n,v),N.loop(False{},xs,ys,i,v,r,p,q,m)) : S.Value}:
  {==}

def env(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) -> G.Env:
  G.Bind{2n,S.word(v),G.Bind{1n,S.word(i),G.Bind{0n,P.record(False{},xs,ys),G.EmptyEnv{}}}}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +m: Nat) ->
  {P.source(1024n,S.Modulo{m},False{},xs,ys,S.signed_shift(i,10n),B.masked(64n,i,1023n),S.word(B.low(32n,v))) ==
   G.eval(C.tree(),env(xs,ys,i,v),S.Modulo{m}) : S.Value}:
  {==}

# The machine and the source agree for a key and value of 64 bits. Both
# are cut at P.source, so the fill loop is replaced only once.
def executed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +r: Nat, +p: Nat, +q: Nat, +m: Nat) ->
  {W.run_resizes(Target.code(),N.inputs(False{},xs,ys,i,v,r,p,q),m) == G.eval(C.tree(),env(xs,ys,i,v),S.Modulo{m}) : S.Value}:
  +b = S.signed_shift(i,10n)
  +o = B.masked(64n,i,1023n)
  +w = B.low(32n,v)
  +middle = P.source(1024n,S.Modulo{m},False{},xs,ys,b,o,S.word(w))
  +run = W.run_resizes(Target.code(),N.inputs(False{},xs,ys,i,v,r,p,q),m)
  +rows = N.loop(False{},xs,ys,i,v,r,p,q,m)
  Equal.trans(S.Value,run,middle,G.eval(C.tree(),env(xs,ys,i,v),S.Modulo{m}),
    Equal.trans(S.Value,run,N.machine(False{},xs,ys,b,o,w,rows),middle,machine(xs,ys,i,v,r,p,q,m),
      N.execution(m,False{},xs,ys,b,o,w,rows,N.looped(False{},xs,ys,i,v,r,p,q,m))),
    source(xs,ys,i,v,m))

def Target.execution(xs,ys,key,value,record,data,pages,m):
  executed(xs,ys,S.bits64(key),S.bits64(value),record,data,pages,m)
