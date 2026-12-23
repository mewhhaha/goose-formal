import Base
import ./Capture.bend as Capture
import ./Goose.bend as G
import ./PROOF.bend as Source
import ./Semantics.bend as S
import ./Target.bend as Target
import ./TypeIndex.bend as I
import ./TypeIndexMachine.bend as X
import ./TypeSyncCode.bend as Code
import ./TypeSyncMachine.bend as Y
import ./Wasm.bend as W

def same_code() -> {Code.code() == Target.code() : W.Code}:
  {==}

def arguments(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat,
    +h1: Nat, +d2: Nat, +h2: Nat) ->
  {W.SetAt{0n,W.Mutable{r,0n,X.fields(t,a,b,n,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2)},W.BaseLocals{}} == Target.inputs(t,a,b,n,r,d0,h0,d1,h1,d2,h2) : W.Locals}:
  {==}

def Target.execution(p0, p1, p2, p3, record, data0, header0, data1, header1, data2, header2, m):
  +t = p0
  +a = p1
  +b = p2
  +n = p3
  +r = record
  +m = m
  +d0 = data0
  +h0 = header0
  +d1 = data1
  +h1 = header1
  +d2 = data2
  +h2 = header2
  %Equal.sym(S.Value,G.eval(Capture.tree(),Capture.inputs(t,a,b,n),S.Modulo{m}),I.whole(False{},S.Modulo{m},I.input(t,a,b,n)),
      Source.sourced(False{},Capture.tree(),{==},t,a,b,n,S.Modulo{m})) :
    {W.run_index(Target.code(),Target.inputs(t,a,b,n,r,d0,h0,d1,h1,d2,h2),m,t) == _ : S.Value}
  %arguments(t,a,b,n,r,d0,h0,d1,h1,d2,h2) :
    {W.run_index(Target.code(),_,m,t) == I.whole(False{},S.Modulo{m},I.input(t,a,b,n)) : S.Value}
  %same_code() : {W.run_index(_,W.SetAt{0n,W.Mutable{r,0n,X.fields(t,a,b,n,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2)},W.BaseLocals{}},m,t) ==
    I.whole(False{},S.Modulo{m},I.input(t,a,b,n)) : S.Value}
  Y.execution(t,a,b,n,r,X.Place{d0,X.Hashed{}},h0,d1,h1,d2,h2,W.Unknown{},m)
