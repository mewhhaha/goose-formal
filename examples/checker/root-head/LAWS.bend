import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./RootNumber.bend as N

# A nonnegative key names a node. A negative key encodes a symbol
# as -1-index. Check the signed table length before widening a head.
def lookup(+rows: List<&2,List<&2,Nat>>, +i: Nat) -> S.Atom:
  +n = S.rows(rows)
  +value = S.cell(S.row_at(rows,i),0n)
  Bool.pick(S.Atom,Bool.and(Bool.not(Z.high(63n,n)),Nat.is_lt(i,n)),
    S.Word{B.extend(31n,32n,value)},S.Limit{True{},0n})

law root:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +value: Nat
  for allowed: {G.eval(Req.entry(),C.inputs(xs,ys,value),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,ys,value) == S.Good{Bool.pick(S.Atom,Z.high(63n,S.bits64(value)),lookup(ys,N.index(63n,value)),lookup(xs,S.bits64(value)))} : S.Value}

# Modulo arithmetic also describes the Wasm result at the signed
# minimum, where the source's intermediate negation overflows.
law wrapped:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +value: Nat
  for +m: Nat
  {M.run(xs,ys,value) == S.choose(G.eval(Req.entry(),C.inputs(xs,ys,value),S.Exact{}),
    G.eval(C.tree(),C.inputs(xs,ys,value),S.Modulo{m}),S.Fault{}) : S.Value} &
  {G.eval(C.tree(),C.inputs(xs,ys,value),S.Modulo{m}) ==
   S.Good{Bool.pick(S.Atom,Z.high(63n,S.bits64(value)),lookup(ys,N.index(63n,value)),lookup(xs,S.bits64(value)))} : S.Value}
