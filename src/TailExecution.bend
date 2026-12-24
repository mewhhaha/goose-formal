import Base
import ./Capture.bend as A
import ./Goose.bend as G
import ./Semantics.bend as S
import ./TailCall.bend as K
import ./TailRoot.bend as Source
import ./TailRule.bend as U
import ./TailWasm.bend as B
import ./Target.bend as T
import ./Wasm.bend as W

# Neither side is unfolded here as long as every term is spelled exactly
# as in its own theorem. The two names of the call mode meet on their own.
def named(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+m: Nat) ->
  {U.result(K.mode(m),xs,ys,S.bits64(i)) == U.result(U.Plain{S.Modulo{m}},xs,ys,S.bits64(i)) : S.Value}:
  {==}

def sourced(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+m: Nat) ->
  {U.result(U.Plain{S.Modulo{m}},xs,ys,S.bits64(i)) == G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m}) : S.Value}:
  +y = U.result(U.Plain{S.Modulo{m}},xs,ys,S.bits64(i))
  +z = G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m})
  Equal.sym(S.Value,z,y,Source.source(S.Modulo{m},xs,ys,i))

# The source and the compiled body are each proved equal to the same rule.
def execution(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.tail_query(T.code(),T.inputs(xs,ys,i,r,l,h,e,g),m,T.recursion(),T.queries(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m}) : S.Value}:
  +x = W.tail_query(T.code(),T.inputs(xs,ys,i,r,l,h,e,g),m,T.recursion(),T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs)
  +y = U.result(K.mode(m),xs,ys,S.bits64(i))
  +w = U.result(U.Plain{S.Modulo{m}},xs,ys,S.bits64(i))
  +z = G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,x,y,z,B.compiled(xs,ys,i,r,l,h,e,g,m),Equal.trans(S.Value,y,w,z,named(xs,ys,i,m),sourced(xs,ys,i,m)))
