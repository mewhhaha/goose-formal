import Base
import ./Capture.bend as A
import ./ComponentRoot.bend as Source
import ./ComponentWasm.bend as B
import ./Goose.bend as G
import ./Semantics.bend as S
import ./TailCall.bend as K
import ./TailRule.bend as U
import ./Target.bend as T
import ./Wasm.bend as W

# As in FrameExecution, both sides stay folded and the two names of the
# call mode meet on their own.
def named(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+m: Nat) ->
  {Source.result(K.mode(m),xs,ys,S.bits64(i)) == Source.result(U.Plain{S.Modulo{m}},xs,ys,S.bits64(i)) : S.Value}:
  {==}

def sourced(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+m: Nat) ->
  {Source.result(U.Plain{S.Modulo{m}},xs,ys,S.bits64(i)) == G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m}) : S.Value}:
  +y = Source.result(U.Plain{S.Modulo{m}},xs,ys,S.bits64(i))
  +z = G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m})
  Equal.sym(S.Value,z,y,Source.source(S.Modulo{m},xs,ys,i))

# The source and the compiled body are each proved equal to the same rule.
def execution(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.enter_pair(T.code(),T.inputs(xs,ys,i,r,l,h,e,g),m,T.cc_frame_size_index(),T.helper(),T.cc_frame_size_body(),T.code(),T.queries(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m}) : S.Value}:
  +x = W.enter_pair(T.code(),T.inputs(xs,ys,i,r,l,h,e,g),m,T.cc_frame_size_index(),T.helper(),T.cc_frame_size_body(),T.code(),T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs)
  +y = Source.result(K.mode(m),xs,ys,S.bits64(i))
  +w = Source.result(U.Plain{S.Modulo{m}},xs,ys,S.bits64(i))
  +z = G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,x,y,z,B.compiled(xs,ys,i,r,l,h,e,g,m),Equal.trans(S.Value,y,w,z,named(xs,ys,i,m),sourced(xs,ys,i,m)))

# The law calls the query and its body by number.
def numbered(+t: W.Immediate,+q: W.Code,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,
             index: {T.cc_frame_size_index() == t : W.Immediate},body: {T.cc_frame_size_body() == q : W.Code}) ->
  {W.enter_pair(T.code(),T.inputs(xs,ys,i,r,l,h,e,g),m,t,T.helper(),q,T.code(),T.queries(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m}) : S.Value}:
  %index : {W.enter_pair(T.code(),T.inputs(xs,ys,i,r,l,h,e,g),m,_,T.helper(),q,T.code(),T.queries(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m}) : S.Value}
  %body : {W.enter_pair(T.code(),T.inputs(xs,ys,i,r,l,h,e,g),m,T.cc_frame_size_index(),T.helper(),_,T.code(),T.queries(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m}) : S.Value}
  execution(xs,ys,i,r,l,h,e,g,m)
