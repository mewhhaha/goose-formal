import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Refine.bend as F
import ./Semantics.bend as S
import ./Target.bend as Target
import ./TextRoom.bend as R
import ./Wasm.bend as W

# Every test of the free space, in the order of the run. Text 0 is the name.
def tests() -> List<&2,R.Test>:
  [R.RoomFits{R.RoomOf{0n},R.RoomSum{R.RoomExactly{18n},R.RoomOf{0n}}},
   R.RoomFits{R.RoomOf{0n},R.RoomSum{R.RoomExactly{2n},R.RoomOf{0n}}},
   R.RoomFits{R.RoomOf{0n},R.RoomSum{R.RoomExactly{18n},R.RoomOf{0n}}},
   R.RoomFits{R.RoomOf{0n},R.RoomSum{R.RoomExactly{2n},R.RoomOf{0n}}},
   R.RoomFits{R.RoomOf{0n},R.RoomSum{R.RoomExactly{2n},R.RoomOf{0n}}},
   R.RoomEqual{R.RoomOf{0n},R.RoomOf{0n}},
   R.RoomFits{R.RoomOf{0n},R.RoomSum{R.RoomExactly{2n},R.RoomOf{0n}}},
   R.RoomFits{R.RoomSum{R.RoomOf{0n},R.RoomExactly{2n}},R.RoomSum{R.RoomExactly{2n},R.RoomOf{0n}}},
   R.RoomFits{R.RoomSum{R.RoomOf{0n},R.RoomExactly{2n}},R.RoomSum{R.RoomExactly{2n},R.RoomOf{0n}}},
   R.RoomFits{R.RoomSum{R.RoomOf{0n},R.RoomExactly{2n}},R.RoomSum{R.RoomExactly{2n},R.RoomOf{0n}}},
   R.RoomBoth{R.RoomEqual{R.RoomOf{0n},R.RoomOf{0n}},R.RoomFits{R.RoomSum{R.RoomOf{0n},R.RoomExactly{2n}},R.RoomSum{R.RoomExactly{2n},R.RoomOf{0n}}}},
   R.RoomBoth{R.RoomEqual{R.RoomSum{R.RoomOf{0n},R.RoomExactly{2n}},R.RoomWhole{R.JoinedText{R.GivenText{0n},R.FixedText{[96n,63n]}}}},R.RoomEqual{R.RoomSum{R.RoomOf{0n},R.RoomExactly{2n}},R.RoomWhole{R.JoinedText{R.GivenText{0n},R.FixedText{[96n,63n]}}}}}]

def ran(+xs: List<&2,Nat>,+name: List<&2,Nat>,+ptr: Nat,+src: Nat,+i0: Nat,+i1: Nat,+m: Nat) ->
  {W.run(Target.code(),Target.inputs(xs,name,ptr,src,i0,i1),m) ==
   R.checked(tests(),[name],S.Good{S.Buffer{xs,S.concat(L.question(),S.concat(name,[96n,63n]))}}) : S.Value}:
  {==}

def Target.execution(xs,name,ptr,src,i0,i1,m):
  +xs = xs
  +name = name
  +ptr = ptr
  +src = src
  +i0 = i0
  +i1 = i1
  +m = m
  +answer : S.Atom = S.Buffer{xs,S.concat(L.question(),S.concat(name,[96n,63n]))}
  +source = G.eval(C.tree(),C.inputs(xs,name),S.Modulo{m})
  +run = W.run(Target.code(),Target.inputs(xs,name,ptr,src,i0,i1),m)
  %Equal.sym(S.Value,source,S.Good{answer},F.returned(C.tree(),C.inputs(xs,name),m,answer,L.emit(xs,name))) :
    {run == _ : S.Value}
  Equal.trans(S.Value,run,R.checked(tests(),[name],S.Good{answer}),S.Good{answer},ran(xs,name,ptr,src,i0,i1,m),
    R.through(tests(),[name],S.Good{answer},{==}))
