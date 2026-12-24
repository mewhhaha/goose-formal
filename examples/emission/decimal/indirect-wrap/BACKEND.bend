import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalCaller.bend as Caller
import ./DecimalField.bend as D
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./PROOF.bend as User
import ./Parts.bend as J
import ./Refine.bend as F
import ./Semantics.bend as S
import ./Target.bend as Target
import ./TextRoom.bend as R
import ./Wasm.bend as W

# The texts are the prefix, the parameters and the arguments.
def texts(+prefix: List<&2,Nat>,+params: List<&2,Nat>,+args: List<&2,Nat>) -> List<&2,List<&2,Nat>>:
  [prefix,params,args]

# Every test of the free space, in the order of the run.
def tests() -> List<&2,R.Test>:
  [R.RoomFits{R.RoomOf{0n},R.RoomSum{R.RoomExactly{144n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}}},
   R.RoomFits{R.RoomOf{0n},R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}}},
   R.RoomFits{R.RoomOf{0n},R.RoomSum{R.RoomExactly{144n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}}},
   R.RoomFits{R.RoomOf{0n},R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}}},
   R.RoomFits{R.RoomOf{0n},R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}}},
   R.RoomEqual{R.RoomOf{0n},R.RoomOf{0n}},
   R.RoomFits{R.RoomOf{0n},R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}}},
   R.RoomBoth{R.RoomEqual{R.RoomOf{0n},R.RoomOf{0n}},R.RoomBoth{R.RoomEqual{R.RoomOf{0n},R.RoomOf{0n}},R.RoomFits{R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}},R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}}}}},
   R.RoomFits{R.RoomOf{1n},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomOf{1n},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomOf{1n},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomOf{1n},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomOf{1n},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomEqual{R.RoomOf{1n},R.RoomOf{1n}},
   R.RoomFits{R.RoomOf{1n},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomExactly{1n},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomSum{R.RoomOf{1n},R.RoomExactly{1n}},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomExactly{1n},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomSum{R.RoomOf{1n},R.RoomExactly{1n}},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomSum{R.RoomOf{1n},R.RoomExactly{1n}},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomBoth{R.RoomEqual{R.RoomOf{1n},R.RoomOf{1n}},R.RoomFits{R.RoomSum{R.RoomOf{1n},R.RoomExactly{1n}},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}}},
   R.RoomFits{R.RoomOf{0n},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomSum{R.RoomSum{R.RoomOf{1n},R.RoomExactly{1n}},R.RoomOf{0n}},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomOf{0n},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomSum{R.RoomSum{R.RoomOf{1n},R.RoomExactly{1n}},R.RoomOf{0n}},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomSum{R.RoomSum{R.RoomOf{1n},R.RoomExactly{1n}},R.RoomOf{0n}},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomEqual{R.RoomOf{0n},R.RoomOf{0n}},
   R.RoomBoth{R.RoomEqual{R.RoomSum{R.RoomOf{1n},R.RoomExactly{1n}},R.RoomWhole{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}}}},R.RoomFits{R.RoomSum{R.RoomSum{R.RoomOf{1n},R.RoomExactly{1n}},R.RoomOf{0n}},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}}},
   R.RoomFits{R.RoomExactly{6n},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{1n},R.RoomExactly{1n}},R.RoomOf{0n}},R.RoomExactly{6n}},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomExactly{6n},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{1n},R.RoomExactly{1n}},R.RoomOf{0n}},R.RoomExactly{6n}},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{1n},R.RoomExactly{1n}},R.RoomOf{0n}},R.RoomExactly{6n}},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}},
   R.RoomBoth{R.RoomEqual{R.RoomSum{R.RoomSum{R.RoomOf{1n},R.RoomExactly{1n}},R.RoomOf{0n}},R.RoomWhole{R.JoinedText{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}},R.GivenText{0n}}}},R.RoomFits{R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{1n},R.RoomExactly{1n}},R.RoomOf{0n}},R.RoomExactly{6n}},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}}},
   R.RoomBoth{R.RoomEqual{R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{1n},R.RoomExactly{1n}},R.RoomOf{0n}},R.RoomExactly{6n}},R.RoomWhole{R.JoinedText{R.JoinedText{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}},R.GivenText{0n}},R.FixedText{[118n,97n,108n,117n,101n,95n]}}}},R.RoomBoth{R.RoomEqual{R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{1n},R.RoomExactly{1n}},R.RoomOf{0n}},R.RoomExactly{6n}},R.RoomWhole{R.JoinedText{R.JoinedText{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}},R.GivenText{0n}},R.FixedText{[118n,97n,108n,117n,101n,95n]}}}},R.RoomFits{R.RoomSum{R.RoomWhole{R.JoinedText{R.JoinedText{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}},R.GivenText{0n}},R.FixedText{[118n,97n,108n,117n,101n,95n]}}},R.RoomExactly{64n}},R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}}}}},
   R.RoomFits{R.RoomOf{2n},R.RoomLeft{R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}},R.RoomSum{R.RoomWhole{R.JoinedText{R.JoinedText{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}},R.GivenText{0n}},R.FixedText{[118n,97n,108n,117n,101n,95n]}}},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomOf{2n},R.RoomLeft{R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}},R.RoomSum{R.RoomWhole{R.JoinedText{R.JoinedText{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}},R.GivenText{0n}},R.FixedText{[118n,97n,108n,117n,101n,95n]}}},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomOf{2n},R.RoomLeft{R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}},R.RoomSum{R.RoomWhole{R.JoinedText{R.JoinedText{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}},R.GivenText{0n}},R.FixedText{[118n,97n,108n,117n,101n,95n]}}},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomOf{2n},R.RoomLeft{R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}},R.RoomSum{R.RoomWhole{R.JoinedText{R.JoinedText{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}},R.GivenText{0n}},R.FixedText{[118n,97n,108n,117n,101n,95n]}}},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomOf{2n},R.RoomLeft{R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}},R.RoomSum{R.RoomWhole{R.JoinedText{R.JoinedText{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}},R.GivenText{0n}},R.FixedText{[118n,97n,108n,117n,101n,95n]}}},R.RoomExactly{64n}}}},
   R.RoomEqual{R.RoomOf{2n},R.RoomOf{2n}},
   R.RoomFits{R.RoomOf{2n},R.RoomLeft{R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}},R.RoomSum{R.RoomWhole{R.JoinedText{R.JoinedText{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}},R.GivenText{0n}},R.FixedText{[118n,97n,108n,117n,101n,95n]}}},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomExactly{1n},R.RoomLeft{R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}},R.RoomSum{R.RoomWhole{R.JoinedText{R.JoinedText{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}},R.GivenText{0n}},R.FixedText{[118n,97n,108n,117n,101n,95n]}}},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomSum{R.RoomOf{2n},R.RoomExactly{1n}},R.RoomLeft{R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}},R.RoomSum{R.RoomWhole{R.JoinedText{R.JoinedText{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}},R.GivenText{0n}},R.FixedText{[118n,97n,108n,117n,101n,95n]}}},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomExactly{1n},R.RoomLeft{R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}},R.RoomSum{R.RoomWhole{R.JoinedText{R.JoinedText{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}},R.GivenText{0n}},R.FixedText{[118n,97n,108n,117n,101n,95n]}}},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomSum{R.RoomOf{2n},R.RoomExactly{1n}},R.RoomLeft{R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}},R.RoomSum{R.RoomWhole{R.JoinedText{R.JoinedText{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}},R.GivenText{0n}},R.FixedText{[118n,97n,108n,117n,101n,95n]}}},R.RoomExactly{64n}}}},
   R.RoomFits{R.RoomSum{R.RoomOf{2n},R.RoomExactly{1n}},R.RoomLeft{R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}},R.RoomSum{R.RoomWhole{R.JoinedText{R.JoinedText{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}},R.GivenText{0n}},R.FixedText{[118n,97n,108n,117n,101n,95n]}}},R.RoomExactly{64n}}}},
   R.RoomBoth{R.RoomEqual{R.RoomOf{2n},R.RoomOf{2n}},R.RoomFits{R.RoomSum{R.RoomOf{2n},R.RoomExactly{1n}},R.RoomLeft{R.RoomLeft{R.RoomSum{R.RoomExactly{136n},R.RoomSum{R.RoomSum{R.RoomSum{R.RoomOf{0n},R.RoomOf{1n}},R.RoomOf{0n}},R.RoomOf{2n}}},R.RoomSum{R.RoomOf{0n},R.RoomExactly{64n}}},R.RoomSum{R.RoomWhole{R.JoinedText{R.JoinedText{R.JoinedText{R.GivenText{1n},R.FixedText{[32n]}},R.GivenText{0n}},R.FixedText{[118n,97n,108n,117n,101n,95n]}}},R.RoomExactly{64n}}}}}]

def last() -> List<&2,R.Test>:
  +width : R.Size = R.RoomSum{R.RoomOf{2n},R.RoomExactly{1n}}
  +whole : R.Size = R.RoomWhole{R.JoinedText{R.GivenText{2n},R.FixedText{[10n]}}}
  [R.RoomBoth{R.RoomEqual{width,whole},R.RoomEqual{width,whole}}]

# The text between the numbers, joined in the order of the calls.
def between(+prefix: List<&2,Nat>,+params: List<&2,Nat>) -> List<&2,Nat>:
  S.concat(S.concat(S.concat(params,[32n]),prefix),L.value())

# The two numbers, each with the text since the number before it.
def calls(+prefix: List<&2,Nat>,+x: Nat,+params: List<&2,Nat>,+header: Nat) -> D.Calls:
  D.Pending{B.low(64n,x),header,between(prefix,params),
    D.Pending{B.low(64n,x),header,S.concat(L.define(),prefix),D.NoneLeft{}}}

def ended(+xs: List<&2,Nat>,+prefix: List<&2,Nat>,+x: Nat,+params: List<&2,Nat>,+args: List<&2,Nat>,
          +h: Nat,+p1: Nat,+p2: Nat,+p3: Nat,+i0: Nat,+i1: Nat,+i2: Nat,+i3: Nat,+m: Nat) -> W.Ended:
  +ls = Target.inputs(xs,prefix,x,params,args,h,p1,p2,p3,i0,i1,i2,i3)
  W.buffer_ended(Target.code(),W.get(ls,0n),ls,m)

def finish(+prefix: List<&2,Nat>,+x: Nat,+params: List<&2,Nat>,+args: List<&2,Nat>,+h: Nat,+rest: S.Value) -> W.Ended:
  W.Ended{D.slots(Target.writer0(),calls(prefix,x,params,h)),rest}

def ran(+xs: List<&2,Nat>,+prefix: List<&2,Nat>,+x: Nat,+params: List<&2,Nat>,+args: List<&2,Nat>,
        +h: Nat,+p1: Nat,+p2: Nat,+p3: Nat,+i0: Nat,+i1: Nat,+i2: Nat,+i3: Nat,+m: Nat) ->
  {ended(xs,prefix,x,params,args,h,p1,p2,p3,i0,i1,i2,i3,m) ==
   R.guarded(tests(),texts(prefix,params,args),
     finish(prefix,x,params,args,h,R.checked(last(),texts(prefix,params,args),P.result(Nil{},S.concat(args,[10n]))))) : W.Ended}:
  {==}

# The field has room for every append.
def settled(+prefix: List<&2,Nat>,+x: Nat,+params: List<&2,Nat>,+args: List<&2,Nat>,+h: Nat) ->
  {R.guarded(tests(),texts(prefix,params,args),
     finish(prefix,x,params,args,h,R.checked(last(),texts(prefix,params,args),P.result(Nil{},S.concat(args,[10n]))))) ==
   finish(prefix,x,params,args,h,P.result(Nil{},S.concat(args,[10n]))) : W.Ended}:
  +given = texts(prefix,params,args)
  +rest = P.result(Nil{},S.concat(args,[10n]))
  %R.through(last(),given,rest,{==}) :
    {R.guarded(tests(),given,finish(prefix,x,params,args,h,R.checked(last(),given,rest))) == finish(prefix,x,params,args,h,_) : W.Ended}
  R.reached(tests(),given,finish(prefix,x,params,args,h,R.checked(last(),given,rest)),{==})

def meaning(+prefix: List<&2,Nat>,+x: Nat,+params: List<&2,Nat>,+args: List<&2,Nat>,+h: Nat) ->
  {S.concat(D.text(calls(prefix,x,params,h)),S.concat(args,[10n])) ==
   L.line(prefix,S.signed_digits(B.low(64n,x)),params,args) : List<&2,Nat>}:
  +v = B.low(64n,x)
  +word = S.signed_digits(v)
  +rest = S.concat(args,[10n])
  +goal = L.line(prefix,word,params,args)
  +middle = between(prefix,params)
  +more = S.concat(word,rest)
  +made = S.concat(S.concat(L.define(),prefix),S.concat(word,S.concat(middle,more)))
  %Equal.sym(List<&2,Nat>,S.concat(D.text(calls(prefix,x,params,h)),rest),
     P.text(D.ordered(calls(prefix,x,params,h),P.ClosingBytes{rest})),D.in_order(calls(prefix,x,params,h),P.ClosingBytes{rest})) :
    {_ == goal : List<&2,Nat>}
  %Equal.sym(Nat,B.low(64n,v),v,P.masked(64n,x)) :
    {S.concat(S.concat(L.define(),prefix),S.concat(S.signed_digits(_),S.concat(middle,S.concat(S.signed_digits(_),rest)))) ==
     goal : List<&2,Nat>}
  %J.assoc(params,[32n],S.concat(prefix,S.concat(L.value(),more))) :
    {made == S.concat(L.define(),S.concat(prefix,S.concat(word,_))) : List<&2,Nat>}
  %J.assoc(S.concat(params,[32n]),prefix,S.concat(L.value(),more)) :
    {made == S.concat(L.define(),S.concat(prefix,S.concat(word,_))) : List<&2,Nat>}
  %J.assoc(S.concat(S.concat(params,[32n]),prefix),L.value(),more) :
    {made == S.concat(L.define(),S.concat(prefix,S.concat(word,_))) : List<&2,Nat>}
  {==}

def Target.execution(xs,prefix,x,params,args,h,p1,p2,p3,i0,i1,i2,i3,m):
  +xs = xs
  +prefix = prefix
  +x = x
  +params = params
  +args = args
  +h = h
  +p1 = p1
  +p2 = p2
  +p3 = p3
  +i0 = i0
  +i1 = i1
  +i2 = i2
  +i3 = i3
  +m = m
  +rest = S.concat(args,[10n])
  +given = texts(prefix,params,args)
  +answer : S.Atom = S.Buffer{xs,L.line(prefix,S.signed_digits(B.low(64n,x)),params,args)}
  +source = G.eval(C.tree(),C.inputs(xs,prefix,x,params,args),S.Modulo{m})
  +end = ended(xs,prefix,x,params,args,h,p1,p2,p3,i0,i1,i2,i3,m)
  +done = finish(prefix,x,params,args,h,P.result(Nil{},rest))
  %Equal.sym(S.Value,source,S.Good{answer},
     F.returned(C.tree(),C.inputs(xs,prefix,x,params,args),m,answer,
       Equal.trans(S.Value,G.eval(C.tree(),C.inputs(xs,prefix,x,params,args),S.Exact{}),Model.run(xs,prefix,x,params,args),S.Good{answer},
         Equal.sym(S.Value,Model.run(xs,prefix,x,params,args),G.eval(C.tree(),C.inputs(xs,prefix,x,params,args),S.Exact{}),
           User.translation(xs,prefix,x,params,args)),
         L.emit(xs,prefix,x,params,args)))) :
    {W.field_result_of(end,xs,m) == _ : S.Value}
  %meaning(prefix,x,params,args,h) : {W.field_result_of(end,xs,m) == P.result(xs,_) : S.Value}
  D.finished(end,calls(prefix,x,params,h),Target.writer0(),rest,xs,m,
    Equal.trans(W.Ended,end,R.guarded(tests(),given,finish(prefix,x,params,args,h,R.checked(last(),given,P.result(Nil{},rest)))),done,
      ran(xs,prefix,x,params,args,h,p1,p2,p3,i0,i1,i2,i3,m),settled(prefix,x,params,args,h)),
    Caller.written(calls(prefix,x,params,h),m))
