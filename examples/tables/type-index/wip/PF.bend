import Base
import ./Semantics.bend as S
import ./Target.bend as Target
import ./TypeIndexMachine.bend as X
import ./Wasm.bend as W

def row(+j: Nat, +k: Nat, +a: List<&2,List<&2,Nat>>, +x: Nat, +d1: Nat, +h1: Nat, +tail: W.Locals, +m: Nat) ->
  {W.index_fill_turn(1n+j,X.copy(Target.code()),19n,X.copying(k,X.sized(x,X.wiped(a,x,d1,h1,tail))),68n,16n,X.frame(),X.filler(),m) == W.IndexRow{[S.Ones{64n},S.Ones{64n}]} : W.IndexFill}:
  {==}

# Keep the cells opaque. Unfolding -1 would build 2^64 - 1.
def onward(+j: Nat, +cells: List<&2,S.Cell>, +step: W.IndexFill, +later: S.Value,
           one: {step == W.IndexRow{cells} : W.IndexFill}, rest: {later == S.table(S.repeated_cells(j,cells)) : S.Value}) ->
  {W.index_fill_next(step,later) == S.table(S.repeated_cells(1n+j,cells)) : S.Value}:
  %Equal.sym(W.IndexFill,step,W.IndexRow{cells},one) : {W.index_fill_next(_,later) == S.table(S.repeated_cells(1n+j,cells)) : S.Value}
  %Equal.sym(S.Value,later,S.table(S.repeated_cells(j,cells)),rest) :
    {W.index_fill_next(W.IndexRow{cells},_) == S.table(S.repeated_cells(1n+j,cells)) : S.Value}
  {==}

def fill(left: Nat, +k: Nat, +a: List<&2,List<&2,Nat>>, +x: Nat, +d1: Nat, +h1: Nat, +tail: W.Locals, +m: Nat, +cells: List<&2,S.Cell>,
         +same: {W.IndexRow{[S.Ones{64n},S.Ones{64n}]} == W.IndexRow{cells} : W.IndexFill}) ->
  {X.filled(left,Target.code(),k,X.sized(x,X.wiped(a,x,d1,h1,tail)),m) == S.table(S.repeated_cells(left,cells)) : S.Value}:
  match left:
    case 0n: {==}
    case 1n+j:
      +j = j
      +step = W.index_fill_turn(1n+j,X.copy(Target.code()),19n,X.copying(k,X.sized(x,X.wiped(a,x,d1,h1,tail))),68n,16n,X.frame(),X.filler(),m)
      onward(j,cells,step,X.filled(j,Target.code(),k,X.sized(x,X.wiped(a,x,d1,h1,tail)),m),
        Equal.trans(W.IndexFill,step,W.IndexRow{[S.Ones{64n},S.Ones{64n}]},W.IndexRow{cells},row(j,k,a,x,d1,h1,tail,m),same),fill(j,k,a,x,d1,h1,tail,m,cells,same))
