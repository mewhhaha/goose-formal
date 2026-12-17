import Base
import ./Semantics.bend as S
import ./Token.bend as T
import ./TokenWindow.bend as X
import ./Window.bend as V
import ./Model.bend as Model

def physics() -> List<&2,Nat>:
  [112n,104n,121n,115n,105n,99n,115n]

def gfx() -> List<&2,Nat>:
  [103n,102n,120n]

def audio() -> List<&2,Nat>:
  [97n,117n,100n,105n,111n]

def ui() -> List<&2,Nat>:
  [117n,105n]

def member(+a: V.Range) -> Bool:
  Bool.or(Bool.or(Bool.or(V.same(a,V.whole(physics())),V.same(a,V.whole(gfx()))),
                          V.same(a,V.whole(audio()))),V.same(a,V.whole(ui())))

def answer(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  S.within(T.valid(data,rows,id),S.bit(member(X.selected(data,rows,id))))

# A missing token denotes empty text. An existing row with a broken
# span faults before any later alternative can be tried.
law names:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(data,rows,id) == S.predicate(answer(data,rows,id)) : Maybe<&2,Bool>}
