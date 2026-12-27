import Base
import ./Capture.bend as C
import ./FlatScanAccepted.bend as A
import ./FlatScanArmChecked.bend as B
import ./FlatScanArmWrapped.bend as V
import ./FlatScanBadSize.bend as T
import ./FlatScanPlain.bend as P
import ./FlatScanPlainCases.bend as L
import ./FlatScanRule.bend as Z
import ./FlatScanSourceCases.bend as U
import ./FlatScanTranslate.bend as Y
import ./FlatScanWrapped.bend as W
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as H
import ./Model.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailRule.bend as K

def visited(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+zs: K.Rows(),
            row: A.Struct(K.Checked{},xs,ys,S.bits64(id)),sized: A.Size(K.Checked{},xs,ys,S.bits64(id),D.Class1{},zs),
            finished: A.Finished(K.Checked{},xs,zs,S.bits64(id))) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value} &
  {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  (((valid,fits),miss),eight,allowed) = row
  (actual,ok) = finished
  B.checked(xs,ys,zs,id,valid,fits,miss,eight,allowed,
    U.computed(K.Checked{},xs,ys,S.bits64(id),D.Class1{},zs,S.Exact{},{==},sized),actual,
    ok)

# For any successful reply of the checked flat rule, both readers
# return the same Boolean and the same complete updated record.
def checked(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,
            yes: {A.accepted(Z.run(K.Checked{},xs,ys,S.bits64(id))) == True{} : Bool}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value} &
  {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  U.checked(xs,ys,id,yes,+zs => row => sized => finished => visited(xs,ys,id,zs,row,sized,finished))

# No entry assumptions are needed to compare the exact readers.
def translation(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  Y.translation(xs,ys,id)

def impossible(+m: Nat,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,
               bad: {D.valid_key(S.Modulo{m},S.bits64(id)) == False{} : Bool}) ->
  {X.value(xs,Z.run(W.mode(m),xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  Empty.absurd(
    {X.value(xs,Z.run(W.mode(m),xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value},
    H.impossible(Equal.sym(Bool,True{},False{},bad)))

def failed(+m: Nat,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,row: A.Struct(W.mode(m),xs,ys,S.bits64(id)),
           bad: {X.classify(xs,ys,S.bits64(id),S.Modulo{m}) == D.Failed{} : D.Reply}) ->
  {X.value(xs,Z.run(W.mode(m),xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  (((valid,_),miss),eight,_) = row
  T.wrap(xs,ys,id,m,valid,miss,eight,bad)

def scanned(+m: Nat,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+zs: K.Rows(),
            row: A.Struct(W.mode(m),xs,ys,S.bits64(id)),sized: A.Size(W.mode(m),xs,ys,S.bits64(id),D.Class1{},zs)) ->
  {X.value(xs,Z.run(W.mode(m),xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  (((valid,_),miss),eight,_) = row
  V.scanned(xs,ys,zs,id,m,valid,miss,eight,
    U.computed(W.mode(m),xs,ys,S.bits64(id),D.Class1{},zs,S.Modulo{m},{==},sized))

# The wrapping rule tracks every result, including faults. All selected
# children receive the same modulus and the latest returned rows.
def wrapped(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat) ->
  {X.value(xs,Z.run(W.mode(m),xs,ys,S.bits64(id))) ==
    G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  +mode = W.mode(m)
  L.cases(
    {X.value(xs,Z.run(W.mode(m),xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value},
    S.Modulo{m},xs,ys,S.bits64(id),
    out => U.as_mode(mode,xs,ys,id,S.Modulo{m},{==},U.outside(mode,xs,ys,id,out)),
    valid => bad => impossible(m,xs,ys,id,bad),
    +v => key => stored => U.as_mode(mode,xs,ys,id,S.Modulo{m},{==},U.cached(mode,xs,ys,id,v,key,stored)),
    empty => fail => U.bypass(m,xs,ys,id,empty,fail),
    row => bad => failed(m,xs,ys,id,row,bad),
    +zs => +c => row => sized => neg => U.skipped(m,xs,ys,id,zs,c,row,sized,neg),
    +zs => row => sized => scanned(m,xs,ys,id,zs,row,sized))
