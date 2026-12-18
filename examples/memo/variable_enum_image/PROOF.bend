import Base
import ./Goose.bend as G
import ./Capture.bend as C
import ./Semantics.bend as S
import ./Model.bend as M
import ./EnumImageSource.bend as Z
import ./EnumImageTotal.bend as E
import ./ImageTypeTotal.bend as T
import ./LAWS.bend as L
import ./Safety.bend as Safety

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  Z.translation(xs,ys,id)

def L.image(xs,ys,id):
  Z.classified(xs,ys,id)

def L.outside(xs,ys,id,out):
  +ys = ys
  +id = id
  E.selected(xs,ys,id,False{},E.outside(ys,S.bits64(id),out))

def L.skipped(xs,ys,id,admitted,inside,test):
  +ys = ys
  +id = id
  E.selected(xs,ys,id,False{},E.tag(ys,S.bits64(id),False{},admitted,inside,test))

def L.forwarded(xs,ys,id,admitted,inside,test):
  +ys = ys
  +id = id
  E.selected(xs,ys,id,True{},E.tag(ys,S.bits64(id),True{},admitted,inside,test))

def L.succeeds(xs,ys,id,ok):
  E.total(xs,ys,id,ok)

def Safety.total(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  T.answer(xs,M.run(xs,ys,id),L.succeeds(xs,ys,id,ok))

def Safety.satisfiable():
  ([],[[3n]],0n,{==})
