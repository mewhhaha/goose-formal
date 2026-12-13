import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./MaskWrite.bend as M
import ./LAWS.bend as L
import ./Write.bend as W
import ./Endian.bend as E
import ./Safety.bend as Safety

def L.append_bytes(xs,x):
  M.correct(L.wide(),xs,x)

def L.read_back(xs,x):
  +xs = xs
  +x = x
  %Equal.sym(S.Value,Model.run(xs,x),W.written(L.width(),True{},xs,x),L.append_bytes(xs,x)) :
    {W.readback(L.width(),True{},S.count(xs),_) == S.Good{E.answer(True{},W.payload(L.width(),x))} : S.Value}
  W.roundtrip(L.width(),True{},xs,x)

def Safety.total(xs,x):
  +xs = xs
  +x = x
  (S.Buffer{xs,W.digits(L.width(),x)},L.append_bytes(xs,x))

def L.recover_input(xs,x,fits):
  +xs = xs
  +x = x
  %W.in_range(L.width(),x,fits) :
    {W.readback(L.width(),True{},S.count(xs),Model.run(xs,x)) == S.Good{E.answer(True{},_)} : S.Value}
  L.read_back(xs,x)
