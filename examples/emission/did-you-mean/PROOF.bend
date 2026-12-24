import Base
import ./Parts.bend as P
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def source(ok: Bool, xs: List<&2,Nat>, name: List<&2,Nat>) -> S.Value:
  S.bind(S.within(ok,S.Good{S.Buffer{xs,S.concat(L.question(),name)}}),+v =>
    S.bind(S.apply(~S.splice,v,S.view([96n,63n])),+w => w))

def L.emit(xs,name):
  +xs = xs
  +name = name
  %P.valid(S.count(name)) :
    {source(_,xs,name) == S.Good{S.Buffer{xs,S.concat(L.question(),S.concat(name,[96n,63n]))}} : S.Value}
  {==}

def Safety.total(xs,name):
  +xs = xs
  +name = name
  (S.Buffer{xs,S.concat(L.question(),S.concat(name,[96n,63n]))},L.emit(xs,name))
