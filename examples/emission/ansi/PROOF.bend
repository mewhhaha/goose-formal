import Base
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def valid(+n: Nat) -> {True{} == Nat.is_eq(n,n) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      valid(i)

def finish(block: S.Value) -> S.Value:
  S.bind(block,+v => S.bind(S.apply(~S.push,v,S.word(109n)),+w => w))

def source(ok: Bool, xs: List<&2,Nat>, code: List<&2,Nat>) -> S.Value:
  finish(S.within(ok,S.Good{S.Buffer{xs,27n <> 91n <> code}}))

def L.emit(xs,color,code):
  match color:
    case False{}:
      {==}
    case True{}:
      +xs = xs
      +code = code
      %valid(S.count(code)) :
        {source(_,xs,code) == S.Good{S.Buffer{xs,L.suffix(True{},code)}} : S.Value}
      {==}

def Safety.total(xs,color,code):
  +xs = xs
  +color = color
  +code = code
  (S.Buffer{xs,L.suffix(color,code)},L.emit(xs,color,code))
