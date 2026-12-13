import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Slices.bend as V
import ./Scan.bend as N
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def Laws.consume(data, pos, width):
  %Equal.sym(S.Value, Model.callee0(S.view(data), S.word(pos), S.word(width)),
    S.Good{N.expected(data, pos, width)}, N.read(data, pos, width)) :
    {V.consume(S.cursor(data, pos), S.word(width), _) == S.Good{Laws.expected(data, pos, width)} : S.Value}
  V.finish(data, pos, width, N.length(data, pos, width), V.fits(S.count(data), pos, width), {==})

def Safety.total(data, pos, width):
  (Laws.expected(data, pos, width), Laws.consume(data, pos, width))
