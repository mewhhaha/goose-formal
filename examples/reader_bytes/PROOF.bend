import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Slices.bend as V
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def Laws.consume(data, pos, size):
  %Equal.sym(S.Value, Model.callee0(S.view(data), S.word(pos), S.word(size)),
    S.Good{V.expected(data, pos, size)}, V.read(data, pos, size)) :
    {V.consume(S.cursor(data, pos), S.word(size), _) == S.Good{Laws.expected(data, pos, size)} : S.Value}
  V.finish(data, pos, size, size, V.fits(S.count(data), pos, size), {==})

def Safety.total(data, pos, size):
  (Laws.expected(data, pos, size), Laws.consume(data, pos, size))
