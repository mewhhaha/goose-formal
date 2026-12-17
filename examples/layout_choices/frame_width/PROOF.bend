import Base
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./Safety.bend as Safety

def L.width(hit,cached,image,run,plain):
  match hit image run:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def Safety.total(hit,cached,image,run,plain):
  +hit = hit
  +cached = cached
  +image = image
  +run = run
  +plain = plain
  (S.Word{L.expected(hit,cached,image,run,plain)},L.width(hit,cached,image,run,plain))
