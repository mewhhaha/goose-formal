import Base
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.region(image,array,fixed,variable,limited):
  match image array fixed variable limited:
    case True{} _ _ _ _: {==}
    case False{} False{} _ _ _: {==}
    case False{} True{} True{} _ _: {==}
    case False{} True{} False{} True{} _: {==}
    case False{} True{} False{} False{} True{}: {==}
    case False{} True{} False{} False{} False{}: {==}

def Safety.total(image,array,fixed,variable,limited):
  +image = image
  +array = array
  +fixed = fixed
  +variable = variable
  +limited = limited
  (L.expected(image,array,fixed,variable,limited),L.region(image,array,fixed,variable,limited))
