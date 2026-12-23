import Base
import ./LAWS.bend as L

def L.total(last,full,more,scale,extra):
  match full extra:
    case _ True{}: {==}
    case True{} False{}: {==}
    case False{} False{}: {==}
