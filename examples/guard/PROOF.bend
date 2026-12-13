import Base
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def Laws.identity(flag):
  match flag:
    case True{}:
      {==}
    case False{}:
      {==}
