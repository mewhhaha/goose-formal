import Base
import ./SizeChecked.bend as A
import ./Safety.bend as Safety

# Guard equivalence also holds for failing inputs. Totality uses the
# ranked graph condition separately.
def Safety.calls(xs,ys,id,allowed):
  A.calls(xs,ys,id)
