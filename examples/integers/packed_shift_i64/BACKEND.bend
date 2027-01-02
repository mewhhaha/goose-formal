import Base
import ./Target.bend as Target

# Keep the input symbolic. Evaluating 1 << 59 as a unary natural
# before applying the word mask would expand a very large numeral.
def Target.execution(a,m):
  {==}
