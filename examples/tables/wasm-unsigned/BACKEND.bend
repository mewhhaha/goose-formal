import Base
import ./Semantics.bend as S
import ./Tables.bend as T
import ./UnsignedQuery.bend as U
import ./Target.bend as Target

# At -O0 both type-kind calls survive. The optimized code inlines
# both and skips the final unsigned check after the signed guard.
def Target.execution(xs,id,record,data,header,m):
  U.compiled(xs,id,T.checks(Target.code()),T.helper_checks(Target.code()),S.Modulo{m})
