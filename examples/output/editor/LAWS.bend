import Base
import ./Semantics.bend as S
import ./Model.bend as M

# The complete diagnostic precedes the status, including the prefix
# and trailing newline proved for driver_error.
def message() -> S.Value:
  S.view([101n,100n,105n,116n,111n,114n,32n,116n,111n,111n,108n,115n,32n,
          114n,101n,113n,117n,105n,114n,101n,32n,116n,104n,101n,32n,110n,
          97n,116n,105n,118n,101n,32n,99n,111n,109n,112n,105n,108n,101n,
          114n])

law diagnostic_status:
  {M.run() == S.apply(~S.pair,M.callee0(message()),S.word(2n)) : S.Value}
