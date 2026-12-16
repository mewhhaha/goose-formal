import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def label(kind: Nat) -> S.Value:
  match kind:
    case 0n: # an integer
      S.view([97n,110n,32n,105n,110n,116n,101n,103n,101n,114n])
    case 1n: # an integer
      S.view([97n,110n,32n,105n,110n,116n,101n,103n,101n,114n])
    case 2n: # a float
      S.view([97n,32n,102n,108n,111n,97n,116n])
    case 3n: # a bool
      S.view([97n,32n,98n,111n,111n,108n])
    case 4n: # a string
      S.view([97n,32n,115n,116n,114n,105n,110n,103n])
    case 5n+rest: # an integer
      S.view([97n,110n,32n,105n,110n,116n,101n,103n,101n,114n])

law exact_text:
  for +kind: Nat
  {Model.run(kind) == label(kind) : S.Value}
