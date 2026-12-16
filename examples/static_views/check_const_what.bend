import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def label(assertion: Bool) -> S.Value:
  match assertion:
    case False{}: # const if condition
      S.view([99n,111n,110n,115n,116n,32n,105n,102n,32n,99n,111n,110n,100n,105n,116n,105n,111n,110n])
    case True{}: # const assert condition
      S.view([99n,111n,110n,115n,116n,32n,97n,115n,115n,101n,114n,116n,32n,99n,111n,110n,100n,105n,116n,105n,111n,110n])

law exact_text:
  for +assertion: Bool
  {Model.run(assertion) == label(assertion) : S.Value}
