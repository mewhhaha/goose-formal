import Base
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Model.bend as Model

type Rule is Data:
  Rename{dispatch: List<&2,Nat>, range: List<&2,Nat>}

# The accepted names and exact replacements, in source order.
def rules() -> List<&2,Rule>:
  [# gp_parse_dispatch -> gp_parse_range
   Rename{[103n,112n,95n,112n,97n,114n,115n,101n,95n,100n,105n,115n,112n,97n,116n,99n,104n],
          [103n,112n,95n,112n,97n,114n,115n,101n,95n,114n,97n,110n,103n,101n]},
   # gp_parse_spmd_dispatch -> gp_parse_spmd_range
   Rename{[103n,112n,95n,112n,97n,114n,115n,101n,95n,115n,112n,109n,100n,95n,100n,105n,115n,112n,97n,116n,99n,104n],
          [103n,112n,95n,112n,97n,114n,115n,101n,95n,115n,112n,109n,100n,95n,114n,97n,110n,103n,101n]},
   # gp_wasm_dispatch -> gp_wasm_range
   Rename{[103n,112n,95n,119n,97n,115n,109n,95n,100n,105n,115n,112n,97n,116n,99n,104n],
          [103n,112n,95n,119n,97n,115n,109n,95n,114n,97n,110n,103n,101n]},
   # gp_opt_collect_dispatch -> gp_opt_collect_range
   Rename{[103n,112n,95n,111n,112n,116n,95n,99n,111n,108n,108n,101n,99n,116n,95n,100n,105n,115n,112n,97n,116n,99n,104n],
          [103n,112n,95n,111n,112n,116n,95n,99n,111n,108n,108n,101n,99n,116n,95n,114n,97n,110n,103n,101n]},
   # gp_opt_body_dispatch -> gp_opt_body_range
   Rename{[103n,112n,95n,111n,112n,116n,95n,98n,111n,100n,121n,95n,100n,105n,115n,112n,97n,116n,99n,104n],
          [103n,112n,95n,111n,112n,116n,95n,98n,111n,100n,121n,95n,114n,97n,110n,103n,101n]},
   # gp_check_dispatch -> gp_check_range
   Rename{[103n,112n,95n,99n,104n,101n,99n,107n,95n,100n,105n,115n,112n,97n,116n,99n,104n],
          [103n,112n,95n,99n,104n,101n,99n,107n,95n,114n,97n,110n,103n,101n]},
   # gp_life_dispatch -> gp_life_range
   Rename{[103n,112n,95n,108n,105n,102n,101n,95n,100n,105n,115n,112n,97n,116n,99n,104n],
          [103n,112n,95n,108n,105n,102n,101n,95n,114n,97n,110n,103n,101n]},
   # gp_life_val_dispatch -> gp_life_val_range
   Rename{[103n,112n,95n,108n,105n,102n,101n,95n,118n,97n,108n,95n,100n,105n,115n,112n,97n,116n,99n,104n],
          [103n,112n,95n,108n,105n,102n,101n,95n,118n,97n,108n,95n,114n,97n,110n,103n,101n]},
   # gp_cgen_dispatch -> gp_cgen_range
   Rename{[103n,112n,95n,99n,103n,101n,110n,95n,100n,105n,115n,112n,97n,116n,99n,104n],
          [103n,112n,95n,99n,103n,101n,110n,95n,114n,97n,110n,103n,101n]}]

def lookup(+xs: List<&2,Nat>, rules: List<&2,Rule>) -> List<&2,Nat>:
  match rules:
    case Nil{}: Nil{}
    case Rename{key,value} <> rest:
      Bool.pick(List<&2,Nat>,Q.equal(xs,key),value,lookup(xs,rest))

law exact_text:
  for +xs: List<&2,Nat>
  {Model.run(xs) == S.view(lookup(xs,rules())) : S.Value}
