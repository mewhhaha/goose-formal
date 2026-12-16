import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def label(host: Nat) -> S.Value:
  match host:
    case 0n: # write
      S.view([119n,114n,105n,116n,101n])
    case 1n: # print_i64
      S.view([112n,114n,105n,110n,116n,95n,105n,54n,52n])
    case 2n: # print_u64
      S.view([112n,114n,105n,110n,116n,95n,117n,54n,52n])
    case 3n: # print_f64
      S.view([112n,114n,105n,110n,116n,95n,102n,54n,52n])
    case 4n: # print_f32
      S.view([112n,114n,105n,110n,116n,95n,102n,51n,50n])
    case 5n: # print_bool
      S.view([112n,114n,105n,110n,116n,95n,98n,111n,111n,108n])
    case 6n: # newline
      S.view([110n,101n,119n,108n,105n,110n,101n])
    case 7n: # abort
      S.view([97n,98n,111n,114n,116n])
    case 8n: # exit
      S.view([101n,120n,105n,116n])
    case 9n: # format_f32
      S.view([102n,111n,114n,109n,97n,116n,95n,102n,51n,50n])
    case 10n: # format_f64
      S.view([102n,111n,114n,109n,97n,116n,95n,102n,54n,52n])
    case 11n: # hardware_threads
      S.view([104n,97n,114n,100n,119n,97n,114n,101n,95n,116n,104n,114n,101n,97n,100n,115n])
    case 12n: # thread_spawn
      S.view([116n,104n,114n,101n,97n,100n,95n,115n,112n,97n,119n,110n])
    case 13n: # thread_wait
      S.view([116n,104n,114n,101n,97n,100n,95n,119n,97n,105n,116n])
    case 14n: # qput
      S.view([113n,112n,117n,116n])
    case 15n: # qget
      S.view([113n,103n,101n,116n])
    case 16n: # qpoll
      S.view([113n,112n,111n,108n,108n])
    case 17n: # qlimit
      S.view([113n,108n,105n,109n,105n,116n])
    case 18n+rest: # exit
      S.view([101n,120n,105n,116n])

law exact_text:
  for +host: Nat
  {Model.run(host) == label(host) : S.Value}
