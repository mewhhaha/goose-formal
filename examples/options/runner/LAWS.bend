import Base
import ./Sequence.bend as Q
import ./Semantics.bend as S
import ./Model.bend as M

# auto
def auto() -> List<&2,Nat>:
  [97n,117n,116n,111n]

# wasmtime
def wasmtime() -> List<&2,Nat>:
  [119n,97n,115n,109n,116n,105n,109n,101n]

# winch
def winch() -> List<&2,Nat>:
  [119n,105n,110n,99n,104n]

# wtime-aot
def wtime_aot() -> List<&2,Nat>:
  [119n,116n,105n,109n,101n,45n,97n,111n,116n]

# wtime-aot-fast
def wtime_aot_fast() -> List<&2,Nat>:
  [119n,116n,105n,109n,101n,45n,97n,111n,116n,45n,102n,97n,115n,116n]

# wtime
def wtime() -> List<&2,Nat>:
  [119n,116n,105n,109n,101n]

# node
def node() -> List<&2,Nat>:
  [110n,111n,100n,101n]

# --runner must be auto, wasmtime, winch, wtime-aot, wtime-aot-fast, wtime or node
def message() -> List<&2,Nat>:
  [45n,45n,114n,117n,110n,110n,101n,114n,32n,109n,117n,115n,116n,32n,98n,101n,32n,97n,117n,116n,111n,
   44n,32n,119n,97n,115n,109n,116n,105n,109n,101n,44n,32n,119n,105n,110n,99n,104n,44n,32n,119n,116n,
   105n,109n,101n,45n,97n,111n,116n,44n,32n,119n,116n,105n,109n,101n,45n,97n,111n,116n,45n,102n,97n,
   115n,116n,44n,32n,119n,116n,105n,109n,101n,32n,111n,114n,32n,110n,111n,100n,101n]

# The number of an accepted name.
def number(+value: List<&2,Nat>) -> Maybe<&2,Nat>:
  Bool.pick(Maybe<&2,Nat>,Q.equal(value,auto()),Some{0n},
  Bool.pick(Maybe<&2,Nat>,Q.equal(value,wasmtime()),Some{1n},
  Bool.pick(Maybe<&2,Nat>,Q.equal(value,winch()),Some{2n},
  Bool.pick(Maybe<&2,Nat>,Q.equal(value,wtime_aot()),Some{3n},
  Bool.pick(Maybe<&2,Nat>,Q.equal(value,wtime_aot_fast()),Some{4n},
  Bool.pick(Maybe<&2,Nat>,Q.equal(value,wtime()),Some{5n},
  Bool.pick(Maybe<&2,Nat>,Q.equal(value,node()),Some{6n},
  None{})))))))

# Field 18 is runner and field 42 is bad. Entry 50 lists the
# writes to stderr in order and ends in a true marker.
def options(choice: Nat, bad: Bool, trace: S.Atom) -> S.Atom:
  S.Field{18n,S.Word{choice},S.Field{42n,S.Bit{bad},S.Field{50n,trace,S.EmptyRecord{}}}}

def quiet() -> S.Atom:
  S.Bit{True{}}

def write(+data: List<&2,Nat>, rest: S.Atom) -> S.Atom:
  S.Pair{S.Pair{S.Bit{True{}},S.View{0n,S.count(data),data}},rest}

# The text "goosew: ", the message and a newline.
def diagnostic() -> S.Atom:
  write([103n,111n,111n,115n,101n,119n,58n,32n],write(message(),write([10n],quiet())))

def outcome(old: Nat, bad: Bool, choice: Maybe<&2,Nat>) -> S.Atom:
  match choice:
    case Some{n}: options(n,bad,quiet())
    case None{}: options(old,True{},diagnostic())

# An accepted name changes only runner and prints nothing. Any other
# value keeps runner, sets bad and prints one diagnostic.
law update:
  for +old: Nat
  for +bad: Bool
  for +value: List<&2,Nat>
  {M.run(old,bad,value) == S.Good{outcome(old,bad,number(value))} : S.Value}
