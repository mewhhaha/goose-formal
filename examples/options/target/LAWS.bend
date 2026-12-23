import Base
import ./Sequence.bend as Q
import ./Semantics.bend as S
import ./Model.bend as M

# wasm-direct
def wasm_direct() -> List<&2,Nat>:
  [119n,97n,115n,109n,45n,100n,105n,114n,101n,99n,116n]

# native
def native() -> List<&2,Nat>:
  [110n,97n,116n,105n,118n,101n]

# c
def cc() -> List<&2,Nat>:
  [99n]

# aot
def aot() -> List<&2,Nat>:
  [97n,111n,116n]

# aot-x64
def aot_x64() -> List<&2,Nat>:
  [97n,111n,116n,45n,120n,54n,52n]

# wtime-aot
def wtime_aot() -> List<&2,Nat>:
  [119n,116n,105n,109n,101n,45n,97n,111n,116n]

# wtime-aot-x64
def wtime_aot_x64() -> List<&2,Nat>:
  [119n,116n,105n,109n,101n,45n,97n,111n,116n,45n,120n,54n,52n]

# aot-aarch64
def aot_aarch64() -> List<&2,Nat>:
  [97n,111n,116n,45n,97n,97n,114n,99n,104n,54n,52n]

# wtime-aot-aarch64
def wtime_aot_aarch64() -> List<&2,Nat>:
  [119n,116n,105n,109n,101n,45n,97n,111n,116n,45n,97n,97n,114n,99n,104n,54n,52n]

# target must be wasm-direct, native, c, aot-x64 or aot-aarch64
def message() -> List<&2,Nat>:
  [116n,97n,114n,103n,101n,116n,32n,109n,117n,115n,116n,32n,98n,101n,32n,119n,97n,115n,109n,45n,100n,
   105n,114n,101n,99n,116n,44n,32n,110n,97n,116n,105n,118n,101n,44n,32n,99n,44n,32n,97n,111n,116n,
   45n,120n,54n,52n,32n,111n,114n,32n,97n,111n,116n,45n,97n,97n,114n,99n,104n,54n,52n]

# The number of an accepted name.
def number(+value: List<&2,Nat>) -> Maybe<&2,Nat>:
  Bool.pick(Maybe<&2,Nat>,Q.equal(value,wasm_direct()),Some{0n},
  Bool.pick(Maybe<&2,Nat>,Bool.or(Q.equal(value,native()),Q.equal(value,cc())),Some{1n},
  Bool.pick(Maybe<&2,Nat>,
    Bool.or(Q.equal(value,aot()),Bool.or(Q.equal(value,aot_x64()),
      Bool.or(Q.equal(value,wtime_aot()),Q.equal(value,wtime_aot_x64())))),Some{2n},
  Bool.pick(Maybe<&2,Nat>,Bool.or(Q.equal(value,aot_aarch64()),Q.equal(value,wtime_aot_aarch64())),Some{3n},
  None{}))))

# Field 16 is target, field 17 is target_set and field 42 is bad. Entry
# 50 lists the writes to stderr in order and ends in a true marker.
def options(choice: Nat, bad: Bool, trace: S.Atom) -> S.Atom:
  S.Field{16n,S.Word{choice},S.Field{17n,S.Bit{True{}},S.Field{42n,S.Bit{bad},S.Field{50n,trace,S.EmptyRecord{}}}}}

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

# Every value sets target_set. An accepted name selects its target and
# prints nothing. Any other value keeps the target, sets bad and prints
# one diagnostic.
law update:
  for +old: Nat
  for +set: Bool
  for +bad: Bool
  for +value: List<&2,Nat>
  {M.run(old,set,bad,value) == S.Good{outcome(old,bad,number(value))} : S.Value}
