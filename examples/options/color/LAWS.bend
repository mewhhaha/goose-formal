import Base
import ./Sequence.bend as Q
import ./Semantics.bend as S
import ./Model.bend as M

# auto
def auto() -> List<&2,Nat>:
  [97n,117n,116n,111n]

# always
def always() -> List<&2,Nat>:
  [97n,108n,119n,97n,121n,115n]

# never
def never() -> List<&2,Nat>:
  [110n,101n,118n,101n,114n]

# --color must be auto, always or never
def message() -> List<&2,Nat>:
  [45n,45n,99n,111n,108n,111n,114n,32n,109n,117n,115n,116n,32n,98n,101n,32n,97n,117n,116n,111n,44n,
   32n,97n,108n,119n,97n,121n,115n,32n,111n,114n,32n,110n,101n,118n,101n,114n]

# The number of an accepted name.
def number(+value: List<&2,Nat>) -> Maybe<&2,Nat>:
  Bool.pick(Maybe<&2,Nat>,Q.equal(value,auto()),Some{0n},
  Bool.pick(Maybe<&2,Nat>,Q.equal(value,always()),Some{1n},
  Bool.pick(Maybe<&2,Nat>,Q.equal(value,never()),Some{2n},
  None{})))

# Field 38 is color and field 42 is bad. Entry 50 lists the
# writes to stderr in order and ends in a true marker.
def options(choice: Nat, bad: Bool, trace: S.Atom) -> S.Atom:
  S.Field{38n,S.Word{choice},S.Field{42n,S.Bit{bad},S.Field{50n,trace,S.EmptyRecord{}}}}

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

# An accepted name changes only color and prints nothing. Any other
# value keeps color, sets bad and prints one diagnostic.
law update:
  for +old: Nat
  for +bad: Bool
  for +value: List<&2,Nat>
  {M.run(old,bad,value) == S.Good{outcome(old,bad,number(value))} : S.Value}
