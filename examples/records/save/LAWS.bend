import Base
import ./Semantics.bend as S
import ./Model.bend as Model

# The session also saves type_indexed, which restore skips.
def saved(entry: Nat, source: Nat, unwinding: Bool, marked: Bool,
    count: Nat, indexed: Nat, stamp: Nat, negative: Nat,
    deps: Bool, directory: Nat, length: Nat, compiler: Nat,
    size: Nat) -> S.Atom:
  S.Field{6n,S.Word{entry},S.Field{7n,S.Word{source},S.Field{8n,S.Bit{unwinding},
    S.Field{9n,S.Bit{marked},S.Field{10n,S.Word{count},S.Field{11n,S.Word{indexed},
    S.Field{12n,S.Word{stamp},S.Field{13n,S.Word{negative},S.Field{14n,S.Bit{deps},
    S.Field{15n,S.Word{directory},S.Field{16n,S.Word{length},S.Field{17n,S.Word{compiler},
    S.Field{18n,S.Word{size},
    S.EmptyRecord{}}}}}}}}}}}}}}

law save:
  for +negative: Nat
  for +indexed: Nat
  for +stamp: Nat
  for +entry: Nat
  for +source: Nat
  for +unwinding: Bool
  for +marked: Bool
  for +count: Nat
  for +deps: Bool
  for +directory: Nat
  for +length: Nat
  for +compiler: Nat
  for +size: Nat
  for old_entry: Nat
  for old_source: Nat
  for old_unwinding: Bool
  for old_marked: Bool
  for old_count: Nat
  for old_indexed: Nat
  for old_stamp: Nat
  for old_negative: Nat
  for old_deps: Bool
  for old_directory: Nat
  for old_length: Nat
  for old_compiler: Nat
  for old_size: Nat
  {Model.run(negative, indexed, stamp, entry, source, unwinding,
    marked, count, deps, directory, length, compiler,
    size, old_entry, old_source, old_unwinding, old_marked, old_count,
    old_indexed, old_stamp, old_negative, old_deps, old_directory, old_length,
    old_compiler, old_size) ==
    S.Good{saved(entry, source, unwinding, marked, count, indexed,
    stamp, negative, deps, directory, length, compiler,
    size)} : S.Value}
