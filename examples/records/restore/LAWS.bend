import Base
import ./Semantics.bend as S
import ./Model.bend as Model

# Program and WatchSession have different field orders. Replace all
# twelve observed values, regardless of the previous Program state.
def restored(entry: Nat, source: Nat, unwinding: Bool, marked: Bool,
    count: Nat, stamp: Nat, negative: Nat, deps: Bool,
    directory: Nat, length: Nat, compiler: Nat, size: Nat) -> S.Atom:
  S.Field{9n,S.Word{negative},S.Field{20n,S.Word{stamp},S.Field{23n,S.Word{entry},
    S.Field{24n,S.Word{source},S.Field{46n,S.Bit{unwinding},S.Field{47n,S.Bit{marked},
    S.Field{56n,S.Word{count},S.Field{59n,S.Bit{deps},S.Field{60n,S.Word{directory},
    S.Field{61n,S.Word{length},S.Field{62n,S.Word{compiler},S.Field{63n,S.Word{size},
    S.EmptyRecord{}}}}}}}}}}}}}

law restore:
  for old_negative: Nat
  for old_stamp: Nat
  for old_entry: Nat
  for old_source: Nat
  for old_unwinding: Bool
  for old_marked: Bool
  for old_count: Nat
  for old_deps: Bool
  for old_directory: Nat
  for old_length: Nat
  for old_compiler: Nat
  for old_size: Nat
  for +entry: Nat
  for +source: Nat
  for +unwinding: Bool
  for +marked: Bool
  for +count: Nat
  for +stamp: Nat
  for +negative: Nat
  for +deps: Bool
  for +directory: Nat
  for +length: Nat
  for +compiler: Nat
  for +size: Nat
  {Model.run(old_negative, old_stamp, old_entry, old_source, old_unwinding, old_marked,
    old_count, old_deps, old_directory, old_length, old_compiler, old_size,
    entry, source, unwinding, marked, count, stamp,
    negative, deps, directory, length, compiler, size) ==
    S.Good{restored(entry, source, unwinding, marked, count, stamp,
    negative, deps, directory, length, compiler, size)} : S.Value}
