import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as Model
import ./LAWS.bend as L
import ./Safety.bend as Safety

def cases(+zero: Bool, +negative: Bool, +large: Bool, +symbol: Nat, +ref: Bool, +id: Nat) ->
  {S.choose(S.bit(zero),L.pair(False{},S.Word{symbol},ref,0n),
     S.choose(S.bit(negative),L.pair(False{},S.Limit{True{},0n},ref,0n),
       S.choose(S.bit(large),L.pair(False{},S.Word{id},ref,0n),L.pair(Nat.is_eq(id,id),S.Word{id},True{},id)))) ==
   L.result(zero,negative,large,symbol,ref,id) : S.Value}:
  match zero negative large:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def L.relay(stop,symbol,ref,field,id):
  cases(Nat.is_eq(id,0n),Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,stop)),symbol,ref,id)

def finite(+zero: Bool, +negative: Bool, +large: Bool, +symbol: Nat, +ref: Bool, +id: Nat) ->
  (&a:S.Atom -> {L.result(zero,negative,large,symbol,ref,id) == S.Good{a} : S.Value}):
  match zero negative large:
    case True{} _ _: (S.Pair{S.Bit{False{}},S.Field{0n,S.Word{symbol},S.Field{1n,S.Bit{ref},S.Field{2n,S.Word{0n},S.EmptyRecord{}}}}},{==})
    case False{} True{} _: (S.Pair{S.Bit{False{}},S.Field{0n,S.Limit{True{},0n},S.Field{1n,S.Bit{ref},S.Field{2n,S.Word{0n},S.EmptyRecord{}}}}},{==})
    case False{} False{} True{}: (S.Pair{S.Bit{False{}},S.Field{0n,S.Word{id},S.Field{1n,S.Bit{ref},S.Field{2n,S.Word{0n},S.EmptyRecord{}}}}},{==})
    case False{} False{} False{}: (S.Pair{S.Bit{Nat.is_eq(id,id)},S.Field{0n,S.Word{id},S.Field{1n,S.Bit{True{}},S.Field{2n,S.Word{id},S.EmptyRecord{}}}}},{==})

def Safety.total(stop,symbol,ref,field,id):
  +stop = stop
  +symbol = symbol
  +ref = ref
  +field = field
  +id = id
  +zero = Nat.is_eq(id,0n)
  +negative = Cmp.is_lt(Z.compare(id,0n))
  +large = Cmp.is_ge(Z.compare(id,stop))
  %Equal.sym(S.Value,Model.run(stop,symbol,ref,field,id),L.result(zero,negative,large,symbol,ref,id),cases(zero,negative,large,symbol,ref,id)) :
    (&a:S.Atom -> {_ == S.Good{a} : S.Value})
  finite(zero,negative,large,symbol,ref,id)
