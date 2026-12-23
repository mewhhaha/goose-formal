import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as Model
import ./LAWS.bend as L
import ./Safety.bend as Safety

def cases(+negative: Bool, +large: Bool, +ref: Bool, +field: Nat, +id: Nat, +flag: Bool) ->
  {S.choose(S.bit(negative),L.pair(False{},S.Limit{True{},0n},ref,field),
     S.choose(S.bit(large),L.pair(False{},S.Word{id},ref,field),
       S.choose(S.bit(flag),L.pair(Nat.is_eq(id,id),S.Word{id},flag,id),L.pair(Nat.is_eq(field,id),S.Word{id},flag,field)))) ==
   L.result(negative,large,ref,field,id,flag) : S.Value}:
  match negative large flag:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def L.publish(stop,symbol,ref,field,id,flag):
  cases(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,stop)),ref,field,id,flag)

def finite(+negative: Bool, +large: Bool, +ref: Bool, +field: Nat, +id: Nat, +flag: Bool) ->
  (&a:S.Atom -> {L.result(negative,large,ref,field,id,flag) == S.Good{a} : S.Value}):
  match negative large:
    case True{} _: (S.Pair{S.Bit{False{}},S.Field{0n,S.Limit{True{},0n},S.Field{1n,S.Bit{ref},S.Field{2n,S.Word{field},S.EmptyRecord{}}}}},{==})
    case False{} True{}: (S.Pair{S.Bit{False{}},S.Field{0n,S.Word{id},S.Field{1n,S.Bit{ref},S.Field{2n,S.Word{field},S.EmptyRecord{}}}}},{==})
    case False{} False{}: (S.Pair{S.Bit{Nat.is_eq(Bool.pick(Nat,flag,id,field),id)},S.Field{0n,S.Word{id},S.Field{1n,S.Bit{flag},S.Field{2n,S.Word{Bool.pick(Nat,flag,id,field)},S.EmptyRecord{}}}}},{==})

def Safety.total(stop,symbol,ref,field,id,flag):
  +stop = stop
  +symbol = symbol
  +ref = ref
  +field = field
  +id = id
  +flag = flag
  +negative = Cmp.is_lt(Z.compare(id,0n))
  +large = Cmp.is_ge(Z.compare(id,stop))
  %Equal.sym(S.Value,Model.run(stop,symbol,ref,field,id,flag),L.result(negative,large,ref,field,id,flag),cases(negative,large,ref,field,id,flag)) :
    (&a:S.Atom -> {_ == S.Good{a} : S.Value})
  finite(negative,large,ref,field,id,flag)
