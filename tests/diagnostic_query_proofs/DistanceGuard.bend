import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./DistanceCutoff.bend as K

def over(+limit:Nat) -> Nat:
  S.sum(64n,S.bits64(limit),1n)

def reject(x:Nat,limit:Nat) -> Bool:
  Cmp.is_gt(Z.compare(x,S.bits64(limit)))

def choose(x:Nat,+limit:Nat,continued:Nat) -> Nat:
  Bool.pick(Nat,reject(x,limit),over(limit),continued)

def increment(+limit:Nat,safe:{S.safe(S.Plus{},63n,S.bits64(limit),1n) == True{} : Bool}) ->
  {K.increment(limit) == S.word(over(limit)) : S.Value}:
  %Equal.sym(Bool,S.safe(S.Plus{},63n,S.bits64(limit),1n),True{},safe) :
    {S.checked(_,over(limit)) == S.word(over(limit)) : S.Value}
  {==}

def exact(+x:Nat,+limit:Nat,+v:S.Value,+out:Nat,+yes:Bool,
          gt:{reject(x,limit) == yes : Bool},small:{Nat.is_lt(x,65n) == True{} : Bool},
          later:{v == S.word(out) : S.Value}) ->
  {S.choose(S.bit(yes),K.increment(limit),v) == S.word(Bool.pick(Nat,yes,over(limit),out)) : S.Value}:
  match yes:
    case True{}: increment(limit,K.safe(x,limit,Z.high(63n,S.bits64(limit)),{==},small,gt))
    case False{}: later

def check(+x:Nat,+limit:Nat,+v:S.Value,+out:Nat,small:{Nat.is_lt(x,65n) == True{} : Bool},
          later:{v == S.word(out) : S.Value}) ->
  {K.check(x,limit,v) == S.word(choose(x,limit,out)) : S.Value}:
  exact(x,limit,v,out,reject(x,limit),{==},small,later)
