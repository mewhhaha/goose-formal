import Base
import ./Semantics.bend as S
import ./GuardedPath.bend as H
import ./Query.bend as Q

# A checked read is attempted only for a nonnegative child. The two
# fallthrough paths can carry different scratch locals at the backedge.
def branch(+sign: Cmp, +order: Cmp, +child: Cmp, +access: Cmp, +hit: Bool,
           +index: Bool, +i: Nat, yes: S.Value, no: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),H.absent(index),Q.load(1n,order,
    S.choose(S.bit(Cmp.is_ge(child)),Q.load(1n,access,
      S.choose(S.bit(Bool.not(hit)),Q.load(0n,order,yes),H.answer(index,i))),
      Q.load(0n,order,no))))

def result(+child: Cmp, +access: Cmp, +hit: Bool, +index: Bool, +i: Nat, +yes: S.Value, +no: S.Value, +out: S.Value,
           a: {yes == out : S.Value}, b: {no == out : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(child)),Q.load(1n,access,
      S.choose(S.bit(Bool.not(hit)),yes,H.answer(index,i))),no) ==
   S.choose(H.read(Cmp.is_lt(child),Cmp.is_lt(access),S.bit(hit)),H.answer(index,i),out) : S.Value}:
  match child access hit:
    case LT{} _ _: b
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case EQ{} LT{} True{}: {==}
    case EQ{} LT{} False{}: a
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}
    case GT{} LT{} True{}: {==}
    case GT{} LT{} False{}: a

def choose(+sign: Cmp, +order: Cmp, +child: Cmp, +access: Cmp, +hit: Bool, +index: Bool, +i: Nat,
           +yes: S.Value, +no: S.Value, +out: S.Value, a: {yes == out : S.Value}, b: {no == out : S.Value}) ->
  {branch(sign,order,child,access,hit,index,i,yes,no) ==
   H.step(Cmp.is_lt(sign),Cmp.is_lt(order),H.read(Cmp.is_lt(child),Cmp.is_lt(access),S.bit(hit)),index,i,out) : S.Value}:
  match sign order:
    case LT{} _: {==}
    case EQ{} EQ{}: {==}
    case GT{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} GT{}: {==}
    case EQ{} LT{}: result(child,access,hit,index,i,yes,no,out,a,b)
    case GT{} LT{}: result(child,access,hit,index,i,yes,no,out,a,b)
