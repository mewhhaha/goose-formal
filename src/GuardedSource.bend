import Base
import ./Semantics.bend as S
import ./Bounds.bend as A
import ./Cursor32.bend as D
import ./GuardedPath.bend as H

def step(+sign: Cmp, +inside: Bool, +child: Nat, +link: Nat, +index: Bool, +i: Nat,
         test: @+v:S.Value -> S.Value, next: @+v:S.Value -> S.Value, +hit: S.Value,
         ok: {test(S.word(child)) == hit : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.choose(S.bind(S.within(inside,S.word(child)),test),
     H.answer(index,i),S.bind(S.within(inside,S.word(link)),next)),H.absent(index)) ==
   H.step(Cmp.is_lt(sign),inside,hit,index,i,next(S.word(link))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}:
      %ok : {S.choose(test(S.word(child)),H.answer(index,i),next(S.word(link))) ==
             S.choose(_,H.answer(index,i),next(S.word(link))) : S.Value}
      {==}
    case GT{} True{}:
      %ok : {S.choose(test(S.word(child)),H.answer(index,i),next(S.word(link))) ==
             S.choose(_,H.answer(index,i),next(S.word(link))) : S.Value}
      {==}

def direct(+sign: Cmp, +inside: Bool, +kind: Nat, +tag: Nat) ->
  {S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(sign)),
     S.binary(S.Eq{},S.Exact{},S.widen32(S.within(inside,S.word(kind))),S.word(tag))) ==
   H.read(Cmp.is_lt(sign),inside,S.bit(Nat.is_eq(D.wide(kind),tag))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} True{}: {==}
    case EQ{} False{}: {==}
    case GT{} True{}: {==}
    case GT{} False{}: {==}

def either(+a: Bool, +b: Bool) ->
  {S.choose(S.bit(a),S.bit(True{}),S.bit(b)) == S.bit(Bool.or(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def select(+skip: Bool, +v: S.Value) ->
  {S.choose(S.bit(skip),S.bit(False{}),v) == Bool.pick(S.Value,skip,S.bit(False{}),v) : S.Value}:
  match skip:
    case True{}: {==}
    case False{}: {==}

def start(+neg: Bool, +inside: Bool, +skip: Bool, result: S.Value) -> S.Value:
  Bool.pick(S.Value,neg,S.bit(False{}),S.within(inside,Bool.pick(S.Value,skip,S.bit(False{}),result)))

def done(+neg: Bool, +inside: Bool, +skip: Bool, +result: S.Value, +valid: Bool,
         ok: A.Truth(Bool.or(neg,Bool.and(inside,Bool.or(skip,valid)))),
         go: A.Truth(valid) -> H.Total(False{},result)) ->
  H.Total(False{},start(neg,inside,skip,result)):
  match neg inside skip:
    case True{} _ _: (False{},{==})
    case False{} False{} _: match ok:
    case False{} True{} True{}: (False{},{==})
    case False{} True{} False{}: go(ok)
