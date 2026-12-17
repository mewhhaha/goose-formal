import Base
import ./Semantics.bend as S
import ./ArrayRange.bend as R
import ./ArrayDecision.bend as D

def both(x: S.Value, y: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},x,y)

def pair(a: Bool, +b: Bool, +c: Bool, d: Bool, rest: S.Value) -> S.Value:
  slices = R.either(both(S.bit(a),S.bit(b)),both(S.bit(c),S.bit(d)))
  stop = R.either(S.bit(Bool.not(c)),S.bit(Bool.not(b)))
  S.choose(slices,S.bit(True{}),S.choose(stop,S.bit(False{}),rest))

def cases(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +x: S.Value, +out: Bool,
          ok: {x == S.bit(out) : S.Value}) ->
  {pair(a,b,c,d,x) ==
   S.bit(Bool.or(Bool.and(a,b),Bool.or(Bool.and(c,d),Bool.and(c,Bool.and(b,out))))) : S.Value}:
  match a b c d:
    case True{} True{} _ _: {==}
    case True{} False{} False{} _: {==}
    case True{} False{} True{} True{}: {==}
    case True{} False{} True{} False{}: {==}
    case False{} _ False{} _: {==}
    case False{} _ True{} True{}: {==}
    case False{} False{} True{} False{}: {==}
    case False{} True{} True{} False{}: ok

def forms(+a: Nat, +b: Nat, +x: S.Value, +out: Bool, ok: {x == S.bit(out) : S.Value}) ->
  {S.choose(R.either(both(S.bit(Nat.is_eq(a,6n)),S.bit(Nat.is_eq(b,5n))),
                     both(S.bit(Nat.is_eq(a,5n)),S.bit(Nat.is_eq(b,6n)))),S.bit(True{}),
     S.choose(R.either(S.bit(Nat.is_ne(a,5n)),S.bit(Nat.is_ne(b,5n))),S.bit(False{}),x)) ==
   S.bit(D.forms(a,b,out)) : S.Value}:
  cases(Nat.is_eq(a,6n),Nat.is_eq(b,5n),Nat.is_eq(a,5n),Nat.is_eq(b,6n),x,out,ok)

def end(diff: Bool, sizes: Bool, record: Bool, tag: Bool, distinct: Bool, integer: Bool,
        counts: Bool, signs: Bool) -> S.Value:
  S.choose(S.bit(diff),S.bit(True{}),S.choose(S.bit(sizes),S.bit(True{}),
    S.choose(R.either(S.bit(record),S.bit(tag)),S.bit(distinct),
      S.choose(S.bit(integer),R.either(S.bit(counts),S.bit(signs)),S.bit(False{})))))

def finish(+diff: Bool, +sizes: Bool, +record: Bool, +tag: Bool, +distinct: Bool,
           +integer: Bool, +counts: Bool, +signs: Bool) ->
  {end(diff,sizes,record,tag,distinct,integer,counts,signs) ==
   S.bit(Bool.or(diff,Bool.or(sizes,Bool.pick(Bool,Bool.or(record,tag),distinct,
      Bool.and(integer,Bool.or(counts,signs)))))) : S.Value}:
  match diff sizes record tag integer counts:
    case True{} _ _ _ _ _: {==}
    case False{} True{} _ _ _ _: {==}
    case False{} False{} True{} _ _ _: {==}
    case False{} False{} False{} True{} _ _: {==}
    case False{} False{} False{} False{} False{} _: {==}
    case False{} False{} False{} False{} True{} True{}: {==}
    case False{} False{} False{} False{} True{} False{}: {==}
