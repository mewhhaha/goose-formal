import Base
import ./Model.bend as Model
import ./LAWS.bend as Laws
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Compiler.bend as T

def complement(+n: Nat) ->
  {S.apply(~S.endpoint, S.word(B.shift(n, 1n)), S.decoded(S.boundary(True{}, n))) ==
    S.word(Z.weight(Nat.add(n,Nat.sub(64n,n)))) : S.Value}:
  %B.negative_power(n, Nat.sub(64n,n)) :
    {S.word(Nat.add(B.shift(n, 1n), B.shift(n, Z.mask(Nat.sub(64n,n))))) == S.word(_) : S.Value}
  {==}

def Laws.lower_bound(i):
  match i:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n+rest:
      {==}

def sum(+i: Nat) ->
  {Nat.add(Laws.signed_bits(T.primitive(i)), Nat.sub(64n, Laws.signed_bits(T.primitive(i)))) == 64n : Nat}:
  match i:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n+rest:
      {==}

def equation(+unsigned: Bool, +n: Nat) ->
  {S.apply(~S.endpoint, S.word(Laws.magnitude(unsigned,n)), S.decoded(S.Good{Laws.pattern(unsigned,n)})) ==
    S.word(Laws.goal(unsigned, Nat.add(n,Nat.sub(64n,n)))) : S.Value}:
  match unsigned:
    case True{}:
      {==}
    case False{}:
      complement(n)

def Laws.complement(i):
  +i = i
  +unsigned = T.unsigned(T.primitive(i))
  +n = Laws.signed_bits(T.primitive(i))
  %sum(i) :
    {S.apply(~S.endpoint, S.word(Laws.magnitude(unsigned,n)), S.decoded(Model.run(i))) ==
      S.word(Laws.goal(unsigned, _)) : S.Value}
  %Equal.sym(S.Value, Model.run(i), S.Good{Laws.expected(T.primitive(i))}, Laws.lower_bound(i)) :
    {S.apply(~S.endpoint, S.word(Laws.magnitude(unsigned,n)), S.decoded(_)) ==
      S.word(Laws.goal(unsigned, Nat.add(n,Nat.sub(64n,n)))) : S.Value}
  equation(unsigned,n)

def Safety.total(i):
  (Laws.expected(T.primitive(i)), Laws.lower_bound(i))
