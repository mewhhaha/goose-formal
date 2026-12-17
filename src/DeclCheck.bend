import Base
import ./Semantics.bend as S
import ./Diverges.bend as V
import ./Cursor32.bend as D

# Both inlined tests return through distinct locals when the bit
# is clear, when an intermediate comparison fails and when the
# last tag comparison supplies the result directly.
def branch(enabled: Bool, a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool, g: Bool, h: Bool,
           off: S.Value, +skip: S.Value, last: S.Value) -> S.Value:
  final = S.choose(S.bit(Bool.not(h)),last,S.bit(True{}))
  name = S.choose(S.bit(g),final,skip)
  text = S.choose(S.bit(f),name,skip)
  nil = S.choose(S.bit(e),text,skip)
  literal = S.choose(S.bit(d),nil,skip)
  decimal = S.choose(S.bit(c),literal,skip)
  integer = S.choose(S.bit(b),decimal,skip)
  S.choose(S.bit(enabled),S.choose(S.bit(a),integer,skip),off)

def selected(mask: Nat, +tag: Nat, off: S.Value, +skip: S.Value, last: S.Value) -> S.Value:
  branch(Nat.is_ne(mask,0n),Nat.is_ne(tag,3n),Nat.is_ne(tag,43n),Nat.is_ne(tag,12n),
    Nat.is_ne(tag,13n),Nat.is_ne(tag,15n),Nat.is_ne(tag,16n),Nat.is_ne(tag,14n),Nat.is_ne(tag,17n),
    off,skip,last)

def tags(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool, g: Bool, h: Bool) -> Bool:
  x = Bool.and(Bool.and(Bool.and(a,b),c),d)
  Bool.and(Bool.and(Bool.and(Bool.and(x,e),f),g),h)

def exact(+enabled: Bool, +a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool, +h: Bool,
          +off: S.Value, +skip: S.Value, +last: S.Value, +out: S.Value,
          p: {off == out : S.Value}, q: {skip == out : S.Value}, r: {last == out : S.Value}) ->
  {branch(enabled,a,b,c,d,e,f,g,h,off,skip,last) ==
   S.choose(S.bit(Bool.and(enabled,tags(a,b,c,d,e,f,g,h))),S.bit(True{}),out) : S.Value}:
  match enabled a b c d e f g h:
    case False{} _ _ _ _ _ _ _ _: p
    case True{} False{} _ _ _ _ _ _ _: q
    case True{} True{} False{} _ _ _ _ _ _: q
    case True{} True{} True{} False{} _ _ _ _ _: q
    case True{} True{} True{} True{} False{} _ _ _ _: q
    case True{} True{} True{} True{} True{} False{} _ _ _: q
    case True{} True{} True{} True{} True{} True{} False{} _ _: q
    case True{} True{} True{} True{} True{} True{} True{} False{} _: q
    case True{} True{} True{} True{} True{} True{} True{} True{} False{}: r
    case True{} True{} True{} True{} True{} True{} True{} True{} True{}: {==}

def tag(row: List<&2,Nat>) -> Nat:
  D.wide(S.cell(row,2n))

def mask(row: List<&2,Nat>) -> Nat:
  V.mask(S.cell(row,1n))

def same(+row: List<&2,Nat>, +off: S.Value, +skip: S.Value, +last: S.Value, +out: S.Value,
         p: {off == out : S.Value}, q: {skip == out : S.Value}, r: {last == out : S.Value}) ->
  {selected(mask(row),tag(row),off,skip,last) == S.choose(S.bit(V.selected(row)),S.bit(True{}),out) : S.Value}:
  +i = tag(row)
  exact(Nat.is_ne(mask(row),0n),Nat.is_ne(i,3n),Nat.is_ne(i,43n),Nat.is_ne(i,12n),
    Nat.is_ne(i,13n),Nat.is_ne(i,15n),Nat.is_ne(i,16n),Nat.is_ne(i,14n),Nat.is_ne(i,17n),
    off,skip,last,out,p,q,r)
