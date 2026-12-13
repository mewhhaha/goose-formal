import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Owner.bend as O
import ./Query.bend as Q
import ./LAWS.bend as Laws
import ./Safety.bend as Safety
import ./Model.bend as Model

def source(+inside: Bool, count: Nat, +p: S.Policy) -> S.Value:
  +x = S.within(inside,S.word(count))
  S.choose(S.binary(S.SignedLt{},p,x,S.word(256n)),S.word(1n),
    S.choose(S.binary(S.SignedLt{},p,x,S.power(16n)),S.word(2n),
      S.choose(S.binary(S.SignedLe{},p,x,S.boundary(False{},32n)),S.word(4n),S.word(8n))))

def select(+inside: Bool, array: Nat, count: Nat, owner: S.Value, +p: S.Policy) -> S.Value:
  different = S.binary(S.Ne{},p,S.within(inside,S.word(array)),S.word(2n))
  S.choose(S.binary(S.Or{},p,different,owner),S.word(0n),source(inside,count,p))

def widths(+a: Bool, +b: Bool, +c: Bool) ->
  {S.choose(S.bit(a),S.word(1n),S.choose(S.bit(b),S.word(2n),
    S.choose(S.bit(c),S.word(4n),S.word(8n)))) == S.word(Laws.size(a,b,c)) : S.Value}:
  match a b c:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def choose(+limited: Bool, +owner: Bool, +count: Nat) ->
  {S.choose(S.choose(S.bit(Bool.not(limited)),S.bit(True{}),S.bit(owner)),S.word(0n),
    source(True{},count,S.Exact{})) ==
    S.word(Bool.pick(Nat,Bool.and(limited,Bool.not(owner)),Laws.width(count),0n)) : S.Value}:
  match limited owner:
    case False{} _:
      {==}
    case True{} True{}:
      {==}
    case True{} False{}:
      widths(Cmp.is_lt(Z.compare(count,256n)),Z.fits(16n,count),Z.fits(32n,count))

def held(+inside: Bool, +array: Nat, +count: Nat, +owner: Bool) ->
  {select(inside,array,count,S.bit(owner),S.Exact{}) == S.within(inside,
    S.word(Bool.pick(Nat,Bool.and(Nat.is_eq(array,2n),Bool.not(owner)),Laws.width(count),0n))) : S.Value}:
  match inside:
    case False{}:
      {==}
    case True{}:
      choose(Nat.is_eq(array,2n),owner,count)

def Laws.prefix(xs,id):
  +xs = xs
  +id = id
  +n = S.rows(xs)
  +inside = Nat.is_lt(id,n)
  +row = S.row_at(xs,id)
  +kind = S.cell(row,0n)
  +array = S.cell(row,9n)
  +count = S.cell(row,2n)
  +small = O.rejected(True{},id)
  +v = O.source(True{},small,Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,n)),
    inside,kind,array,count,S.Exact{})
  %Equal.sym(S.Value,v,S.bit(O.answer(True{},xs,id)),
    O.safe(small,Z.high(63n,id),Z.high(63n,n),id,n,True{},kind,array,count)) :
    {select(inside,array,count,_,S.Exact{}) == S.within(inside,S.word(Laws.answer(xs,id))) : S.Value}
  held(inside,array,count,O.answer(True{},xs,id))

def valid(+inside: Bool, +n: Nat, ok: {S.bit(inside) == S.bit(True{}) : S.Value}) ->
  {S.within(inside,S.word(n)) == S.word(n) : S.Value}:
  %Equal.sym(S.Value,S.bit(inside),S.bit(True{}),ok) :
    {S.within(Q.flag(_),S.word(n)) == S.word(n) : S.Value}
  {==}

def Safety.total(xs,id,ok):
  +xs = xs
  +id = id
  +inside = Nat.is_lt(id,S.rows(xs))
  +n = Laws.answer(xs,id)
  (S.Word{n},Equal.trans(S.Value,Model.run(xs,id),S.within(inside,S.word(n)),S.word(n),
    Laws.prefix(xs,id),valid(inside,n,ok)))

def Safety.satisfiable():
  (Nil{} <> Nil{}, (0n, {==}))
