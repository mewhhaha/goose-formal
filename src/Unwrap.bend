import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./WideCast.bend as L
import ./IndexKey.bend as K

# Facts about a walk through explicit dereferences that do not depend
# on the function that contains the walk.
def taken(+a: Bool, +b: Bool, +i: Nat, +x: S.Value, +y: S.Value, ok: {x == y : S.Value}) ->
  {S.choose(S.choose(S.bit(a),S.bit(b),S.bit(False{})),x,S.word(i)) == Bool.pick(S.Value,Bool.and(a,b),y,S.word(i)) : S.Value}:
  match a b:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: ok

def visit(+sign: Cmp, +inside: Bool, +kind: Nat, +op: Nat, +left: Nat, +i: Nat, f: @+v:S.Value -> S.Value, +out: S.Value, ok: {f(S.word(D.wide(left))) == out : S.Value}) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(sign)),
      S.binary(S.Eq{},S.Exact{},S.widen32(S.within(inside,S.word(kind))),S.word(18n))),
      S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(op)),S.word(23n))),
    S.bind(S.widen32(S.within(inside,S.word(left))),f),S.word(i)) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),S.word(i),S.within(inside,
     Bool.pick(S.Value,Bool.and(Nat.is_eq(D.wide(kind),18n),Nat.is_eq(op,23n)),out,S.word(i)))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: taken(Nat.is_eq(D.wide(kind),18n),Nat.is_eq(op,23n),i,f(S.word(D.wide(left))),out,ok)
    case GT{} True{}: taken(Nat.is_eq(D.wide(kind),18n),Nat.is_eq(op,23n),i,f(S.word(D.wide(left))),out,ok)

# Both loops return a word or a fault. A binding of the result then
# has the same meaning as the continuation in the specification.
def Shape(v: S.Value) -> Type:
  match v:
    case S.Fault{}: Unit
    case S.Good{S.Word{_}}: Unit
    case _: Empty

def pick(b: Bool, +x: S.Value, +y: S.Value, p: Shape(x), q: Shape(y)) -> Shape(Bool.pick(S.Value,b,x,y)):
  match b:
    case True{}: p
    case False{}: q

def within(b: Bool, +x: S.Value, p: Shape(x)) -> Shape(S.within(b,x)):
  match b:
    case True{}: p
    case False{}: Unit{}

def deref(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> Shape(K.unwrap(n,xs,i)):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      +go = Bool.and(Nat.is_eq(D.wide(D.value(xs,i,2n)),18n),Nat.is_eq(D.value(xs,i,0n),23n))
      +v = K.unwrap(k,xs,L.link(xs,i))
      +row = Bool.pick(S.Value,go,v,S.word(i))
      pick(Cmp.is_lt(Z.compare(i,0n)),S.word(i),S.within(Nat.is_lt(i,S.rows(xs)),row),Unit{},
        within(Nat.is_lt(i,S.rows(xs)),row,pick(go,v,S.word(i),deref(k,xs,L.link(xs,i)),Unit{})))

def bound(v: S.Value, f: @+v:S.Value -> S.Value, g: @+i:Nat -> S.Value, p: Shape(v),
          ok: @+i:Nat -> {f(S.word(i)) == g(i) : S.Value}) -> {S.bind(v,f) == K.then(v,g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Word{i}}: ok(i)
    case S.Good{S.Bit{_}}: match p:
    case S.Good{S.Limit{_,_}}: match p:
    case S.Good{S.Power{_}}: match p:
    case S.Good{S.Flags{_}}: match p:
    case S.Good{S.Int{_,_}}: match p:
    case S.Good{S.Float{_,_}}: match p:
    case S.Good{S.View{_,_,_}}: match p:
    case S.Good{S.Pair{_,_}}: match p:
    case S.Good{S.Buffer{_,_}}: match p:
    case S.Good{S.Table{_}}: match p:
    case S.Good{S.Row{_}}: match p:
    case S.Good{S.PendingRow{_}}: match p:
    case S.Good{S.EmptyRecord{}}: match p:
    case S.Good{S.Field{_,_,_}}: match p:
