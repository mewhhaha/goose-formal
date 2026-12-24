import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./RowRange.bend as D
import ./NumericRange.bend as NR
import ./NumericState.bend as NS
import ./NumericChoice.bend as NC

# The query returns a word or traps, so no other state reaches the caller.
def Settled(v: S.Value) -> Type:
  match v:
    case S.Fault{}: Unit
    case S.Good{S.Word{_}}: Unit
    case _: Empty

def either(b: Bool,x: S.Value,y: S.Value,yes: Settled(x),no: Settled(y)) -> Settled(S.choose(S.bit(b),x,y)):
  match b:
    case True{}: yes
    case False{}: no

def found(order: Cmp,v: Nat,x: Nat,i: Nat,tail: S.Value) -> S.Value:
  S.choose(S.binary(S.Eq{},S.Exact{},S.within(Cmp.is_lt(order),S.word(v)),S.word(x)),S.word(i),tail)

def hits(+order: Cmp,+v: Nat,+x: Nat,+i: Nat,+tail: S.Value,ok: Settled(tail)) ->
  Settled(found(order,v,x,i,tail)):
  match order:
    case LT{}: either(Nat.is_eq(v,x),S.word(i),tail,Unit{},ok)
    case EQ{}: Unit{}
    case GT{}: Unit{}

def scanned(n: Nat,+xs: List<&2,List<&2,Nat>>,+id: Nat,+first: Nat,+i: Nat,+m: Nat) ->
  Settled(NR.scan(n,xs,id,NR.field(xs,id),first,i,S.Modulo{m})):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      +w = NR.field(xs,id)
      +tail = NR.scan(k,xs,id,w,first,D.next(i),S.Modulo{m})
      +order = Nat.cmp(i,S.rows(xs))
      either(Cmp.is_lt(Z.compare(i,NS.limit(first))),found(order,NR.field(xs,i),w,i,tail),S.word(id),
        hits(order,NR.field(xs,i),w,i,tail,scanned(k,xs,id,first,D.next(i),m)),Unit{})

def inside(b: Bool,v: S.Value,ok: Settled(v)) -> Settled(S.within(b,v)):
  match b:
    case True{}: ok
    case False{}: Unit{}

def word(+xs: List<&2,List<&2,Nat>>,+id: Nat,+m: Nat) -> Settled(NC.run(xs,id,S.Modulo{m})):
  +p : S.Policy = S.Modulo{m}
  +r = S.row_at(xs,id)
  +n : Nat = 1n+S.rows(xs)
  +w = NR.field(xs,id)
  +six = NR.scan(n,xs,id,w,6n,6n,p)
  +two = NR.scan(n,xs,id,w,2n,2n,p)
  +tail = S.choose(S.bit(NC.unsigned(r)),six,two)
  +single = S.choose(S.bit(Nat.is_eq(S.cell(r,2n),32n)),S.word(10n),S.word(11n))
  +stored = S.choose(S.bit(Nat.is_eq(S.cell(r,10n),1n)),S.word(5n),tail)
  +other = S.choose(S.bit(Nat.is_ne(S.cell(r,0n),3n)),S.word(id),stored)
  +read = S.choose(S.bit(Nat.is_eq(S.cell(r,0n),4n)),single,other)
  +body = S.within(Nat.is_lt(id,S.rows(xs)),read)
  either(Cmp.is_lt(Z.compare(id,0n)),S.word(id),S.choose(S.bit(Cmp.is_le(Z.compare(id,11n))),S.word(id),body),Unit{},
    either(Cmp.is_le(Z.compare(id,11n)),S.word(id),body,Unit{},
      inside(Nat.is_lt(id,S.rows(xs)),read,
        either(Nat.is_eq(S.cell(r,0n),4n),single,other,
          either(Nat.is_eq(S.cell(r,2n),32n),S.word(10n),S.word(11n),Unit{},Unit{}),
          either(Nat.is_ne(S.cell(r,0n),3n),S.word(id),stored,Unit{},
            either(Nat.is_eq(S.cell(r,10n),1n),S.word(5n),tail,Unit{},
              either(NC.unsigned(r),six,two,scanned(n,xs,id,6n,6n,m),scanned(n,xs,id,2n,2n,m))))))))
