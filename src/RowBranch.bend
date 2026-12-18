import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./RowMatch.bend as F
import ./RowRange.bend as D

# Optimized row scans branch away on a mismatch. Some issue a
# second checked read to return a different field from the same row.
type Style is Data:
  Embedded{}
  Borrowed{}
  Mapped{}
  Copied{}
  Classified{}

def against(f: F.Filter, row: List<&2,Nat>, +more: S.Value, hit: S.Value) -> S.Value:
  match f:
    case F.Any{}: hit
    case F.Negative{c}: S.choose(S.bit(Cmp.is_ge(Z.compare(S.cell(row,c),0n))),more,hit)
    case F.Nonnegative{c}: S.choose(S.bit(Cmp.is_lt(Z.compare(S.cell(row,c),0n))),more,hit)
    case F.Equals{c,x}: S.choose(S.bit(Nat.is_ne(S.cell(row,c),x)),more,hit)

def reverse(+b: Bool, +yes: S.Value, +no: S.Value) ->
  {S.choose(S.bit(Bool.not(b)),no,yes) == S.choose(S.bit(b),yes,no) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def sign(+order: Cmp, +a: S.Value, +b: S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(order)),a,b) == S.choose(S.bit(Cmp.is_lt(order)),b,a) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def same(f: F.Filter, +row: List<&2,Nat>, +no: S.Value, +yes: S.Value) ->
  {against(f,row,no,yes) == S.choose(S.bit(F.check(f,row)),yes,no) : S.Value}:
  match f:
    case F.Any{}: {==}
    case F.Negative{+c}: sign(Z.compare(S.cell(row,c),0n),no,yes)
    case F.Nonnegative{+c}:
      +order = Z.compare(S.cell(row,c),0n)
      Equal.sym(S.Value,S.choose(S.bit(Cmp.is_ge(order)),yes,no),S.choose(S.bit(Cmp.is_lt(order)),no,yes),
        sign(order,yes,no))
    case F.Equals{+c,+x}: reverse(Nat.is_eq(S.cell(row,c),x),yes,no)

def test(+q: F.Query, +row: List<&2,Nat>, +hit: S.Value, +more: S.Value) -> S.Value:
  match q:
    case F.Find{k,x,f,out,z}:
      S.choose(S.bit(Nat.is_ne(S.cell(row,k),x)),more,against(f,row,more,hit))

def choose(+first: Bool, +second: Bool, +yes: S.Value, +no: S.Value) ->
  {S.choose(S.bit(Bool.not(first)),no,S.choose(S.bit(second),yes,no)) ==
   S.choose(S.bit(Bool.and(first,second)),yes,no) : S.Value}:
  match first:
    case True{}: {==}
    case False{}: {==}

def pick(+q: F.Query, +row: List<&2,Nat>, +more: S.Value) ->
  {test(q,row,S.Good{F.result(q,row)},more) == F.decide(q,row,more) : S.Value}:
  match q:
    case F.Find{+k,+x,+f,+out,+z}:
      +rule : F.Query = F.Find{k,x,f,out,z}
      +a = Nat.is_eq(S.cell(row,k),x)
      +b = F.check(f,row)
      +hit : S.Value = S.Good{F.result(rule,row)}
      %Equal.sym(S.Value,against(f,row,more,hit),S.choose(S.bit(b),hit,more),same(f,row,more,hit)) :
        {S.choose(S.bit(Bool.not(a)),more,_) == F.decide(rule,row,more) : S.Value}
      choose(a,b,hit,more)

def value(style: Style, order: Cmp, hit: S.Value) -> S.Value:
  match style:
    case Mapped{}: S.choose(S.bit(Cmp.is_lt(order)),hit,S.Fault{})
    case _: hit

def loaded(style: Style, +order: Cmp, +q: F.Query, +row: List<&2,Nat>, more: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(order)),
    test(q,row,value(style,order,S.Good{F.result(q,row)}),more),S.Fault{})

def bounds(style: Style, +order: Cmp, q: F.Query, row: List<&2,Nat>, more: S.Value) -> S.Value:
  match style:
    case Embedded{}: S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},loaded(Embedded{},order,q,row,more))
    case Borrowed{}: S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},loaded(Borrowed{},order,q,row,more))
    case Mapped{}: S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},loaded(Mapped{},order,q,row,more))
    case other: loaded(other,order,q,row,more)

def checked(style: Style, order: Cmp, +q: F.Query, +row: List<&2,Nat>, +more: S.Value) ->
  {bounds(style,order,q,row,more) == S.within(Cmp.is_lt(order),F.decide(q,row,more)) : S.Value}:
  match style order:
    case Embedded{} LT{}: pick(q,row,more)
    case Embedded{} EQ{}: {==}
    case Embedded{} GT{}: {==}
    case Borrowed{} LT{}: pick(q,row,more)
    case Borrowed{} EQ{}: {==}
    case Borrowed{} GT{}: {==}
    case Mapped{} LT{}: pick(q,row,more)
    case Mapped{} EQ{}: {==}
    case Mapped{} GT{}: {==}
    case Copied{} LT{}: pick(q,row,more)
    case Copied{} EQ{}: {==}
    case Copied{} GT{}: {==}
    case Classified{} LT{}: pick(q,row,more)
    case Classified{} EQ{}: {==}
    case Classified{} GT{}: {==}

def one(style: Style, signed: Bool, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +q: F.Query, more: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(D.compare(signed,i,limit))),S.Good{F.fallback(q)},
    bounds(style,Nat.cmp(i,S.rows(xs)),q,S.row_at(xs,i),more))

def agrees(+style: Style, +signed: Bool, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +q: F.Query, +more: S.Value) ->
  {one(style,signed,i,limit,xs,q,more) == D.enter(signed,i,limit,xs,q,more) : S.Value}:
  +order = D.compare(signed,i,limit)
  +index = Nat.cmp(i,S.rows(xs))
  +row = S.row_at(xs,i)
  +miss : S.Value = S.Good{F.fallback(q)}
  %checked(style,index,q,row,more) : {one(style,signed,i,limit,xs,q,more) ==
     S.choose(S.bit(Cmp.is_lt(order)),_,miss) : S.Value}
  sign(order,miss,bounds(style,index,q,row,more))
