import Base
import ./Links.bend as L
import ./Semantics.bend as S
import ./Signed.bend as Z

# Follow a link through a slice of records, which has no record that
# holds the table. The entry condition of such a walk is this chain with
# one test for each row and a final one. A repeated or missing row never
# gives true.
def test(+active: Bool, +inside: Bool, next: S.Value) -> S.Value:
  S.choose(S.bit(active),S.choose(S.bit(inside),next,S.bit(False{})),S.bit(True{}))

def chain(n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +i: Nat) -> S.Value:
  match n:
    case 0n:
      S.Fault{}
    case 1n+k:
      test(Cmp.is_ge(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),chain(k,xs,key,narrow,L.next(xs,key,narrow,i)))

# The value of a walk that returns true at the first row on its path
# with the wanted cell, and false at the end of the path.
def step(+active: Bool, +inside: Bool, +hit: Bool, next: S.Value) -> S.Value:
  S.choose(S.bit(active),S.within(inside,S.choose(S.bit(hit),S.bit(True{}),next)),S.bit(False{}))

def search(n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +column: Nat, +wanted: Nat, +i: Nat) -> S.Value:
  match n:
    case 0n:
      S.Fault{}
    case 1n+k:
      step(Cmp.is_ge(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),
        Nat.is_eq(S.cell(S.row_at(xs,i),column),wanted),
        search(k,xs,key,narrow,column,wanted,L.next(xs,key,narrow,i)))

def matched(ids: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +column: Nat, +wanted: Nat) -> Bool:
  match ids:
    case Nil{}:
      False{}
    case i <> tail:
      Bool.or(Nat.is_eq(S.cell(S.row_at(xs,i),column),wanted),matched(tail,xs,column,wanted))

# The path is complete: it starts at i and ends at a negative link.
def Answer(+xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +column: Nat, +wanted: Nat, +i: Nat, +v: S.Value) -> Type:
  (&ids:List<&2,Nat> -> L.Path(ids,xs,key,narrow,i) &
    {v == S.bit(matched(ids,xs,column,wanted)) : S.Value})

def ended(order: Cmp, no: {Cmp.is_ge(order) == False{} : Bool}) -> {Cmp.is_lt(order) == True{} : Bool}:
  match order:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool},%no : L.Enabled(S.bit(_)) Unit{})
    case GT{}:
      Empty.absurd({False{} == True{} : Bool},%no : L.Enabled(S.bit(_)) Unit{})

def found(+hit: Bool, +rest: Bool, +v: S.Value, eq: {v == S.bit(rest) : S.Value}) ->
  {S.choose(S.bit(hit),S.bit(True{}),v) == S.bit(Bool.or(hit,rest)) : S.Value}:
  match hit:
    case True{}:
      {==}
    case False{}:
      eq

def extend(+xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +column: Nat, +wanted: Nat, +i: Nat, +v: S.Value,
           active: {Cmp.is_ge(Z.compare(i,0n)) == True{} : Bool},
           inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},
           rest: Answer(xs,key,narrow,column,wanted,L.next(xs,key,narrow,i),v)) ->
  Answer(xs,key,narrow,column,wanted,i,
    S.choose(S.bit(Nat.is_eq(S.cell(S.row_at(xs,i),column),wanted)),S.bit(True{}),v)):
  (+ids,path,eq) = rest
  (i <> ids,(({==},(active,(inside,path))),
    found(Nat.is_eq(S.cell(S.row_at(xs,i),column),wanted),matched(ids,xs,column,wanted),v,eq)))

def branch(+xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +column: Nat, +wanted: Nat, +i: Nat,
           +next: S.Value, +v: S.Value, +a: Bool, +b: Bool,
           active: {Cmp.is_ge(Z.compare(i,0n)) == a : Bool}, inside: {Nat.is_lt(i,S.rows(xs)) == b : Bool},
           ok: {test(a,b,next) == S.bit(True{}) : S.Value},
           more: {next == S.bit(True{}) : S.Value} -> Answer(xs,key,narrow,column,wanted,L.next(xs,key,narrow,i),v)) ->
  Answer(xs,key,narrow,column,wanted,i,
    step(a,b,Nat.is_eq(S.cell(S.row_at(xs,i),column),wanted),v)):
  match a b:
    case True{} True{}:
      extend(xs,key,narrow,column,wanted,i,v,active,inside,more(ok))
    case True{} False{}:
      Empty.absurd(Answer(xs,key,narrow,column,wanted,i,S.Fault{}),
        %Equal.sym(S.Value,S.bit(False{}),S.bit(True{}),ok) : L.Enabled(_) Unit{})
    case False{} _:
      (Nil{},(ended(Z.compare(i,0n),active),{==}))

law complete:
  for n: Nat
  for +xs: List<&2,List<&2,Nat>>
  for +key: Nat
  for +narrow: Bool
  for +column: Nat
  for +wanted: Nat
  for +i: Nat
  for ok: {chain(n,xs,key,narrow,i) == S.bit(True{}) : S.Value}
  Answer(xs,key,narrow,column,wanted,i,search(n,xs,key,narrow,column,wanted,i))

def complete(n,xs,key,narrow,column,wanted,i,ok):
  match n:
    case 0n:
      Empty.absurd(Answer(xs,key,narrow,column,wanted,i,S.Fault{}),
        %Equal.sym(S.Value,S.Fault{},S.bit(True{}),ok) : L.Enabled(_) Unit{})
    case 1n+ +k:
      +j = L.next(xs,key,narrow,i)
      branch(xs,key,narrow,column,wanted,i,chain(k,xs,key,narrow,j),search(k,xs,key,narrow,column,wanted,j),
        Cmp.is_ge(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),{==},{==},ok,
        good => complete(k,xs,key,narrow,column,wanted,j,good))
