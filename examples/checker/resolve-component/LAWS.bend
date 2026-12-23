import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Model.bend as M
import ./Bits.bend as B
import ./Names.bend as N

def negative(i: Nat) -> Bool:
  Cmp.is_lt(Z.compare(i,0n))

def record(data: List<&2,Nat>, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, ts: List<&2,List<&2,Nat>>, ss: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(0n,S.view(data),S.put(3n,S.table(xs),S.put(4n,S.table(ys),S.put(5n,S.table(ts),S.put(11n,S.table(ss),S.blank())))))

# The answer and the program afterwards. Only the symbols can change.
def pair(b: Bool, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>) -> S.Value:
  S.apply(~S.pair,S.bit(b),record(data,xs,ys,ts,ss))

# A field can match unless it is padding.
def named(node: List<&2,Nat>) -> Bool:
  Nat.is_eq(B.single(19n,S.cell(node,1n)),0n)

def spelling(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +id: Nat, +token: Nat) -> S.Value:
  N.result(Nat.is_eq(id,token),data,N.load(xs,id),N.load(xs,token))

def visit(candidate: Bool, test: S.Value, i: Nat, +more: S.Value) -> S.Value:
  Bool.pick(S.Value,candidate,S.choose(test,S.word(i),more),more)

def step(stop: Bool, inside: Bool, +i: Nat, v: S.Value) -> S.Value:
  Bool.pick(S.Value,stop,S.word(i),S.within(inside,v))

# The cursor of the first field that is not padding and has the wanted
# spelling, or the negative link that ends the chain. Padding is never
# compared, and nothing after the first match is read.
def find(n: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +token: Nat, +i: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      +row = S.row_at(ys,D.wide(i))
      step(Cmp.is_lt(Z.compare32(i,0n)),Nat.is_lt(D.wide(i),S.rows(ys)),i,
        visit(named(row),spelling(data,xs,D.wide(S.cell(row,3n)),token),i,
          find(k,data,xs,ys,token,S.cell(row,6n))))

def resume(v: S.Value, next: @i:Nat -> S.Value) -> S.Value:
  match v:
    case S.Good{S.Word{i}}: next(i)
    case _: S.Fault{}

# A constant field or a constant owner makes the component immutable.
def constant(node: List<&2,Nat>, kind: List<&2,Nat>) -> Bool:
  Bool.or(Nat.is_ne(B.masked(64n,S.cell(node,1n),2n),0n),Nat.is_ne(B.masked(64n,S.cell(kind,5n),4n),0n))

# Bind the symbol to its field, give it the field's type, and clear the
# mutable flag if required. Every other column and row keeps its value.
def bound(+ss: List<&2,List<&2,Nat>>, +sym: Nat, i: Nat, kind: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(S.replaced(ss,sym,13n,D.wide(i)),sym,1n,D.wide(kind))

def locked(constant: Bool, +ss: List<&2,List<&2,Nat>>, +sym: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,constant,S.replaced(ss,sym,5n,B.and_not(64n,S.cell(S.row_at(ss,sym),5n),8n)),ss)

def settle(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>,
           +sym: Nat, +owner: Nat, +i: Nat) -> S.Value:
  +node = S.row_at(ys,D.wide(i))
  Bool.pick(S.Value,Cmp.is_lt(Z.compare32(i,0n)),pair(False{},data,xs,ys,ts,ss),
    S.within(Nat.is_lt(D.wide(i),S.rows(ys)),
      Bool.pick(S.Value,Cmp.is_lt(Z.compare32(S.cell(node,10n),0n)),pair(False{},data,xs,ys,ts,ss),
        pair(True{},data,xs,ys,ts,locked(constant(node,S.row_at(ts,owner)),bound(ss,sym,i,S.cell(node,10n)),sym)))))

# A root structure: a structure type whose declaration has the root bit.
def structure(kind: List<&2,Nat>) -> Bool:
  Nat.is_eq(S.cell(kind,0n),8n)

def rooted(+node: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_eq(D.wide(S.cell(node,2n)),5n),Nat.is_ne(B.single(43n,S.cell(node,1n)),0n))

def member(eligible: Bool, inside: Bool, usable: Bool, +no: S.Value, search: S.Value) -> S.Value:
  Bool.pick(S.Value,eligible,S.within(inside,Bool.pick(S.Value,usable,search,no)),no)

def owned(neg: Bool, inside: Bool, no: S.Value, v: S.Value) -> S.Value:
  Bool.pick(S.Value,neg,no,S.within(inside,v))

# Only a component symbol without a field needs work.
def pending(done: Bool, yes: S.Value, inside: Bool, v: S.Value) -> S.Value:
  Bool.pick(S.Value,done,yes,S.within(inside,v))

def result(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat) -> S.Value:
  +symbol = S.row_at(ss,sym)
  +parent = S.cell(symbol,12n)
  +owner = S.cell(S.row_at(ss,parent),1n)
  +kind = S.row_at(ts,owner)
  +declaration = S.cell(kind,3n)
  +node = S.row_at(ys,declaration)
  +no = pair(False{},data,xs,ys,ts,ss)
  S.within(Nat.is_lt(sym,S.rows(ss)),
    pending(Bool.or(negative(parent),Cmp.is_ge(Z.compare(S.cell(symbol,13n),0n))),pair(True{},data,xs,ys,ts,ss),
      Nat.is_lt(parent,S.rows(ss)),
      owned(negative(owner),Nat.is_lt(owner,S.rows(ts)),no,
        member(Bool.and(structure(kind),Cmp.is_ge(Z.compare(declaration,0n))),Nat.is_lt(declaration,S.rows(ys)),
          Bool.and(rooted(node),Bool.not(negative(S.cell(kind,7n)))),no,
          resume(find(1n+S.rows(ys),data,xs,ys,S.cell(symbol,0n),S.cell(node,4n)),
            i => settle(data,xs,ys,ts,ss,sym,owner,i))))))

# This agreement includes faults.
law resolved:
  for +data: List<&2,Nat>
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +ts: List<&2,List<&2,Nat>>
  for +ss: List<&2,List<&2,Nat>>
  for +sym: Nat
  {M.run(data,xs,ys,ts,ss,sym) == result(data,xs,ys,ts,ss,sym) : S.Value}
