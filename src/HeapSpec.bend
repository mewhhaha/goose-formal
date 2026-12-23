import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./NestSpec.bend as L

# Where one call has got to: at its first statement, or in its walk with
# the cursor.
type Place is Data:
  Enter{}
  At{cursor: Nat}

def is_kind(row: List<&2,Nat>, k: Nat) -> Bool:
  Nat.is_eq(D.wide(S.cell(row,2n)),k)

# Literals and local calls hold no name.
def plain(+row: List<&2,Nat>) -> Bool:
  Bool.or(Bool.or(Bool.or(Bool.or(Bool.or(is_kind(row,12n),is_kind(row,13n)),is_kind(row,14n)),is_kind(row,15n)),is_kind(row,16n)),is_kind(row,47n))

def names(row: List<&2,Nat>, x: Nat) -> Bool:
  Nat.is_eq(D.wide(S.cell(row,11n)),x)

# None is an index outside the table, a list of siblings that does not
# end, or more than 26 nested calls. The entry condition rules out all three.
def begin(outside: Bool, inside: Bool, name: Bool, hit: Bool, plain: Bool, kids: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  Bool.pick(Maybe<&2,Bool>,outside,Some{True{}},L.within(inside,
    Bool.pick(Maybe<&2,Bool>,name,Some{hit},Bool.pick(Maybe<&2,Bool>,plain,Some{False{}},kids))))

# An operand is searched only when its link is not negative.
def operand(there: Bool, answer: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  Bool.pick(Maybe<&2,Bool>,there,answer,Some{False{}})

def linked(c: Nat) -> Bool:
  Cmp.is_ge(Z.compare32(c,0n))

def visit(more: Bool, inside: Bool, child: Maybe<&2,Bool>, next: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  Bool.pick(Maybe<&2,Bool>,more,L.either(child,L.within(inside,next)),Some{False{}})

# The plan holds one list of siblings for every call that can still nest.
# A child past the cutoff answers yes before its own row is read.
def find(plan: S.Schedule, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, at: Place) -> Maybe<&2,Bool>:
  match plan at:
    case S.Query{S.Visit{+sub,rest}} _:
      +row = S.row_at(xs,i)
      +ok = L.deeper(p,d)
      +e = S.sum(64n,d,1n)
      begin(Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_gt(Z.compare(d,24n))),Nat.is_lt(i,S.rows(xs)),
        is_kind(row,17n),names(row,x),plain(row),
        L.either(operand(linked(S.cell(row,7n)),L.within(ok,find(sub,p,xs,D.wide(S.cell(row,7n)),x,e,Enter{}))),
        L.either(operand(linked(S.cell(row,8n)),L.within(ok,find(sub,p,xs,D.wide(S.cell(row,8n)),x,e,Enter{}))),
        L.either(operand(linked(S.cell(row,9n)),L.within(ok,find(sub,p,xs,D.wide(S.cell(row,9n)),x,e,Enter{}))),
          find(rest,p,xs,i,x,d,At{S.cell(row,4n)})))))
    case S.Visit{sub,rest} At{+c}:
      +j = D.wide(c)
      visit(linked(c),Nat.is_lt(j,S.rows(xs)),
        L.within(L.deeper(p,d),find(sub,p,xs,j,x,S.sum(64n,d,1n),Enter{})),
        find(rest,p,xs,i,x,d,At{S.cell(S.row_at(xs,j),6n)}))
    case _ _: None{}

# A call at depth 0 can nest 25 more before the cutoff answers yes.
def search(p: S.Policy, +xs: List<&2,List<&2,Nat>>, i: Nat, x: Nat, d: Nat) -> Maybe<&2,Bool>:
  find(S.schedule(S.paced(1n+S.rows(xs),26n),2n+S.rows(xs)),p,xs,i,x,d,Enter{})

def result(p: S.Policy, xs: List<&2,List<&2,Nat>>, i: Nat, x: Nat, d: Nat) -> Maybe<&2,Bool>:
  search(p,xs,S.bits64(i),S.bits64(x),S.bits64(d))
