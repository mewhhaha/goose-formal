import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D

# Where one call has got to: at its first statement, or in its walk with
# the borrowed row and the cursor.
type Place is Data:
  Enter{}
  At{row: List<&2,Nat>, cursor: Nat}

def is_kind(row: List<&2,Nat>, k: Nat) -> Bool:
  Nat.is_eq(D.wide(S.cell(row,2n)),k)

# Functions, function values and imports start a scope of their own.
def scope(+row: List<&2,Nat>) -> Bool:
  Bool.or(is_kind(row,3n),Bool.or(is_kind(row,43n),is_kind(row,1n)))

def names(row: List<&2,Nat>, x: Nat) -> Bool:
  Nat.is_eq(D.wide(S.cell(row,11n)),x)

def binds(+row: List<&2,Nat>, x: Nat) -> Bool:
  Bool.and(is_kind(row,10n),names(row,x))

# None is an index outside the table, a list of siblings that does not
# end, or more than 130 nested calls. The last needs a depth below zero,
# where the function itself may still answer. The entry condition rules
# out all three. The second search runs only after a first no.
def either(first: Maybe<&2,Bool>, then: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  match first:
    case Some{True{}}: Some{True{}}
    case Some{False{}}: then
    case None{}: None{}

def within(ok: Bool, answer: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  Bool.pick(Maybe<&2,Bool>,ok,answer,None{})

def begin(outside: Bool, inside: Bool, scope: Bool, hit: Bool, walk: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  Bool.pick(Maybe<&2,Bool>,outside,Some{False{}},within(inside,
    Bool.pick(Maybe<&2,Bool>,scope,Some{False{}},Bool.pick(Maybe<&2,Bool>,hit,Some{True{}},walk))))

def visit(done: Bool, inside: Bool, hit: Bool, child: Maybe<&2,Bool>, next: Maybe<&2,Bool>, tail: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  Bool.pick(Maybe<&2,Bool>,done,tail,within(inside,Bool.pick(Maybe<&2,Bool>,hit,Some{True{}},either(child,next))))

# The next depth must fit an i64. The cutoff keeps it far below that.
def deeper(p: S.Policy, d: Nat) -> Bool:
  match p:
    case S.Exact{}: S.safe(S.Plus{},63n,d,1n)
    case S.Modulo{m}: True{}

# The plan holds one list of siblings for every call that can still nest.
def find(plan: S.Schedule, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, at: Place) -> Maybe<&2,Bool>:
  match plan at:
    case S.Query{S.Visit{sub,rest}} _:
      +row = S.row_at(xs,i)
      begin(Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_gt(Z.compare(d,128n))),Nat.is_lt(i,S.rows(xs)),
        scope(row),binds(row,x),find(rest,p,xs,i,x,d,At{row,S.cell(row,4n)}))
    case S.Visit{+sub,rest} At{+row,+c}:
      +ok = deeper(p,d)
      +e = S.sum(64n,d,1n)
      +j = D.wide(c)
      +here = S.row_at(xs,j)
      visit(Cmp.is_lt(Z.compare32(c,0n)),Nat.is_lt(j,S.rows(xs)),Bool.and(names(here,x),is_kind(row,10n)),
        within(ok,find(sub,p,xs,j,x,e,Enter{})),
        find(rest,p,xs,i,x,d,At{row,S.cell(here,6n)}),
        either(either(within(ok,find(sub,p,xs,D.wide(S.cell(row,7n)),x,e,Enter{})),
                      within(ok,find(sub,p,xs,D.wide(S.cell(row,8n)),x,e,Enter{}))),
               within(ok,find(sub,p,xs,D.wide(S.cell(row,9n)),x,e,Enter{}))))
    case _ _: None{}

# A call at depth 0 can nest 129 more before the cutoff answers no.
# S.paced returns its limit, so every call gets the same budget of 130.
def search(p: S.Policy, +xs: List<&2,List<&2,Nat>>, i: Nat, x: Nat, d: Nat) -> Maybe<&2,Bool>:
  find(S.schedule(S.paced(1n+S.rows(xs),130n),2n+S.rows(xs)),p,xs,i,x,d,Enter{})

def result(p: S.Policy, xs: List<&2,List<&2,Nat>>, i: Nat, x: Nat, d: Nat) -> Maybe<&2,Bool>:
  search(p,xs,S.bits64(i),S.bits64(x),S.bits64(d))
