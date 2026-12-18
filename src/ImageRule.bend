import Base
import ./Semantics.bend as S
import ./SizeClass.bend as R
import ./Bits.bend as B
import ./Signed.bend as Z

# A missing result denotes a fault, including exhaustion. Short-circuit
# decisions deliberately discard faults on paths that were never taken.
def value(r: Maybe<&2,Bool>) -> S.Value:
  match r:
    case None{}: S.Fault{}
    case Some{b}: S.bit(b)

def pick(b: Bool,x: Maybe<&2,Bool>,y: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  Bool.pick(Maybe<&2,Bool>,b,x,y)

def any(first: Maybe<&2,Bool>,tail: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  match first:
    case None{}: None{}
    case Some{True{}}: Some{True{}}
    case Some{False{}}: tail

def open(+mode: Nat,n: Nat) -> Bool:
  Bool.or(Nat.is_eq(mode,1n),Bool.and(Nat.is_eq(mode,2n),Cmp.is_lt(Z.compare(n,0n))))

def variable(+row: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_eq(S.cell(row,0n),9n),Nat.is_ne(B.single(31n,S.cell(row,5n)),0n))

def decide(+row: List<&2,Nat>,element: Maybe<&2,Bool>,fields: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  +k = S.cell(row,0n)
  pick(variable(row),Some{True{}},
    pick(Nat.is_eq(k,3n),Some{Nat.is_ne(S.cell(row,10n),0n)},
      pick(Nat.is_eq(k,7n),Some{Nat.is_eq(S.cell(row,11n),0n)},
        pick(Nat.is_eq(k,5n),
          pick(open(S.cell(row,9n),S.cell(row,2n)),Some{True{}},element),fields))))

def head(xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> R.Cursor:
  R.first(xs,S.cell(row,0n),S.cell(row,3n))

def active(row: List<&2,Nat>) -> Bool:
  Nat.is_eq(B.single(19n,S.cell(row,1n)),0n)

def step(used: Bool,child: Maybe<&2,Bool>,tail: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  any(pick(used,child,Some{False{}}),tail)

def walk(nonnegative: Bool,inside: Bool,result: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  pick(nonnegative,pick(inside,result,None{}),Some{False{}})

def run(plan: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,at: R.Cursor) ->
  Maybe<&2,Bool>:
  match plan at:
    case S.Query{S.Visit{sub,fields}} R.At{+i}:
      +row = S.row_at(ys,i)
      pick(Nat.is_lt(i,S.rows(ys)),
        decide(row,run(sub,xs,ys,R.At{S.cell(row,1n)}),run(fields,xs,ys,head(xs,row))),None{})
    case S.Visit{sub,rest} R.At{+i}:
      +row = S.row_at(xs,i)
      walk(R.nonnegative(i),Nat.is_lt(i,S.rows(xs)),
        step(active(row),run(sub,xs,ys,R.At{R.wide(row,10n)}),run(rest,xs,ys,R.At{R.wide(row,6n)})))
    case S.Visit{_,_} R.NoFields{}: Some{False{}}
    case _ _: None{}

def plan(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Schedule:
  S.schedule(1n+S.rows(ys),1n+(1n+S.rows(xs)))

def result(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> Maybe<&2,Bool>:
  run(plan(xs,ys),xs,ys,R.At{i})
