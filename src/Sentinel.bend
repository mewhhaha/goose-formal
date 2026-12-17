import Base
import ./Bounds.bend as A
import ./Semantics.bend as S
import ./Signed.bend as Z

# Follow signed links until a negative sentinel. The scan can also
# finish early on a selected row, before looking at its successor.
def step(stop: Bool, inside: Bool, found: Bool, yes: S.Value, no: S.Value, next: S.Value) -> S.Value:
  Bool.pick(S.Value,stop,no,S.within(inside,S.choose(S.bit(found),yes,next)))

def scan(~test: @+table:List<&2,List<&2,Nat>> -> @+row:List<&2,Nat> -> Bool,
         n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +i: Nat,
         +yes: S.Value, +no: S.Value) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      +row = S.row_at(xs,i)
      step(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),test(ys,row),yes,no,
        scan(~test,k,xs,ys,key,narrow,S.link(narrow,S.cell(row,key)),yes,no))

def Together(end: S.Value, result: S.Value, yes: S.Value, no: S.Value) -> Type:
  (&j:Nat -> &b:Bool -> A.Truth(Cmp.is_lt(Z.compare(j,0n))) &
    {end == S.word(j) : S.Value} & {result == S.choose(S.bit(b),yes,no) : S.Value})

def take(+found: Bool, +end: S.Value, +next: S.Value, +yes: S.Value, +no: S.Value,
         more: Together(end,next,yes,no)) ->
  Together(end,S.choose(S.bit(found),yes,next),yes,no):
  match found:
    case True{}:
      (j,b,neg,eq,rest) = more
      (j,True{},neg,eq,{==})
    case False{}: more

def one(+stop: Bool, +inside: Bool, seen: Bool, more: Bool, +found: Bool, +i: Nat,
        +end: S.Value, +next: S.Value, +yes: S.Value, +no: S.Value,
        sign: {Cmp.is_lt(Z.compare(i,0n)) == stop : Bool},
        ok: A.Truth(Bool.or(stop,Bool.and(inside,Bool.and(Bool.not(seen),more)))),
        go: A.Truth(more) -> Together(end,next,yes,no)) ->
  Together(Bool.pick(S.Value,stop,S.word(i),S.within(inside,end)),
    step(stop,inside,found,yes,no,next),yes,no):
  match stop inside seen:
    case True{} _ _:
      (i,False{},%Equal.sym(Bool,Cmp.is_lt(Z.compare(i,0n)),True{},sign) : A.Truth(_) Unit{},{==},{==})
    case False{} False{} _: match ok:
    case False{} True{} True{}: match ok:
    case False{} True{} False{}: take(found,end,next,yes,no,go(ok))

# The full path condition is sufficient for every choice of selector.
# It also supplies a negative endpoint when no row matches.
def finite(~test: @+table:List<&2,List<&2,Nat>> -> @+row:List<&2,Nat> -> Bool,
           n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
           +key: Nat, +narrow: Bool, +seen: List<&2,Nat>, +i: Nat,
           +yes: S.Value, +no: S.Value,
           ok: A.Truth(S.acyclic(n,xs,key,narrow,S.Always{},seen,i))) ->
  Together(S.follow(n,xs,key,narrow,S.Always{},i),scan(~test,n,xs,ys,key,narrow,i,yes,no),yes,no):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +row = S.row_at(xs,i)
      +j = S.link(narrow,S.cell(row,key))
      one(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.seen(seen,i),
        S.acyclic(k,xs,key,narrow,S.Always{},i <> seen,j),test(ys,row),i,
        S.follow(k,xs,key,narrow,S.Always{},j),scan(~test,k,xs,ys,key,narrow,j,yes,no),
        yes,no,{==},ok,more => finite(~test,k,xs,ys,key,narrow,i <> seen,j,yes,no,more))
