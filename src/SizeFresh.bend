import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeBounds.bend as B
import ./SizeGuarded.bend as G

# Recompute the size class without reading or writing either memo
# column. The ranked layout premise excludes exhausted schedules,
# out-of-range indices and invalid declaration links. Outside that
# domain the default values below have no correctness claim.
def promote(+xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>, +c: D.Class) -> D.Class:
  +d = S.cell(row,3n)
  +root = D.root(S.row_at(xs,d))
  Bool.pick(D.Class,Nat.is_eq(D.size(c),0n),c,
    Bool.pick(D.Class,B.active(row),Bool.pick(D.Class,root,D.Class2{},c),c))

def decide(+xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>, kind: D.Decision,
           loop: @+j:D.Cursor -> @+a:D.Class -> D.Class) -> D.Class:
  match kind:
    case D.Direct{c}: c
    case D.Fields{j,a}: promote(xs,row,loop(j,a))

def query(+xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>, i: Nat,
          loop: @+j:D.Cursor -> @+a:D.Class -> D.Class) -> D.Class:
  Bool.pick(D.Class,Cmp.is_lt(Z.compare(i,0n)),D.Class0{},decide(xs,row,D.choose(xs,row),loop))

def level(+row: List<&2,Nat>, +a: D.Class, child: D.Class) -> D.Class:
  Bool.pick(D.Class,D.active(row),D.maximum(a,child),a)

def visit(+xs: List<&2,List<&2,Nat>>, at: D.Cursor, +a: D.Class,
          child: @+k:Nat -> D.Class, tail: @+j:D.Cursor -> @+b:D.Class -> D.Class) -> D.Class:
  match at:
    case D.At{+i}:
      +row = S.row_at(xs,i)
      +b = level(row,a,child(D.wide(row,10n)))
      Bool.pick(D.Class,D.nonnegative(i),tail(D.At{D.wide(row,6n)},b),a)
    case _: a

def eval(s: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, at: D.Cursor, a: D.Class) -> D.Class:
  match s:
    case S.Query{fields}:
      match at:
        case D.At{+i}:
          query(xs,S.row_at(ys,i),i,+j => +b => eval(fields,xs,ys,j,b))
        case _: D.Class0{}
    case S.Visit{sub,rest}:
      visit(xs,at,a,+k => eval(sub,xs,ys,D.At{k},D.Class0{}),+j => +b => eval(rest,xs,ys,j,b))
    case _: D.Class0{}

def fresh(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, i: Nat) -> D.Class:
  eval(G.root(xs,ys),xs,ys,D.At{i},D.Class0{})

def value(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, id: Nat) -> Nat:
  D.size(fresh(xs,ys,S.bits64(id)))
