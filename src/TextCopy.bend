import Base
import ./Bounds.bend as A
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

# The bounds on each source view justify copying its exact bytes to the
# private message. A token outside the table contributes no bytes.
def own(n: Nat) -> A.Truth(Nat.is_le(n,n)):
  match n:
    case 0n: Unit{}
    case 1n+i: own(i)

def out_of_bounds(a: Bool, ok: A.Truth(Bool.and(a,False{}))) -> Empty:
  match a:
    case True{}: ok
    case False{}: ok

def bounds(lo: Nat, hi: Nat, end: Nat, ok: A.Truth(Bool.and(Nat.is_le(lo,hi),Nat.is_le(hi,end)))) ->
  A.Truth(Nat.is_le(Nat.add(lo,Nat.sub(hi,lo)),end)):
  match lo hi end:
    case 0n 0n _: ok
    case 0n 1n+h e: ok
    case 1n+l 0n _: match ok:
    case 1n+l 1n+h 0n: out_of_bounds(Nat.is_le(l,h),ok)
    case 1n+l 1n+h 1n+e: bounds(l,h,e,ok)

def fragment(v: S.Atom) -> List<&2,Nat>:
  match v:
    case S.View{off,n,data}: S.take_bytes(n,S.drop_bytes(off,data))
    case _: Nil{}

def saved(v: S.Atom) -> S.Value:
  S.Good{S.Buffer{Nil{},fragment(v)}}

def copy_if(ok: Bool, v: S.Value, yes: A.Truth(ok)) ->
  {S.within(ok,v) == v : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: match yes:

def copy(+off: Nat,+n: Nat,+data: List<&2,Nat>,yes: A.Truth(Nat.is_le(Nat.add(off,n),S.count(data)))) ->
  {S.part(S.Good{S.View{off,n,data}}) == saved(S.View{off,n,data}) : S.Value}:
  copy_if(Nat.is_le(Nat.add(off,n),S.count(data)),saved(S.View{off,n,data}),yes)

def Copied(+v: S.Atom) -> Type:
  {S.part(S.Good{v}) == saved(v) : S.Value}

def permitted(+missing: Bool, inside: Bool, +data: List<&2,Nat>, +row: List<&2,Nat>,
              ok: A.Truth(Bool.or(missing,Bool.and(inside,T.fits(row,S.count(data)))))) ->
  Copied(Bool.pick(S.Atom,missing,S.View{0n,0n,Nil{}},T.span(data,row))):
  match missing inside:
    case True{} _: {==}
    case False{} True{}:
      copy(T.start(row),Nat.sub(T.stop(row),T.start(row)),data,bounds(T.start(row),T.stop(row),S.count(data),ok))
    case False{} False{}: match ok:

def whole(+xs: List<&2,Nat>) ->
  {S.part(S.view(xs)) == saved(S.View{0n,S.count(xs),xs}) : S.Value}:
  copy(0n,S.count(xs),xs,own(S.count(xs)))

def checked(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat,
            +yes: {T.valid(data,rows,i) == True{} : Bool}) ->
  {S.part(T.expected(data,rows,i)) == saved(T.answer(data,rows,i)) : S.Value}:
  valid : A.Truth(T.valid(data,rows,i)) = %Equal.sym(Bool,T.valid(data,rows,i),True{},yes) : A.Truth(_) Unit{}
  %Equal.sym(Bool,T.valid(data,rows,i),True{},yes) :
    {S.part(S.within(_,S.Good{T.answer(data,rows,i)})) == saved(T.answer(data,rows,i)) : S.Value}
  permitted(T.missing(i,S.rows(rows)),Nat.is_lt(i,S.rows(rows)),data,S.row_at(rows,i),valid)
