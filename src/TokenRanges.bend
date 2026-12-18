import Base
import ./Semantics.bend as S
import ./Bounds.bend as A
import ./Token.bend as T
import ./Names.bend as N

# This is a sufficient invariant on a token table. A particular
# comparison may still be safe by identity or by its interned key.
def valid(xs: List<&2,List<&2,Nat>>, size: Nat) -> Bool:
  S.intervals(xs,1n,2n,size)

def impossible(+x: Bool, bad: A.Truth(False{})) -> {x == True{} : Bool}:
  match bad:

def head(+a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) ->
  {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: ok

def tail(+a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) ->
  {b == True{} : Bool}:
  match a:
    case True{}: ok
    case False{}: impossible(b,%Equal.sym(Bool,False{},True{},ok) : A.Truth(_) Unit{})

def fits(+xs: List<&2,List<&2,Nat>>, +size: Nat, +i: Nat,
         ok: {valid(xs,size) == True{} : Bool}, live: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {T.fits(S.row_at(xs,i),size) == True{} : Bool}:
  match xs i:
    case Nil{} 0n: impossible(T.fits([],size),%Equal.sym(Bool,False{},True{},live) : A.Truth(_) Unit{})
    case Nil{} 1n+_: impossible(T.fits([],size),%Equal.sym(Bool,False{},True{},live) : A.Truth(_) Unit{})
    case +row <> +more 0n: head(T.fits(row,size),valid(more,size),ok)
    case +row <> +more 1n+j: fits(more,size,j,tail(T.fits(row,size),valid(more,size),ok),live)

def available(+missing: Bool, +inside: Bool, +valid: Bool,
              ready: A.Truth(Bool.not(missing)) -> {inside == True{} : Bool},
              ok: {inside == True{} : Bool} -> {valid == True{} : Bool}) ->
  {Bool.or(missing,Bool.and(inside,valid)) == True{} : Bool}:
  match missing:
    case True{}: {==}
    case False{}:
      +live : {inside == True{} : Bool} = ready(Unit{})
      %Equal.sym(Bool,inside,True{},live) : {Bool.and(_,valid) == True{} : Bool} ok(live)

def present(+xs: List<&2,List<&2,Nat>>, +size: Nat, +id: Nat, ok: {valid(xs,size) == True{} : Bool}) ->
  {N.valid(size,N.load(xs,id)) == True{} : Bool}:
  +t = N.load(xs,id)
  available(N.missing(t),N.inside(t),T.fits(N.row(t),size),N.ready(xs,id),live => fits(xs,size,id,ok,live))

def allowed(+eq: Bool, +fast: Bool, +a: Bool, +b: Bool, x: {a == True{} : Bool}, y: {b == True{} : Bool}) ->
  {Bool.or(eq,Bool.or(fast,Bool.and(a,b))) == True{} : Bool}:
  match eq fast:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}:
      %Equal.sym(Bool,a,True{},x) : {Bool.and(_,b) == True{} : Bool} y

def safe(+xs: List<&2,List<&2,Nat>>, +size: Nat, +i: Nat, +j: Nat, +ok: {valid(xs,size) == True{} : Bool}) ->
  {N.safe(Nat.is_eq(i,j),size,N.load(xs,i),N.load(xs,j)) == True{} : Bool}:
  +a = N.load(xs,i)
  +b = N.load(xs,j)
  allowed(Nat.is_eq(i,j),N.shortcut(a,b),N.valid(size,a),N.valid(size,b),
    present(xs,size,i,ok),present(xs,size,j,ok))
