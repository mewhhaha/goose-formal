import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./TokenMachine.bend as T
import ./Packing.bend as P
import ./Falling.bend as F
import ./Target.bend as Target

# A suffix ends at the size of its enclosing view, so only its start
# needs testing. Reuse the compiled slice law with the upper test erased.
def last(+n: Nat) -> {W.greater(n,n) == False{} : Bool}:
  %Equal.sym(Bool,W.greater(n,n),Bool.not(Nat.is_le(n,n)),P.greater(n,n)) :
    {_ == False{} : Bool}
  %Equal.sym(Bool,Nat.is_le(n,n),True{},F.same(n)) :
    {Bool.not(_) == False{} : Bool}
  {==}

def shorter(large: Bool,+v: S.Value) ->
  {S.choose(S.bit(large),S.Fault{},v) == T.test(large,False{},v) : S.Value}:
  match large:
    case True{}: {==}
    case False{}: {==}

def suffix(+xs: List<&2,Nat>) -> S.Value:
  +n = S.count(xs)
  S.choose(S.bit(W.greater(14n,n)),S.Fault{},T.region(14n,S.difference(64n,n,14n),n,xs))

def select(trim: Bool,+v: S.Value) -> S.Value:
  S.seq(v,S.choose(S.bit(trim),S.apply(~S.subview,v,S.apply(~S.pair,S.word(14n),S.length(v))),v))

def bound(+xs: List<&2,Nat>) -> {suffix(xs) == T.checked(xs,14n,S.count(xs)) : S.Value}:
  +n = S.count(xs)
  +part = T.region(14n,S.difference(64n,n,14n),n,xs)
  %Equal.sym(Bool,W.greater(n,n),False{},last(n)) :
    {suffix(xs) == T.test(W.greater(14n,n),_,part) : S.Value}
  shorter(W.greater(14n,n),part)

def trimmed(+xs: List<&2,Nat>) ->
  {suffix(xs) == select(True{},S.view(xs)) : S.Value}:
  Equal.trans(S.Value,suffix(xs),T.checked(xs,14n,S.count(xs)),select(True{},S.view(xs)),
    bound(xs),T.slice(xs,14n,S.count(xs)))

def picked(trim: Bool,+xs: List<&2,Nat>) -> S.Value:
  S.choose(S.bit(trim),suffix(xs),S.view(xs))

def received(+inside: Cmp, +trim: Bool, +row: List<&2,Nat>) ->
  {S.choose(S.bit(Cmp.is_ge(inside)),S.Fault{},
     S.choose(S.bit(Cmp.is_lt(inside)),picked(trim,S.view_bytes(row)),S.Fault{})) ==
   select(trim,S.as_slice(S.within(Cmp.is_lt(inside),S.Good{S.Row{row}}))) : S.Value}:
  match inside trim:
    case LT{} True{}: trimmed(S.view_bytes(row))
    case LT{} False{}: {==}
    case EQ{} _: {==}
    case GT{} _: {==}

def branches(+sign: Cmp, +inside: Cmp, +trim: Bool, +row: List<&2,Nat>) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),
     S.choose(S.bit(Cmp.is_ge(inside)),S.Fault{},
       S.choose(S.bit(Cmp.is_lt(inside)),picked(trim,S.view_bytes(row)),S.Fault{})),
     S.view(Nil{})) ==
   S.choose(S.bit(Cmp.is_lt(sign)),S.view(Nil{}),
     select(trim,S.as_slice(S.within(Cmp.is_lt(inside),S.Good{S.Row{row}})))) : S.Value}:
  match sign:
    case LT{}: {==}
    case EQ{}: received(inside,trim,row)
    case GT{}: received(inside,trim,row)

def Target.execution(i,trim,xs,ptr,record,m):
  match trim:
    case True{}:
      +i = i
      +xs = xs
      branches(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),True{},S.row_at(xs,i))
    case False{}:
      +i = i
      +xs = xs
      branches(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),False{},S.row_at(xs,i))
