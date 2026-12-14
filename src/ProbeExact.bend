import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Bucket.bend as K
import ./BucketIndex.bend as I
import ./Complement.bend as C
import ./Links.bend as L
import ./Positive.bend as P
import ./ProbeSource.bend as U
import ./ProbeStep.bend as V
import ./ProbeTable.bend as T
import ./Probing.bend as J
import ./Refine.bend as R
import ./Residue.bend as N
import ./Semantics.bend as S
import ./Signed.bend as Z

# Both arithmetic policies agree on each successful signed operation.
def signed(ok: Bool, +x: Nat, +y: Nat, policy: S.Policy,
           eq: {S.checked(ok,x) == S.word(y) : S.Value}) ->
  {S.decide(False{},policy,ok,x) == S.word(y) : S.Value}:
  match ok policy:
    case True{} S.Exact{}:
      eq
    case True{} S.Modulo{m}:
      eq
    case False{} +policy:
      Empty.absurd({S.decide(False{},policy,False{},x) == S.word(y) : S.Value},
        %Equal.sym(S.Value,S.Fault{},S.word(y),eq) : R.Defined(_)
        Unit{})

def previous(+k: Nat, +t: Nat, p: S.Policy, clear: {Z.high(2n+k,1n+t) == False{} : Bool}) ->
  {S.calculate_at(2n+k,S.Minus{},False{},p,S.word(1n+t),S.word(1n)) == S.word(t) : S.Value}:
  signed(S.safe(S.Minus{},2n+k,1n+t,1n),S.difference(3n+k,1n+t,1n),t,p,I.predecessor(k,t,clear))

def widen(+k: Nat, +t: Nat, clear: {Z.high(k,1n+t) == False{} : Bool}) ->
  {B.extend(k,32n,t) == t : Nat}:
  +x : Nat = 1n+t
  bound = P.below(k,x,
    %Equal.sym(Bool,Z.high(k,x),False{},clear) : {S.bit(Bool.not(_)) == S.bit(True{}) : S.Value}
    {==})
  %Equal.sym(Bool,Z.high(k,t),False{},T.sign(k,t,B.lower(t,Z.weight(k),bound))) :
    {B.fill(_,1n+k,32n,t) == t : Nat}
  {==}

def offset(+t: Nat, +p: S.Policy, ok: {Z.high(31n,1n+t) == False{} : Bool}) ->
  {S.widen32(S.calculate_at(31n,S.Minus{},False{},p,S.word(1n+t),S.word(1n))) == S.word(t) : S.Value}:
  +x = S.calculate_at(31n,S.Minus{},False{},p,S.word(1n+t),S.word(1n))
  L.twice({Z.high(31n,1n+t) == False{} : Bool},{S.widen32(x) == S.word(t) : S.Value},
    R.duplicate(Bool,Z.high(31n,1n+t),False{},ok),a => b =>
    %Equal.sym(S.Value,x,S.word(t),previous(29n,t,p,a)) : {S.widen32(_) == S.word(t) : S.Value}
    %widen(31n,t,b) : {S.word(B.extend(31n,32n,t)) == S.word(_) : S.Value}
    {==})

def test(+ys: List<&2,List<&2,Nat>>, +id: Nat, +index: S.Value, p: S.Policy) -> S.Value:
  S.binary(S.Eq{},p,S.widen32(S.apply(~S.column,S.table(ys),S.apply(~S.pair,index,S.word(0n)))),S.word(id))

def load(+ys: List<&2,List<&2,Nat>>, +id: Nat, +j: Nat, p: S.Policy,
         inside: Z.Below(j,S.rows(ys))) ->
  {test(ys,id,S.word(j),p) == S.bit(J.accepts(1n+j,ys,id)) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(ys)),True{},N.smaller(j,S.rows(ys),inside)) :
    {S.binary(S.Eq{},p,S.widen32(S.within(_,S.word(T.get(ys,j)))),S.word(id)) ==
     S.bit(J.accepts(1n+j,ys,id)) : S.Value}
  {==}

def resolve(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +j: Nat, +p: S.Policy,
            +index: S.Value, eq: {index == S.word(j) : S.Value}, inside: Z.Below(j,S.rows(ys))) ->
  {U.with_index(U.root(xs,ys),S.word(id),S.word(1n+j),p,index) ==
   S.bit(J.accepts(1n+j,ys,id)) : S.Value}:
  %Equal.sym(S.Value,index,S.word(j),eq) : {test(ys,id,_,p) == S.bit(J.accepts(1n+j,ys,id)) : S.Value}
  load(ys,id,j,p,inside)

def inserted(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +x: Nat, +j: Nat, +p: S.Policy,
             equal: {x == 1n+j : Nat},
             eq: {S.widen32(S.calculate_at(31n,S.Minus{},False{},p,S.word(x),S.word(1n))) == S.word(j) : S.Value},
             inside: Z.Below(j,S.rows(ys))) ->
  {U.lookup(U.root(xs,ys),S.word(id),S.word(x),p) == S.bit(J.accepts(x,ys,id)) : S.Value}:
  +index = S.widen32(S.calculate_at(31n,S.Minus{},False{},p,S.word(x),S.word(1n)))
  %Equal.sym(S.Value,index,S.word(j),eq) :
    {U.with_index(U.root(xs,ys),S.word(id),S.word(x),p,_) == S.bit(J.accepts(x,ys,id)) : S.Value}
  %Equal.sym(Nat,x,1n+j,equal) :
    {U.with_index(U.root(xs,ys),S.word(id),S.word(_),p,S.word(j)) == S.bit(J.accepts(_,ys,id)) : S.Value}
  resolve(xs,ys,id,j,p,S.word(j),{==},inside)

def check(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, x: Nat, +p: S.Policy,
          valid: T.Valid(x,S.rows(ys))) ->
  {U.lookup(U.root(xs,ys),S.word(id),S.word(x),p) == S.bit(J.accepts(x,ys,id)) : S.Value}:
  match x:
    case 0n:
      {==}
    case 1n+ +j:
      (ok,inside) = valid
      inserted(xs,ys,id,1n+j,j,p,{==},offset(j,p,ok),inside)

def guard(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +i: Nat, +p: S.Policy,
          valid: A.Truth(S.references(xs,S.rows(ys))), bounds: Z.Below(i,S.rows(xs)) & Z.Below(i,S.rows(xs))) ->
  {U.guard(U.root(xs,ys),S.word(id),S.word(i),p) == S.bit(J.stop(J.Index{xs,ys,id},i)) : S.Value}:
  (a,b) = bounds
  +x = T.get(xs,i)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},N.smaller(i,S.rows(xs),a)) :
    {S.bind(S.within(_,S.word(x)),+v => U.lookup(U.root(xs,ys),S.word(id),v,p)) ==
     S.bit(J.accepts(x,ys,id)) : S.Value}
  check(xs,ys,id,x,p,T.reference(xs,S.rows(ys),i,valid,b))
