import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalCaller.bend as Caller
import ./DecimalField.bend as D
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./PROOF.bend as User
import ./Refine.bend as F
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./StoredNumber.bend as N
import ./Target.bend as Target
import ./Wasm.bend as W

def ended(+types: List<&2,List<&2,Nat>>,+xs: List<&2,Nat>,+id: Nat,+p1: Nat,+r: Nat,+d: Nat,+h: Nat,
          +i0: Nat,+i1: Nat,+i2: Nat,+m: Nat) -> W.Ended:
  +ls = Target.inputs(types,xs,id,p1,r,d,h,i0,i1,i2)
  W.beside_ended(Target.code(),W.get(ls,1n),ls,m,1n)

def fault() -> W.Ended:
  W.Ended{W.Unknown{},S.Fault{}}

# The name of a pool makes one call. Without a pool there is none.
def calls(+high: Bool,+c: Nat,+p1: Nat) -> D.Calls:
  Bool.pick(D.Calls,high,D.NoneLeft{},D.Pending{c,p1,L.prefix(),D.NoneLeft{}})

def rest(+high: Bool) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,high,[48n],[40n,41n])

def finish(+high: Bool,+c: Nat,+p1: Nat) -> W.Ended:
  W.Ended{D.slots(Target.writer0(),calls(high,c,p1)),P.result(Nil{},rest(high))}

def paths(+order: Cmp,+low: Bool,+c: Nat,+p1: Nat) -> W.Ended:
  Bool.pick(W.Ended,Cmp.is_ge(order),fault(),Bool.pick(W.Ended,Cmp.is_lt(order),
    Bool.pick(W.Ended,low,finish(True{},c,p1),finish(False{},c,p1)),fault()))

def ran(+types: List<&2,List<&2,Nat>>,+xs: List<&2,Nat>,+id: Nat,+p1: Nat,+r: Nat,+d: Nat,+h: Nat,
        +i0: Nat,+i1: Nat,+i2: Nat,+m: Nat) ->
  {ended(types,xs,id,p1,r,d,h,i0,i1,i2,m) ==
   paths(Nat.cmp(S.bits64(id),S.rows(types)),Cmp.is_lt(Z.order(Z.high(63n,L.pool(types,id)),False{},L.pool(types,id),0n)),
     L.pool(types,id),p1) : W.Ended}:
  {==}

def least(c: Nat) -> {Cmp.is_lt(Nat.cmp(c,0n)) == False{} : Bool}:
  match c:
    case 0n: {==}
    case 1n+n: {==}

def sign(+high: Bool,+c: Nat) -> {Cmp.is_lt(Z.order(high,False{},c,0n)) == high : Bool}:
  match high:
    case True{}: {==}
    case False{}: least(c)

def picked(+high: Bool,+c: Nat,+p1: Nat) ->
  {Bool.pick(W.Ended,high,finish(True{},c,p1),finish(False{},c,p1)) == finish(high,c,p1) : W.Ended}:
  match high:
    case True{}: {==}
    case False{}: {==}

def inner(order: Cmp,+low: Bool,+c: Nat,+p1: Nat,inside: {Cmp.is_lt(order) == True{} : Bool}) ->
  {paths(order,low,c,p1) == Bool.pick(W.Ended,low,finish(True{},c,p1),finish(False{},c,p1)) : W.Ended}:
  match order:
    case LT{}: {==}
    case EQ{}: Empty.absurd({fault() == Bool.pick(W.Ended,low,finish(True{},c,p1),finish(False{},c,p1)) : W.Ended},N.never(inside))
    case GT{}: Empty.absurd({fault() == Bool.pick(W.Ended,low,finish(True{},c,p1),finish(False{},c,p1)) : W.Ended},N.never(inside))

def settled(+order: Cmp,+high: Bool,+c: Nat,+p1: Nat,inside: {Cmp.is_lt(order) == True{} : Bool}) ->
  {paths(order,Cmp.is_lt(Z.order(high,False{},c,0n)),c,p1) == finish(high,c,p1) : W.Ended}:
  %Equal.sym(Bool,Cmp.is_lt(Z.order(high,False{},c,0n)),high,sign(high,c)) :
    {paths(order,_,c,p1) == finish(high,c,p1) : W.Ended}
  Equal.trans(W.Ended,paths(order,high,c,p1),Bool.pick(W.Ended,high,finish(True{},c,p1),finish(False{},c,p1)),finish(high,c,p1),
    inner(order,high,c,p1,inside),picked(high,c,p1))

# The machine prints the 64 bits of the stored number.
def meaning(+high: Bool,+c: Nat,+p1: Nat,fits: {B.low(64n,c) == c : Nat}) ->
  {S.concat(D.text(calls(high,c,p1)),rest(high)) ==
   Bool.pick(List<&2,Nat>,high,[48n],S.concat(L.prefix(),S.concat(S.signed_digits(c),[40n,41n]))) : List<&2,Nat>}:
  match high:
    case True{}: {==}
    case False{}:
      %Equal.sym(Nat,B.low(64n,c),c,fits) :
        {S.concat(S.concat(L.prefix(),S.signed_digits(_)),[40n,41n]) ==
         S.concat(L.prefix(),S.concat(S.signed_digits(c),[40n,41n])) : List<&2,Nat>}
      {==}

def executed(+types: List<&2,List<&2,Nat>>,+xs: List<&2,Nat>,+id: Nat,+p1: Nat,+r: Nat,+d: Nat,+h: Nat,
             +i0: Nat,+i1: Nat,+i2: Nat,+m: Nat,
             known: N.Known(Nat.is_lt(S.bits64(id),S.rows(types)),L.pool(types,id))) ->
  {W.field_result_of(ended(types,xs,id,p1,r,d,h,i0,i1,i2,m),xs,m) ==
   P.result(xs,L.origin(L.pool(types,id))) : S.Value}:
  (inside,fits) = known
  +c = L.pool(types,id)
  +high = Z.high(63n,c)
  +end = ended(types,xs,id,p1,r,d,h,i0,i1,i2,m)
  %meaning(high,c,p1,fits) : {W.field_result_of(end,xs,m) == P.result(xs,_) : S.Value}
  D.finished(end,calls(high,c,p1),Target.writer0(),rest(high),xs,m,
    Equal.trans(W.Ended,end,paths(Nat.cmp(S.bits64(id),S.rows(types)),Cmp.is_lt(Z.order(high,False{},c,0n)),c,p1),finish(high,c,p1),
      ran(types,xs,id,p1,r,d,h,i0,i1,i2,m),settled(Nat.cmp(S.bits64(id),S.rows(types)),high,c,p1,inside)),
    Caller.written(calls(high,c,p1),m))

def Target.execution(types,xs,id,p1,r,d,h,i0,i1,i2,m,allowed):
  +types = types
  +xs = xs
  +id = id
  +p1 = p1
  +r = r
  +d = d
  +h = h
  +i0 = i0
  +i1 = i1
  +i2 = i2
  +m = m
  +allowed = allowed
  +source = G.eval(C.tree(),C.inputs(types,xs,id),S.Exact{})
  +answer : S.Atom = S.Buffer{xs,L.origin(L.pool(types,id))}
  +end = ended(types,xs,id,p1,r,d,h,i0,i1,i2,m)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(types,xs,id),S.Modulo{m}),S.Good{answer},
     F.returned(C.tree(),C.inputs(types,xs,id),m,answer,
       Equal.trans(S.Value,source,Model.run(types,xs,id),S.Good{answer},
         Equal.sym(S.Value,Model.run(types,xs,id),source,User.translation(types,xs,id)),
         User.emitted(types,xs,id,User.given(types,xs,id,allowed))))) :
    {W.field_result_of(end,xs,m) == _ : S.Value}
  executed(types,xs,id,p1,r,d,h,i0,i1,i2,m,User.given(types,xs,id,allowed))
