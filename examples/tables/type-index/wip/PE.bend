import Base
import ./CodeSplit.bend as C
import ./OrderedLink.bend as O
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./TypeIndex.bend as I
import ./TypeIndexAfter.bend as F
import ./TypeIndexLink.bend as K
import ./TypeIndexMachine.bend as X
import ./TypeIndexStep.bend as E
import ./TypeLink.bend as T
import ./Wasm.bend as W
import ./PA.bend as A
import ./PB.bend as D
import ./PN.bend as N
import ./PL.bend as L
import ./PK.bend as J
import ./PD.bend as Y
import ./PZ.bend as Q
import ./PF.bend as V
import ./TypeIndexResize.bend as R
import ./Bits.bend as B

def visited(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {W.index_visit(X.double(Target.code()),W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m) == Bool.pick(W.IndexTurn,Bool.not(Cmp.is_lt(Z.compare(x,S.multiply(64n,2n,S.rows(t))))),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}},W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{B.low(64n,B.shift(1n,x))},W.Unknown{}}) : W.IndexTurn}:
  {==}

def again(+k: Nat, +body: W.Code, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {L.turns(k,body,r,old,m,W.index_visit(body,W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)) == L.turns(1n+k,body,r,old,m,W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}}) : W.IndexTurn}:
  {==}

def more(+j: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +value: S.Value, next: {X.sizing(Target.code(),L.turns(j,X.double(Target.code()),r,old,m,W.index_visit(X.double(Target.code()),W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)),r,old,m,1n+S.rows(t)) == value : S.Value}) ->
  {X.sizing(Target.code(),L.turns(1n+j,X.double(Target.code()),r,old,m,W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}}),r,old,m,1n+S.rows(t)) == value : S.Value}:
  %again(j,X.double(Target.code()),t,a,b,n,x,r,d0,h0,d1,h1,d2,h2,old,m) : {X.sizing(Target.code(),_,r,old,m,1n+S.rows(t)) == value : S.Value}
  next

def ended(+k: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.sizing(Target.code(),L.turns(k,X.double(Target.code()),r,old,m,W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}}),r,old,m,1n+S.rows(t)) == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}:
  %L.leaves(k,X.double(Target.code()),r,old,m,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}) : {X.sizing(Target.code(),_,r,old,m,1n+S.rows(t)) == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  Y.rebuilds(t,a,b,n,x,r,d0,h0,d1,h1,d2,h2,old,m)

def sorted(c: Cmp, +leave: W.IndexTurn, +next: W.IndexTurn, +double: S.Value, +x: Nat, -f: @+v:S.Value -> S.Value, -h: W.IndexTurn -> S.Value,
           ends: {h(leave) == f(S.word(x)) : S.Value}, more: {h(next) == S.bind(double,f) : S.Value}) ->
  {h(Bool.pick(W.IndexTurn,Bool.not(Cmp.is_lt(c)),leave,next)) == S.bind(S.choose(S.bit(Cmp.is_lt(c)),double,S.word(x)),f) : S.Value}:
  match c:
    case LT{}: more
    case EQ{}: ends
    case GT{}: ends

# The doubling loop, from the visit with k more visits to go.
def sizes(k: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.sizing(Target.code(),L.turns(k,X.double(Target.code()),r,old,m,W.index_visit(X.double(Target.code()),W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)),r,old,m,1n+S.rows(t)) == S.bind(I.sizes(1n+k,S.Modulo{m},S.table(t),S.word(x)),+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}:
  match k:
    case 0n:
      %Equal.sym(W.IndexTurn,W.index_visit(X.double(Target.code()),W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m),Bool.pick(W.IndexTurn,Bool.not(Cmp.is_lt(Z.compare(x,S.multiply(64n,2n,S.rows(t))))),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}},W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{B.low(64n,B.shift(1n,x))},W.Unknown{}}),visited(t,a,b,n,x,r,d0,h0,d1,h1,d2,h2,old,m)) :
        {X.sizing(Target.code(),L.turns(0n,X.double(Target.code()),r,old,m,_),r,old,m,1n+S.rows(t)) == S.bind(I.sizes(1n,S.Modulo{m},S.table(t),S.word(x)),+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
      sorted(Z.compare(x,S.multiply(64n,2n,S.rows(t))),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}},W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{B.low(64n,B.shift(1n,x))},W.Unknown{}},I.sizes(0n,S.Modulo{m},S.table(t),S.word(B.low(64n,B.shift(1n,x)))),x,+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)),
        v => X.sizing(Target.code(),L.turns(0n,X.double(Target.code()),r,old,m,v),r,old,m,1n+S.rows(t)),ended(0n,t,a,b,n,x,r,d0,h0,d1,h1,d2,h2,old,m),{==})
    case 1n+j:
      +j = j
      %Equal.sym(W.IndexTurn,W.index_visit(X.double(Target.code()),W.Mutable{r,0n,old},W.Long{x},W.Unknown{},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m),Bool.pick(W.IndexTurn,Bool.not(Cmp.is_lt(Z.compare(x,S.multiply(64n,2n,S.rows(t))))),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}},W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{B.low(64n,B.shift(1n,x))},W.Unknown{}}),visited(t,a,b,n,x,r,d0,h0,d1,h1,d2,h2,old,m)) :
        {X.sizing(Target.code(),L.turns(1n+j,X.double(Target.code()),r,old,m,_),r,old,m,1n+S.rows(t)) == S.bind(I.sizes(1n+1n+j,S.Modulo{m},S.table(t),S.word(x)),+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))) : S.Value}
      sorted(Z.compare(x,S.multiply(64n,2n,S.rows(t))),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}},W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{B.low(64n,B.shift(1n,x))},W.Unknown{}},I.sizes(1n+j,S.Modulo{m},S.table(t),S.word(B.low(64n,B.shift(1n,x)))),x,+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)),
        v => X.sizing(Target.code(),L.turns(1n+j,X.double(Target.code()),r,old,m,v),r,old,m,1n+S.rows(t)),ended(1n+j,t,a,b,n,x,r,d0,h0,d1,h1,d2,h2,old,m),more(j,t,a,b,n,B.low(64n,B.shift(1n,x)),r,d0,h0,d1,h1,d2,h2,old,m,S.bind(I.sizes(1n+j,S.Modulo{m},S.table(t),S.word(B.low(64n,B.shift(1n,x)))),+size => S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),size),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))),sizes(j,t,a,b,n,B.low(64n,B.shift(1n,x)),r,d0,h0,d1,h1,d2,h2,old,m)))
