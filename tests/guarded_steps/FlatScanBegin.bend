import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./FlatScanDeclare.bend as P
import ./FlatScanEntry.bend as E
import ./FlatScanKind.bend as B
import ./FlatScanOuter.bend as O
import ./GuardDeclare.bend as D
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def loop(c: W.Code) -> W.Code:
  A.after(89n,B.fields(c))

def ready(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),i: Nat,ls: W.Locals) -> W.Locals:
  +d = D.declaration(ys,i)
  P.initial(P.tables(R.owner(a,xs),ls),d,D.first(xs,d))

# Split at the end of the declared-field setup. The suffix contains
# the whole linked scan, so only compare the preceding instructions.
def checked(+f: W.Code,front: {A.take(89n,f,W.End{}) == P.code() : W.Code}) ->
  {f == J.emit(J.prefix(P.code()),A.after(89n,f)) : W.Code}:
  +tail = A.after(89n,f)
  %O.restore(89n,f) : {_ == J.emit(J.prefix(P.code()),tail) : W.Code}
  %Equal.sym(W.Code,A.take(89n,f,W.End{}),P.code(),front) :
    {J.emit(J.prefix(_),tail) == J.emit(J.prefix(P.code()),tail) : W.Code}
  {==}

def shape(+xs: K.Rows(),+ys: K.Rows(),+child: W.Code) ->
  {B.fields(E.link(xs,ys,child)) == J.emit(J.prefix(P.code()),loop(E.link(xs,ys,child))) : W.Code}:
  checked(B.fields(E.link(xs,ys,child)),{==})

def following(+body: W.Code,+tail: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,
              code: {body == J.emit(J.prefix(P.code()),tail) : W.Code},
              step: {F.path(W.limited(P.code(),f,m,n)) == g : W.Flow}) ->
  {F.path(W.limited(body,f,m,n)) == F.path(W.limited(tail,g,m,n)) : W.Flow}:
  +p = J.prefix(P.code())
  +a = W.limited(J.emit(p,W.End{}),f,m,n)
  +out = F.path(W.limited(tail,g,m,n))
  %Equal.sym(W.Code,body,J.emit(p,tail),code) : {F.path(W.limited(_,f,m,n)) == out : W.Flow}
  %Equal.sym(W.Flow,W.limited(J.emit(p,tail),f,m,n),W.limited(tail,a,m,n),J.compose_at(p,tail,f,m,n)) :
    {F.path(_) == out : W.Flow}
  %Equal.sym(W.Code,J.emit(p,W.End{}),P.code(),{==}) :
    {F.path(W.limited(tail,W.limited(_,f,m,n),m,n)) == out : W.Flow}
  F.exec_at(tail,W.limited(P.code(),f,m,n),m,n,g,step)

def start(+a: R.ABI,+xs: K.Rows(),+zs: K.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,
          +body: W.Code,+tail: W.Code,front: {body == J.emit(J.prefix(P.code()),tail) : W.Code},
          owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
          actual: {Nat.is_lt(D.declaration(zs,i),S.rows(xs)) == True{} : Bool}) ->
  {F.path(W.limited(body,R.start(ls,zs),m,n)) ==
   F.path(W.limited(tail,R.start(ready(a,xs,zs,i,ls),zs),m,n)) : W.Flow}:
  +g = R.start(ready(a,xs,zs,i,ls),zs)
  +f = R.start(ls,zs)
  %actual : {F.path(W.limited(body,f,m,n)) ==
    F.path(W.limited(tail,Bool.pick(W.Flow,_,g,W.Trap{}),m,n)) : W.Flow}
  following(body,tail,f,P.target(xs,zs,P.tables(R.owner(a,xs),ls),D.declaration(zs,i)),m,n,
    front,P.entered(a,xs,zs,i,ls,m,n,owner,key,inside))
