import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeReturn.bend as R
import ./StorageSlot.bend as L
import ./TailCall.bend as K
import ./TailCode.bend as C
import ./TailFlow.bend as N
import ./TailGrow.bend as H
import ./TailRule.bend as U
import ./TailSearch.bend as D
import ./TailSteps.bend as E
import ./TailTests.bend as T
import ./Wasm.bend as W

# After a cache miss the answer starts as no. The type row is addressed
# once, then the search runs in its own block.
def piece(+from: Nat,+size: Nat) -> W.Code:
  A.take(size,A.after(from,C.main()),W.End{})

def cleared(ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Flag{False{}},ls}

def clear(+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat) ->
  {F.path(W.limited(piece(11n,4n),T.start(ls,ys,W.EmptyStack{}),m,n)) == T.start(cleared(ls),ys,W.EmptyStack{}) : W.Flow}:
  {==}

def tabled(+p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = L.types(p)
  W.SetAt{12n,L.table(h),W.SetAt{5n,h,cleared(ls)}}

def table(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {F.path(W.limited(piece(15n,17n),T.start(cleared(ls),ys,W.EmptyStack{}),m,n)) == T.start(tabled(R.owner(a,xs),ls),ys,W.EmptyStack{}) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),rec) :
    {F.path(T.read(piece(15n,17n),cleared(ls),ys,_,m,n)) == T.start(tabled(R.owner(a,xs),ls),ys,W.EmptyStack{}) : W.Flow}
  {==}

# The bound test and the address each read the key again.
def test(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {F.path(W.limited(piece(32n,8n),T.start(tabled(R.owner(a,xs),ls),ys,W.EmptyStack{}),m,n)) ==
   T.over(a,xs,ys,i,tabled(R.owner(a,xs),ls)) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {F.path(T.read(piece(32n,8n),tabled(R.owner(a,xs),ls),ys,_,m,n)) == T.over(a,xs,ys,i,tabled(R.owner(a,xs),ls)) : W.Flow}
  {==}

def ready(+p: W.Slot,+i: Nat,+ls: W.Locals) -> W.Locals:
  W.SetAt{5n,T.row(p,i),tabled(p,ls)}

def put(+a: R.ABI,+ys: U.Rows(),+i: Nat,+ws: W.Locals) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_lt(Nat.cmp(i,S.rows(R.initial(a)))),T.start(ws,ys,W.EmptyStack{}),W.Trap{})

def address(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {F.path(W.limited(piece(40n,6n),T.on_base(R.owner(a,xs),tabled(R.owner(a,xs),ls),ys),m,n)) == put(a,ys,i,ready(R.owner(a,xs),i,ls)) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {T.column(piece(40n,6n),a,xs,ys,tabled(R.owner(a,xs),ls),_,m,n) == put(a,ys,i,ready(R.owner(a,xs),i,ls)) : W.Flow}
  {==}

def row(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {F.path(W.limited(J.emit(J.prefix(piece(32n,8n)),piece(40n,6n)),T.start(tabled(R.owner(a,xs),ls),ys,W.EmptyStack{}),m,n)) ==
   L.bounded(Nat.cmp(i,S.rows(R.initial(a))),T.start(ready(R.owner(a,xs),i,ls),ys,W.EmptyStack{})) : W.Flow}:
  +ws = tabled(R.owner(a,xs),ls)
  T.guarded(J.prefix(piece(32n,8n)),piece(40n,6n),T.start(ws,ys,W.EmptyStack{}),Cmp.is_ge(Nat.cmp(i,S.rows(R.initial(a)))),
    T.on_base(R.owner(a,xs),ws,ys),put(a,ys,i,ready(R.owner(a,xs),i,ls)),m,n,
    test(a,xs,ys,i,ls,m,n,key),address(a,xs,ys,i,ls,m,n,key))

def known(+a: R.ABI,+xs: U.Rows(),+i: Nat,+ls: W.Locals,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
          key: {W.get(ls,1n) == W.Long{i} : W.Slot},bare: {W.shared(ls) == W.BaseLocals{} : W.Locals}) ->
  D.Known(a,xs,i,ready(R.owner(a,xs),i,ls)):
  +r = T.row(R.owner(a,xs),i)
  %rec : {H.Regs{W.get(ls,0n),W.get(ls,1n),W.Flag{False{}},r,W.Long{0n},W.shared(ls)} == H.Regs{_,W.Long{i},W.Flag{False{}},r,W.Long{0n},W.BaseLocals{}} : H.Regs}
  %key : {H.Regs{W.get(ls,0n),W.get(ls,1n),W.Flag{False{}},r,W.Long{0n},W.shared(ls)} == H.Regs{W.get(ls,0n),_,W.Flag{False{}},r,W.Long{0n},W.BaseLocals{}} : H.Regs}
  %bare : {H.Regs{W.get(ls,0n),W.get(ls,1n),W.Flag{False{}},r,W.Long{0n},W.shared(ls)} == H.Regs{W.get(ls,0n),W.get(ls,1n),W.Flag{False{}},r,W.Long{0n},_} : H.Regs}
  {==}

# The code from the miss to the end of the search block.
def code(+q: C.Kit,+child: W.Code,+c: W.Code) -> W.Code:
  A.take(35n,A.after(11n,C.main()),W.Block{C.inner(q,child,c),W.End{}})

def choice(+d: Nat,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+m: Nat) -> X.Reply:
  U.choose(K.mode(m),xs,ys,i,+zs => +k => U.run(d,K.mode(m),xs,zs,k))

def entered(+d: Nat,+q: C.Kit,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,ys),
            +here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},+sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
            +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},+bare: {W.shared(ls) == W.BaseLocals{} : W.Locals},
            ih: D.Below(d,child,a,xs,m)) ->
  N.Meets(N.Top{},code(q,child,D.turns(q,xs)),T.start(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,choice(d,xs,ys,i,m)):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +r = choice(d,xs,ys,i,m)
  +b = Nat.cmp(i,S.rows(R.initial(a)))
  +c = code(q,child,D.turns(q,xs))
  +ws = tabled(p,ls)
  +vs = ready(p,i,ls)
  +out = Bool.pick(X.Reply,Cmp.is_lt(b),r,X.Failed{})
  %D.present(Cmp.is_lt(b),r,here) : N.Meets(N.Top{},c,T.start(ls,ys,W.EmptyStack{}),m,n,p,i,_)
  N.then(N.Top{},J.prefix(piece(11n,4n)),A.after(4n,c),T.start(ls,ys,W.EmptyStack{}),T.start(cleared(ls),ys,W.EmptyStack{}),m,n,p,i,out,clear(ls,ys,m,n),
    N.then(N.Top{},J.prefix(piece(15n,17n)),A.after(21n,c),T.start(cleared(ls),ys,W.EmptyStack{}),T.start(ws,ys,W.EmptyStack{}),m,n,p,i,out,table(a,xs,ys,ls,m,n,rec),
      N.then(N.Top{},J.prefix(piece(32n,14n)),A.after(35n,c),T.start(ws,ys,W.EmptyStack{}),L.bounded(b,T.start(vs,ys,W.EmptyStack{})),m,n,p,i,out,row(a,xs,ys,i,ls,m,n,key),
        N.bounded(N.Top{},A.after(35n,c),b,T.start(vs,ys,W.EmptyStack{}),m,n,p,i,r,
          E.enter(N.Top{},C.inner(q,child,D.turns(q,xs)),W.End{},vs,ys,m,n,p,i,r,
            D.searched(d,q,child,a,xs,ys,i,vs,m,same,length,known(a,xs,i,ls,rec,key,bare),here,sign,ih))))))
