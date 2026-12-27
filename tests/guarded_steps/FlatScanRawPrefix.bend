import Base
import ./CodeSplit.bend as A
import ./FlatScanPath.bend as P
import ./FlatScanRawAlias.bend as Y
import ./FlatScanRawBound.bend as B
import ./FlatScanRawCut.bend as C
import ./FlatScanRawIndex.bend as I
import ./FlatScanRawMove.bend as J
import ./FlatScanRawSplit.bend as L
import ./FlatScanRawTable.bend as H
import ./FlatScanTarget.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def checked(+c: W.Code,+test: Cmp,+f: W.Flow,+out: W.Flow,+m: Nat,+n: Nat,
            next: {L.run(c,f,m,n) == Bool.pick(W.Flow,Cmp.is_lt(test),out,W.Trap{}) : W.Flow}) ->
  {L.run(c,Bool.pick(W.Flow,Cmp.is_ge(test),W.Trap{},f),m,n) ==
   Bool.pick(W.Flow,Cmp.is_lt(test),out,W.Trap{}) : W.Flow}:
  match test:
    case LT{}: next
    case EQ{}: L.trap(c,m,n)
    case GT{}: L.trap(c,m,n)

def inside(+c: W.Code,+b: Bool,+f: W.Flow,+out: W.Flow,+m: Nat,+n: Nat,
           next: {L.run(c,f,m,n) == out : W.Flow}) ->
  {L.run(c,Bool.pick(W.Flow,b,f,W.Trap{}),m,n) == Bool.pick(W.Flow,b,out,W.Trap{}) : W.Flow}:
  match b:
    case True{}: next
    case False{}: L.trap(c,m,n)

def padding(+c: W.Code,+b: Bool,+f: W.Flow,+ls: W.Locals,+ys: K.Rows(),+out: W.Flow,+m: Nat,+n: Nat,
            next: {L.run(c,f,m,n) == out : W.Flow}) ->
  {L.run(c,Bool.pick(W.Flow,b,f,W.Jump{0n,ls,R.state(ys)}),m,n) ==
   Bool.pick(W.Flow,b,out,W.Jump{0n,ls,R.state(ys)}) : W.Flow}:
  match b:
    case True{}: next
    case False{}: L.jump(c,0n,ls,R.state(ys),m,n)

def cursor(c: W.Code) -> W.Code:
  A.after(17n,c)

def pointer(c: W.Code) -> W.Code:
  A.after(8n,cursor(c))

def active(c: W.Code) -> W.Code:
  A.after(18n,pointer(c))

def header(c: W.Code) -> W.Code:
  A.after(1n,active(c))

def element(c: W.Code) -> W.Code:
  A.after(17n,header(c))

def decision(c: W.Code) -> W.Code:
  A.after(25n,element(c))

def Segment(c: W.Code,k: Nat,f: W.Flow,g: W.Flow,m: Nat,n: Nat) -> Type:
  {L.run(A.take(k,c,W.End{}),f,m,n) == g : W.Flow}

# The code starts after the signed cursor test. Split off each prefix
# before the next test, retaining the actual locals in the resulting flow.
def Steps(+c: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+j: Nat,+m: Nat,+n: Nat) -> Type:
  +i = S.link(True{},j)
  +s = C.links(a,xs,ls)
  +t = B.checked(a,xs,ls,j)
  +u = J.moved(a,xs,ls,j)
  +v = H.frame(a,u)
  +w = I.row(a,xs,ls,j)
  Segment(c,17n,R.start(ls,ys),R.start(s,ys),m,n) &
  Segment(cursor(c),8n,R.start(s,ys),Bool.pick(W.Flow,Nat.is_ge(i,S.rows(xs)),W.Trap{},R.start(t,ys)),m,n) &
  Segment(pointer(c),18n,R.start(t,ys),Bool.pick(W.Flow,Nat.is_lt(i,S.rows(xs)),R.start(u,ys),W.Trap{}),m,n) &
  Segment(active(c),1n,R.start(u,ys),
    Bool.pick(W.Flow,D.active(P.row(xs,j)),R.start(u,ys),W.Jump{0n,u,R.state(ys)}),m,n) &
  Segment(header(c),17n,R.start(u,ys),R.start(v,ys),m,n) &
  Segment(element(c),25n,R.start(v,ys),I.test(I.key(xs,j),S.rows(R.initial(a)),R.start(w,ys)),m,n)

def proved(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),
           +ls: W.Locals,+j: Nat,+m: Nat,+n: Nat,
           +owner: {W.get(ls,0n) == P.owner(a,xs) : W.Slot},
           cur: {W.get(ls,5n) == W.Full32{j} : W.Slot},
           alias: {W.get(ls,8n) == W.Flag{False{}} : W.Slot}) ->
  Steps(A.after(4n,Q.ops(im,fx,wd,fr)),a,xs,ys,ls,j,m,n):
  (C.header(im,fx,wd,fr,a,xs,ys,ls,m,n,owner),
   B.bound(im,fx,wd,fr,a,xs,ys,ls,m,n,j,cur),
   J.advance(im,fx,wd,fr,a,xs,ys,ls,m,n,j),
   Y.padding(im,fx,wd,fr,a,xs,ys,ls,m,n,j,alias),
   H.table(im,fx,wd,fr,a,xs,ys,J.moved(a,xs,ls,j),m,n,owner),
   I.locate(im,fx,wd,fr,a,xs,ys,ls,m,n,j))

def join(+c: W.Code,+k: Nat,+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,+out: W.Flow,
         part: Segment(c,k,f,g,m,n),next: {L.run(A.after(k,c),g,m,n) == out : W.Flow}) ->
  {L.run(c,f,m,n) == out : W.Flow}:
  Equal.trans(W.Flow,L.run(c,f,m,n),L.run(A.after(k,c),g,m,n),out,L.follow(c,k,f,g,m,n,part),next)

def selected(+c: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+j: Nat,m: Nat,n: Nat) -> W.Flow:
  +u = J.moved(a,xs,ls,j)
  +w = I.row(a,xs,ls,j)
  +go = L.run(decision(c),R.start(w,ys),m,n)
  Bool.pick(W.Flow,Nat.is_lt(S.link(True{},j),S.rows(xs)),
    Bool.pick(W.Flow,D.active(P.row(xs,j)),
      Bool.pick(W.Flow,Nat.is_lt(I.key(xs,j),S.rows(ys)),go,W.Trap{}),
      W.Jump{0n,u,R.state(ys)}),W.Trap{})

def execute(+c: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+j: Nat,+m: Nat,+n: Nat,
            same: {S.rows(ys) == S.rows(R.initial(a)) : Nat},steps: Steps(c,a,xs,ys,ls,j,m,n)) ->
  {L.run(c,R.start(ls,ys),m,n) == selected(c,a,xs,ys,ls,j,m,n) : W.Flow}:
  (first,bound,advance,skip,table,last) = steps
  +i = S.link(True{},j)
  +k = I.key(xs,j)
  +s = C.links(a,xs,ls)
  +t = B.checked(a,xs,ls,j)
  +u = J.moved(a,xs,ls,j)
  +v = H.frame(a,u)
  +w = I.row(a,xs,ls,j)
  +go = L.run(decision(c),R.start(w,ys),m,n)
  +live = D.active(P.row(xs,j))
  +hit = Bool.pick(W.Flow,Nat.is_lt(k,S.rows(ys)),go,W.Trap{})
  +todo = Bool.pick(W.Flow,live,hit,W.Jump{0n,u,R.state(ys)})
  +out = Bool.pick(W.Flow,Nat.is_lt(i,S.rows(xs)),todo,W.Trap{})
  +high = Bool.pick(W.Flow,Nat.is_ge(i,S.rows(xs)),W.Trap{},R.start(t,ys))
  +low = Bool.pick(W.Flow,Nat.is_lt(i,S.rows(xs)),R.start(u,ys),W.Trap{})
  +field = Bool.pick(W.Flow,live,R.start(u,ys),W.Jump{0n,u,R.state(ys)})
  +found = Bool.pick(W.Flow,Nat.is_lt(k,S.rows(ys)),R.start(w,ys),W.Trap{})
  query = Equal.trans(W.Flow,L.run(A.take(25n,element(c),W.End{}),R.start(v,ys),m,n),
    I.test(k,S.rows(R.initial(a)),R.start(w,ys)),found,last,I.current(k,S.rows(R.initial(a)),ys,R.start(w,ys),same))
  join(c,17n,R.start(ls,ys),R.start(s,ys),m,n,out,first,
    join(cursor(c),8n,R.start(s,ys),high,m,n,out,bound,
      checked(pointer(c),Nat.cmp(i,S.rows(xs)),R.start(t,ys),todo,m,n,
        join(pointer(c),18n,R.start(t,ys),low,m,n,out,advance,
          inside(active(c),Nat.is_lt(i,S.rows(xs)),R.start(u,ys),todo,m,n,
            join(active(c),1n,R.start(u,ys),field,m,n,todo,skip,
              padding(header(c),live,R.start(u,ys),u,ys,hit,m,n,
                join(header(c),17n,R.start(u,ys),R.start(v,ys),m,n,hit,table,
                  join(element(c),25n,R.start(v,ys),found,m,n,hit,query,
                    inside(decision(c),Nat.is_lt(k,S.rows(ys)),R.start(w,ys),go,m,n,{==}))))))))))
