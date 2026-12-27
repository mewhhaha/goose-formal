import Base
import ./CodeSplit.bend as A
import ./FlatScanOuter.bend as O
import ./FlatScanRestarted.bend as T
import ./FlatScanRule.bend as Z
import ./FlatScanVisit.bend as V
import ./Signed.bend as H
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

# Only a nonnegative cursor reaches the first read in the field body.
def Need(go: Bool,g: W.Flow,p: W.Slot,i: Nat,a: Z.Action) -> Type:
  match go:
    case True{}: T.Turn(g,p,i,a)
    case False{}: Unit

def checked(+f: W.Flow,+g: W.Flow,+p: W.Slot,+i: Nat,+a: Z.Action,
            same: {f == g : W.Flow},reply: T.Turn(g,p,i,a)) ->
  T.Turn(f,p,i,a):
  %Equal.sym(W.Flow,f,g,same) : T.Turn(_,p,i,a)
  reply

def decide(+o: Cmp,+f: W.Flow,+g: W.Flow,+mode: K.Mode,+p: W.Slot,+i: Nat,
           +xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,+r: Z.Route,
           stop: @neg: {Cmp.is_lt(o) == True{} : Bool} -> T.Turn(f,p,i,Z.Finished{j,b,True{},ys}),
           live: @pos: {Cmp.is_lt(o) == False{} : Bool} -> {f == g : W.Flow},
           next: Need(Cmp.is_ge(o),g,p,i,Z.select(mode,xs,ys,j,b,r))) ->
  T.Turn(f,p,i,Z.select(mode,xs,ys,j,b,Bool.pick(Z.Route,Cmp.is_ge(o),r,Z.EndScan{}))):
  match o:
    case LT{}: stop({==})
    case EQ{}: checked(f,g,p,i,Z.select(mode,xs,ys,j,b,r),live({==}),next)
    case GT{}: checked(f,g,p,i,Z.select(mode,xs,ys,j,b,r),live({==}),next)

def turn(+body: W.Code,+mode: K.Mode,+p: W.Slot,+i: Nat,+xs: K.Rows(),+ys: K.Rows(),
         +j: Nat,+b: Bool,+ls: W.Locals,+m: Nat,+limit: Nat,
         +prefix: {A.take(5n,body,W.End{}) == O.gate(W.End{}) : W.Code},
         frame: T.Live(ls,p,i,j,b,True{}),
         next: Need(Cmp.is_ge(H.compare32(j,0n)),T.visit(A.after(4n,body),ls,ys,m,limit),
                    p,i,Z.select(mode,xs,ys,j,b,V.enter(xs,ys,j)))) ->
  T.Turn(T.visit(body,ls,ys,m,limit),p,i,Z.step(mode,xs,ys,j,b)):
  (owner,key,+cur,seen,ok,alias,base) = frame
  +f = T.visit(body,ls,ys,m,limit)
  +g = T.visit(A.after(4n,body),ls,ys,m,limit)
  +o = H.compare32(j,0n)
  +r = V.enter(xs,ys,j)
  %Equal.sym(Z.Route,Z.route(xs,ys,j),Bool.pick(Z.Route,Cmp.is_ge(o),r,Z.EndScan{}),V.gate(xs,ys,j)) :
    T.Turn(f,p,i,Z.select(mode,xs,ys,j,b,_))
  decide(o,f,g,mode,p,i,xs,ys,j,b,r,
    neg => (ls,O.ended(body,ls,R.state(ys),m,limit,j,prefix,cur,neg),owner,key,cur,seen,ok,alias,base),
    pos => O.advanced(body,ls,R.state(ys),m,limit,j,prefix,cur,pos),
    next)
