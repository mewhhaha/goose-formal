import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./TripBank.bend as B
import ./TripLocals.bend as L
import ./TripHead.bend as H
import ./TripLower.bend as F
import ./TripLetters.bend as U
import ./TripPair.bend as K
import ./TripPrior.bend as P

# No earlier assignment may change either pointer, the frame base,
# the limit or the outer loop bound. The loop entry installs j = 1.
def initial(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+ls:W.Locals,
            +x:Nat,+j:Nat,+ca:Nat) ->
  {B.live(K.setup(B.cols(ys),U.tagged(ca,U.prefix(x,j,H.registers(i,L.caller(p,xs,q,ys,limit,i,ls)))))) ==
   B.live(B.activate(i,1n,i,ca,W.Flag{False{}},B.cols(ys),B.row(p,xs,q,ys,limit,i))) : W.Locals}:
  {==}

def both(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+ls:W.Locals,
         +x:Nat,+j:Nat,+ca:Nat,+y:Nat,+k:Nat) ->
  {B.live(K.setup(B.cols(ys),P.received(y,k,U.tagged(ca,U.prefix(x,j,H.registers(i,L.caller(p,xs,q,ys,limit,i,ls))))))) ==
   B.live(B.activate(i,1n,i,ca,W.Small{F.value(y)},B.cols(ys),B.row(p,xs,q,ys,limit,i))) : W.Locals}:
  {==}

def aligned(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+ls:W.Locals) ->
  K.Aligned(p,xs,q,ys,limit,i,U.found(i,xs,H.registers(i,L.caller(p,xs,q,ys,limit,i,ls)))):
  +j = U.first(i)
  +k = U.second(i)
  +x = W.byte(xs,j)
  +y = W.byte(xs,k)
  +ca = F.value(x)
  +start = H.registers(i,L.caller(p,xs,q,ys,limit,i,ls))
  +tag = U.tagged(ca,U.prefix(x,j,start))
  K.checked(B.row(p,xs,q,ys,limit,i),i,B.cols(ys),ca,F.value(y),tag,P.received(y,k,tag),
    Nat.is_lt(j,S.count(xs)),P.without_prior(i),Nat.is_lt(k,S.count(xs)),
    initial(p,xs,q,ys,limit,i,ls,x,j,ca),both(p,xs,q,ys,limit,i,ls,x,j,ca,y,k))
