import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticWord.bend as U
import ./TripLoad.bend as L
import ./TripCopy.bend as P
import ./TripJoin.bend as J
import ./TripBank.bend as B
import ./TripPair.bend as K
import ./TripLocals.bend as V
import ./TripHead.bend as H
import ./TripLetters.bend as A

# The outer header puts the row index into 9 before entering the
# body. The six instructions through local 12 establish both
# counters for the inner loop using the length of the second slice.
def initial() -> W.Code:
  Q.select(Q.outer(),0n,13n)

def first() -> W.Code:
  Q.select(Q.outer(),0n,40n)

def setup() -> W.Code:
  Q.select(Q.outer(),40n,6n)

def code() -> W.Code:
  Q.select(Q.outer(),0n,46n)

def start(i:Nat,ls:W.Locals,g:D.Grid) -> W.Flow:
  W.Run{W.SetAt{9n,W.Long{i},ls},W.EmptyStack{},D.state(g)}

def letters(+i:Nat,xs:List<&2,Nat>,ls:W.Locals) -> K.Letters:
  A.found(i,xs,H.registers(i,ls))

def entered(v:K.Letters,g:D.Grid) -> W.Flow:
  A.flow(v,P.rows(g))

def same(+i:Nat,+ls:W.Locals,+g:D.Grid) ->
  {H.done(i,ls,g) == U.stored(H.registers(i,ls),P.rows(H.initial(i,g))) : W.Flow}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def loaded(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {L.run(first(),start(i,V.caller(p,xs,q,ys,limit,i,ls),g),m) ==
   entered(letters(i,xs,V.caller(p,xs,q,ys,limit,i,ls)),H.initial(i,g)) : W.Flow}:
  +base = V.caller(p,xs,q,ys,limit,i,ls)
  +rows = P.rows(H.initial(i,g))
  +next = U.stored(H.registers(i,base),rows)
  +a = start(i,base,g)
  +end = entered(letters(i,xs,base),H.initial(i,g))
  Equal.trans(W.Flow,L.run(first(),a,m),L.run(A.body(),next,m),end,
    J.step(initial(),A.body(),a,m,next,
      Equal.trans(W.Flow,H.begin(i,base,g,m),H.done(i,base,g),next,
        H.stored(p,xs,q,ys,limit,i,ls,g,m),same(i,base,g))),
    A.complete(i,p,xs,H.registers(i,base),rows,m,{==},{==},{==}))

def ready(ys:List<&2,Nat>,v:K.Letters,g:D.Grid) -> W.Flow:
  match v:
    case K.Invalid{}: W.Trap{}
    case K.LettersAt{ca,prior,ls}: U.stored(K.setup(B.cols(ys),ls),P.rows(g))

def at(n:Nat,f:W.Flow,m:Nat) -> W.Flow:
  L.run(Q.select(setup(),n,6n),f,m)

def saved(ls:W.Locals) -> W.Locals:
  W.SetAt{11n,W.Long{1n},ls}

def count(+p:Nat,+xs:List<&2,Nat>,+ys:List<&2,Nat>,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
          end:{W.get(ls,5n) == W.Long{S.count(ys)} : W.Slot},
          input:{W.get(ls,0n) == W.DirectSlice{p,S.count(xs),xs} : W.Slot}) ->
  {L.run(setup(),U.stored(ls,rows),m) == U.stored(K.setup(B.cols(ys),ls),rows) : W.Flow}:
  +next = saved(ls)
  +target = U.stored(K.setup(B.cols(ys),ls),rows)
  %Equal.sym(W.Slot,W.get(ls,5n),W.Long{S.count(ys)},end) :
    {at(3n,W.push(_,next,W.EmptyStack{},U.live(rows)),m) == target : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),W.DirectSlice{p,S.count(xs),xs},input) :
    {at(5n,W.add64(S.count(ys),1n,_,next,W.EmptyStack{},U.live(rows)),m) == target : W.Flow}
  {==}

def prepared(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+v:K.Letters,+g:D.Grid,+m:Nat,
             +ok:K.Aligned(p,xs,q,ys,limit,i,v)) ->
  {L.run(setup(),entered(v,g),m) == ready(ys,v,g) : W.Flow}:
  match v:
    case K.Invalid{}: {==}
    case K.LettersAt{+ca,+prior,+ls}:
      +bank = B.cell(p,xs,q,ys,limit,i,1n,i,ca,prior)
      +fresh = K.setup(B.cols(ys),ls)
      count(p,xs,ys,ls,P.rows(g),m,B.read(fresh,bank,5n,ok),B.read(fresh,bank,0n,ok))

def complete(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
             ok:K.Aligned(p,xs,q,ys,limit,i,letters(i,xs,V.caller(p,xs,q,ys,limit,i,ls)))) ->
  {L.run(code(),start(i,V.caller(p,xs,q,ys,limit,i,ls),g),m) ==
   ready(ys,letters(i,xs,V.caller(p,xs,q,ys,limit,i,ls)),H.initial(i,g)) : W.Flow}:
  +base = V.caller(p,xs,q,ys,limit,i,ls)
  +v = letters(i,xs,base)
  +rows = H.initial(i,g)
  +a = start(i,base,g)
  +b = entered(v,rows)
  Equal.trans(W.Flow,L.run(code(),a,m),L.run(setup(),b,m),ready(ys,v,rows),
    J.step(first(),setup(),a,m,b,loaded(p,xs,q,ys,limit,i,ls,g,m)),
    prepared(p,xs,q,ys,limit,i,v,rows,m,ok))
