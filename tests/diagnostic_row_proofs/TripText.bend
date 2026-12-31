import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Modular.bend as M
import ./TripAccess.bend as D
import ./TripOuterStage.bend as X
import ./TripLower.bend as L
import ./TripRead.bend as T
import ./TripPrior.bend as P
import ./TripPair.bend as K
import ./TripLetters.bend as U

# Bring the two source reads to the same decision as the compiled code.
# The first character has no predecessor. It never forces the second
# read, including the wraparound subtraction.
def next(+m:Nat,+fuel:Nat,+env:List<&2,S.Value>,+a:S.Value,+b:S.Value,+c:S.Atom,+i:Nat,letters:K.Letters) -> S.Value:
  match letters:
    case K.Invalid{}: S.Fault{}
    case K.LettersAt{ca,prior,ls}:
      X.start(m,fuel,env,a,b,S.Good{c},i,S.word(ca),S.word(prior),X.next(m,D.at(4n,env)))

def paired(+m:Nat,+fuel:Nat,+env:List<&2,S.Value>,+a:S.Value,+b:S.Value,+c:S.Atom,+i:Nat,
           +ca:Nat,+prior:Nat,+ls:W.Locals,+below:W.Locals,+ok:Bool,+order:Cmp,+valid:Bool) ->
  {X.open_row(m,fuel,env,a,b,S.Good{c},i,
      Bool.pick(S.Value,ok,S.word(ca),S.Fault{}),
      S.choose(S.bit(Cmp.is_gt(order)),Bool.pick(S.Value,valid,S.word(prior),S.Fault{}),S.word(0n))) ==
   next(m,fuel,env,a,b,c,i,K.pair(ca,prior,ls,below,ok,Cmp.is_le(order),valid)) : S.Value}:
  match ok order valid:
    case False{} LT{} False{}: {==}
    case False{} LT{} True{}: {==}
    case False{} EQ{} False{}: {==}
    case False{} EQ{} True{}: {==}
    case False{} GT{} False{}: {==}
    case False{} GT{} True{}: {==}
    case True{} LT{} False{}: {==}
    case True{} LT{} True{}: {==}
    case True{} EQ{} False{}: {==}
    case True{} EQ{} True{}: {==}
    case True{} GT{} False{}: {==}
    case True{} GT{} True{}: {==}

def letter(+xs:List<&2,Nat>,+j:Nat) -> S.Value:
  Bool.pick(S.Value,Nat.is_lt(j,S.count(xs)),S.word(L.value(W.byte(xs,j))),S.Fault{})

def pull(+m:Nat,+env:List<&2,S.Value>,+xs:List<&2,Nat>,+i:Nat,+n:Nat,
         eq:{D.at(0n,env) == S.view(xs) : S.Value}) ->
  {X.read(m,env,i,n) == T.source(xs,S.difference(64n,i,n),m) : S.Value}:
  %Equal.sym(S.Value,D.at(0n,env),S.view(xs),eq) :
    {M.fn89451(m,S.apply(~S.index,_,S.calculate(S.Minus{},False{},S.Modulo{m},S.word(i),S.word(n)))) ==
     T.source(xs,S.difference(64n,i,n),m) : S.Value}
  {==}

def load(+m:Nat,+env:List<&2,S.Value>,+xs:List<&2,Nat>,+i:Nat,+n:Nat,
         eq:{D.at(0n,env) == S.view(xs) : S.Value}) ->
  {X.read(m,env,i,n) == letter(xs,S.difference(64n,i,n)) : S.Value}:
  +j = S.difference(64n,i,n)
  Equal.trans(S.Value,X.read(m,env,i,n),T.source(xs,j,m),letter(xs,j),
    pull(m,env,xs,i,n,eq),T.read(xs,j,m,Nat.is_lt(j,S.count(xs)),{==}))

def prior(+xs:List<&2,Nat>,+i:Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_gt(Z.compare(i,1n))),letter(xs,U.second(i)),S.word(0n))

def earlier(+m:Nat,+env:List<&2,S.Value>,+xs:List<&2,Nat>,+i:Nat,
            eq:{D.at(0n,env) == S.view(xs) : S.Value}) ->
  {X.old(m,env,i) == prior(xs,i) : S.Value}:
  %Equal.sym(S.Value,X.read(m,env,i,2n),letter(xs,U.second(i)),load(m,env,xs,i,2n,eq)) :
    {S.choose(S.bit(Cmp.is_gt(Z.compare(i,1n))),_,S.word(0n)) == prior(xs,i) : S.Value}
  {==}

def complete(+m:Nat,+fuel:Nat,+env:List<&2,S.Value>,+a:S.Value,+b:S.Value,+c:S.Atom,+i:Nat,
             +xs:List<&2,Nat>,+ls:W.Locals,+eq:{D.at(0n,env) == S.view(xs) : S.Value}) ->
  {X.open_row(m,fuel,env,a,b,S.Good{c},i,X.read(m,env,i,1n),X.old(m,env,i)) ==
   next(m,fuel,env,a,b,c,i,U.found(i,xs,ls)) : S.Value}:
  +j = U.first(i)
  +k = U.second(i)
  +x = W.byte(xs,j)
  +y = W.byte(xs,k)
  +ca = L.value(x)
  +ready = U.tagged(ca,U.prefix(x,j,ls))
  %Equal.sym(S.Value,X.read(m,env,i,1n),letter(xs,j),load(m,env,xs,i,1n,eq)) :
    {X.open_row(m,fuel,env,a,b,S.Good{c},i,_,X.old(m,env,i)) == next(m,fuel,env,a,b,c,i,U.found(i,xs,ls)) : S.Value}
  %Equal.sym(S.Value,X.old(m,env,i),prior(xs,i),earlier(m,env,xs,i,eq)) :
    {X.open_row(m,fuel,env,a,b,S.Good{c},i,letter(xs,j),_) == next(m,fuel,env,a,b,c,i,U.found(i,xs,ls)) : S.Value}
  paired(m,fuel,env,a,b,c,i,ca,L.value(y),ready,P.received(y,k,ready),
    Nat.is_lt(j,S.count(xs)),Z.compare(i,1n),Nat.is_lt(k,S.count(xs)))
