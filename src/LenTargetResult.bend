import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./Query.bend as Q
import ./IndexKey.bend as K
import ./ArrayPath.bend as A
import ./TokenWindow.bend as X
import ./LenTarget.bend as Spec
import ./LenTargetWorld.bend as O
import ./LenTargetMachine.bend as E
import ./LenTargetToken.bend as T
import ./LenTargetWasm.bend as N
import ./Target.bend as Target

# The decisions of the compiled code give the result of the specification.
# The node is read again before each branch, so its row check repeats.
def tests(+order: Cmp, +sym: Cmp, +next: Cmp, +kind: Bool, +named: Bool, +flag: Bool, +index: Bool, +first: Bool, +single: Bool, hit: S.Value, +no: S.Value) -> S.Value:
  alone = Q.load(1n,next,S.choose(S.bit(Bool.not(single)),no,Q.load(0n,order,hit)))
  one = Q.load(0n,order,S.choose(S.bit(first),Q.load(0n,order,alone),no))
  second = Q.load(1n,sym,S.choose(S.bit(index),one,no))
  flags = Q.load(1n,sym,S.choose(S.bit(flag),second,no))
  S.choose(S.bit(kind),S.choose(S.bit(named),flags,no),no)

def tested(+sym: Cmp, +next: Cmp, +kind: Bool, +named: Bool, +flag: Bool, +index: Bool, +first: Bool, +single: Bool, +hit: S.Value, +no: S.Value) ->
  {tests(LT{},sym,next,kind,named,flag,index,first,single,hit,no) ==
   Spec.called(kind,named,Cmp.is_lt(sym),flag,index,first,Cmp.is_lt(next),single,hit,no) : S.Value}:
  match sym next kind named flag index first single:
    case _ _ False{} _ _ _ _ _: {==}
    case _ _ True{} False{} _ _ _ _: {==}
    case EQ{} _ True{} True{} _ _ _ _: {==}
    case GT{} _ True{} True{} _ _ _ _: {==}
    case LT{} _ True{} True{} False{} _ _ _: {==}
    case LT{} _ True{} True{} True{} False{} _ _: {==}
    case LT{} _ True{} True{} True{} True{} False{} _: {==}
    case LT{} EQ{} True{} True{} True{} True{} True{} _: {==}
    case LT{} GT{} True{} True{} True{} True{} True{} _: {==}
    case LT{} LT{} True{} True{} True{} True{} True{} True{}: {==}
    case LT{} LT{} True{} True{} True{} True{} True{} False{}: {==}

def member(+k: Bool, +q: Bool, +v: S.Value, +p: S.Value, +no: S.Value) ->
  {N.part(k,q,LT{},v,p,no) == Bool.pick(S.Value,Bool.and(k,q),S.choose(v,p,no),no) : S.Value}:
  match k q:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def reached(+sym: Cmp, +next: Cmp, +kind: Bool, +named: Bool, +flag: Bool, +index: Bool, +first: Bool, +single: Bool, +hit: S.Value, +x: S.Value, +y: S.Value, same: {x == y : S.Value}) ->
  {tests(LT{},sym,next,kind,named,flag,index,first,single,hit,x) ==
   Spec.called(kind,named,Cmp.is_lt(sym),flag,index,first,Cmp.is_lt(next),single,hit,y) : S.Value}:
  %same : {tests(LT{},sym,next,kind,named,flag,index,first,single,hit,x) ==
   Spec.called(kind,named,Cmp.is_lt(sym),flag,index,first,Cmp.is_lt(next),single,hit,_) : S.Value}
  tested(sym,next,kind,named,flag,index,first,single,hit,x)

def opened(+sign: Cmp, +order: Cmp, +sym: Cmp, +next: Cmp, +kind: Bool, +named: Bool, +flag: Bool, +index: Bool, +first: Bool, +single: Bool,
           +hit: S.Value, +k: Bool, +q: Bool, +v: S.Value, +p: S.Value, +no: S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,order,Q.load(0n,order,tests(order,sym,next,kind,named,flag,index,first,single,hit,N.part(k,q,order,v,p,no)))),no) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),no,S.within(Cmp.is_lt(order),
     Spec.called(kind,named,Cmp.is_lt(sym),flag,index,first,Cmp.is_lt(next),single,hit,Bool.pick(S.Value,Bool.and(k,q),S.choose(v,p,no),no)))) : S.Value}:
  match sign order:
    case LT{} _: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}
    case EQ{} LT{}: reached(sym,next,kind,named,flag,index,first,single,hit,N.part(k,q,LT{},v,p,no),Bool.pick(S.Value,Bool.and(k,q),S.choose(v,p,no),no),member(k,q,v,p,no))
    case GT{} LT{}: reached(sym,next,kind,named,flag,index,first,single,hit,N.part(k,q,LT{},v,p,no),Bool.pick(S.Value,Bool.and(k,q),S.choose(v,p,no),no),member(k,q,v,p,no))

def result(+o: O.World) -> S.Value:
  match o:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: Spec.result(text,tokens,xs,ys,zs,fs,b,c,i)

def decided(+o: O.World) ->
  {N.whole(o,E.call(o,O.path(o,N.argument(o)),N.member(o),N.member(o),N.member(o),N.member(o),N.member(o))) == result(o) : S.Value}:
  match o:
    case O.Make{+text,+tokens,+xs,+ys,+zs,+fs,a,+b,+c,+i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}:
      +s = D.wide(D.value(xs,i,11n))
      +arg = D.wide(D.value(xs,i,4n))
      opened(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.cmp(s,S.rows(zs)),Nat.cmp(arg,S.rows(xs)),
        Nat.is_eq(D.wide(D.value(xs,i,2n)),20n),Cmp.is_ge(Z.compare32(D.value(xs,i,11n),0n)),
        Bool.not(K.clear(64n,D.value(zs,s,5n),64n)),Nat.is_eq(D.value(zs,s,9n),21n),Cmp.is_ge(Z.compare32(D.value(xs,i,4n),0n)),
        Cmp.is_lt(Z.compare32(D.value(xs,arg,6n),0n)),A.result(xs,ys,zs,fs,b,c,arg),
        Nat.is_eq(D.wide(D.value(xs,i,2n)),21n),Cmp.is_lt(Z.compare32(D.value(xs,i,11n),0n)),
        X.same(text,tokens,D.wide(D.value(xs,i,3n)),[108n,101n,110n]),A.result(xs,ys,zs,fs,b,c,D.wide(D.value(xs,i,7n))),A.miss(b,c))

def compiled(+o: O.World, +m: Nat) ->
  {W.answer_in(Target.code(),O.locals(o),m,N.limit(o)) == result(o) : S.Value}:
  Equal.trans(S.Value,W.answer_in(Target.code(),O.locals(o),m,N.limit(o)),
    N.whole(o,E.call(o,O.path(o,N.argument(o)),N.member(o),N.member(o),N.member(o),N.member(o),N.member(o))),result(o),
    N.compiled(o,m),decided(o))
