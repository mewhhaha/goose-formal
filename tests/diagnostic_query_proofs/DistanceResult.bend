import Base
import ./Model.bend as M
import ./Semantics.bend as S
import ./Bounds.bend as A
import ./Residue.bend as B
import ./DistanceCells.bend as C
import ./DistanceIndex.bend as I
import ./DistanceRotate.bend as D
import ./DistanceSeed.bend as H
import ./DistanceLetter.bend as L
import ./DistanceInner.bend as J
import ./DistanceCutoff.bend as K
import ./DistanceStage.bend as F
import ./DistanceSweep.bend as P
import ./DistanceShape.bend as V
import ./DistanceSpec.bend as Q
import ./DistanceGuard.bend as G
import ./DistanceTrace.bend as T
import ./DistanceMinimum.bend as N
import ./DistanceCandidate.bend as U

# After any row, the remaining rows are correct for every table with
# the new width and value bounds. The row minimum is used for the test
# before moving a single column of either previous row.
def Continue(+left:Nat,+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+diff:S.Value,+i:Nat,+n:Nat) -> Type:
  @+a:List<&2,List<&2,Nat>> -> @+b:List<&2,List<&2,Nat>> -> @+c:List<&2,List<&2,Nat>> ->
  @wa:{S.rows(a) == 65n : Nat} -> @wb:{S.rows(b) == 65n : Nat} -> @wc:{S.rows(c) == 65n : Nat} ->
  @va:{C.valid(1n+n,a) == True{} : Bool} -> @vb:{C.valid(1n+n,b) == True{} : Bool} ->
  @vc:{C.valid(1n+n,c) == True{} : Bool} ->
  {F.invoke(1n+left,F.caller(xs,ys,limit,diff),S.table(a),S.table(b),S.table(c),S.word(1n+1n+i)) == S.word(Q.walk(left,xs,ys,limit,a,b,c,1n+i)) : S.Value}

def increment(+i:Nat,rows:{Nat.is_lt(i,65n) == True{} : Bool}) ->
  {F.next(S.word(i)) == S.word(1n+i) : S.Value}:
  I.first(i,rows)

def consume(+fuel:Nat,+env:List<&2,S.Value>,+a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,
            +c:S.Value,+at:S.Value,+next:S.Value,+goal:S.Value,
            step:{at == next : S.Value},
            ok:{F.invoke(fuel,env,S.table(a),S.table(b),c,next) == goal : S.Value}) ->
  {F.proceed(fuel,env,c,at,D.pair(a,b)) == goal : S.Value}:
  %Equal.sym(S.Value,at,next,step) : {F.proceed(fuel,env,c,_,D.pair(a,b)) == goal : S.Value}
  ok

def moved(+left:Nat,+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+diff:S.Value,
          +a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,+i:Nat,+n:Nat,
          rows:{Nat.is_lt(1n+i,65n) == True{} : Bool},wc:{S.rows(c) == 65n : Nat},vc:{C.valid(1n+n,c) == True{} : Bool},
          fits:V.Fits(1n+n,a) & V.Fits(1n+n,b),go:Continue(left,xs,ys,limit,diff,i,n)) ->
  {F.proceed(1n+left,F.caller(xs,ys,limit,diff),S.table(c),F.next(S.word(1n+i)),D.pair(a,b)) ==
   S.word(Q.walk(left,xs,ys,limit,a,b,c,1n+i)) : S.Value}:
  ((wa,va),(wb,vb)) = fits
  consume(1n+left,F.caller(xs,ys,limit,diff),a,b,S.table(c),F.next(S.word(1n+i)),S.word(2n+i),
          S.word(Q.walk(left,xs,ys,limit,a,b,c,1n+i)),increment(1n+i,rows),go(a,b,c,wa,wb,wc,va,vb,vc))

def chain(+env:List<&2,S.Value>,i:Nat,best:S.Value,ca:S.Value,prior:S.Value,pair:S.Value) -> List<&2,S.Value>:
  [D.at(0n,env),D.at(1n,env),D.at(2n,env),D.at(3n,env),D.at(4n,env),D.at(5n,env),
   S.word(i),D.at(6n,env),best,ca,prior,pair]

def rewritten(+fuel:Nat,+env:List<&2,S.Value>,
              +a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,
              +i:Nat,+best:S.Value,+ca:S.Value,+prior:S.Value,+pair:S.Value,+count:Nat,+end:Nat) ->
  {F.exchange(fuel,env,S.table(a),S.table(b),S.table(c),i,best,ca,prior,pair,count,S.word(end)) ==
   F.proceed(fuel,env,S.table(c),F.next(S.word(i)),
     D.run(count,chain(env,i,best,ca,prior,pair),a,b,c,0n,end)) : S.Value}:
  {==}

def copy(+fuel:Nat,+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+diff:S.Value,
         +a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,
         +i:Nat,+best:S.Value,+ca:S.Value,+prior:S.Value,+pair:S.Value,+count:Nat,+bound:S.Value,
         +end:Nat,+result:S.Value,+target:S.Value,
         good:{bound == S.word(end) : S.Value},steps:{count == 66n : Nat},
         copied:{D.run(66n,chain(F.caller(xs,ys,limit,diff),1n+i,best,ca,prior,pair),a,b,c,0n,end) == result : S.Value},
         done:{F.proceed(fuel,F.caller(xs,ys,limit,diff),S.table(c),F.next(S.word(1n+i)),result) == target : S.Value}) ->
  {F.exchange(fuel,F.caller(xs,ys,limit,diff),S.table(a),S.table(b),S.table(c),1n+i,best,ca,prior,pair,count,bound) == target : S.Value}:
  +env = chain(F.caller(xs,ys,limit,diff),1n+i,best,ca,prior,pair)
  +ctx = F.caller(xs,ys,limit,diff)
  +row = S.table(c)
  +key = F.next(S.word(1n+i))
  %Equal.sym(S.Value,bound,S.word(end),good) :
    {F.exchange(fuel,ctx,S.table(a),S.table(b),row,1n+i,best,ca,prior,pair,count,_) == target : S.Value}
  %Equal.sym(S.Value,F.exchange(fuel,ctx,S.table(a),S.table(b),row,1n+i,best,ca,prior,pair,count,S.word(end)),
             F.proceed(fuel,ctx,row,key,D.run(count,env,a,b,c,0n,end)),
             rewritten(fuel,ctx,a,b,c,1n+i,best,ca,prior,pair,count,end)) :
    {_ == target : S.Value}
  %Equal.sym(Nat,count,66n,steps) :
    {F.proceed(fuel,ctx,row,key,D.run(_,env,a,b,c,0n,end)) == target : S.Value}
  %Equal.sym(S.Value,D.run(66n,env,a,b,c,0n,end),result,copied) :
    {F.proceed(fuel,ctx,row,key,_) == target : S.Value}
  done

def rotate(+left:Nat,+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+diff:S.Value,
           +a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,
           +i:Nat,+n:Nat,+best:Nat,+ca:Nat,+prior:Nat,
           rows:{Nat.is_lt(1n+i,65n) == True{} : Bool},+cols:{Nat.is_lt(S.count(ys),65n) == True{} : Bool},
           +wa:{S.rows(a) == 65n : Nat},+wb:{S.rows(b) == 65n : Nat},+wc:{S.rows(c) == 65n : Nat},
           va:{C.valid(n,a) == True{} : Bool},vb:{C.valid(n,b) == True{} : Bool},
           +vc:{C.valid(1n+n,c) == True{} : Bool},go:Continue(left,xs,ys,limit,diff,i,n)) ->
  {F.exchange(1n+left,F.caller(xs,ys,limit,diff),S.table(a),S.table(b),S.table(c),1n+i,S.word(best),S.word(ca),S.word(prior),J.result(c,best),
              S.allowed(64n,S.word64(limit)),F.next(S.word(S.count(ys)))) ==
   S.word(Q.walk(left,xs,ys,limit,P.first(1n+S.count(ys),0n,a,b,c),P.second(1n+S.count(ys),0n,b,c),c,1n+i)) : S.Value}:
  +env = chain(F.caller(xs,ys,limit,diff),1n+i,S.word(best),S.word(ca),S.word(prior),J.result(c,best))
  +size = S.count(ys)
  +end : Nat = 1n+size
  +count = S.allowed(64n,S.word64(limit))
  +out = S.word(Q.walk(left,xs,ys,limit,P.first(1n+S.count(ys),0n,a,b,c),P.second(1n+S.count(ys),0n,b,c),c,1n+i))
  +first = P.first(end,0n,a,b,c)
  +second = P.second(end,0n,b,c)
  copy(1n+left,xs,ys,limit,diff,a,b,c,i,S.word(best),S.word(ca),S.word(prior),J.result(c,best),count,
       F.next(S.word(size)),end,D.pair(first,second),out,increment(size,cols),H.fuel(S.bits64(limit)),
       P.rotate_result(env,a,b,c,end,cols,wa,wb,wc),
       moved(left,xs,ys,limit,diff,first,second,c,i,n,rows,wc,vc,V.moved(n,a,b,c,end,cols,wa,wb,wc,va,vb,vc),go))

def label(+fuel:Nat,+env:List<&2,S.Value>,+a:S.Value,+b:S.Value,+c:List<&2,List<&2,Nat>>,
          +i:Nat,+ca:S.Value,+prior:S.Value,+best:Nat,+word:S.Value,+width:S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGt{},S.Exact{},S.word(best),word),F.next(word),
    F.exchange(fuel,env,a,b,S.table(c),i,S.word(best),ca,prior,J.result(c,best),S.allowed(64n,word),F.next(width)))

def selected(+fuel:Nat,+env:List<&2,S.Value>,+a:S.Value,+b:S.Value,+c:List<&2,List<&2,Nat>>,
             +i:Nat,+ca:S.Value,+prior:S.Value,+best:Nat,+word:S.Value,+width:S.Value,+goal:S.Value,
             low:{D.at(2n,env) == word : S.Value},end:{D.at(4n,env) == width : S.Value},
             done:{label(fuel,env,a,b,c,i,ca,prior,best,word,width) == goal : S.Value}) ->
  {F.choose(fuel,env,a,b,i,ca,prior,J.result(c,best)) == goal : S.Value}:
  %Equal.sym(S.Value,D.at(2n,env),word,low) :
    {label(fuel,env,a,b,c,i,ca,prior,best,_,D.at(4n,env)) == goal : S.Value}
  %Equal.sym(S.Value,D.at(4n,env),width,end) :
    {label(fuel,env,a,b,c,i,ca,prior,best,word,_) == goal : S.Value}
  done

def convert(+v:S.Value,+x:Nat,+y:Nat,eq:{x == y : Nat},ok:{v == S.word(y) : S.Value}) ->
  {v == S.word(x) : S.Value}:
  %Equal.sym(Nat,x,y,eq) : {v == S.word(_) : S.Value}
  ok

def reduce(+fuel:Nat,+env:List<&2,S.Value>,+a:S.Value,+b:S.Value,+c:List<&2,List<&2,Nat>>,
           +i:Nat,+ca:S.Value,+prior:S.Value,+best:Nat,+limit:Nat,+width:S.Value,+out:Nat,+target:Nat,
           at:{D.at(2n,env) == S.word64(limit) : S.Value},end:{D.at(4n,env) == width : S.Value},
           exact:{target == G.choose(best,limit,out) : Nat},low:{Nat.is_lt(best,65n) == True{} : Bool},
           done:{F.exchange(fuel,env,a,b,S.table(c),i,S.word(best),ca,prior,J.result(c,best),
                            S.allowed(64n,S.word64(limit)),F.next(width)) == S.word(out) : S.Value}) ->
  {F.choose(fuel,env,a,b,i,ca,prior,J.result(c,best)) == S.word(target) : S.Value}:
  +later = F.exchange(fuel,env,a,b,S.table(c),i,S.word(best),ca,prior,J.result(c,best),S.allowed(64n,S.word64(limit)),F.next(width))
  selected(fuel,env,a,b,c,i,ca,prior,best,S.word64(limit),width,S.word(target),at,end,
    convert(K.check(best,limit,later),target,G.choose(best,limit,out),exact,G.check(best,limit,later,out,low,done)))

def publish(+left:Nat,+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+diff:S.Value,
            +a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+i:Nat,+n:Nat,+ca:Nat,+prior:Nat,+answer:S.Value,+m:T.Row(),
            rows:{Nat.is_lt(1n+i,65n) == True{} : Bool},cols:{Nat.is_lt(S.count(ys),65n) == True{} : Bool},
            wa:{S.rows(a) == 65n : Nat},wb:{S.rows(b) == 65n : Nat},
            va:{C.valid(n,a) == True{} : Bool},vb:{C.valid(n,b) == True{} : Bool},
            done:T.Exact(n,answer,m),go:Continue(left,xs,ys,limit,diff,i,n)) ->
  {F.choose(1n+left,F.caller(xs,ys,limit,diff),S.table(a),S.table(b),1n+i,S.word(ca),S.word(prior),answer) ==
   S.word(Q.score(left,xs,ys,limit,a,b,i,m)) : S.Value}:
  (eq,(wc,(vc,low))) = done
  +c = T.values(m)
  +best = T.best(m)
  +end : Nat = 1n+S.count(ys)
  +out = Q.walk(left,xs,ys,limit,P.first(end,0n,a,b,c),P.second(end,0n,b,c),c,1n+i)
  %Equal.sym(S.Value,answer,J.result(c,best),eq) :
    {F.choose(1n+left,F.caller(xs,ys,limit,diff),S.table(a),S.table(b),1n+i,S.word(ca),S.word(prior),_) == S.word(Q.score(left,xs,ys,limit,a,b,i,m)) : S.Value}
  reduce(1n+left,F.caller(xs,ys,limit,diff),S.table(a),S.table(b),c,1n+i,S.word(ca),S.word(prior),best,
    limit,S.word(S.count(ys)),out,Q.score(left,xs,ys,limit,a,b,i,m),{==},{==},{==},low,
    rotate(left,xs,ys,limit,diff,a,b,c,i,n,best,ca,prior,rows,cols,wa,wb,wc,va,vb,vc,go))

def stash(+env:List<&2,S.Value>) -> List<&2,S.Value>:
  [D.at(0n,env),D.at(2n,env),D.at(3n,env),D.at(4n,env),D.at(5n,env),D.at(6n,env)]

def scan(+count:Nat,+env:List<&2,S.Value>,+view:S.Value,+a:S.Value,+b:S.Value,+c:S.Value,
         +i:Nat,+ca:S.Value,+prior:S.Value,+bound:S.Value) -> S.Value:
  M.loop0_1(count,D.at(0n,env),view,D.at(2n,env),D.at(3n,env),D.at(4n,env),D.at(5n,env),
            a,b,c,S.word(i),D.at(6n,env),S.word(i),ca,prior,S.word(1n),bound)

def scanned(+count:Nat,+env:List<&2,S.Value>,+ys:List<&2,Nat>,
            +a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,
            +i:Nat,+ca:Nat,+prior:Nat) ->
  {scan(count,env,S.view(ys),S.table(a),S.table(b),S.table(c),1n+i,S.word(ca),S.word(prior),S.word(1n+S.count(ys))) ==
   J.run(count,stash(env),ys,i,ca,prior,a,b,c,S.word(1n),1n+i) : S.Value}:
  {==}

def loaded(+fuel:Nat,+env:List<&2,S.Value>,+a:S.Value,+b:S.Value,+c:S.Value,
           +i:Nat,+ca:S.Value,+prior:S.Value,+bound:S.Value,+view:S.Value,+end:S.Value,+result:S.Value,+target:S.Value,
           text:{D.at(1n,env) == view : S.Value},length:{bound == end : S.Value},
           exact:{scan(S.visits(view),env,view,a,b,c,i,ca,prior,end) == result : S.Value},
           done:{F.choose(fuel,env,a,b,i,ca,prior,result) == target : S.Value}) ->
  {F.start(fuel,env,a,b,c,i,ca,prior,bound) == target : S.Value}:
  %Equal.sym(S.Value,bound,end,length) : {F.start(fuel,env,a,b,c,i,ca,prior,_) == target : S.Value}
  %Equal.sym(S.Value,D.at(1n,env),view,text) :
    {F.choose(fuel,env,a,b,i,ca,prior,scan(S.visits(_),env,_,a,b,c,i,ca,prior,end)) == target : S.Value}
  %Equal.sym(S.Value,scan(S.visits(view),env,view,a,b,c,i,ca,prior,end),result,exact) :
    {F.choose(fuel,env,a,b,i,ca,prior,_) == target : S.Value}
  done

def start(+left:Nat,+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+diff:S.Value,
          +a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,+i:Nat,+n:Nat,
          +ca:Nat,+prior:Nat,+rows:{Nat.is_lt(1n+i,65n) == True{} : Bool},+cols:{Nat.is_lt(S.count(ys),65n) == True{} : Bool},
          small:{Nat.is_lt(n,129n) == True{} : Bool},+wa:{S.rows(a) == 65n : Nat},
          +wb:{S.rows(b) == 65n : Nat},wc:{S.rows(c) == 65n : Nat},+va:{C.valid(n,a) == True{} : Bool},
          +vb:{C.valid(n,b) == True{} : Bool},vc:{C.valid(1n+n,c) == True{} : Bool},
          go:Continue(left,xs,ys,limit,diff,i,n)) ->
  {F.start(1n+left,F.caller(xs,ys,limit,diff),S.table(a),S.table(b),S.table(c),1n+i,S.word(ca),S.word(prior),F.next(S.word(S.count(ys)))) ==
   S.word(Q.score(left,xs,ys,limit,a,b,i,T.measured(ys,i,ca,prior,a,b,c))) : S.Value}:
  +ctx = F.caller(xs,ys,limit,diff)
  +env = stash(ctx)
  +answer = J.run(S.visits(S.view(ys)),env,ys,i,ca,prior,a,b,c,S.word(1n),1n+i)
  +m = T.measured(ys,i,ca,prior,a,b,c)
  loaded(1n+left,ctx,S.table(a),S.table(b),S.table(c),1n+i,S.word(ca),S.word(prior),F.next(S.word(S.count(ys))),
    S.view(ys),S.word(1n+S.count(ys)),answer,S.word(Q.score(left,xs,ys,limit,a,b,i,m)),{==},increment(S.count(ys),cols),
    scanned(S.visits(S.view(ys)),ctx,ys,a,b,c,i,ca,prior),
    publish(left,xs,ys,limit,diff,a,b,i,n,ca,prior,answer,m,rows,cols,wa,wb,va,vb,
      T.complete(env,ys,i,ca,prior,a,b,c,n,rows,cols,small,wa,wb,wc,va,vb,vc),go))

def pull(+env:List<&2,S.Value>,+xs:List<&2,Nat>,+i:Nat,+n:Nat,eq:{D.at(0n,env) == S.view(xs) : S.Value}) ->
  {F.read(env,i,n) == L.read(xs,L.subtract(i,n)) : S.Value}:
  %Equal.sym(S.Value,D.at(0n,env),S.view(xs),eq) :
    {M.fn89451(S.apply(~S.index,_,S.calculate(S.Minus{},False{},S.Exact{},S.word(i),S.word(n)))) == L.read(xs,L.subtract(i,n)) : S.Value}
  {==}

def older(+env:List<&2,S.Value>,+xs:List<&2,Nat>,+i:Nat,eq:{D.at(0n,env) == S.view(xs) : S.Value}) ->
  {F.old(env,i) == S.choose(L.test(i),L.read(xs,L.subtract(i,2n)),S.word(0n)) : S.Value}:
  %Equal.sym(S.Value,F.read(env,i,2n),L.read(xs,L.subtract(i,2n)),pull(env,xs,i,2n,eq)) :
    {S.choose(L.test(i),_,S.word(0n)) == S.choose(L.test(i),L.read(xs,L.subtract(i,2n)),S.word(0n)) : S.Value}
  {==}

def advance(+fuel:Nat,+env:List<&2,S.Value>,+a:S.Value,+b:S.Value,+c:S.Value,+i:Nat,
            +first:List<&2,List<&2,Nat>>,+ca:Nat,+prior:Nat,+width:S.Value,+goal:S.Value,
            ok:{S.binary(S.SignedLt{},S.Exact{},S.word(i),D.at(6n,env)) == S.bit(True{}) : S.Value},
            end:{D.at(4n,env) == width : S.Value},
            fill:{F.write(c,i) == S.table(first) : S.Value},
            byte:{F.read(env,i,1n) == S.word(ca) : S.Value},old:{F.old(env,i) == S.word(prior) : S.Value},
            done:{F.start(fuel,env,a,b,S.table(first),i,S.word(ca),S.word(prior),F.next(width)) == goal : S.Value}) ->
  {F.invoke(1n+fuel,env,a,b,c,S.word(i)) == goal : S.Value}:
  +test = S.binary(S.SignedLt{},S.Exact{},S.word(i),D.at(6n,env))
  %Equal.sym(S.Value,F.invoke(1n+fuel,env,a,b,c,S.word(i)),F.tests(fuel,env,a,b,c,i,test),F.opened(fuel,env,a,b,c,i)) :
    {_ == goal : S.Value}
  %Equal.sym(S.Value,test,S.bit(True{}),ok) : {F.tests(fuel,env,a,b,c,i,_) == goal : S.Value}
  %Equal.sym(S.Value,F.write(c,i),S.table(first),fill) :
    {F.open_row(fuel,env,a,b,_,i,F.read(env,i,1n),F.old(env,i)) == goal : S.Value}
  %Equal.sym(S.Value,F.read(env,i,1n),S.word(ca),byte) :
    {F.open_row(fuel,env,a,b,S.table(first),i,_,F.old(env,i)) == goal : S.Value}
  %Equal.sym(S.Value,F.old(env,i),S.word(prior),old) :
    {F.open_row(fuel,env,a,b,S.table(first),i,S.word(ca),_) == goal : S.Value}
  %Equal.sym(S.Value,D.at(4n,env),width,end) :
    {F.start(fuel,env,a,b,S.table(first),i,S.word(ca),S.word(prior),F.next(_)) == goal : S.Value}
  done

def active(+env:List<&2,S.Value>,+i:Nat,+n:Nat,eq:{D.at(6n,env) == S.word(1n+n) : S.Value},
           more:{Nat.is_lt(i,n) == True{} : Bool},rows:{Nat.is_lt(n,65n) == True{} : Bool}) ->
  {S.binary(S.SignedLt{},S.Exact{},S.word(1n+i),D.at(6n,env)) == S.bit(True{}) : S.Value}:
  %Equal.sym(S.Value,D.at(6n,env),S.word(1n+n),eq) :
    {S.binary(S.SignedLt{},S.Exact{},S.word(1n+i),_) == S.bit(True{}) : S.Value}
  I.continues(1n+i,1n+n,more,I.widen(n,65n,130n,rows,{==}))

def placed(+c:List<&2,List<&2,Nat>>,+i:Nat,wc:{S.rows(c) == 65n : Nat}) ->
  {F.write(S.table(c),i) == S.table(C.put(c,0n,i)) : S.Value}:
  C.replace(c,0n,i,%Equal.sym(Nat,S.rows(c),65n,wc) : {Nat.is_lt(0n,_) == True{} : Bool} {==})

def formula(+left:Nat,+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,
            +a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,+i:Nat,
            bound:{Nat.is_lt(S.count(ys),65n) == True{} : Bool},width:{S.rows(c) == 65n : Nat}) ->
  {Q.walk(1n+left,xs,ys,limit,a,b,c,i) ==
   Q.score(left,xs,ys,limit,a,b,i,T.measured(ys,i,L.at(xs,i),L.previous(xs,i),a,b,C.put(c,0n,1n+i))) : Nat}:
  +ca = L.at(xs,i)
  +prior = L.previous(xs,i)
  +m = T.measured(ys,i,ca,prior,a,b,C.put(c,0n,1n+i))
  +next = Q.continued(left,xs,ys,limit,a,b,T.values(m),i)
  Equal.sym(Nat,G.choose(T.best(m),limit,next),G.choose(N.least(S.count(ys),T.values(m)),limit,next),
    N.branch(S.count(ys),m,limit,next,N.measured(ys,i,ca,prior,a,b,c,bound,width)))

# At entry to row i+1 every stored value is at most 64+i. The new
# first cell i+1 satisfies that bound as well. Each selected predecessor
# can then raise the bound by at most one.
def cap(i: Nat) -> Nat: Nat.add(i,64n)

def step(+left: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+limit: Nat,+diff: S.Value,
         +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+i: Nat,
         +more: {Nat.is_lt(i,S.count(xs)) == True{} : Bool},+rows: {Nat.is_lt(S.count(xs),65n) == True{} : Bool},
         +cols: {Nat.is_lt(S.count(ys),65n) == True{} : Bool},wa: {S.rows(a) == 65n : Nat},
         wb: {S.rows(b) == 65n : Nat},+wc: {S.rows(c) == 65n : Nat},
         va: {C.valid(cap(i),a) == True{} : Bool},vb: {C.valid(cap(i),b) == True{} : Bool},
         vc: {C.valid(cap(i),c) == True{} : Bool},go: Continue(left,xs,ys,limit,diff,i,cap(i))) ->
  {F.invoke(1n+1n+left,F.caller(xs,ys,limit,diff),S.table(a),S.table(b),S.table(c),S.word(1n+i)) == S.word(Q.walk(1n+left,xs,ys,limit,a,b,c,i)) : S.Value}:
  +fuel : Nat = 1n+left
  +target = Q.walk(1n+left,xs,ys,limit,a,b,c,i)
  +n = cap(i)
  +fit = I.widen(i,S.count(xs),64n,more,rows)
  +small = C.small(n,128n,I.offset(i,64n,64n,fit))
  +first = C.put(c,0n,1n+i)
  +ca = L.at(xs,i)
  +prior = L.previous(xs,i)
  +ctx = F.caller(xs,ys,limit,diff)
  +width = S.word(S.count(ys))
  +scan = F.start(fuel,ctx,S.table(a),S.table(b),S.table(first),1n+i,S.word(ca),S.word(prior),F.next(width))
  +m = T.measured(ys,i,ca,prior,a,b,first)
  advance(fuel,ctx,S.table(a),S.table(b),S.table(c),1n+i,first,ca,prior,width,S.word(target),
    active(ctx,i,S.count(xs),{==},more,rows),{==},
    placed(c,1n+i,wc),
    Equal.trans(S.Value,F.read(ctx,1n+i,1n),L.read(xs,L.subtract(1n+i,1n)),S.word(ca),
      pull(ctx,xs,1n+i,1n,{==}),L.here(xs,i,more,fit)),
    Equal.trans(S.Value,F.old(ctx,1n+i),S.choose(L.test(1n+i),L.read(xs,L.subtract(1n+i,2n)),S.word(0n)),S.word(prior),
      older(ctx,xs,1n+i,{==}),L.prior(xs,i,more,fit)),
    convert(scan,target,Q.score(left,xs,ys,limit,a,b,i,m),formula(left,xs,ys,limit,a,b,c,i,cols,wc),
      start(left,xs,ys,limit,diff,a,b,first,i,n,ca,prior,fit,cols,small,wa,wb,
        D.retains(0n,1n+i,c,wc),va,vb,C.weaker(n,first,C.changed(n,c,0n,1n+i,vc,B.more(i,63n))),go)))

def stop(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+diff:S.Value,
         +a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,
         rows:{Nat.is_lt(S.count(xs),65n) == True{} : Bool},cols:{Nat.is_lt(S.count(ys),65n) == True{} : Bool},
         width:{S.rows(b) == 65n : Nat}) ->
  {F.invoke(1n,F.caller(xs,ys,limit,diff),S.table(a),S.table(b),S.table(c),S.word(1n+S.count(xs))) ==
   S.word(C.get(b,S.count(ys))) : S.Value}:
  +i : Nat = 1n+S.count(xs)
  +j = S.count(ys)
  +ctx = F.caller(xs,ys,limit,diff)
  +test = S.binary(S.SignedLt{},S.Exact{},S.word(i),D.at(6n,ctx))
  +goal = S.word(C.get(b,j))
  %Equal.sym(S.Value,F.invoke(1n,ctx,S.table(a),S.table(b),S.table(c),S.word(i)),
    F.tests(0n,ctx,S.table(a),S.table(b),S.table(c),i,test),F.opened(0n,ctx,S.table(a),S.table(b),S.table(c),i)) :
    {_ == goal : S.Value}
  %Equal.sym(S.Value,test,S.bit(False{}),I.exits(i,I.widen(S.count(xs),65n,130n,rows,{==}))) :
    {F.tests(0n,ctx,S.table(a),S.table(b),S.table(c),i,_) == goal : S.Value}
  C.read(b,j,U.allowed(b,j,width,cols))

def stopped(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+diff:S.Value,
            +a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,+i:Nat,
            same:{i == S.count(xs) : Nat},rows:{Nat.is_lt(S.count(xs),65n) == True{} : Bool},
            cols:{Nat.is_lt(S.count(ys),65n) == True{} : Bool},wb:{S.rows(b) == 65n : Nat}) ->
  {F.invoke(1n,F.caller(xs,ys,limit,diff),S.table(a),S.table(b),S.table(c),S.word(1n+i)) == S.word(C.get(b,S.count(ys))) : S.Value}:
  %Equal.sym(Nat,i,S.count(xs),same) :
    {F.invoke(1n,F.caller(xs,ys,limit,diff),S.table(a),S.table(b),S.table(c),S.word(1n+_)) == S.word(C.get(b,S.count(ys))) : S.Value}
  stop(xs,ys,limit,diff,a,b,c,rows,cols,wb)

def repeat(left: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+limit: Nat,+diff: S.Value,
           +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+i: Nat,
           +ends: {Nat.add(i,left) == S.count(xs) : Nat},+rows: {Nat.is_lt(S.count(xs),65n) == True{} : Bool},
           +cols: {Nat.is_lt(S.count(ys),65n) == True{} : Bool},wa: {S.rows(a) == 65n : Nat},
           wb: {S.rows(b) == 65n : Nat},wc: {S.rows(c) == 65n : Nat},
           va: {C.valid(cap(i),a) == True{} : Bool},vb: {C.valid(cap(i),b) == True{} : Bool},
           vc: {C.valid(cap(i),c) == True{} : Bool}) ->
  {F.invoke(1n+left,F.caller(xs,ys,limit,diff),S.table(a),S.table(b),S.table(c),S.word(1n+i)) == S.word(Q.walk(left,xs,ys,limit,a,b,c,i)) : S.Value}:
  match left:
    case 0n:
      +same = Equal.trans(Nat,i,Nat.add(i,0n),S.count(xs),Equal.sym(Nat,Nat.add(i,0n),i,A.right_zero(i)),ends)
      convert(F.invoke(1n,F.caller(xs,ys,limit,diff),S.table(a),S.table(b),S.table(c),S.word(1n+i)),
        Q.walk(0n,xs,ys,limit,a,b,c,i),C.get(b,S.count(ys)),{==},stopped(xs,ys,limit,diff,a,b,c,i,same,rows,cols,wb))
    case 1n++k:
      +more : {Nat.is_lt(i,S.count(xs)) == True{} : Bool} =
        %ends : {Nat.is_lt(i,_) == True{} : Bool} B.more(i,k)
      step(k,xs,ys,limit,diff,a,b,c,i,more,rows,cols,wa,wb,wc,va,vb,vc,
        (+x => +y => +z => wx => wy => wz => vx => vy => vz =>
          repeat(k,xs,ys,limit,diff,x,y,z,1n+i,
            Equal.trans(Nat,1n+Nat.add(i,k),Nat.add(i,1n+k),S.count(xs),
              Equal.sym(Nat,Nat.add(i,1n+k),1n+Nat.add(i,k),A.right_succ(i,k)),ends),
            rows,cols,wx,wy,wz,vx,vy,vz)))

def complete(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+limit: Nat,+diff: S.Value,+a: List<&2,List<&2,Nat>>,
             rows: {Nat.is_lt(S.count(xs),65n) == True{} : Bool},cols: {Nat.is_lt(S.count(ys),65n) == True{} : Bool},
             +width: {S.rows(a) == 65n : Nat},+ok: {C.valid(64n,a) == True{} : Bool}) ->
  {F.invoke(1n+S.count(xs),F.caller(xs,ys,limit,diff),S.table(a),S.table(a),S.table(C.zero()),S.word(1n+0n)) == S.word(Q.walk(S.count(xs),xs,ys,limit,a,a,C.zero(),0n)) : S.Value}:
  repeat(S.count(xs),xs,ys,limit,diff,a,a,C.zero(),0n,{==},rows,cols,width,width,C.count(),ok,ok,C.ready(64n))
