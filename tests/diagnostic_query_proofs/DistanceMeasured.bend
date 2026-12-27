import Base
import ./DistanceStage.bend as J
import ./DistanceRotate.bend as D
import ./Semantics.bend as S
import ./Model.bend as M
import ./DistanceCells.bend as C
import ./DistanceIndex.bend as I
import ./DistanceSeed.bend as H
import ./DistanceCutoff.bend as K
import ./DistanceResult.bend as O
import ./DistanceDifference.bend as F
import ./DistanceGap.bend as A
import ./DistanceSweep.bend as P
import ./DistanceShape.bend as V
import ./DistanceSpec.bend as Q
import ./DistanceGuard.bend as G

def env(+xs: List<&2,Nat>,+ys: List<&2,Nat>,limit: Nat,diff: S.Value) -> List<&2,S.Value>:
  [S.view(xs),S.view(ys),S.word64(limit),S.word(S.count(xs)),S.word(S.count(ys)),diff]

def stack(+env:List<&2,S.Value>,end:S.Value) -> List<&2,S.Value>:
  [D.at(0n,env),D.at(1n,env),D.at(2n,env),D.at(3n,env),D.at(4n,env),D.at(5n,env),end]

def outer(+fuel:Nat,+env:List<&2,S.Value>,+a:List<&2,List<&2,Nat>>,+end:S.Value) -> S.Value:
  M.loop0_0(fuel,D.at(0n,env),D.at(1n,env),D.at(2n,env),D.at(3n,env),D.at(4n,env),D.at(5n,env),
            S.table(a),S.table(a),S.table(C.zero()),S.word(1n),end)

def shifted(+fuel:Nat,+env:List<&2,S.Value>,+a:List<&2,List<&2,Nat>>,+end:S.Value) ->
  {outer(fuel,env,a,end) == J.invoke(fuel,stack(env,end),S.table(a),S.table(a),S.table(C.zero()),S.word(1n+0n)) : S.Value}:
  {==}

def begin(+env:List<&2,S.Value>,+a:List<&2,List<&2,Nat>>,+ctx:List<&2,S.Value>,+fuel:Nat,+end:S.Value,+goal:S.Value,
          visits:{S.visits(D.at(0n,env)) == fuel : Nat},
          inc:{S.calculate(S.Plus{},False{},S.Exact{},D.at(3n,env),S.word(1n)) == end : S.Value},
          frame:{stack(env,end) == ctx : List<&2,S.Value>},
          done:{J.invoke(fuel,ctx,S.table(a),S.table(a),S.table(C.zero()),S.word(1n+0n)) == goal : S.Value}) ->
  {H.outer(env,a) == goal : S.Value}:
  +next = S.calculate(S.Plus{},False{},S.Exact{},D.at(3n,env),S.word(1n))
  %Equal.sym(Nat,S.visits(D.at(0n,env)),fuel,visits) : {outer(_,env,a,next) == goal : S.Value}
  %Equal.sym(S.Value,next,end,inc) : {outer(fuel,env,a,_) == goal : S.Value}
  %Equal.sym(S.Value,outer(fuel,env,a,end),J.invoke(fuel,stack(env,end),S.table(a),S.table(a),S.table(C.zero()),S.word(1n+0n)),
             shifted(fuel,env,a,end)) : {_ == goal : S.Value}
  %Equal.sym(List<&2,S.Value>,stack(env,end),ctx,frame) :
    {J.invoke(fuel,_,S.table(a),S.table(a),S.table(C.zero()),S.word(1n+0n)) == goal : S.Value}
  done

def count(+v:S.Value,+n:Nat,same:{v == S.word(n) : S.Value},ok:{Nat.is_lt(n,65n) == True{} : Bool}) ->
  {S.calculate(S.Plus{},False{},S.Exact{},v,S.word(1n)) == S.word(1n+n) : S.Value}:
  %Equal.sym(S.Value,v,S.word(n),same) : {S.calculate(S.Plus{},False{},S.Exact{},_,S.word(1n)) == S.word(1n+n) : S.Value}
  I.first(n,ok)

def ready(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+diff:S.Value,+a:List<&2,List<&2,Nat>>,
          +rows:{Nat.is_lt(S.count(xs),65n) == True{} : Bool},cols:{Nat.is_lt(S.count(ys),65n) == True{} : Bool},
          fits:V.Fits(64n,a)) ->
  {H.outer(env(xs,ys,limit,diff),a) == S.word(Q.walk(S.count(xs),xs,ys,limit,a,a,C.zero(),0n)) : S.Value}:
  (width,valid) = fits
  +params = env(xs,ys,limit,diff)
  +amount = S.count(xs)
  begin(params,a,J.caller(xs,ys,limit,diff),1n+amount,S.word(1n+amount),S.word(Q.walk(amount,xs,ys,limit,a,a,C.zero(),0n)),
    {==},count(D.at(3n,params),amount,{==},rows),{==},O.complete(xs,ys,limit,diff,a,rows,cols,width,valid))

def fresh(+env:List<&2,S.Value>,fuel:Nat,end:S.Value) -> S.Value:
  +row = S.table(C.zero())
  M.loop0_3(fuel,D.at(0n,env),D.at(1n,env),D.at(2n,env),D.at(3n,env),D.at(4n,env),D.at(5n,env),
            row,row,row,S.word(0n),end)

def initialized(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,diff:S.Value) -> S.Value:
  fresh(env(xs,ys,limit,diff),S.allowed(64n,S.word64(limit)),J.next(S.word(S.count(ys))))

def clear(+env:List<&2,S.Value>,+fuel:Nat,+bound:S.Value,+end:Nat,+a:List<&2,List<&2,Nat>>,+goal:S.Value,
          inc:{bound == S.word(end) : S.Value},steps:{fuel == 66n : Nat},
          seeded:{H.run(66n,env,C.zero(),0n,end) == H.outer(env,a) : S.Value},
          done:{H.outer(env,a) == goal : S.Value}) ->
  {fresh(env,fuel,bound) == goal : S.Value}:
  %Equal.sym(S.Value,bound,S.word(end),inc) : {fresh(env,fuel,_) == goal : S.Value}
  %Equal.sym(Nat,fuel,66n,steps) : {H.run(_,env,C.zero(),0n,end) == goal : S.Value}
  %Equal.sym(S.Value,H.run(66n,env,C.zero(),0n,end),H.outer(env,a),seeded) : {_ == goal : S.Value}
  done

def seed(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+diff:S.Value,
         rows:{Nat.is_lt(S.count(xs),65n) == True{} : Bool},+cols:{Nat.is_lt(S.count(ys),65n) == True{} : Bool}) ->
  {initialized(xs,ys,limit,diff) == S.word(Q.rows(xs,ys,limit)) : S.Value}:
  +params = env(xs,ys,limit,diff)
  +end : Nat = 1n+S.count(ys)
  +a = P.seeded(end,0n,C.zero())
  +out = Q.walk(S.count(xs),xs,ys,limit,a,a,C.zero(),0n)
  clear(params,S.allowed(64n,S.word64(limit)),J.next(S.word(S.count(ys))),end,a,S.word(Q.rows(xs,ys,limit)),
        O.increment(S.count(ys),cols),H.fuel(S.bits64(limit)),P.seed_result(params,end,cols),
        O.convert(H.outer(params,a),Q.rows(xs,ys,limit),out,{==},ready(xs,ys,limit,diff,a,rows,cols,V.initialized(end,cols))))

def guard(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+limit: Nat,v: S.Value) -> S.Value:
  S.bind(v,+d => S.choose(S.binary(S.SignedGt{},S.Exact{},d,S.word64(limit)),K.increment(limit),initialized(xs,ys,limit,d)))

def absolute(+d: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},d,S.word(0n)),S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),d),d)

def difference(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+limit: Nat,v: S.Value) -> S.Value:
  S.bind(v,+d => guard(xs,ys,limit,absolute(d)))

def body(+xs: List<&2,Nat>,+ys: List<&2,Nat>,limit: Nat) -> S.Value:
  difference(xs,ys,limit,S.calculate(S.Minus{},False{},S.Exact{},S.word(S.count(xs)),S.word(S.count(ys))))

def guarded(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+d:Nat,+gap:Nat,
            rows:{Nat.is_lt(S.count(xs),65n) == True{} : Bool},cols:{Nat.is_lt(S.count(ys),65n) == True{} : Bool},
            abs:A.Exact(d,gap)) ->
  {guard(xs,ys,limit,F.absolute(d)) == S.word(G.choose(gap,limit,Q.rows(xs,ys,limit))) : S.Value}:
  (eq,small) = abs
  %Equal.sym(S.Value,F.absolute(d),S.word(gap),eq) :
    {guard(xs,ys,limit,_) == S.word(G.choose(gap,limit,Q.rows(xs,ys,limit))) : S.Value}
  G.check(gap,limit,initialized(xs,ys,limit,S.word(gap)),Q.rows(xs,ys,limit),small,
    seed(xs,ys,limit,S.word(gap),rows,cols))

def execute(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,
            +rows:{Nat.is_lt(S.count(xs),65n) == True{} : Bool},+cols:{Nat.is_lt(S.count(ys),65n) == True{} : Bool}) ->
  {body(xs,ys,limit) == S.word(Q.distance(xs,ys,limit)) : S.Value}:
  +a = S.count(xs)
  +b = S.count(ys)
  +d = S.difference(64n,a,b)
  %Equal.sym(Bool,S.safe(S.Minus{},63n,a,b),True{},F.checked(a,b,rows,cols)) :
    {difference(xs,ys,limit,S.checked(_,d)) == S.word(Q.distance(xs,ys,limit)) : S.Value}
  guarded(xs,ys,limit,d,A.gap(a,b),rows,cols,A.exact(a,b,rows,cols))
