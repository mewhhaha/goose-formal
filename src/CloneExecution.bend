import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./SelectedFlow.bend as F
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./ImageTypeRule.bend as X
import ./CloneRule.bend as Z
import ./CloneProbe.bend as K
import ./CloneLoop.bend as U
import ./CloneFinish.bend as E
import ./CloneDecision.bend as M

def answer(+ys: List<&2,List<&2,Nat>>,outside: Bool,inside: Bool,hit: Maybe<&2,D.Class>,miss: X.Reply) -> X.Reply:
  Bool.pick(X.Reply,outside,X.Flagged{False{},ys},Bool.pick(X.Reply,Bool.and(inside,True{}),X.select(ys,hit,miss),X.Failed{}))

def Scan(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+d: Nat,+m: Nat) -> Type:
  @+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
  @+outside: {X.outside(i,ys) == False{} : Bool} -> M.Dispatch(sub,tail,a,xs,i,d,m)

# A nonzero cached pair jumps directly to the return label. The image
# call, signed comparison and both clone publications are unreachable.
def choose(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+d: Nat,+m: Nat,+f: W.Flow,+outside: Bool,+inside: Bool,+hit: Maybe<&2,D.Class>,
           scan: Scan(sub,tail,a,xs,ys,i,d,m),
           ok: K.Holds(K.answer(R.owner(a,xs),i,d,R.state(ys),outside,inside,hit),f),
           range: {Nat.is_lt(i,S.rows(ys)) == inside : Bool},bound: {X.outside(i,ys) == outside : Bool},
           length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {K.read(W.exec(M.rest(sub,tail,a,xs),f,m)) ==
    E.goal(answer(ys,outside,inside,hit,M.after(sub,tail,xs,i,d,m,X.run(S.Modulo{m},xs,ys,i)))) : K.Read}:
  match outside inside hit:
    case True{} _ _: E.skip(M.rest(sub,tail,a,xs),f,m,X.Flagged{False{},ys},ok)
    case False{} False{} _: E.skip(M.rest(sub,tail,a,xs),f,m,X.Failed{},ok)
    case False{} True{} Some{c}:
      E.skip(M.rest(sub,tail,a,xs),f,m,X.Flagged{Nat.is_eq(D.size(c),1n),ys},ok)
    case False{} True{} None{}:
      (same,owner,key,depth) = ok
      +ls = K.frame(f)
      +r = M.after(sub,tail,xs,i,d,m,X.run(S.Modulo{m},xs,ys,i))
      %Equal.sym(W.Flow,f,R.start(ls,ys),same) :
        {K.read(W.exec(M.rest(sub,tail,a,xs),_,m)) == E.goal(r) : K.Read}
      M.miss(sub,tail,a,xs,ys,i,d,ls,m,owner,key,depth,length,scan(range,bound))

def run(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        +i: Nat,+d: Nat,+m: Nat,+top: Bool,+ls: W.Locals,scan: Scan(sub,tail,a,xs,ys,i,d,m),
        +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {R.finish(W.exec(U.code(S.Query{S.Visit{sub,tail}},1n,a,xs),R.start(K.params(top,R.owner(a,xs),i,d,ls),ys),m)) ==
   U.end(Z.run(S.Query{S.Visit{sub,tail}},S.Modulo{m},1n,xs,ys,D.At{i},d)) : W.Flow}:
  +s : S.Schedule = S.Query{S.Visit{sub,tail}}
  +op = J.prefix(K.body())
  +t = M.rest(sub,tail,a,xs)
  +start = R.start(K.params(top,R.owner(a,xs),i,d,ls),ys)
  +f = K.run(a,xs,ys,i,d,top,ls,m)
  +k = K.answer(R.owner(a,xs),i,d,R.state(ys),X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),Z.lookup(ys,i))
  +r = Z.run(s,S.Modulo{m},1n,xs,ys,D.At{i},d)
  %Equal.sym(W.Flow,W.exec(J.emit(op,t),start,m),W.exec(t,f,m),J.compose(op,t,start,m)) :
    {K.finish(_,m) == U.end(r) : W.Flow}
  E.result(W.exec(t,f,m),m,r,K.use(W.exec(t,f,m),W.exec(t,F.path(f),m),E.goal(r),F.through(t,f,m),
    choose(sub,tail,a,xs,ys,i,d,m,F.path(f),X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),Z.lookup(ys,i),scan,
      K.evidence(f,k,K.simulate(top,a,xs,ys,i,d,ls,m,length)),{==},{==},length)))
