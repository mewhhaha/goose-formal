import Base
import ./ClonePlan.bend as J
import ./LayoutSchedule.bend as P
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageAdvance.bend as V
import ./StorageCode.bend as C
import ./StorageDispatch.bend as M
import ./StorageExecution.bend as E
import ./StorageLoop.bend as U
import ./StorageProbe.bend as K
import ./StorageRule.bend as Q
import ./Wasm.bend as W

# An outer call and a nested call assign the two arguments in opposite
# orders. The table and its header keep the same length throughout.
def Query(+s: S.Schedule,+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+ls: W.Locals ->
  @length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {R.finish(W.exec(C.code(s),R.start(K.params(top,R.owner(a,xs),i,ls),ys),m)) ==
    U.end(Q.run(s,S.Modulo{m},xs,ys,D.At{i})) : W.Flow}

def scan(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+m: Nat,+length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
         ih: U.Query(sub,a,xs,m),loops: U.Loops(S.Visit{sub,tail},a,xs,m)) -> E.Scan(sub,tail,a,xs,ys,i,m):
  +ls => +inside => owner => key =>
    M.execute(sub,tail,a,xs,ys,i,ls,m,ih,loops,owner,key,
      (%length : {Nat.is_lt(i,_) == True{} : Bool} inside),length)

def Goal(s: S.Schedule,q: Bool,top: Bool,a: R.ABI,xs: List<&2,List<&2,Nat>>,m: Nat) -> Type:
  match q:
    case True{}: Query(s,top,a,xs,m)
    case False{}: U.Loops(s,a,xs,m)

def induction(+s: S.Schedule,+q: Bool,+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,
              +valid: {J.valid(s,q) == True{} : Bool}) -> Goal(s,q,top,a,xs,m):
  match s q:
    case S.NoChild{} True{}: +ys => +i => +ls => length => {==}
    case S.Exhausted{} False{}: V.empty(a,xs,m)
    case S.Query{S.Visit{+sub,+tail}} True{}:
      +x = J.valid(sub,True{})
      +y = J.valid(tail,False{})
      +ys => +i => +ls => length =>
        +size : {S.rows(ys) == S.rows(R.initial(a)) : Nat} = length
        E.run(sub,tail,a,xs,ys,i,m,top,ls,
          scan(sub,tail,a,xs,ys,i,m,size,
            induction(sub,True{},False{},a,xs,m,P.head(x,y,P.both(x,y,valid))),
            induction(S.Visit{sub,tail},False{},False{},a,xs,m,valid)),size)
    case S.Visit{+sub,+tail} False{}:
      +x = J.valid(sub,True{})
      +y = J.valid(tail,False{})
      V.visit(sub,tail,a,xs,m,induction(sub,True{},False{},a,xs,m,P.head(x,y,P.both(x,y,valid))),
        induction(tail,False{},False{},a,xs,m,P.tail(x,y,P.both(x,y,valid))))
    case S.NoChild{} False{}: P.absurd(Goal(S.NoChild{},False{},top,a,xs,m),P.impossible(valid))
    case S.Exhausted{} True{}: P.absurd(Goal(S.Exhausted{},True{},top,a,xs,m),P.impossible(valid))
    case S.Visit{sub,tail} True{}: P.absurd(Goal(S.Visit{sub,tail},True{},top,a,xs,m),P.impossible(valid))
    case S.Query{S.Visit{sub,tail}} False{}:
      P.absurd(Goal(S.Query{S.Visit{sub,tail}},False{},top,a,xs,m),P.impossible(valid))
    case S.Query{S.NoChild{}} +b: P.absurd(Goal(S.Query{S.NoChild{}},b,top,a,xs,m),P.impossible(valid))
    case S.Query{S.Exhausted{}} +b: P.absurd(Goal(S.Query{S.Exhausted{}},b,top,a,xs,m),P.impossible(valid))
    case S.Query{S.Query{rest}} +b: P.absurd(Goal(S.Query{S.Query{rest}},b,top,a,xs,m),P.impossible(valid))
