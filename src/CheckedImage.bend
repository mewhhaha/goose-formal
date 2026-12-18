import Base
import ./ImageCheckPlan.bend as J
import ./ImageCheckQuery.bend as Q
import ./ImageCheckScan.bend as W
import ./LayoutSource.bend as R
import ./Goose.bend as G
import ./ImageCheck.bend as C
import ./Semantics.bend as S
import ./ScheduleOrder.bend as O
import ./SizeTotal.bend as U
import ./ImageGraph.bend as H
import ./ImageRule.bend as I
import ./ImageAgreement.bend as P

def Goal(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,query: Bool,
         +d: Nat,n: Nat,+links: Nat) -> Type:
  match query:
    case True{}: C.Calls(s,xs,ys,C.code(d,links),P.emitted(d,links))
    case False{}: C.Paths(s,xs,ys,n,C.marked(C.code(d,links)),P.emitted(d,links))

def induction(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+query: Bool,
              +d: Nat,+n: Nat,+links: Nat,
              +budget: {O.within(s,I.plan(xs,ys)) == True{} : Bool},
              +fits: {J.shape(s,query,d,n,links) == True{} : Bool}) ->
  Goal(s,xs,ys,query,d,n,links):
  match s query d n:
    case S.Query{S.Visit{+sub,+rest}} True{} 1n++d _:
      +root = I.plan(xs,ys)
      +fit = O.fits(sub,root)
      +a = O.within(sub,root)
      +b = O.within(rest,root)
      +both = U.right(fit,Bool.and(a,b),budget)
      +p = J.shape(sub,True{},d,0n,links)
      +q = J.shape(rest,False{},d,links,links)
      +x = C.code(d,links)
      +y = P.emitted(d,links)
      Q.query(sub,rest,xs,ys,links,x,y,
        C.proven(sub,xs,ys,x,y,U.left(fit,Bool.and(a,b),budget),
          induction(sub,xs,ys,True{},d,0n,links,U.left(a,b,both),U.left(p,q,fits))),
        induction(rest,xs,ys,False{},d,links,links,U.right(a,b,both),U.right(p,q,fits)))
    case S.Visit{+sub,+rest} False{} +d 1n++n:
      +root = I.plan(xs,ys)
      +fit = O.fits(sub,root)
      +a = O.within(sub,root)
      +b = O.within(rest,root)
      +both = U.right(fit,Bool.and(a,b),budget)
      +p = J.shape(sub,True{},d,0n,links)
      +q = J.shape(rest,False{},d,n,links)
      +x = C.code(d,links)
      +y = P.emitted(d,links)
      W.scan(sub,rest,xs,ys,n,C.marked(x),y,
        C.proven(sub,xs,ys,x,y,U.left(fit,Bool.and(a,b),budget),
          induction(sub,xs,ys,True{},d,0n,links,U.left(a,b,both),U.left(p,q,fits))),
        induction(rest,xs,ys,False{},d,n,links,U.right(a,b,both),U.right(p,q,fits)))
    case S.NoChild{} True{} 0n _: +i => +env => ok => {==}
    case S.Exhausted{} False{} _ 0n: +at => +env => ok => r => k => {==}
    case S.NoChild{} True{} 1n++d +n:
      U.impossible(Goal(S.NoChild{},xs,ys,True{},1n+d,n,links),fits)
    case S.NoChild{} False{} +d +n:
      U.impossible(Goal(S.NoChild{},xs,ys,False{},d,n,links),fits)
    case S.Exhausted{} True{} +d +n:
      U.impossible(Goal(S.Exhausted{},xs,ys,True{},d,n,links),fits)
    case S.Exhausted{} False{} +d 1n++n:
      U.impossible(Goal(S.Exhausted{},xs,ys,False{},d,1n+n,links),fits)
    case S.Visit{+a,+b} False{} +d 0n:
      U.impossible(Goal(S.Visit{a,b},xs,ys,False{},d,0n,links),fits)
    case S.Visit{+a,+b} True{} +d +n:
      U.impossible(Goal(S.Visit{a,b},xs,ys,True{},d,n,links),fits)
    case S.Query{S.Visit{+a,+b}} True{} 0n +n:
      U.impossible(Goal(S.Query{S.Visit{a,b}},xs,ys,True{},0n,n,links),fits)
    case S.Query{S.Visit{+a,+b}} False{} +d +n:
      U.impossible(Goal(S.Query{S.Visit{a,b}},xs,ys,False{},d,n,links),fits)
    case S.Query{S.NoChild{}} +q +d +n:
      U.impossible(Goal(S.Query{S.NoChild{}},xs,ys,q,d,n,links),fits)
    case S.Query{S.Exhausted{}} +q +d +n:
      U.impossible(Goal(S.Query{S.Exhausted{}},xs,ys,q,d,n,links),fits)
    case S.Query{S.Query{+k}} +q +d +n:
      U.impossible(Goal(S.Query{S.Query{k}},xs,ys,q,d,n,links),fits)

def image(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
          ok: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  {G.execute(C.code(1n+S.rows(ys),1n+S.rows(xs)),R.frame(xs,ys,i,env),S.Exact{}) ==
    I.value(I.result(xs,ys,i)) : S.Value}:
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  +e = R.frame(xs,ys,i,env)
  Equal.trans(S.Value,G.execute(C.code(d,n),e,S.Exact{}),G.execute(P.emitted(d,n),e,S.Exact{}),I.value(I.result(xs,ys,i)),
    induction(I.plan(xs,ys),xs,ys,True{},d,0n,n,O.full(d,1n+n),J.full(d,n))(i,env,ok),
    R.image(d,n,S.Exact{},xs,ys,i,env))
