import Base
import ./BINDINGS.bend as B
import ./FrameAgree.bend as A
import ./FrameCode.bend as F
import ./FrameNested.bend as J
import ./FrameRule.bend as R
import ./FrameVisit.bend as V
import ./Goose.bend as G
import ./LayoutSchedule.bend as L
import ./RegionCache.bend as C
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailRule.bend as U

# A query without a visit would still answer from the cache, where the rule
# fails. The schedules that occur give every query at least one visit.
def solid(s: S.Schedule,query: Bool) -> Bool:
  match s query:
    case S.NoChild{} True{}: True{}
    case S.Exhausted{} False{}: True{}
    case S.Query{S.Visit{sub,rest}} True{}: Bool.and(solid(sub,True{}),solid(rest,False{}))
    case S.Visit{sub,rest} False{}: Bool.and(solid(sub,True{}),solid(rest,False{}))
    case _ _: False{}

def passes(n: Nat,+sub: S.Schedule,+ok: {solid(sub,True{}) == True{} : Bool}) -> {solid(S.passes(n,sub),False{}) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+n:
      %Equal.sym(Bool,solid(sub,True{}),True{},ok) : {Bool.and(_,solid(S.passes(n,sub),False{})) == True{} : Bool}
      passes(n,sub,ok)

def schedule(depth: Nat,+links: Nat) -> {solid(S.schedule(depth,1n+links),True{}) == True{} : Bool}:
  match depth:
    case 0n: {==}
    case 1n++n: passes(1n+links,S.schedule(n,1n+links),schedule(n,links))

def pair(+a: Bool,+b: Bool,x: {a == True{} : Bool},y: {b == True{} : Bool}) -> {Bool.and(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},x) : {Bool.and(_,b) == True{} : Bool}
  y

def sound(+s: S.Schedule,+query: Bool,+ok: {solid(s,query) == True{} : Bool}) -> {L.valid(s,query) == True{} : Bool}:
  match s query:
    case S.NoChild{} True{}: {==}
    case S.Exhausted{} False{}: {==}
    case S.Query{S.Visit{+sub,+rest}} True{}:
      +a = solid(sub,True{})
      +b = solid(rest,False{})
      pair(L.valid(sub,True{}),L.valid(rest,False{}),sound(sub,True{},L.head(a,b,L.both(a,b,ok))),sound(rest,False{},L.tail(a,b,L.both(a,b,ok))))
    case S.Visit{+sub,+rest} False{}:
      +a = solid(sub,True{})
      +b = solid(rest,False{})
      pair(L.valid(sub,True{}),L.valid(rest,False{}),sound(sub,True{},L.head(a,b,L.both(a,b,ok))),sound(rest,False{},L.tail(a,b,L.both(a,b,ok))))
    case S.Query{S.Exhausted{}} True{}: L.absurd({L.valid(S.Query{S.Exhausted{}},True{}) == True{} : Bool},L.impossible(ok))
    case S.Query{S.NoChild{}} True{}: L.absurd({L.valid(S.Query{S.NoChild{}},True{}) == True{} : Bool},L.impossible(ok))
    case S.Query{S.Query{x}} True{}: L.absurd({L.valid(S.Query{S.Query{x}},True{}) == True{} : Bool},L.impossible(ok))
    case S.NoChild{} False{}: L.absurd({L.valid(S.NoChild{},False{}) == True{} : Bool},L.impossible(ok))
    case S.Exhausted{} True{}: L.absurd({L.valid(S.Exhausted{},True{}) == True{} : Bool},L.impossible(ok))
    case S.Query{x} False{}: L.absurd({L.valid(S.Query{x},False{}) == True{} : Bool},L.impossible(ok))
    case S.Visit{x,y} True{}: L.absurd({L.valid(S.Visit{x,y},True{}) == True{} : Bool},L.impossible(ok))

def Goal(m: F.Mode,s: S.Schedule,query: Bool,xs: U.Rows()) -> Type:
  match query:
    case True{}: V.Call(m,s,xs)
    case False{}: V.Walk(m,s,xs)

def leaf(+m: F.Mode,+xs: U.Rows()) -> V.Call(m,S.NoChild{},xs):
  match m:
    case F.Model{}: +ys => +i => +env => fit => {==}
    case F.Source{+c,+n,+l}: +ys => +i => +env => fit => {==}

def stop(+m: F.Mode,+xs: U.Rows()) -> V.Walk(m,S.Exhausted{},xs):
  match m:
    case F.Model{}: +g => +ys => +j => +a => +env => fit => r => c => n => {==}
    case F.Source{+c,+n,+l}: +g => +ys => +j => +a => +env => fit => r => k => z => {==}

# One induction covers the model, the source and the checked source.
def induction(+m: F.Mode,+s: S.Schedule,+query: Bool,+xs: U.Rows(),+ok: {solid(s,query) == True{} : Bool}) -> Goal(m,s,query,xs):
  match s query:
    case S.NoChild{} True{}: leaf(m,xs)
    case S.Exhausted{} False{}: stop(m,xs)
    case S.Query{S.Visit{+sub,+rest}} True{}:
      +a = solid(sub,True{})
      +b = solid(rest,False{})
      +one = L.head(a,b,L.both(a,b,ok))
      A.simulate(m,sub,rest,xs,sound(sub,True{},one),induction(m,sub,True{},xs,one),
        induction(m,S.Visit{sub,rest},False{},xs,ok),induction(m,S.Visit{sub,rest},False{},xs,ok),
        induction(m,S.Visit{sub,rest},False{},xs,ok),induction(m,S.Visit{sub,rest},False{},xs,ok),
        +ys => +i => +env => fit => out => J.image(m,xs,ys,i,env,fit,out),+ys => +i => +env => fit => J.run(m,xs,ys,i,env,fit),
        +ys => +i => +env => sign => live => J.root(m,xs,ys,i,env,sign,live),+ys => +i => +env => fit => J.tail(m,xs,ys,i,env,fit),
        +ys => +i => +env => fit => J.region(m,xs,ys,i,env,fit),+ys => +i => +env => live => J.prepare(m,xs,ys,i,env,live))
    case S.Visit{+sub,+rest} False{}:
      +a = solid(sub,True{})
      +b = solid(rest,False{})
      +one = L.head(a,b,L.both(a,b,ok))
      V.simulate(m,sub,rest,xs,sound(sub,True{},one),induction(m,sub,True{},xs,one),
        induction(m,rest,False{},xs,L.tail(a,b,L.both(a,b,ok))))
    case S.Query{S.Exhausted{}} True{}: L.absurd(Goal(m,S.Query{S.Exhausted{}},True{},xs),L.impossible(ok))
    case S.Query{S.NoChild{}} True{}: L.absurd(Goal(m,S.Query{S.NoChild{}},True{},xs),L.impossible(ok))
    case S.Query{S.Query{+x}} True{}: L.absurd(Goal(m,S.Query{S.Query{x}},True{},xs),L.impossible(ok))
    case S.NoChild{} False{}: L.absurd(Goal(m,S.NoChild{},False{},xs),L.impossible(ok))
    case S.Exhausted{} True{}: L.absurd(Goal(m,S.Exhausted{},True{},xs),L.impossible(ok))
    case S.Query{+x} False{}: L.absurd(Goal(m,S.Query{x},False{},xs),L.impossible(ok))
    case S.Visit{+x,+y} True{}: L.absurd(Goal(m,S.Visit{x,y},True{},xs),L.impossible(ok))

def model(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {V.call(F.Model{},S.schedule(1n+S.rows(ys),1n+S.rows(xs)),G.EmptyEnv{},xs,ys,S.word(i)) == R.result(U.Plain{S.Exact{}},xs,ys,i) : S.Value}:
  +s = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  induction(F.Model{},s,True{},xs,schedule(1n+S.rows(ys),S.rows(xs)))(ys,i,G.EmptyEnv{},{==})
