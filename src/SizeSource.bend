import Base
import ./SizeFrame.bend as T
import ./SizePlan.bend as P
import ./SizeClass.bend as D
import ./SizeQuery.bend as A
import ./SizeVisit.bend as L
import ./QueryAgreement.bend as Q
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Model.bend as M

def head(+a: Bool,+b: Bool,pair: {a == True{} : Bool} & {b == True{} : Bool}) ->
  {a == True{} : Bool}:
  (x,y) = pair
  x

def tail(+a: Bool,+b: Bool,pair: {a == True{} : Bool} & {b == True{} : Bool}) ->
  {b == True{} : Bool}:
  (x,y) = pair
  y

def induction(+s: S.Schedule,+query: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
              +valid: {P.valid(s,query) == True{} : Bool}) -> P.Goal(query,s,p,xs):
  match s query:
    case S.NoChild{} True{}:
      +ys => +i => +env => {==}
    case S.Exhausted{} False{}:
      +ys => +at => +a => +env => r => i => v => {==}
    case S.Query{+fields} True{}:
      A.simulate(fields,p,xs,induction(fields,False{},p,xs,valid))
    case S.Visit{+sub,+rest} False{}:
      +a = P.valid(sub,True{})
      +b = P.valid(rest,False{})
      L.simulate(P.template(),sub,rest,p,xs,induction(sub,True{},p,xs,head(a,b,P.both(a,b,valid))),
        induction(rest,False{},p,xs,tail(a,b,P.both(a,b,valid))))
    case S.NoChild{} False{}:
      P.absurd(P.Goal(False{},S.NoChild{},p,xs),P.impossible(valid))
    case S.Exhausted{} True{}:
      P.absurd(P.Goal(True{},S.Exhausted{},p,xs),P.impossible(valid))
    case S.Query{fields} False{}:
      P.absurd(P.Goal(False{},S.Query{fields},p,xs),P.impossible(valid))
    case S.Visit{sub,rest} True{}:
      P.absurd(P.Goal(True{},S.Visit{sub,rest},p,xs),P.impossible(valid))

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) == D.result(p,xs,ys,S.bits64(i)) : S.Value}:
  +depth : Nat = 1n+S.rows(ys)
  +links : Nat = 1n+S.rows(xs)
  +s = S.schedule(depth,links)
  %P.source(depth,links) :
    {G.execute(_,C.inputs(xs,ys,i),p) == D.result(p,xs,ys,S.bits64(i)) : S.Value}
  induction(s,True{},p,xs,P.schedule(depth,links))(ys,S.bits64(i),G.EmptyEnv{})

def exact(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(xs,ys,i) == D.result(S.Exact{},xs,ys,S.bits64(i)) : S.Value}:
  Equal.trans(S.Value,M.run(xs,ys,i),G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}),
    D.result(S.Exact{},xs,ys,S.bits64(i)),Q.translation(xs,ys,i),source(S.Exact{},xs,ys,i))

# Project the actual source result. Stores may materialize implicit
# trailing zeros, so compare cells and the row count, not row lengths.
def observed(q: T.Probe,old: Nat,v: S.Value) -> Type:
  match v:
    case S.Fault{}: Unit
    case S.Good{S.Pair{S.Word{n},S.Field{4n,S.Table{xs},S.Field{5n,S.Table{ys},S.EmptyRecord{}}}}}:
      {T.read(q,ys) == old : Nat}
    case _: Empty

def observe(+q: T.Probe,+old: Nat,+xs: List<&2,List<&2,Nat>>,+r: D.Reply,ok: T.Held(q,old,r)) ->
  observed(q,old,D.value(xs,r)):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{c,ys}: ok

def frame(+q: T.Probe,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
          stable: {T.stable(q) == True{} : Bool}) ->
  observed(q,T.read(q,ys),M.run(xs,ys,i)):
  +s = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  +k : D.Cursor = D.At{S.bits64(i)}
  +r = D.run(s,S.Exact{},xs,ys,k,D.Class0{})
  %Equal.sym(S.Value,M.run(xs,ys,i),D.value(xs,r),exact(xs,ys,i)) :
    observed(q,T.read(q,ys),_)
  observe(q,T.read(q,ys),xs,r,T.frame(s,q,S.Exact{},xs,ys,k,D.Class0{},stable))
