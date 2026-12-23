import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Cursor32.bend as D
import ./Model.bend as M
import ./LAWS.bend as L
import ./NestSpec.bend as Q
import ./NestModel.bend as N
import ./NestSource.bend as T
import ./FreshModel.bend as F

def record(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>) -> S.Value:
  N.table(F.others(ts,ss),xs)

# The search with the symbol of an expression and depth zero.
def query(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +o: Nat, +p: S.Policy, +v3: S.Value) -> S.Value:
  N.search(S.schedule(S.paced(1n+S.rows(xs),130n),2n+S.rows(xs)),p,record(xs,ts,ss),S.word64(o),S.widen32(S.member(v3,11n)),S.word(0n),S.Fault{},S.Fault{})

def answers(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +e: Nat, +o: Nat, +p: S.Policy) ->
  {F.outer(record(xs,ts,ss),S.word64(e),+v => query(xs,ts,ss,o,p,v)) == N.value(L.result(p,xs,ts,ss,e,o)) : S.Value}:
  +s = D.wide(S.cell(S.row_at(xs,S.bits64(e)),11n))
  F.result(ts,ss,xs,e,+v => query(xs,ts,ss,o,p,v),Q.search(p,xs,S.bits64(o),s,0n),
    N.find(S.schedule(S.paced(1n+S.rows(xs),130n),2n+S.rows(xs)),p,F.others(ts,ss),xs,S.bits64(o),s,0n,Q.Enter{}))

def scope(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +e: Nat, +o: Nat) -> G.Env:
  +env = C.inputs(xs,ts,ss,e,o)
  +v3 = S.apply(~S.index,S.member(record(xs,ts,ss),4n),S.word64(e))
  +v4 = S.apply(~S.index,S.member(record(xs,ts,ss),11n),S.widen32(S.member(v3,11n)))
  G.Bind{8n,S.word(0n),G.Bind{7n,S.widen32(S.member(v3,11n)),G.Bind{6n,S.word64(o),G.Bind{5n,record(xs,ts,ss),G.Bind{4n,v4,G.Bind{3n,v3,env}}}}}}

def opened(+n: Nat, +xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +e: Nat, +o: Nat, +p: S.Policy) -> S.Value:
  +env = scope(xs,ts,ss,e,o)
  S.seq(G.lookup(env,5n),S.seq(G.lookup(env,6n),S.seq(G.lookup(env,7n),S.seq(G.lookup(env,8n),G.execute(T.tree(n,1n+S.rows(xs)),env,p)))))

def calls(+n: Nat, +xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +e: Nat, +o: Nat, +p: S.Policy) ->
  {opened(n,xs,ts,ss,e,o,p) == T.called(S.schedule(n,2n+S.rows(xs)),p,scope(xs,ts,ss,e,o)) : S.Value}:
  +env = scope(xs,ts,ss,e,o)
  %T.met(n,1n+S.rows(xs),env,p) : {opened(n,xs,ts,ss,e,o,p) == _ : S.Value}
  %T.schedule(n,1n+S.rows(xs)) : {S.seq(G.lookup(env,5n),S.seq(G.lookup(env,6n),S.seq(G.lookup(env,7n),S.seq(G.lookup(env,8n),G.execute(_,env,p))))) ==
    T.entered(S.schedule(n,2n+S.rows(xs)),env,p) : S.Value}
  {==}

def before(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +e: Nat, +o: Nat, p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ts,ss,e,o),p) == F.outer(record(xs,ts,ss),S.word64(e),+v => opened(S.paced(S.rows(xs),130n),xs,ts,ss,e,o,p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{+m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +e: Nat, +o: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ts,ss,e,o),p) == N.value(L.result(p,xs,ts,ss,e,o)) : S.Value}:
  +n = S.paced(S.rows(xs),130n)
  %answers(xs,ts,ss,e,o,p) : {G.eval(C.tree(),C.inputs(xs,ts,ss,e,o),p) == _ : S.Value}
  %calls(n,xs,ts,ss,e,o,p) : {G.eval(C.tree(),C.inputs(xs,ts,ss,e,o),p) == F.outer(record(xs,ts,ss),S.word64(e),+v => _) : S.Value}
  before(xs,ts,ss,e,o,p)

def answered(r: Maybe<&2,Bool>) -> {S.predicate(N.value(r)) == r : Maybe<&2,Bool>}:
  match r:
    case None{}: {==}
    case Some{b}: {==}

def exact(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +e: Nat, +o: Nat) ->
  {M.run(xs,ts,ss,e,o) == L.result(S.Exact{},xs,ts,ss,e,o) : Maybe<&2,Bool>}:
  +answer = L.result(S.Exact{},xs,ts,ss,e,o)
  %answered(answer) : {M.run(xs,ts,ss,e,o) == _ : Maybe<&2,Bool>}
  %answers(xs,ts,ss,e,o,S.Exact{}) : {M.run(xs,ts,ss,e,o) == S.predicate(_) : Maybe<&2,Bool>}
  %T.model(S.schedule(S.paced(1n+S.rows(xs),130n),2n+S.rows(xs)),T.blank(scope(xs,ts,ss,e,o))) :
    {M.run(xs,ts,ss,e,o) == S.predicate(F.outer(record(xs,ts,ss),S.word64(e),+v => _)) : Maybe<&2,Bool>}
  {==}
