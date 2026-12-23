import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./WideCast.bend as L
import ./WideCastDecision.bend as N
import ./VisitAgreement.bend as V

def one(+n: Nat, +bound: Nat, +env: G.Env, p: S.Policy) ->
  {G.execute(V.loop(1n+n,bound),env,p) ==
   V.round(env,G.execute(V.loop(n,bound),V.back(env),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def translate(n: Nat, +bound: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(V.loop(n,bound),env,p) == M.walk(n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %translate(k,bound,V.back(env),p) :
        {G.execute(V.loop(1n+k,bound),env,p) == V.round(env,_) : S.Value}
      one(k,bound,env,p)

def evaluated(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) ==
   V.before(C.inputs(xs,ys,i),G.execute(V.loop(1n+S.rows(xs),1n+S.rows(xs)),V.start(C.inputs(xs,ys,i)),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) == M.run(xs,ys,i) : S.Value}:
  +env = C.inputs(xs,ys,i)
  %translate(1n+S.rows(xs),1n+S.rows(xs),V.start(env),p) :
    {G.eval(C.tree(),env,p) == V.before(env,_) : S.Value}
  evaluated(xs,ys,i,p)


def program(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))

def prove(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +original: Nat, +i: Nat) ->
  {M.walk(n,program(xs,ys),S.word(original),S.word(i)) == L.scan(n,xs,ys,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +j = L.link(xs,i)
      N.read(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),xs,ys,i,
        +v => M.walk(k,program(xs,ys),S.word(original),v),L.scan(k,xs,ys,j),prove(k,xs,ys,original,j))

def agreement(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(xs,ys,i) == L.result(xs,ys,i) : S.Value}:
  prove(1n+S.rows(xs),xs,ys,i,i)
