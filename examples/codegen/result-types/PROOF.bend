import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./NumberList.bend as N
import ./NumberWalk.bend as Walk
import ./NumberSource.bend as Source
import ./NumberSafety.bend as Safe
import ./LAWS.bend as L
import ./Safety.bend as Safety

# The generated model against the captured tree. Only the walk recurs.
def related(fuel: Nat, +env: G.Env, +x: S.Value, +y: S.Value) ->
  {M.relay3033_5(fuel,G.lookup(env,0n),x,G.lookup(env,2n),y,G.lookup(env,6n)) ==
   G.execute(G.relay(fuel,2n,6n,7n,Walk.test(),Walk.body()),env,S.Exact{}) : S.Value}:
  match fuel:
    case 0n: {==}
    case 1n+ +n:
      +later = G.execute(G.relay(n,2n,6n,7n,Walk.test(),Walk.body()),Walk.next(env,S.Exact{}),S.Exact{})
      %related(n,Walk.next(env,S.Exact{}),x,y) :
        {M.relay3033_5(1n+n,G.lookup(env,0n),x,G.lookup(env,2n),y,G.lookup(env,6n)) ==
         N.step(G.execute(Walk.test(),env,S.Exact{}),G.execute(Walk.body(),env,S.Exact{}),G.lookup(env,2n),_) : S.Value}
        {==}

def loop(+nodes: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  M.relay3033_5(1n+S.rows(nodes),Walk.record(nodes,types),S.word(id),N.numbers(out),Source.kind(types,id),Source.first(types,id))

def modelled(+nodes: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat) ->
  {M.run(nodes,types,out,id) ==
   Source.around(S.Exact{},Source.kind(types,id),Source.first(types,id),N.numbers(out),N.numbers(N.with(out,id)),loop(nodes,types,out,id)) : S.Value}:
  {==}

def swapped(+one: S.Value, +two: S.Value, +class: S.Value, +first: S.Value, +same: S.Value, +scalar: S.Value, +goal: S.Value, equal: {one == two : S.Value},
            rest: {Source.around(S.Exact{},class,first,same,scalar,two) == goal : S.Value}) ->
  {Source.around(S.Exact{},class,first,same,scalar,one) == goal : S.Value}:
  %Equal.sym(S.Value,one,two,equal) : {Source.around(S.Exact{},class,first,same,scalar,_) == goal : S.Value}
    rest

def translated(+nodes: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat) ->
  {M.run(nodes,types,out,id) == G.eval(C.tree(),Source.inputs(nodes,types,out,id),S.Exact{}) : S.Value}:
  +env = Source.scope(nodes,types,out,id)
  +walked = G.execute(Source.rounds(nodes),env,S.Exact{})
  +class = Source.kind(types,id)
  +first = Source.first(types,id)
  +scalar = N.numbers(N.with(out,id))
  +planted = G.execute(Source.plant(C.tree(),Source.rounds(nodes)),Source.inputs(nodes,types,out,id),S.Exact{})
  +goal = G.eval(C.tree(),Source.inputs(nodes,types,out,id),S.Exact{})
  N.joined(M.run(nodes,types,out,id),Source.around(S.Exact{},class,first,N.numbers(out),scalar,loop(nodes,types,out,id)),goal,modelled(nodes,types,out,id),
    swapped(loop(nodes,types,out,id),walked,class,first,N.numbers(out),scalar,goal,related(1n+S.rows(nodes),env,S.word(id),class),
      N.joined(Source.around(S.Exact{},class,first,N.numbers(out),scalar,walked),planted,goal,
        Equal.sym(S.Value,planted,Source.around(S.Exact{},class,first,N.numbers(out),scalar,walked),Source.reached(Source.rounds(nodes),nodes,types,out,id,S.Exact{})),
        Equal.sym(S.Value,goal,planted,Source.evaluated(nodes,types,out,id,S.Exact{})))))

def translation(+nodes: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat) ->
  {M.run(nodes,types,out,id) == G.eval(C.tree(),C.inputs(nodes,types,out,id),S.Exact{}) : S.Value}:
  translated(nodes,types,out,id)

def result(+nodes: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat, allowed: L.Allowed(nodes,types,out,id)) ->
  {M.run(nodes,types,out,id) == N.numbers(S.join_rows(out,L.words(nodes,types,id))) : S.Value}:
  N.joined(M.run(nodes,types,out,id),G.eval(C.tree(),Source.inputs(nodes,types,out,id),S.Exact{}),N.numbers(S.join_rows(out,L.words(nodes,types,id))),
    translated(nodes,types,out,id),
    N.joined(G.eval(C.tree(),Source.inputs(nodes,types,out,id),S.Exact{}),Source.result(nodes,types,out,id),N.numbers(S.join_rows(out,L.words(nodes,types,id))),
      Source.meaning(nodes,types,out,id,S.Exact{}),Safe.appended(nodes,types,out,id,allowed)))

def L.appended(nodes,types,out,id,allowed):
  result(nodes,types,out,id,allowed)

def Safety.total(nodes,types,out,id,allowed):
  +nodes = nodes
  +types = types
  +out = out
  +id = id
  (S.Field{0n,S.Table{S.join_rows(out,L.words(nodes,types,id))},S.EmptyRecord{}},result(nodes,types,out,id,allowed))

# An id outside the type table has no list.
def Safety.satisfiable():
  ([],[],[],0n,{==})
