import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./VisitAgreement.bend as V

# The two projections carry different environments. Capture keeps
# every lexical binding, while the extracted helper needs only the
# receiver, the group cursor and the word tested at the loop header.
def translate(n: Nat, +bound: Nat, +env: G.Env) ->
  {G.execute(V.loop(n,bound),env,S.Exact{}) ==
   M.walk(n,G.lookup(env,0n),G.lookup(env,6n),G.lookup(env,7n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %translate(k,bound,V.back(env)) :
        {G.execute(V.loop(1n+k,bound),env,S.Exact{}) == V.round(env,_) : S.Value}
      {==}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +after: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,ys,after),S.Exact{}) == M.run(xs,ys,after) : S.Value}:
  +env = C.inputs(xs,ys,after)
  %translate(1n+S.rows(ys),1n+S.rows(ys),V.start(env)) :
    {G.eval(C.tree(),env,S.Exact{}) == V.before(env,_) : S.Value}
  {==}

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +after: Nat) ->
  {M.run(xs,ys,after) == G.eval(C.tree(),C.inputs(xs,ys,after),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,after),S.Exact{}),M.run(xs,ys,after),source(xs,ys,after))
