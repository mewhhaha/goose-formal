import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./Model.bend as Model
import ./Semantics.bend as S
import ./TextCalls.bend as T
import ./LAWS.bend as L
import ./Safety.bend as Safety

# The bodies of cc_text and cc_id in the captured tree. The loop over the
# digits of a number is unfolded, as in the evaluation of the whole tree.
def text() -> T.Callee:
  T.Callee{1n,5n,6n,0n,C.body1()}

def name() -> T.Callee:
  T.Callee{2n,7n,8n,9n,G.expand(C.body2(),G.EmptyEnv{})}

def says(+xs: List<&2,Nat>, +env: G.Env, +a: S.Atom) -> T.Says(text(),env,a,xs):
  {==}

def labels(+xs: List<&2,Nat>, +x: Nat, +env: G.Env, +a: S.Atom) -> T.Labels(name(),env,a,xs,x):
  {==}

# The prefix is parameter 1, the number 2, the parameters 3 and the arguments 4.
def calls(+prefix: List<&2,Nat>, +x: Nat, +params: List<&2,Nat>, +args: List<&2,Nat>) -> T.Calls:
  +id = B.low(64n,x)
  T.TextCall{T.FixedWords{L.define()},T.NameCall{T.GivenWords{1n,prefix},2n,id,
    T.TextCall{T.GivenWords{3n,params},T.TextCall{T.FixedWords{[32n]},T.TextCall{T.GivenWords{1n,prefix},
      T.NameCall{T.FixedWords{L.value()},2n,id,T.TextCall{T.GivenWords{4n,args},T.LastText{T.FixedWords{[10n]}}}}}}}}}

def parts(+prefix: List<&2,Nat>, +x: Nat, +params: List<&2,Nat>, +args: List<&2,Nat>) -> P.Parts:
  T.parts(calls(prefix,x,params,args))

def known(+xs: List<&2,Nat>, +prefix: List<&2,Nat>, +x: Nat, +params: List<&2,Nat>, +args: List<&2,Nat>) ->
  T.Known(C.inputs(xs,prefix,x,params,args),0n,text(),name(),calls(prefix,x,params,args)):
  +id = B.low(64n,x)
  (+e => +a => says(L.define(),e,a),(Unit{},
  (+e => +a => labels(prefix,id,e,a),((({==},{==}),{==}),(({==},{==}),({==},({==},
  (+e => +a => says(params,e,a),((({==},{==}),{==}),
  (+e => +a => says([32n],e,a),(Unit{},
  (+e => +a => says(prefix,e,a),((({==},{==}),{==}),
  (+e => +a => labels(L.value(),id,e,a),(Unit{},(({==},{==}),({==},({==},
  (+e => +a => says(args,e,a),((({==},{==}),{==}),
  (+e => +a => says([10n],e,a),Unit{})))))))))))))))))))))

def spelled(+xs: List<&2,Nat>, +prefix: List<&2,Nat>, +x: Nat, +params: List<&2,Nat>, +args: List<&2,Nat>) ->
  {G.Block{T.tree(0n,text(),name(),calls(prefix,x,params,args))} == G.prepare(C.tree(),C.inputs(xs,prefix,x,params,args)) : G.Expr}:
  {==}

def translation(+xs: List<&2,Nat>, +prefix: List<&2,Nat>, +x: Nat, +params: List<&2,Nat>, +args: List<&2,Nat>) ->
  {Model.run(xs,prefix,x,params,args) == G.eval(C.tree(),C.inputs(xs,prefix,x,params,args),S.Exact{}) : S.Value}:
  +tree = T.tree(0n,text(),name(),calls(prefix,x,params,args))
  +run = P.run(parts(prefix,x,params,args),S.buffer(xs))
  %spelled(xs,prefix,x,params,args) :
    {Model.run(xs,prefix,x,params,args) == G.execute(_,C.inputs(xs,prefix,x,params,args),S.Exact{}) : S.Value}
  %Equal.sym(S.Value,G.execute(tree,C.inputs(xs,prefix,x,params,args),S.Exact{}),run,
      T.agree(text(),name(),calls(prefix,x,params,args),C.inputs(xs,prefix,x,params,args),0n,S.Buffer{xs,Nil{}},{==},
        known(xs,prefix,x,params,args))) :
    {Model.run(xs,prefix,x,params,args) == _ : S.Value}
  {==}

def L.emit(xs,prefix,id,params,args):
  +id = id
  P.appended(parts(prefix,id,params,args),xs,Nil{},(P.masked(64n,id),(P.masked(64n,id),Unit{})))

def Safety.total(xs,prefix,id,params,args):
  +xs = xs
  +prefix = prefix
  +id = id
  +params = params
  +args = args
  (S.Buffer{xs,P.text(parts(prefix,id,params,args))},L.emit(xs,prefix,id,params,args))
