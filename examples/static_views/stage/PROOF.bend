import Base
import ./ByteMatch.bend as B
import ./Each.bend as E
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Sequence.bend as Q

def test(+xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {Model.callee0(S.view(xs),S.view(ys)) == S.bit(Q.equal(xs,ys)) : S.Value}:
  +x = S.view(xs)
  +y = S.view(ys)
  Equal.trans(S.Value,Model.callee0(x,y),E.plain(x,y),S.bit(Q.equal(xs,ys)),
    E.shallow(~Model.traverse1,~(+a => +b => +i => {==}),~(+n => +a => +b => +i => {==}),x,y),
    B.exact(xs,ys))

def either(+p: S.Policy, x: S.Value, y: S.Value, z: S.Value) -> S.Value:
  S.binary(S.Or{},p,S.binary(S.Or{},p,x,y),z)

def bits(+p: S.Policy, +a: Bool, +b: Bool, +c: Bool) ->
  {either(p,S.bit(a),S.bit(b),S.bit(c)) == S.bit(Bool.or(Bool.or(a,b),c)) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def predicates(+p: S.Policy, +x: S.Value, +y: S.Value, +z: S.Value, +a: Bool, +b: Bool, +c: Bool,
               u: {x == S.bit(a) : S.Value}, v: {y == S.bit(b) : S.Value}, w: {z == S.bit(c) : S.Value}) ->
  {either(p,x,y,z) == S.bit(Bool.or(Bool.or(a,b),c)) : S.Value}:
  +answer = S.bit(Bool.or(Bool.or(a,b),c))
  %Equal.sym(S.Value,x,S.bit(a),u) : {either(p,_,y,z) == answer : S.Value}
  %Equal.sym(S.Value,y,S.bit(b),v) : {either(p,S.bit(a),_,z) == answer : S.Value}
  %Equal.sym(S.Value,z,S.bit(c),w) : {either(p,S.bit(a),S.bit(b),_) == answer : S.Value}
  bits(p,a,b,c)

def L.stages(xs):
  +xs = xs
  +x = S.view(xs)
  +a = L.vert()
  +b = L.frag()
  +c = L.comp()
  %predicates(S.Exact{},Model.callee0(x,S.view(a)),Model.callee0(x,S.view(b)),Model.callee0(x,S.view(c)),
    Q.equal(xs,a),Q.equal(xs,b),Q.equal(xs,c),test(xs,a),test(xs,b),test(xs,c)) :
    {Model.run(xs) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def exact(+p: S.Policy, +xs: List<&2,Nat>) ->
  {G.eval(C.tree(),C.inputs(xs),p) == S.bit(L.allowed(xs)) : S.Value}:
  +x = S.view(xs)
  +env = C.inputs(xs)
  +a = L.vert()
  +b = L.frag()
  +c = L.comp()
  predicates(p,E.deep(~1n,p,x,S.view(a),env),E.deep(~1n,p,x,S.view(b),env),E.deep(~1n,p,x,S.view(c),env),
    Q.equal(xs,a),Q.equal(xs,b),Q.equal(xs,c),B.literal(p,xs,a,env),B.literal(p,xs,b,env),B.literal(p,xs,c,env))

def translation(+xs: List<&2,Nat>) ->
  {Model.run(xs) == S.predicate(G.eval(C.tree(),C.inputs(xs),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs),S.Exact{}),S.bit(L.allowed(xs)),exact(S.Exact{},xs)) :
    {Model.run(xs) == S.predicate(_) : Maybe<&2,Bool>}
  L.stages(xs)

def Safety.total(xs):
  +xs = xs
  (L.allowed(xs),L.stages(xs))
