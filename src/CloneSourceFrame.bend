import Base
import ./Capture.bend as T
import ./CloneCalls.bend as B
import ./CloneModelBranch.bend as A
import ./CloneModelVisit.bend as V
import ./CloneSourceCache.bend as K
import ./CloneSourceQuery.bend as Q
import ./CloneSourceVisit.bend as W
import ./Contracts.bend as C
import ./Goose.bend as G
import ./ImageTypeFrame.bend as I
import ./Requires.bend as E
import ./Semantics.bend as S

def guard(check: Bool,id: Nat,+e: G.Expr) -> G.Expr:
  Bool.pick(G.Expr,check,C.guard(E.rules(),id,C.enforce(e,E.rules())),e)

# Keep all argument bindings, including the shadowed cursor and result
# slots. The same frame is used for ordinary and contract-checked calls.
def region(+check: Bool,+k: Nat,image: G.Expr,child: G.Expr,fields: G.Expr,variants: G.Expr,items: G.Expr) -> G.Expr:
  G.If{G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Name{1n}, G.Integer{0n}}, G.Binary{S.SignedGe{}, G.Name{1n}, G.Length{G.Member{0n, 5n}}}}, G.Block{G.Return{G.Pair{G.Boolean{False{}}, G.Name{0n}}}},
    G.Let{6n, G.Call{1n, G.Let{3n, G.Name{0n}, G.Let{4n, G.Name{1n}, G.Let{5n, G.Integer{k}, guard(check,1n,T.body1())}}}},
    G.If{G.Binary{S.Ne{}, G.Name{6n}, G.Integer{0n}}, G.Block{G.Return{G.Pair{G.Binary{S.Eq{}, G.Name{6n}, G.Integer{2n}}, G.Name{0n}}}},
    G.Let{42n, G.Share{G.Call{2n, G.Let{7n, G.Name{0n}, G.Let{8n, G.Name{1n}, image}}}},
    G.Let{0n, G.Second{G.Name{42n}},
    G.If{G.First{G.Name{42n}}, G.Block{G.Let{0n, G.Share{G.If{G.Binary{S.Eq{}, G.Name{2n}, G.Integer{0n}}, G.Call{6n, G.Let{28n, G.Name{0n}, G.Let{29n, G.Name{1n}, G.Let{30n, G.Integer{k}, G.Let{31n, G.Integer{2n}, guard(check,6n,T.body6())}}}}}, G.Name{0n}}},
    G.Return{G.Pair{G.Boolean{True{}}, G.Name{0n}}}}},
    G.If{G.Binary{S.SignedGt{}, G.Name{2n}, G.Integer{64n}}, G.Block{G.Return{G.Pair{G.Boolean{True{}}, G.Name{0n}}}},
    G.Let{43n, G.Let{43n, G.Name{1n}, G.Second{G.Pair{G.Index{G.Member{0n, 5n}, G.Name{43n}}, G.Name{43n}}}},
    G.Let{44n, G.Boolean{False{}},
    G.Let{54n, G.Share{G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{43n}, G.Integer{0n}}}, G.Constant{1n, 5n}}, G.If{G.Call{9n, G.Let{45n, G.Name{0n}, G.Let{46n, G.Name{1n}, guard(check,9n,T.body9())}}}, G.Pair{G.Boolean{True{}}, G.Name{0n}}, G.Call{0n, G.Let{0n, G.Name{0n}, G.Let{1n, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{43n}, G.Integer{1n}}}, G.Let{2n, G.Compute{S.Plus{}, False{}, G.Name{2n}, G.Integer{1n}}, child}}}}}, G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{43n}, G.Integer{0n}}}, G.Constant{4n, 8n}}, G.Binary{S.SignedGe{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{43n}, G.Integer{3n}}}, G.Integer{0n}}}, G.Block{G.Let{48n, G.Column{G.Member{0n, 4n}, G.Pair{G.Column{G.Member{0n, 5n}, G.Pair{G.Name{43n}, G.Integer{3n}}}, G.Integer{4n}}}, fields}}, G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{43n}, G.Integer{0n}}}, G.Constant{5n, 9n}}, G.Binary{S.SignedGe{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{43n}, G.Integer{3n}}}, G.Integer{0n}}}, G.Block{G.Let{50n, G.Column{G.Member{0n, 4n}, G.Pair{G.Column{G.Member{0n, 5n}, G.Pair{G.Name{43n}, G.Integer{3n}}}, G.Integer{4n}}}, variants}}, G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{43n}, G.Integer{0n}}}, G.Constant{15n, 13n}}, G.Block{G.Let{52n, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{43n}, G.Integer{4n}}}, items}}, G.Pair{G.Name{44n}, G.Name{0n}}}}}}},
    G.Let{0n, G.Second{G.Name{54n}},
    G.Let{44n, G.First{G.Name{54n}},
    G.If{G.Binary{S.Eq{}, G.Name{2n}, G.Integer{0n}}, G.Block{G.Let{0n, G.Share{G.If{G.Name{44n}, G.Call{6n, G.Let{28n, G.Name{0n}, G.Let{29n, G.Name{1n}, G.Let{30n, G.Integer{k}, G.Let{31n, G.Integer{2n}, guard(check,6n,T.body6())}}}}}, G.Call{6n, G.Let{28n, G.Name{0n}, G.Let{29n, G.Name{1n}, G.Let{30n, G.Integer{k}, G.Let{31n, G.Integer{1n}, guard(check,6n,T.body6())}}}}}}},
    G.Return{G.Pair{G.Name{44n}, G.Name{0n}}}}},
    G.Return{G.Pair{G.Name{44n}, G.Name{0n}}}}}}}}}}}}}}}}

def base(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,d: Nat,k: Nat,env: G.Env) -> G.Env:
  G.Bind{6n,K.read_at(check,K.policy(check,p),ys,i,k),W.input(A.receiver(xs,ys),S.word(i),S.word(d),env)}

def scope(pair: S.Value,r: S.Value,v: S.Value,env: G.Env) -> G.Env:
  G.Bind{44n,S.bit(False{}),G.Bind{43n,v,G.Bind{0n,r,G.Bind{42n,pair,env}}}}

def loop(code: G.Expr,p: S.Policy,g: V.Group,env: G.Env,first: S.Value) -> S.Value:
  S.bind(first,+j => G.execute(code,G.Bind{W.cursor(g),j,env},p))

def own(check: Bool,p: S.Policy,env: G.Env,+r: S.Value,i: Nat) -> S.Value:
  S.seq(r,G.execute(guard(check,9n,T.body9()),G.Bind{46n,S.word(i),G.Bind{45n,r,env}},p))

def branch(+check: Bool,child: G.Expr,a: G.Expr,b: G.Expr,c: G.Expr,+p: S.Policy,
           +i: Nat,+d: Nat,+env: G.Env,+r: S.Value,+v: S.Value) -> S.Value:
  +head = A.column(r,4n,A.column(r,5n,v,3n),4n)
  next = W.submit(child,p,env,r,A.column(r,5n,v,1n),W.add(p,d))
  A.branch(r,v,own(check,p,env,r,i),next,loop(a,p,V.Structs{},env,head),
    loop(b,p,V.Enums{},env,head),loop(c,p,V.Tuples{},env,A.column(r,5n,v,4n)))

def caller(+check: Bool,+p: S.Policy,child: G.Expr,a: G.Expr,b: G.Expr,c: G.Expr,
           +i: Nat,+d: Nat,env: G.Env) -> Q.Branch():
  +pair => +r => +v => branch(check,child,a,b,c,K.policy(check,p),i,d,scope(pair,r,v,env),r,v)

def inspect(+check: Bool,+p: S.Policy,image: G.Expr,child: G.Expr,a: G.Expr,b: G.Expr,c: G.Expr,
            +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+k: Nat,env: G.Env) -> S.Value:
  +scope = base(check,p,xs,ys,i,d,k,env)
  result = G.execute(image,I.input(xs,ys,i,scope),K.policy(check,p))
  Q.run_at(check,p,xs,ys,i,d,k,result,caller(check,p,child,a,b,c,i,d,scope))

def aligned(+check: Bool,+p: S.Policy,+image: G.Expr,+child: G.Expr,+a: G.Expr,+b: G.Expr,+c: G.Expr,
            +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+k: Nat,+env: G.Env) ->
  {G.execute(G.Block{region(check,k,image,child,a,b,c)},W.input(A.receiver(xs,ys),S.word(i),S.word(d),env),K.policy(check,p)) ==
   inspect(check,p,image,child,a,b,c,xs,ys,i,d,k,env) : S.Value}:
  match check p:
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{m}: {==}
    case True{} _: {==}
