import Base
import ./BINDINGS.bend as N
import ./Capture.bend as T
import ./Contracts.bend as K
import ./Goose.bend as G
import ./GuardCache.bend as H
import ./GuardCaller.bend as C
import ./QueryAgreement.bend as Q
import ./Requires.bend as U
import ./Semantics.bend as S
import ./SizeCheckQuery.bend as B
import ./SizeCheckWrite.bend as W
import ./SizeGraph.bend as M
import ./SizePlan.bend as P

def getter(check: Bool) -> G.Expr:
  match check:
    case False{}: T.body1()
    case True{}: K.guard(U.rules(),1n,K.enforce(T.body1(),U.rules()))

def setter(check: Bool) -> G.Expr:
  match check:
    case False{}: N.setter()
    case True{}: W.setter()

def child(check: Bool,d: Nat,n: Nat) -> G.Expr:
  match check:
    case False{}: G.Block{Q.tree(d,n)}
    case True{}: G.If{G.RankedLayout{7n,5n,4n,8n,M.shape()},G.Block{B.tree(d,n)},G.Abort{}}

def fields(n: Nat) -> G.Expr:
  G.walk(n,N.tmp(),N.scan_test(),N.stop(),N.found(),N.scan_step(),N.finish())

def scan(walk: G.Expr) -> G.Expr:
  G.Block{G.Let{30n, G.Column{G.Member{0n, 4n}, G.Pair{G.Column{G.Member{0n, 5n}, G.Pair{G.Name{1n}, G.Integer{3n}}}, G.Integer{4n}}},
    G.Let{31n, G.Boolean{False{}}, G.Let{32n, G.Boolean{False{}}, G.Let{33n, G.Boolean{True{}},
    G.Let{36n, G.Pair{G.Name{30n}, G.Pair{G.Name{31n}, G.Pair{G.Name{32n}, G.Name{33n}}}}, walk}}}}}}

# Only the ranked callee and the field walk have been expanded.
# The carrier at 29 is bound before the mutating size guard.
def frame(+check: Bool,size: G.Expr,walk: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Name{1n}, G.Integer{0n}}, G.Binary{S.SignedGe{}, G.Name{1n}, G.Length{G.Member{0n, 5n}}}}, G.Block{G.Return{G.Pair{G.Boolean{False{}}, G.Name{0n}}}},
    G.Let{5n, G.Call{1n, G.Let{2n, G.Name{0n}, G.Let{3n, G.Name{1n}, G.Let{4n, G.Integer{4n}, getter(check)}}}},
    G.If{G.Binary{S.Ne{}, G.Name{5n}, G.Integer{0n}}, G.Block{G.Return{G.Pair{G.Binary{S.Eq{}, G.Name{5n}, G.Integer{2n}}, G.Name{0n}}}},
    G.Let{6n, G.Boolean{False{}},
    G.Let{29n, G.Name{0n},
    G.Let{28n, G.Share{G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{1n}, G.Integer{0n}}}, G.Constant{0n, 8n}}, G.Let{27n, G.Share{G.Call{2n, G.Let{7n, G.Name{0n}, G.Let{8n, G.Name{1n}, size}}}}, G.Let{0n, G.Second{G.Name{27n}}, G.Pair{G.Binary{S.Eq{}, G.First{G.Name{27n}}, G.Integer{1n}}, G.Name{0n}}}}, G.Pair{G.Boolean{False{}}, G.Name{0n}}}},
    G.Let{0n, G.Second{G.Name{28n}},
    G.Let{6n, G.If{G.First{G.Name{28n}}, scan(walk), G.Name{6n}},
    G.Let{0n, G.Share{G.If{G.Name{6n}, G.Call{4n, G.Let{21n, G.Name{0n}, G.Let{22n, G.Name{1n}, G.Let{23n, G.Integer{4n}, G.Let{24n, G.Integer{2n}, setter(check)}}}}}, G.Call{4n, G.Let{21n, G.Name{0n}, G.Let{22n, G.Name{1n}, G.Let{23n, G.Integer{4n}, G.Let{24n, G.Integer{1n}, setter(check)}}}}}}},
    G.Return{G.Pair{G.Name{6n}, G.Name{0n}}}}}}}}}}}}}

def input(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> G.Env:
  G.Bind{1n,S.word(i),G.Bind{0n,P.input(xs,ys),G.EmptyEnv{}}}

def base(+check: Bool,p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> G.Env:
  G.Bind{29n,P.input(xs,ys),G.Bind{6n,S.bit(False{}),G.Bind{5n,H.read(check,H.policy(check,p),ys,i),input(xs,ys,i)}}}

def size(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,code: G.Expr) -> S.Value:
  G.execute(code,P.environment(xs,ys,i,base(check,p,xs,ys,i)),H.policy(check,p))

def start(walk: G.Expr,p: S.Policy,env: G.Env) -> C.Scan():
  +pair => +r => G.execute(scan(walk),G.Bind{0n,r,G.Bind{28n,pair,env}},p)

def split(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+code: G.Expr,+walk: G.Expr) ->
  {G.execute(frame(check,code,walk),input(xs,ys,i),H.policy(check,p)) ==
   C.run(check,p,xs,ys,i,size(check,p,xs,ys,i,code),start(walk,H.policy(check,p),base(check,p,xs,ys,i))) : S.Value}:
  match check p:
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{_}: {==}
    case True{} _: {==}

def root(check: Bool) -> G.Expr:
  Bool.pick(G.Expr,check,K.enforce(T.tree(),U.rules()),T.tree())

def program(+check: Bool,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> G.Expr:
  +n : Nat = 1n+S.rows(xs)
  frame(check,child(check,1n+S.rows(ys),n),fields(n))

def prepared(+check: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.prepare(root(check),input(xs,ys,i)) == program(check,xs,ys) : G.Expr}:
  match check:
    case False{}: {==}
    case True{}: {==}
