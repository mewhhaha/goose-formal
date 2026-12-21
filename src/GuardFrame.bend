import Base
import ./BINDINGS.bend as N
import ./Contracts.bend as K
import ./Goose.bend as G
import ./GuardProjection.bend as V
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
    case False{}: N.get_body()
    case True{}: K.guard(U.rules(),N.get_index(),K.enforce(N.get_body(),U.rules()))

def setter(check: Bool) -> G.Expr:
  match check:
    case False{}: N.setter()
    case True{}: W.setter()

def child(check: Bool,d: Nat,n: Nat) -> G.Expr:
  match check:
    case False{}: G.Block{Q.tree(d,n)}
    case True{}: G.If{G.RankedLayout{N.size_owner(),5n,4n,N.size_id(),M.shape()},G.Block{B.tree(d,n)},G.Abort{}}

def fields(n: Nat) -> G.Expr:
  G.walk(n,V.tmp(),V.scan_test(),V.stop(),V.found(),V.scan_step(),V.finish())

def scan(walk: G.Expr) -> G.Expr:
  G.Block{G.Let{N.slot(30n), G.Column{G.Member{N.slot(0n), 4n}, G.Pair{G.Column{G.Member{N.slot(0n), 5n}, G.Pair{G.Name{N.slot(1n)}, G.Integer{3n}}}, G.Integer{4n}}},
    G.Let{N.slot(31n), G.Boolean{False{}}, G.Let{N.slot(32n), G.Boolean{False{}}, G.Let{N.slot(33n), G.Boolean{True{}},
    G.Let{N.slot(36n), G.Pair{G.Name{N.slot(30n)}, G.Pair{G.Name{N.slot(31n)}, G.Pair{G.Name{N.slot(32n)}, G.Name{N.slot(33n)}}}}, walk}}}}}}

# Only the ranked callee and the field walk have been expanded.
# The carrier at 29 is bound before the mutating size guard.
def frame(+check: Bool,size: G.Expr,walk: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Name{N.slot(1n)}, G.Integer{0n}}, G.Binary{S.SignedGe{}, G.Name{N.slot(1n)}, G.Length{G.Member{N.slot(0n), 5n}}}}, G.Block{G.Return{G.Pair{G.Boolean{False{}}, G.Name{N.slot(0n)}}}},
    G.Let{N.slot(5n), G.Call{N.get_index(), G.Let{N.slot(2n), G.Name{N.slot(0n)}, G.Let{N.slot(3n), G.Name{N.slot(1n)}, G.Let{N.slot(4n), G.Integer{4n}, getter(check)}}}},
    G.If{G.Binary{S.Ne{}, G.Name{N.slot(5n)}, G.Integer{0n}}, G.Block{G.Return{G.Pair{G.Binary{S.Eq{}, G.Name{N.slot(5n)}, G.Integer{2n}}, G.Name{N.slot(0n)}}}},
    G.Let{N.slot(6n), G.Boolean{False{}},
    G.Let{N.slot(29n), G.Name{N.slot(0n)},
    G.Let{N.slot(28n), G.Share{G.If{G.Binary{S.Eq{}, G.Column{G.Member{N.slot(0n), 5n}, G.Pair{G.Name{N.slot(1n)}, G.Integer{0n}}}, G.Constant{N.ty_struct(), 8n}}, G.Let{N.slot(27n), G.Share{G.Call{N.size_index(), G.Let{N.slot(7n), G.Name{N.slot(0n)}, G.Let{N.slot(8n), G.Name{N.slot(1n)}, size}}}}, G.Let{N.slot(0n), G.Second{G.Name{N.slot(27n)}}, G.Pair{G.Binary{S.Eq{}, G.First{G.Name{N.slot(27n)}}, G.Integer{1n}}, G.Name{N.slot(0n)}}}}, G.Pair{G.Boolean{False{}}, G.Name{N.slot(0n)}}}},
    G.Let{N.slot(0n), G.Second{G.Name{N.slot(28n)}},
    G.Let{N.slot(6n), G.If{G.First{G.Name{N.slot(28n)}}, scan(walk), G.Name{N.slot(6n)}},
    G.Let{N.slot(0n), G.Share{G.If{G.Name{N.slot(6n)}, G.Call{N.setter_index(), G.Let{N.slot(21n), G.Name{N.slot(0n)}, G.Let{N.slot(22n), G.Name{N.slot(1n)}, G.Let{N.slot(23n), G.Integer{4n}, G.Let{N.slot(24n), G.Integer{2n}, setter(check)}}}}}, G.Call{N.setter_index(), G.Let{N.slot(21n), G.Name{N.slot(0n)}, G.Let{N.slot(22n), G.Name{N.slot(1n)}, G.Let{N.slot(23n), G.Integer{4n}, G.Let{N.slot(24n), G.Integer{1n}, setter(check)}}}}}}},
    G.Return{G.Pair{G.Name{N.slot(6n)}, G.Name{N.slot(0n)}}}}}}}}}}}}}

def input(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,outer: G.Env) -> G.Env:
  G.Bind{N.slot(1n),S.word(i),G.Bind{N.slot(0n),P.input(xs,ys),outer}}

def base(+check: Bool,p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,outer: G.Env) -> G.Env:
  G.Bind{N.slot(29n),P.input(xs,ys),G.Bind{N.slot(6n),S.bit(False{}),G.Bind{N.slot(5n),H.read(check,H.policy(check,p),ys,i),input(xs,ys,i,outer)}}}

def size(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,outer: G.Env,code: G.Expr) -> S.Value:
  G.execute(code,P.environment(xs,ys,i,base(check,p,xs,ys,i,outer)),H.policy(check,p))

def start(walk: G.Expr,p: S.Policy,env: G.Env) -> C.Scan():
  +pair => +r => G.execute(scan(walk),G.Bind{N.slot(0n),r,G.Bind{N.slot(28n),pair,env}},p)

def split(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,+code: G.Expr,+walk: G.Expr) ->
  {G.execute(frame(check,code,walk),input(xs,ys,i,outer),H.policy(check,p)) ==
   C.run(check,p,xs,ys,i,size(check,p,xs,ys,i,outer,code),start(walk,H.policy(check,p),base(check,p,xs,ys,i,outer))) : S.Value}:
  match check p:
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{_}: {==}
    case True{} _: {==}

def root(check: Bool) -> G.Expr:
  Bool.pick(G.Expr,check,K.enforce(N.guarded(),U.rules()),N.guarded())

def program(+check: Bool,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> G.Expr:
  +n : Nat = 1n+S.rows(xs)
  frame(check,child(check,1n+S.rows(ys),n),fields(n))

def prepared(+check: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env) ->
  {G.prepare(root(check),input(xs,ys,i,outer)) == program(check,xs,ys) : G.Expr}:
  match check:
    case False{}: {==}
    case True{}: {==}
