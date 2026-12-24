import Base
import ./BINDINGS.bend as N
import ./Contracts.bend as K
import ./Goose.bend as G
import ./GuardEntry.bend as E
import ./GuardFrame.bend as A
import ./GuardInvoke.bend as I
import ./GuardRule.bend as F
import ./GuardTotal.bend as H
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./RunDispatch.bend as D
import ./RunRule.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizePlan.bend as P

# cc_self_run called from another function. Its two parameters occupy
# slots chosen by that caller and the environment below them is free.
def frame(code: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.Or{}, G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Name{N.run_id()}, G.Integer{0n}},
    G.Binary{S.Ne{}, G.Column{G.Member{N.run_owner(),5n}, G.Pair{G.Name{N.run_id()}, G.Integer{0n}}}, G.Constant{N.run_array(),5n}}},
    G.Binary{S.Ne{}, G.Column{G.Member{N.run_owner(),5n}, G.Pair{G.Name{N.run_id()}, G.Integer{9n}}}, G.Constant{N.run_grow(),3n}}},
    G.Block{G.Return{G.Pair{G.Boolean{False{}}, G.Name{N.run_owner()}}}},
    G.Return{G.Call{N.run_child(), G.Let{N.slot(0n), G.Name{N.run_owner()}, G.Let{N.slot(1n),
      G.Column{G.Member{N.run_owner(),5n}, G.Pair{G.Name{N.run_id()}, G.Integer{1n}}}, code}}}}}}

def input(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,outer: G.Env) -> G.Env:
  G.Bind{N.run_id(),S.word(i),G.Bind{N.run_owner(),P.input(xs,ys),outer}}

def invoke(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,outer: G.Env,p: S.Policy,code: G.Expr) -> D.Call():
  +v => S.seq(v,G.execute(code,G.Bind{N.slot(1n),v,G.Bind{N.slot(0n),P.input(xs,ys),outer}},p))

def projection(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,+code: G.Expr) ->
  {G.execute(frame(code),input(xs,ys,i,outer),p) == D.run(xs,ys,i,invoke(xs,ys,input(xs,ys,i,outer),p,code)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def execute(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,+code: G.Expr,
            correct: @sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool} ->
              @live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
              @kind: {Nat.is_ne(S.cell(S.row_at(ys,i),0n),5n) == False{} : Bool} ->
              @mode: {Nat.is_ne(S.cell(S.row_at(ys,i),9n),3n) == False{} : Bool} ->
                {G.execute(code,A.input(xs,ys,S.cell(S.row_at(ys,i),1n),input(xs,ys,i,outer)),p) ==
                 F.result(p,xs,ys,S.cell(S.row_at(ys,i),1n)) : S.Value}) ->
  {G.execute(frame(code),input(xs,ys,i,outer),p) == R.result(p,xs,ys,i) : S.Value}:
  +env = input(xs,ys,i,outer)
  Equal.trans(S.Value,G.execute(frame(code),env,p),D.run(xs,ys,i,invoke(xs,ys,env,p,code)),
    R.result(p,xs,ys,i),projection(p,xs,ys,i,outer,code),
    D.agree(p,xs,ys,i,invoke(xs,ys,env,p,code),sign => live => kind => mode => correct(sign,live,kind,mode)))

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env) ->
  {G.execute(frame(A.program(False{},xs,ys)),input(xs,ys,i,outer),p) == R.result(p,xs,ys,i) : S.Value}:
  execute(p,xs,ys,i,outer,A.program(False{},xs,ys),sign => live => kind => mode =>
    I.source(p,xs,ys,S.cell(S.row_at(ys,i),1n),input(xs,ys,i,outer)))

# The caller must admit every row that the nested scan would read.
def extra(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  +row = S.row_at(ys,i)
  E.either(S.bit(Nat.is_ne(S.cell(row,0n),5n)),
    E.either(S.bit(Nat.is_ne(S.cell(row,9n),3n)),E.require(xs,ys,S.cell(row,1n))))

def require(xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  E.either(S.bit(Cmp.is_lt(Z.compare(i,0n))),
    E.both(S.bit(Nat.is_lt(i,S.rows(ys))),extra(xs,ys,i)))

def Allowed(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> Data:
  {require(xs,ys,i) == S.bit(True{}) : S.Value}

def required(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             ok: Allowed(xs,ys,i),sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  {E.both(S.bit(Nat.is_lt(i,S.rows(ys))),extra(xs,ys,i)) == S.bit(True{}) : S.Value}:
  +v = E.both(S.bit(Nat.is_lt(i,S.rows(ys))),extra(xs,ys,i))
  %sign : {E.either(S.bit(_),v) == S.bit(True{}) : S.Value}
  ok

def inside(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           ok: Allowed(xs,ys,i),sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}:
  E.first(Nat.is_lt(i,S.rows(ys)),extra(xs,ys,i),required(xs,ys,i,ok,sign))

def child(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          ok: Allowed(xs,ys,i),sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
          live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          array: {Nat.is_ne(S.cell(S.row_at(ys,i),0n),5n) == False{} : Bool},
          grow: {Nat.is_ne(S.cell(S.row_at(ys,i),9n),3n) == False{} : Bool}) ->
  E.Raw(xs,ys,S.cell(S.row_at(ys,i),1n)):
  +row = S.row_at(ys,i)
  +m = Nat.is_ne(S.cell(row,9n),3n)
  +v = E.require(xs,ys,S.cell(row,1n))
  %grow : {E.either(S.bit(_),v) == S.bit(True{}) : S.Value}
  %array : {E.either(S.bit(_),E.either(S.bit(m),v)) == S.bit(True{}) : S.Value}
  %live : {E.both(S.bit(_),extra(xs,ys,i)) == S.bit(True{}) : S.Value}
  required(xs,ys,i,ok,sign)

def branch(t: Bool,+ys: List<&2,List<&2,Nat>>,+v: X.Reply,
           next: @ok: {t == False{} : Bool} -> T.Success(v)) ->
  T.Success(Bool.pick(X.Reply,t,X.Flagged{False{},ys},v)):
  match t:
    case True{}: Unit{}
    case False{}: next({==})

def selected(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +ok: Allowed(xs,ys,i),+sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  T.Success(Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),R.select(S.Exact{},xs,ys,S.row_at(ys,i)),X.Failed{})):
  +row = S.row_at(ys,i)
  +live = inside(xs,ys,i,ok,sign)
  +j = S.cell(row,1n)
  +b = Nat.is_ne(S.cell(row,9n),3n)
  +v = F.run(S.Exact{},xs,ys,j)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},live) :
    T.Success(Bool.pick(X.Reply,_,R.select(S.Exact{},xs,ys,row),X.Failed{}))
  branch(Nat.is_ne(S.cell(row,0n),5n),ys,Bool.pick(X.Reply,b,X.Flagged{False{},ys},v),
    array => branch(b,ys,v,grow => H.raw_total(xs,ys,j,child(xs,ys,i,ok,sign,live,array,grow))))

def total(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,ok: Allowed(xs,ys,i)) ->
  T.Success(R.run(S.Exact{},xs,ys,i)):
  +v = Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),R.select(S.Exact{},xs,ys,S.row_at(ys,i)),X.Failed{})
  branch(Cmp.is_lt(Z.compare(i,0n)),ys,v,sign => selected(xs,ys,i,ok,sign))

# Find the two inserted checks by callee ordinal. The first one guards
# this frame and the second one the scan inside it.
def precondition(rules: K.Rules,+index: Nat) -> G.Expr:
  match rules:
    case K.CheckCall{target,e,rest}: Bool.pick(G.Expr,Nat.is_eq(target,index),e,precondition(rest,index))
    case K.CheckEntry{target,e,rest}: Bool.pick(G.Expr,Nat.is_eq(target,index),e,precondition(rest,index))
    case _: G.Abort{}

def scope(e: G.Expr) -> G.Expr:
  match e:
    case G.Binary{S.Or{},_,G.Binary{S.And{},_,G.Binary{S.Or{},_,G.Binary{S.Or{},_,G.Let{_,_,x}}}}}: x
    case _: G.Abort{}

def reads(+live: Bool,+row: List<&2,Nat>,slot: Nat,env: G.Env,expr: G.Expr) -> S.Value:
  +kind = S.within(live,S.word(S.cell(row,0n)))
  +mode = S.within(live,S.word(S.cell(row,9n)))
  +key = S.within(live,S.word(S.cell(row,1n)))
  +child = G.execute(scope(expr),G.Bind{slot,key,env},S.Exact{})
  E.either(S.binary(S.Ne{},S.Exact{},kind,S.word(5n)),
    E.either(S.binary(S.Ne{},S.Exact{},mode,S.word(3n)),S.seq(key,child)))

def loaded(+live: Bool,+row: List<&2,Nat>,+slot: Nat,+env: G.Env,+expr: G.Expr,+answer: S.Value,
           correct: {G.execute(scope(expr),G.Bind{slot,S.word(S.cell(row,1n)),env},S.Exact{}) == answer : S.Value}) ->
  {E.both(S.bit(live),reads(live,row,slot,env,expr)) ==
   E.both(S.bit(live),E.either(S.bit(Nat.is_ne(S.cell(row,0n),5n)),
     E.either(S.bit(Nat.is_ne(S.cell(row,9n),3n)),answer))) : S.Value}:
  match live:
    case False{}: {==}
    case True{}:
      %correct : {reads(True{},row,slot,env,expr) == E.either(S.bit(Nat.is_ne(S.cell(row,0n),5n)),
        E.either(S.bit(Nat.is_ne(S.cell(row,9n),3n)),_)) : S.Value}
      {==}
