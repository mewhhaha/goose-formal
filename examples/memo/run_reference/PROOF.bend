import Base
import ./Cursor32.bend as U
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./BINDINGS.bend as N
import ./Bits.bend as B
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Goose.bend as G
import ./GuardEntry.bend as E
import ./GuardFrame.bend as A
import ./GuardInvoke.bend as I
import ./GuardModel.bend as J
import ./GuardRule.bend as F
import ./GuardTotal.bend as H
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./Model.bend as M
import ./Requires.bend as Q
import ./RunDispatch.bend as D
import ./RunRule.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizePlan.bend as P

# Keep the bounds on all four reads. In particular, a missing row is
# a fault only if the signed comparison allowed the first read.
def branch(sign: Bool,+live: Bool,+row: List<&2,Nat>,owner: S.Value,call: D.Call()) -> S.Value:
  +kind = S.within(live,S.word(S.cell(row,0n)))
  +size = S.within(live,S.word(S.cell(row,11n)))
  +flags = S.within(live,S.word(S.cell(row,5n)))
  +key = S.within(live,S.word(S.cell(row,1n)))
  +masked = S.binary(S.BitAnd{64n},S.Exact{},flags,S.word(2n))
  S.choose(E.both(E.both(E.both(S.bit(sign),S.binary(S.Eq{},S.Exact{},kind,S.word(7n))),
    S.binary(S.SignedLt{},S.Exact{},size,S.word(0n))),S.binary(S.Eq{},S.Exact{},masked,S.word(0n))),
    call(key),S.apply(~S.pair,S.bit(False{}),owner))

def dispatch(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,call: D.Call()) -> S.Value:
  branch(Cmp.is_ge(Z.compare(i,0n)),Nat.is_lt(i,S.rows(ys)),S.row_at(ys,i),P.input(xs,ys),call)

def selected(+a: Bool,+b: Bool,+c: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
             +answer: S.Value,+reply: X.Reply,
             correct: @kind: {a == True{} : Bool} -> @size: {b == True{} : Bool} -> @clear: {c == True{} : Bool} ->
               {answer == X.value(xs,reply) : S.Value}) ->
  {S.choose(E.both(E.both(S.bit(a),S.bit(b)),S.bit(c)),answer,S.apply(~S.pair,S.bit(False{}),P.input(xs,ys))) ==
   X.value(xs,Bool.pick(X.Reply,a,Bool.pick(X.Reply,b,
     Bool.pick(X.Reply,c,reply,X.Flagged{False{},ys}),X.Flagged{False{},ys}),X.Flagged{False{},ys})) : S.Value}:
  match a b c:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: correct({==},{==},{==})

def split(+sign: Bool,+live: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +row: List<&2,Nat>,call: D.Call(),
          correct: @positive: {sign == True{} : Bool} -> @inside: {live == True{} : Bool} ->
            @kind: {Nat.is_eq(S.cell(row,0n),7n) == True{} : Bool} ->
            @size: {Cmp.is_lt(Z.compare(S.cell(row,11n),0n)) == True{} : Bool} ->
            @clear: {Nat.is_eq(B.masked(64n,S.cell(row,5n),2n),0n) == True{} : Bool} ->
              {call(S.word(S.cell(row,1n))) == R.result(p,xs,ys,S.cell(row,1n)) : S.Value}) ->
  {branch(sign,live,row,P.input(xs,ys),call) ==
   X.value(xs,Bool.pick(X.Reply,sign,Bool.pick(X.Reply,live,N.select(p,xs,ys,row),X.Failed{}),
     X.Flagged{False{},ys})) : S.Value}:
  match sign live:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      selected(Nat.is_eq(S.cell(row,0n),7n),Cmp.is_lt(Z.compare(S.cell(row,11n),0n)),
        Nat.is_eq(B.masked(64n,S.cell(row,5n),2n),0n),xs,ys,
        call(S.word(S.cell(row,1n))),R.run(p,xs,ys,S.cell(row,1n)),correct({==},{==}))

def agree(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,call: D.Call(),
          correct: @sign: {Cmp.is_ge(Z.compare(i,0n)) == True{} : Bool} ->
            @live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
            @kind: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),7n) == True{} : Bool} ->
            @size: {Cmp.is_lt(Z.compare(S.cell(S.row_at(ys,i),11n),0n)) == True{} : Bool} ->
            @clear: {Nat.is_eq(B.masked(64n,S.cell(S.row_at(ys,i),5n),2n),0n) == True{} : Bool} ->
              {call(S.word(S.cell(S.row_at(ys,i),1n))) == R.result(p,xs,ys,S.cell(S.row_at(ys,i),1n)) : S.Value}) ->
  {dispatch(xs,ys,i,call) == N.result(p,xs,ys,i) : S.Value}:
  split(Cmp.is_ge(Z.compare(i,0n)),Nat.is_lt(i,S.rows(ys)),p,xs,ys,S.row_at(ys,i),call,correct)

# Use raw selected words for both nested invocations. Only the public
# id is narrowed by the entry ABI.
def scan_model(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> D.Call():
  +v => N.guard_model(P.input(xs,ys),v)

def inner_model(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {M.callee0(P.input(xs,ys),S.word(i)) == R.result(S.Exact{},xs,ys,i) : S.Value}:
  Equal.trans(S.Value,M.callee0(P.input(xs,ys),S.word(i)),D.run(xs,ys,i,scan_model(xs,ys)),R.result(S.Exact{},xs,ys,i),
    {==},D.agree(S.Exact{},xs,ys,i,scan_model(xs,ys),sign => live => kind => mode => J.raw(xs,ys,S.cell(S.row_at(ys,i),1n))))

def call_model(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> D.Call():
  +v => M.callee0(P.input(xs,ys),v)

def exact(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == N.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  Equal.trans(S.Value,M.run(xs,ys,id),dispatch(xs,ys,i,call_model(xs,ys)),N.result(S.Exact{},xs,ys,i),
    {==},agree(S.Exact{},xs,ys,i,call_model(xs,ys),sign => live => kind => size => clear =>
      inner_model(xs,ys,S.cell(S.row_at(ys,i),1n))))

# Expose only the two call frames above the shared prepared scan.
def frame(code: G.Expr) -> G.Expr:
  G.Block{G.Return{G.If{G.Binary{S.And{}, G.Binary{S.And{}, G.Binary{S.And{},
    G.Binary{S.SignedGe{}, G.Name{1n}, G.Integer{0n}},
    G.Binary{S.Eq{}, G.Column{G.Member{0n,5n}, G.Pair{G.Name{1n}, G.Integer{0n}}}, G.Constant{0n,7n}}},
    G.Binary{S.SignedLt{}, G.Column{G.Member{0n,5n}, G.Pair{G.Name{1n}, G.Integer{11n}}}, G.Integer{0n}}},
    G.Binary{S.Eq{}, G.Binary{S.BitAnd{64n}, G.Column{G.Member{0n,5n}, G.Pair{G.Name{1n}, G.Integer{5n}}},
      G.Constant{1n,2n}}, G.Integer{0n}}},
    G.Call{1n, G.Let{2n, G.Name{0n}, G.Let{3n,
      G.Column{G.Member{0n,5n}, G.Pair{G.Name{1n}, G.Integer{1n}}}, code}}},
    G.Pair{G.Boolean{False{}}, G.Name{0n}}}}}

def inner(code: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.Or{}, G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Name{3n}, G.Integer{0n}},
    G.Binary{S.Ne{}, G.Column{G.Member{2n,5n}, G.Pair{G.Name{3n}, G.Integer{0n}}}, G.Constant{2n,5n}}},
    G.Binary{S.Ne{}, G.Column{G.Member{2n,5n}, G.Pair{G.Name{3n}, G.Integer{9n}}}, G.Constant{3n,3n}}},
    G.Block{G.Return{G.Pair{G.Boolean{False{}}, G.Name{2n}}}},
    G.Return{G.Call{2n, G.Let{4n, G.Name{2n}, G.Let{5n,
      G.Column{G.Member{2n,5n}, G.Pair{G.Name{3n}, G.Integer{1n}}}, code}}}}}}

def prepared(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {G.prepare(C.tree(),C.inputs(xs,ys,id)) == frame(inner(A.program(False{},xs,ys))) : G.Expr}:
  {==}

def input(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,outer: G.Env) -> G.Env:
  G.Bind{3n,S.word(i),G.Bind{2n,P.input(xs,ys),outer}}

def invoke(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,outer: G.Env,p: S.Policy,code: G.Expr) -> D.Call():
  +v => S.seq(v,G.execute(code,G.Bind{5n,v,G.Bind{4n,P.input(xs,ys),outer}},p))

def nested(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,+code: G.Expr) ->
  {G.execute(inner(code),input(xs,ys,i,outer),p) == D.run(xs,ys,i,invoke(xs,ys,input(xs,ys,i,outer),p,code)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def execute_inner(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,+code: G.Expr,
            correct: @sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool} ->
              @live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
              @kind: {Nat.is_ne(S.cell(S.row_at(ys,i),0n),5n) == False{} : Bool} ->
              @mode: {Nat.is_ne(S.cell(S.row_at(ys,i),9n),3n) == False{} : Bool} ->
                {G.execute(code,A.input(xs,ys,S.cell(S.row_at(ys,i),1n),input(xs,ys,i,outer)),p) ==
                 F.result(p,xs,ys,S.cell(S.row_at(ys,i),1n)) : S.Value}) ->
  {G.execute(inner(code),input(xs,ys,i,outer),p) == R.result(p,xs,ys,i) : S.Value}:
  +env = input(xs,ys,i,outer)
  Equal.trans(S.Value,G.execute(inner(code),env,p),D.run(xs,ys,i,invoke(xs,ys,env,p,code)),
    R.result(p,xs,ys,i),nested(p,xs,ys,i,outer,code),
    D.agree(p,xs,ys,i,invoke(xs,ys,env,p,code),sign => live => kind => mode => correct(sign,live,kind,mode)))

def call(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,id: Nat,p: S.Policy,code: G.Expr) -> D.Call():
  +v => S.seq(v,G.execute(code,G.Bind{3n,v,G.Bind{2n,P.input(xs,ys),C.inputs(xs,ys,id)}},p))

def projection(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+code: G.Expr) ->
  {G.execute(frame(code),C.inputs(xs,ys,id),p) == dispatch(xs,ys,S.bits64(id),call(xs,ys,id,p,code)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def execute(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+code: G.Expr,
            correct: @sign: {Cmp.is_ge(Z.compare(S.bits64(id),0n)) == True{} : Bool} ->
              @live: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool} ->
              @kind: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),7n) == True{} : Bool} ->
              @size: {Cmp.is_lt(Z.compare(S.cell(S.row_at(ys,S.bits64(id)),11n),0n)) == True{} : Bool} ->
              @clear: {Nat.is_eq(B.masked(64n,S.cell(S.row_at(ys,S.bits64(id)),5n),2n),0n) == True{} : Bool} ->
                {G.execute(code,input(xs,ys,S.cell(S.row_at(ys,S.bits64(id)),1n),C.inputs(xs,ys,id)),p) ==
                 R.result(p,xs,ys,S.cell(S.row_at(ys,S.bits64(id)),1n)) : S.Value}) ->
  {G.execute(frame(code),C.inputs(xs,ys,id),p) == N.result(p,xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  Equal.trans(S.Value,G.execute(frame(code),C.inputs(xs,ys,id),p),dispatch(xs,ys,i,call(xs,ys,id,p,code)),
    N.result(p,xs,ys,i),projection(p,xs,ys,id,code),
    agree(p,xs,ys,i,call(xs,ys,id,p,code),sign => live => kind => size => clear => correct(sign,live,kind,size,clear)))

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id),p) == N.result(p,xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  +k = S.cell(S.row_at(ys,i),1n)
  +code = A.program(False{},xs,ys)
  +env = C.inputs(xs,ys,id)
  I.evaluate(C.tree(),env,frame(inner(code)),p,N.result(p,xs,ys,i),prepared(xs,ys,id),
    execute(p,xs,ys,id,inner(code),sign => live => kind => size => clear =>
      execute_inner(p,xs,ys,k,env,code,nonnegative => inside => tag => mode =>
        I.source(p,xs,ys,S.cell(S.row_at(ys,k),1n),input(xs,ys,k,env)))))

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +v = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  +r = N.result(S.Exact{},xs,ys,S.bits64(id))
  Equal.trans(S.Value,M.run(xs,ys,id),r,v,exact(xs,ys,id),
    Equal.sym(S.Value,v,r,source(S.Exact{},xs,ys,id)))

# Both nested keys come straight from element cells. Only the outer
# entry converts its public argument to a 64-bit word.
def run_extra(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  +row = S.row_at(ys,i)
  E.either(S.bit(Nat.is_ne(S.cell(row,0n),5n)),
    E.either(S.bit(Nat.is_ne(S.cell(row,9n),3n)),E.require(xs,ys,S.cell(row,1n))))

def run_require(xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  E.either(S.bit(Cmp.is_lt(Z.compare(i,0n))),
    E.both(S.bit(Nat.is_lt(i,S.rows(ys))),run_extra(xs,ys,i)))

def RunAllowed(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> Data:
  {run_require(xs,ys,i) == S.bit(True{}) : S.Value}

def run_required(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
                 ok: RunAllowed(xs,ys,i),sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  {E.both(S.bit(Nat.is_lt(i,S.rows(ys))),run_extra(xs,ys,i)) == S.bit(True{}) : S.Value}:
  +v = E.both(S.bit(Nat.is_lt(i,S.rows(ys))),run_extra(xs,ys,i))
  %sign : {E.either(S.bit(_),v) == S.bit(True{}) : S.Value}
  ok

def run_inside(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
               ok: RunAllowed(xs,ys,i),sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}:
  E.first(Nat.is_lt(i,S.rows(ys)),run_extra(xs,ys,i),run_required(xs,ys,i,ok,sign))

def run_child(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              ok: RunAllowed(xs,ys,i),sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
              live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
              array: {Nat.is_ne(S.cell(S.row_at(ys,i),0n),5n) == False{} : Bool},
              grow: {Nat.is_ne(S.cell(S.row_at(ys,i),9n),3n) == False{} : Bool}) ->
  E.Raw(xs,ys,S.cell(S.row_at(ys,i),1n)):
  +row = S.row_at(ys,i)
  +m = Nat.is_ne(S.cell(row,9n),3n)
  +v = E.require(xs,ys,S.cell(row,1n))
  %grow : {E.either(S.bit(_),v) == S.bit(True{}) : S.Value}
  %array : {E.either(S.bit(_),E.either(S.bit(m),v)) == S.bit(True{}) : S.Value}
  %live : {E.both(S.bit(_),run_extra(xs,ys,i)) == S.bit(True{}) : S.Value}
  run_required(xs,ys,i,ok,sign)

def run_branch(t: Bool,+ys: List<&2,List<&2,Nat>>,+v: X.Reply,
               next: @ok: {t == False{} : Bool} -> T.Success(v)) ->
  T.Success(Bool.pick(X.Reply,t,X.Flagged{False{},ys},v)):
  match t:
    case True{}: Unit{}
    case False{}: next({==})

def run_selected(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
                 +ok: RunAllowed(xs,ys,i),+sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  T.Success(Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),R.select(S.Exact{},xs,ys,S.row_at(ys,i)),X.Failed{})):
  +row = S.row_at(ys,i)
  +live = run_inside(xs,ys,i,ok,sign)
  +j = S.cell(row,1n)
  +b = Nat.is_ne(S.cell(row,9n),3n)
  +v = F.run(S.Exact{},xs,ys,j)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},live) :
    T.Success(Bool.pick(X.Reply,_,R.select(S.Exact{},xs,ys,row),X.Failed{}))
  run_branch(Nat.is_ne(S.cell(row,0n),5n),ys,Bool.pick(X.Reply,b,X.Flagged{False{},ys},v),
    array => run_branch(b,ys,v,grow => H.raw_total(xs,ys,j,run_child(xs,ys,i,ok,sign,live,array,grow))))

def run_total(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,ok: RunAllowed(xs,ys,i)) ->
  T.Success(R.run(S.Exact{},xs,ys,i)):
  +v = Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),R.select(S.Exact{},xs,ys,S.row_at(ys,i)),X.Failed{})
  run_branch(Cmp.is_lt(Z.compare(i,0n)),ys,v,sign => run_selected(xs,ys,i,ok,sign))

# The same raw cc_self_run contract occurs at two different bindings:
# entry rebinds slot 1, while the inserted check uses slot 3. Keep the
# concrete expression and environment until the respective load is live.
def first(rules: K.Rules) -> G.Expr:
  match rules:
    case K.CheckCall{1n,e,_}: e
    case _: G.Abort{}

def second(rules: K.Rules) -> G.Expr:
  match rules:
    case K.CheckCall{1n,_,K.CheckCall{2n,e,_}}: e
    case _: G.Abort{}

def scope(e: G.Expr) -> G.Expr:
  match e:
    case G.If{_,G.Binary{S.And{},_,G.If{_,G.Let{1n,_,x},_}},_}: x
    case _: G.Abort{}

def scan_scope(e: G.Expr) -> G.Expr:
  match e:
    case G.Binary{S.Or{},_,G.Binary{S.And{},_,G.Binary{S.Or{},_,G.Binary{S.Or{},_,G.Let{_,_,x}}}}}: x
    case _: G.Abort{}

def reads(+live: Bool,+row: List<&2,Nat>,slot: Nat,env: G.Env,expr: G.Expr) -> S.Value:
  +kind = S.within(live,S.word(S.cell(row,0n)))
  +mode = S.within(live,S.word(S.cell(row,9n)))
  +key = S.within(live,S.word(S.cell(row,1n)))
  +child = G.execute(scan_scope(expr),G.Bind{slot,key,env},S.Exact{})
  E.either(S.binary(S.Ne{},S.Exact{},kind,S.word(5n)),
    E.either(S.binary(S.Ne{},S.Exact{},mode,S.word(3n)),S.seq(key,child)))

def loaded(+live: Bool,+row: List<&2,Nat>,+slot: Nat,+env: G.Env,+expr: G.Expr,+answer: S.Value,
           correct: {G.execute(scan_scope(expr),G.Bind{slot,S.word(S.cell(row,1n)),env},S.Exact{}) == answer : S.Value}) ->
  {E.both(S.bit(live),reads(live,row,slot,env,expr)) ==
   E.both(S.bit(live),E.either(S.bit(Nat.is_ne(S.cell(row,0n),5n)),
     E.either(S.bit(Nat.is_ne(S.cell(row,9n),3n)),answer))) : S.Value}:
  match live:
    case False{}: {==}
    case True{}:
      %correct : {reads(True{},row,slot,env,expr) == E.either(S.bit(Nat.is_ne(S.cell(row,0n),5n)),
        E.either(S.bit(Nat.is_ne(S.cell(row,9n),3n)),_)) : S.Value}
      {==}

def inserted(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env) ->
  {G.execute(first(Q.rules()),input(xs,ys,i,outer),S.Exact{}) == run_require(xs,ys,i) : S.Value}:
  +live = Nat.is_lt(i,S.rows(ys))
  +row = S.row_at(ys,i)
  +env = input(xs,ys,i,outer)
  %loaded(live,row,3n,env,first(Q.rules()),E.require(xs,ys,S.cell(row,1n)),{==}) :
    {G.execute(first(Q.rules()),env,S.Exact{}) == E.either(S.bit(Cmp.is_lt(Z.compare(i,0n))),_) : S.Value}
  {==}

def bound(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+i: Nat) ->
  {G.execute(scope(Q.entry()),G.Bind{1n,S.word(i),C.inputs(xs,ys,id)},S.Exact{}) == run_require(xs,ys,i) : S.Value}:
  +live = Nat.is_lt(i,S.rows(ys))
  +row = S.row_at(ys,i)
  +env : G.Env = G.Bind{1n,S.word(i),C.inputs(xs,ys,id)}
  %loaded(live,row,1n,env,scope(Q.entry()),E.require(xs,ys,S.cell(row,1n)),{==}) :
    {G.execute(scope(Q.entry()),env,S.Exact{}) == E.either(S.bit(Cmp.is_lt(Z.compare(i,0n))),_) : S.Value}
  {==}

def Allowed(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,id: Nat) -> Data:
  {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}

def extra(e: G.Expr) -> G.Expr:
  match e:
    case G.If{_,G.Binary{S.And{},_,x},_}: x
    case _: G.Abort{}

def required(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,
             ok: Allowed(xs,ys,id),sign: {Cmp.is_ge(Z.compare(S.bits64(id),0n)) == True{} : Bool}) ->
  {E.both(S.bit(Nat.is_lt(S.bits64(id),S.rows(ys))),
    G.execute(extra(Q.entry()),C.inputs(xs,ys,id),S.Exact{})) == S.bit(True{}) : S.Value}:
  +v = E.both(S.bit(Nat.is_lt(S.bits64(id),S.rows(ys))),G.execute(extra(Q.entry()),C.inputs(xs,ys,id),S.Exact{}))
  %sign : {S.choose(S.bit(_),v,S.bit(True{})) == S.bit(True{}) : S.Value}
  ok

def columns(+live: Bool,+row: List<&2,Nat>,env: G.Env) -> S.Value:
  +kind = S.within(live,S.word(S.cell(row,0n)))
  +size = S.within(live,S.word(S.cell(row,11n)))
  +flags = S.within(live,S.word(S.cell(row,5n)))
  +key = S.within(live,S.word(S.cell(row,1n)))
  +masked = S.binary(S.BitAnd{64n},S.Exact{},flags,S.word(2n))
  +child = G.execute(scope(Q.entry()),G.Bind{1n,key,env},S.Exact{})
  S.choose(E.both(E.both(S.binary(S.Eq{},S.Exact{},kind,S.word(7n)),
    S.binary(S.SignedLt{},S.Exact{},size,S.word(0n))),S.binary(S.Eq{},S.Exact{},masked,S.word(0n))),
    S.seq(key,child),S.bit(True{}))

def child(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,
          ok: Allowed(xs,ys,id),sign: {Cmp.is_ge(Z.compare(S.bits64(id),0n)) == True{} : Bool},
          +live: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
          kind: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),7n) == True{} : Bool},
          size: {Cmp.is_lt(Z.compare(S.cell(S.row_at(ys,S.bits64(id)),11n),0n)) == True{} : Bool},
          clear: {Nat.is_eq(B.masked(64n,S.cell(S.row_at(ys,S.bits64(id)),5n),2n),0n) == True{} : Bool}) ->
  RunAllowed(xs,ys,S.cell(S.row_at(ys,S.bits64(id)),1n)):
  +row = S.row_at(ys,S.bits64(id))
  +env = C.inputs(xs,ys,id)
  +k = S.cell(row,1n)
  +b = Cmp.is_lt(Z.compare(S.cell(row,11n),0n))
  +c = Nat.is_eq(B.masked(64n,S.cell(row,5n),2n),0n)
  +v = G.execute(scope(Q.entry()),G.Bind{1n,S.word(k),env},S.Exact{})
  %bound(xs,ys,id,k) : {_ == S.bit(True{}) : S.Value}
  %clear : {S.choose(S.bit(_),v,S.bit(True{})) == S.bit(True{}) : S.Value}
  %size : {S.choose(E.both(S.bit(_),S.bit(c)),v,S.bit(True{})) == S.bit(True{}) : S.Value}
  %kind : {S.choose(E.both(E.both(S.bit(_),S.bit(b)),S.bit(c)),v,S.bit(True{})) == S.bit(True{}) : S.Value}
  %live : {columns(_,row,env) == S.bit(True{}) : S.Value}
  %live : {E.both(S.bit(_),G.execute(extra(Q.entry()),env,S.Exact{})) == S.bit(True{}) : S.Value}
  required(xs,ys,id,ok,sign)

def step(t: Bool,+ys: List<&2,List<&2,Nat>>,+v: X.Reply,
         next: @ok: {t == True{} : Bool} -> T.Success(v)) ->
  T.Success(Bool.pick(X.Reply,t,v,X.Flagged{False{},ys})):
  match t:
    case False{}: Unit{}
    case True{}: next({==})

def reached(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,
            +ok: Allowed(xs,ys,id),+sign: {Cmp.is_ge(Z.compare(S.bits64(id),0n)) == True{} : Bool}) ->
  T.Success(Bool.pick(X.Reply,Nat.is_lt(S.bits64(id),S.rows(ys)),N.select(S.Exact{},xs,ys,S.row_at(ys,S.bits64(id))),X.Failed{})):
  +i = S.bits64(id)
  +row = S.row_at(ys,i)
  +live = E.first(Nat.is_lt(i,S.rows(ys)),G.execute(extra(Q.entry()),C.inputs(xs,ys,id),S.Exact{}),
    required(xs,ys,id,ok,sign))
  +k = S.cell(row,1n)
  +b = Cmp.is_lt(Z.compare(S.cell(row,11n),0n))
  +c = Nat.is_eq(B.masked(64n,S.cell(row,5n),2n),0n)
  +v = R.run(S.Exact{},xs,ys,k)
  +last = Bool.pick(X.Reply,c,v,X.Flagged{False{},ys})
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},live) :
    T.Success(Bool.pick(X.Reply,_,N.select(S.Exact{},xs,ys,row),X.Failed{}))
  step(Nat.is_eq(S.cell(row,0n),7n),ys,Bool.pick(X.Reply,b,last,X.Flagged{False{},ys}),
    kind => step(b,ys,last,size => step(c,ys,v,clear =>
      run_total(xs,ys,k,child(xs,ys,id,ok,sign,live,kind,size,clear)))))

def total(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,ok: Allowed(xs,ys,id)) ->
  T.Success(N.run(S.Exact{},xs,ys,S.bits64(id))):
  +i = S.bits64(id)
  +v = Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),N.select(S.Exact{},xs,ys,S.row_at(ys,i)),X.Failed{})
  step(Cmp.is_ge(Z.compare(i,0n)),ys,v,sign => reached(xs,ys,id,ok,sign))

# Both call checks remain in the prepared tree. The proofs below
# discharge each one only after the corresponding key was selected.
def guard(test: G.Expr,code: G.Expr) -> G.Expr:
  G.If{test,code,G.Abort{}}

def gated(code: G.Expr) -> G.Expr:
  guard(first(Q.rules()),inner(guard(second(Q.rules()),code)))

def guarded(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {G.prepare(K.enforce(C.tree(),Q.rules()),C.inputs(xs,ys,id)) == frame(gated(A.program(True{},xs,ys))) : G.Expr}:
  {==}

def enter(+test: G.Expr,+code: G.Expr,+env: G.Env,+v: S.Value,
          allowed: {G.execute(test,env,S.Exact{}) == S.bit(True{}) : S.Value},
          done: {G.execute(code,env,S.Exact{}) == v : S.Value}) ->
  {G.execute(guard(test,code),env,S.Exact{}) == v : S.Value}:
  %Equal.sym(S.Value,G.execute(test,env,S.Exact{}),S.bit(True{}),allowed) :
    {S.choose(_,G.execute(code,env,S.Exact{}),S.Fault{}) == v : S.Value}
  done

def checked_inner(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+outer: G.Env,
                  +ok: RunAllowed(xs,ys,k)) ->
  {G.execute(gated(A.program(True{},xs,ys)),input(xs,ys,k,outer),S.Exact{}) ==
   R.result(S.Exact{},xs,ys,k) : S.Value}:
  +env = input(xs,ys,k,outer)
  +code = A.program(True{},xs,ys)
  +p : S.Policy = S.Exact{}
  +j = S.cell(S.row_at(ys,k),1n)
  +test = first(Q.rules())
  +gate = second(Q.rules())
  enter(test,inner(guard(gate,code)),env,R.result(p,xs,ys,k),
    Equal.trans(S.Value,G.execute(test,env,p),run_require(xs,ys,k),S.bit(True{}),inserted(xs,ys,k,outer),ok),
    execute_inner(p,xs,ys,k,outer,guard(gate,code),sign => live => kind => mode =>
      +allowed = run_child(xs,ys,k,ok,sign,live,kind,mode)
      enter(gate,code,A.input(xs,ys,j,env),F.result(p,xs,ys,j),allowed,I.checked(xs,ys,j,env,allowed))))

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,ok: Allowed(xs,ys,id)) ->
  {G.eval(K.enforce(C.tree(),Q.rules()),C.inputs(xs,ys,id),S.Exact{}) ==
   N.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  +k = S.cell(S.row_at(ys,i),1n)
  +code = gated(A.program(True{},xs,ys))
  +env = C.inputs(xs,ys,id)
  +p : S.Policy = S.Exact{}
  I.evaluate(K.enforce(C.tree(),Q.rules()),env,frame(code),p,N.result(p,xs,ys,i),guarded(xs,ys,id),
    execute(p,xs,ys,id,code,sign => live => kind => size => clear =>
      checked_inner(xs,ys,k,env,child(xs,ys,id,ok,sign,live,kind,size,clear))))

def L.run(xs,ys,id):
  exact(xs,ys,id)

def L.negative(xs,ys,id,out):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  +v = Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),N.select(S.Exact{},xs,ys,S.row_at(ys,i)),X.Failed{})
  %out : {M.run(xs,ys,id) == X.value(xs,Bool.pick(X.Reply,_,v,X.Flagged{False{},ys})) : S.Value}
  L.run(xs,ys,id)

def L.missing(xs,ys,id,live,out):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  +v = M.run(xs,ys,id)
  +sel = N.select(S.Exact{},xs,ys,S.row_at(ys,i))
  +r = Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),sel,X.Failed{})
  %out : {v == X.value(xs,Bool.pick(X.Reply,_,sel,X.Failed{})) : S.Value}
  %live : {v == X.value(xs,Bool.pick(X.Reply,_,r,X.Flagged{False{},ys})) : S.Value}
  L.run(xs,ys,id)

def tests(a: Bool,b: Bool,c: Bool,+v: X.Reply,+skip: X.Reply) ->
  {Bool.pick(X.Reply,a,Bool.pick(X.Reply,b,Bool.pick(X.Reply,c,v,skip),skip),skip) ==
   Bool.pick(X.Reply,Bool.and(Bool.and(a,b),c),v,skip) : X.Reply}:
  match a b:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def decision(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,
             sign: {Cmp.is_ge(Z.compare(S.bits64(id),0n)) == True{} : Bool},
             live: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool}) ->
  {M.run(xs,ys,id) == X.value(xs,Bool.pick(X.Reply,L.test(S.row_at(ys,S.bits64(id))),
     R.run(S.Exact{},xs,ys,S.cell(S.row_at(ys,S.bits64(id)),1n)),X.Flagged{False{},ys})) : S.Value}:
  +i = S.bits64(id)
  +row = S.row_at(ys,i)
  +skip : X.Reply = X.Flagged{False{},ys}
  +v = R.run(S.Exact{},xs,ys,S.cell(row,1n))
  +sel = N.select(S.Exact{},xs,ys,row)
  +r = Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),sel,X.Failed{})
  %tests(Nat.is_eq(S.cell(row,0n),7n),Cmp.is_lt(Z.compare(S.cell(row,11n),0n)),
    Nat.is_eq(B.masked(64n,S.cell(row,5n),2n),0n),v,skip) : {M.run(xs,ys,id) == X.value(xs,_) : S.Value}
  %live : {M.run(xs,ys,id) == X.value(xs,Bool.pick(X.Reply,_,sel,X.Failed{})) : S.Value}
  %sign : {M.run(xs,ys,id) == X.value(xs,Bool.pick(X.Reply,_,r,skip)) : S.Value}
  L.run(xs,ys,id)

def L.skipped(xs,ys,id,live,inside,other):
  +xs = xs
  +ys = ys
  +id = id
  +v = R.run(S.Exact{},xs,ys,S.cell(S.row_at(ys,S.bits64(id)),1n))
  %other : {M.run(xs,ys,id) == X.value(xs,Bool.pick(X.Reply,_,v,X.Flagged{False{},ys})) : S.Value}
  decision(xs,ys,id,live,inside)

def L.forwarded(xs,ys,id,live,inside,yes):
  +xs = xs
  +ys = ys
  +id = id
  +k = S.cell(S.row_at(ys,S.bits64(id)),1n)
  +callee = M.callee0(P.input(xs,ys),S.word(k))
  %Equal.sym(S.Value,callee,R.result(S.Exact{},xs,ys,k),inner_model(xs,ys,k)) :
    {M.run(xs,ys,id) == _ : S.Value}
  %yes : {M.run(xs,ys,id) == X.value(xs,Bool.pick(X.Reply,_,R.run(S.Exact{},xs,ys,k),X.Flagged{False{},ys})) : S.Value}
  decision(xs,ys,id,live,inside)

def L.succeeds(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  T.observe(xs,M.run(xs,ys,id),N.run(S.Exact{},xs,ys,S.bits64(id)),
    total(xs,ys,id,ok),L.run(xs,ys,id))

def Safety.total(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  T.answer(xs,M.run(xs,ys,id),L.succeeds(xs,ys,id,ok))

# A negative length, a GROW array and a distinct live element. Prove
# the sign symbolically so the large signed word need not be expanded.
def rows(d: Nat) -> List<&2,List<&2,Nat>>:
  [[7n,1n,0n,0n,0n,0n,0n,0n,0n,0n,0n,d],[5n,2n,0n,0n,0n,0n,0n,0n,0n,3n],[3n]]

def witness(+d: Nat,high: {Z.high(63n,d) == True{} : Bool}) -> Allowed([],rows(d),0n):
  %Equal.sym(Bool,Z.high(63n,d),True{},high) :
    {S.choose(E.both(S.bit(Cmp.is_lt(Z.order(_,False{},d,0n))),S.bit(True{})),
      S.bit(True{}),S.bit(True{})) == S.bit(True{}) : S.Value}
  {==}

def example(+d: Nat,high: {Z.high(63n,d) == True{} : Bool}) ->
  (&xs:List<&2,List<&2,Nat>> -> (&ys:List<&2,List<&2,Nat>> -> (&id:Nat -> Allowed(xs,ys,id)))):
  ([],rows(d),0n,witness(d,high))

def Safety.satisfiable():
  example(Z.weight(63n),U.high(63n))
