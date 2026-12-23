import Base
import ./BINDINGS.bend as N
import ./Capture.bend as T
import ./CheckedSize.bend as J
import ./Contracts.bend as K
import ./Goose.bend as G
import ./GuardEntry.bend as E
import ./GuardFrame.bend as A
import ./GuardInvoke.bend as I
import ./GuardRule.bend as F
import ./ImageGuard.bend as V
import ./ImageTypeCapture.bend as Scope
import ./ImageTypeFrame.bend as M
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as L
import ./Refine.bend as Z
import ./Requires.bend as Q
import ./RunFrame.bend as R
import ./RunRule.bend as U
import ./Semantics.bend as S
import ./Signed.bend as Signed
import ./SizeCheckQuery.bend as Y
import ./SizeClass.bend as D
import ./SizeGraph.bend as H
import ./SizePlan.bend as P
import ./StageCapture.bend as C
import ./StageDispatch.bend as B
import ./StageEntry.bend as O
import ./StageFrame.bend as W
import ./StageRefine.bend as Refine
import ./StageRule.bend as Rule

# Every inserted check stays in the prepared tree. Each is discharged
# only after the tests in front of its call have succeeded.
def guard(test: G.Expr,code: G.Expr) -> G.Expr:
  G.If{test,code,G.Abort{}}

def self_check() -> G.Expr:
  R.precondition(Q.rules(),N.stage_self())

def scan_check() -> G.Expr:
  R.precondition(Q.rules(),N.run_child())

def image_check() -> G.Expr:
  R.precondition(Q.rules(),N.stage_image())

def nested(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> G.Expr:
  guard(self_check(),R.frame(guard(scan_check(),A.program(True{},xs,ys))))

def budget(+v: S.Value) -> G.Expr:
  A.child(True{},S.visits(S.member(S.second(v),5n)),S.visits(S.member(S.second(v),4n)))

def pictured() -> G.Expr:
  V.guarded(image_check())

def self_code() -> G.Expr:
  guard(self_check(),K.enforce(N.run(),Q.rules()))

def size_code() -> G.Expr:
  G.If{G.RankedLayout{N.size_owner(),5n,4n,N.size_id(),H.shape()},K.enforce(N.size(),Q.rules()),G.Abort{}}

def program() -> G.Expr:
  C.caller(self_code(),size_code(),pictured())

# The sizing value is never computed. A successful checked call fixes it
# to the same reply, because evaluation under wrapping refines it.
def scope(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  G.sizing(C.self(nested(xs,ys)),C.base(xs,ys,i))

def picture(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> G.Expr:
  G.prepare(pictured(),M.input(xs,ys,i,C.base(xs,ys,i)))

def sized(+env: G.Env,+v: S.Value) ->
  {G.expand(C.rest(size_code()),G.Bind{N.stage_run(),v,env}) == C.rest(budget(v)) : G.Expr}:
  {==}

def running(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.expand(C.self(self_code()),C.base(xs,ys,i)) == C.self(nested(xs,ys)) : G.Expr}:
  {==}

def body(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.expand(C.select(C.grow(self_code(),size_code()),C.other(pictured())),C.base(xs,ys,i)) ==
   C.select(C.grow(nested(xs,ys),budget(scope(xs,ys,i))),C.other(picture(xs,ys,i))) : G.Expr}:
  +env = C.base(xs,ys,i)
  +v = scope(xs,ys,i)
  C.chosen(env,C.grow(self_code(),size_code()),C.other(pictured()),
    C.grow(nested(xs,ys),budget(v)),C.other(picture(xs,ys,i)),
    C.grown(env,self_code(),size_code(),nested(xs,ys),budget(v),v,{==},running(xs,ys,i),{==},sized(env,v)),
    C.key(pictured(),env,M.input(xs,ys,i,env),{==},{==},{==},{==}))

def prepared(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.prepare(program(),C.input(xs,ys,i)) == C.caller(nested(xs,ys),budget(scope(xs,ys,i)),picture(xs,ys,i)) : G.Expr}:
  C.bound(C.input(xs,ys,i),C.select(C.grow(self_code(),size_code()),C.other(pictured())),C.base(xs,ys,i),
    C.select(C.grow(nested(xs,ys),budget(scope(xs,ys,i))),C.other(picture(xs,ys,i))),{==},{==},{==},body(xs,ys,i))

# The self check is the entry contract of that function at a new slot.
def inserted(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env) ->
  {G.execute(self_check(),R.input(xs,ys,i,outer),S.Exact{}) == R.require(xs,ys,i) : S.Value}:
  +live = Nat.is_lt(i,S.rows(ys))
  +row = S.row_at(ys,i)
  +env = R.input(xs,ys,i,outer)
  %R.loaded(live,row,N.run_id(),env,self_check(),E.require(xs,ys,S.cell(row,1n)),{==}) :
    {G.execute(self_check(),env,S.Exact{}) == E.either(S.bit(Cmp.is_lt(Signed.compare(i,0n))),_) : S.Value}
  {==}

def enter(+test: G.Expr,+code: G.Expr,+env: G.Env,+v: S.Value,
          allowed: {G.execute(test,env,S.Exact{}) == S.bit(True{}) : S.Value},
          done: {G.execute(code,env,S.Exact{}) == v : S.Value}) ->
  {G.execute(guard(test,code),env,S.Exact{}) == v : S.Value}:
  %Equal.sym(S.Value,G.execute(test,env,S.Exact{}),S.bit(True{}),allowed) :
    {S.choose(_,G.execute(code,env,S.Exact{}),S.Fault{}) == v : S.Value}
  done

def self(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,+ok: R.Allowed(xs,ys,i)) ->
  {G.execute(nested(xs,ys),R.input(xs,ys,i,outer),S.Exact{}) == U.result(S.Exact{},xs,ys,i) : S.Value}:
  +env = R.input(xs,ys,i,outer)
  +code = A.program(True{},xs,ys)
  +p : S.Policy = S.Exact{}
  +j = S.cell(S.row_at(ys,i),1n)
  enter(self_check(),R.frame(guard(scan_check(),code)),env,U.result(p,xs,ys,i),
    Equal.trans(S.Value,G.execute(self_check(),env,p),R.require(xs,ys,i),S.bit(True{}),inserted(xs,ys,i,outer),ok),
    R.execute(p,xs,ys,i,outer,guard(scan_check(),code),sign => live => kind => mode =>
      +allowed = R.child(xs,ys,i,ok,sign,live,kind,mode)
      enter(scan_check(),code,A.input(xs,ys,j,env),F.result(p,xs,ys,j),allowed,I.checked(xs,ys,j,env,allowed))))

# Both budgets agree after a completed call. The sizing evaluator runs
# the same guarded program under the wrapping policy.
def simulated(+code: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  Z.Refines(G.execute(code,R.input(xs,ys,i,C.base(xs,ys,i)),S.Exact{}),G.sizing(C.self(code),C.base(xs,ys,i))):
  Z.execute_simulation(C.self(code),C.base(xs,ys,i),0n)

def bounds(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,+zs: List<&2,List<&2,Nat>>,
           +ok: R.Allowed(xs,ys,i),same: {U.run(S.Exact{},xs,ys,i) == X.Flagged{b,zs} : X.Reply}) ->
  {scope(xs,ys,i) == X.value(xs,X.Flagged{b,zs}) : S.Value}:
  Equal.sym(S.Value,X.value(xs,X.Flagged{b,zs}),scope(xs,ys,i),
    (%same : Z.Refines(X.value(xs,_),scope(xs,ys,i))
     %self(xs,ys,i,C.base(xs,ys,i),ok) : Z.Refines(_,scope(xs,ys,i))
     simulated(nested(xs,ys),xs,ys,i)))

# Settle both counts before the checked program is unfolded.
def depth(+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>) ->
  {S.visits(S.member(S.second(X.value(xs,X.Flagged{False{},zs})),5n)) == 1n+S.rows(zs) : Nat}:
  {==}

def links(+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>) ->
  {S.visits(S.member(S.second(X.value(xs,X.Flagged{False{},zs})),4n)) == 1n+S.rows(xs) : Nat}:
  {==}

def returned(+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>) ->
  {budget(X.value(xs,X.Flagged{False{},zs})) == A.child(True{},1n+S.rows(zs),1n+S.rows(xs)) : G.Expr}:
  +v : S.Value = X.value(xs,X.Flagged{False{},zs})
  %depth(xs,zs) : {budget(v) == A.child(True{},_,1n+S.rows(xs)) : G.Expr}
  %links(xs,zs) : {budget(v) == A.child(True{},S.visits(S.member(S.second(v),5n)),_) : G.Expr}
  {==}

def measured(+code: G.Expr,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+j: Nat,+env: G.Env) ->
  {S.bind(S.within(True{},S.word(j)),+k => G.execute(code,
     G.Bind{N.size_id(),k,G.Bind{N.size_owner(),P.input(xs,zs),env}},S.Exact{})) ==
   G.execute(code,P.environment(xs,zs,j,env),S.Exact{}) : S.Value}:
  {==}

def width(+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+j: Nat,+env: G.Env,b: Bool,
          +ok: {H.allowed(xs,zs,j) == True{} : Bool}) ->
  {S.bind(S.within(b,S.word(j)),+k => G.execute(budget(X.value(xs,X.Flagged{False{},zs})),
     G.Bind{N.size_id(),k,G.Bind{N.size_owner(),P.input(xs,zs),env}},S.Exact{})) ==
   D.value(xs,Bool.pick(D.Reply,b,X.classify(xs,zs,j,S.Exact{}),D.Failed{})) : S.Value}:
  match b:
    case False{}: {==}
    case True{}:
      %Equal.sym(G.Expr,budget(X.value(xs,X.Flagged{False{},zs})),A.child(True{},1n+S.rows(zs),1n+S.rows(xs)),returned(xs,zs)) :
        {S.bind(S.within(True{},S.word(j)),+k => G.execute(_,
          G.Bind{N.size_id(),k,G.Bind{N.size_owner(),P.input(xs,zs),env}},S.Exact{})) ==
         D.value(xs,X.classify(xs,zs,j,S.Exact{})) : S.Value}
      Equal.trans(S.Value,
        S.bind(S.within(True{},S.word(j)),+k => G.execute(A.child(True{},1n+S.rows(zs),1n+S.rows(xs)),
          G.Bind{N.size_id(),k,G.Bind{N.size_owner(),P.input(xs,zs),env}},S.Exact{})),
        G.execute(A.child(True{},1n+S.rows(zs),1n+S.rows(xs)),P.environment(xs,zs,j,env),S.Exact{}),
        D.value(xs,X.classify(xs,zs,j,S.Exact{})),
        measured(A.child(True{},1n+S.rows(zs),1n+S.rows(xs)),xs,zs,j,env),
        I.invoke(True{},S.Exact{},xs,zs,j,Y.tree(1n+S.rows(zs),1n+S.rows(xs)),env,ok,J.size(xs,zs,j,env,ok)))

# Read the element with the sizing code opaque.
def element(+code: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+zs: List<&2,List<&2,Nat>>) ->
  {C.size(S.Exact{},xs,ys,i,code)(X.value(xs,X.Flagged{False{},zs}),P.input(xs,zs)) ==
   S.bind(S.within(Nat.is_lt(i,S.rows(zs)),S.word(S.cell(S.row_at(zs,i),1n))),+k => G.execute(code,
     G.Bind{N.size_id(),k,G.Bind{N.size_owner(),P.input(xs,zs),G.Bind{0n,P.input(xs,zs),
       G.Bind{N.stage_run(),X.value(xs,X.Flagged{False{},zs}),C.base(xs,ys,i)}}}},S.Exact{})) : S.Value}:
  {==}

def again(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ok: O.Allowed(xs,ys,i)) ->
  B.Again(S.Exact{},xs,ys,i,C.size(S.Exact{},xs,ys,i,budget(scope(xs,ys,i)))):
  +out => inside => +grow => +zs => +same =>
    +j = S.cell(S.row_at(zs,i),1n)
    %Equal.sym(S.Value,scope(xs,ys,i),X.value(xs,X.Flagged{False{},zs}),
      bounds(xs,ys,i,False{},zs,O.growing(xs,ys,i,ok,out,grow),same)) :
      {C.size(S.Exact{},xs,ys,i,budget(_))(X.value(xs,X.Flagged{False{},zs}),P.input(xs,zs)) ==
       D.value(xs,Rule.element(S.Exact{},xs,zs,i)) : S.Value}
    Equal.trans(S.Value,
      C.size(S.Exact{},xs,ys,i,budget(X.value(xs,X.Flagged{False{},zs})))(X.value(xs,X.Flagged{False{},zs}),P.input(xs,zs)),
      S.bind(S.within(Nat.is_lt(i,S.rows(zs)),S.word(j)),+k => G.execute(budget(X.value(xs,X.Flagged{False{},zs})),
        G.Bind{N.size_id(),k,G.Bind{N.size_owner(),P.input(xs,zs),G.Bind{0n,P.input(xs,zs),
          G.Bind{N.stage_run(),X.value(xs,X.Flagged{False{},zs}),C.base(xs,ys,i)}}}},S.Exact{})),
      D.value(xs,Rule.element(S.Exact{},xs,zs,i)),
      element(budget(X.value(xs,X.Flagged{False{},zs})),xs,ys,i,zs),
      width(xs,zs,j,G.Bind{0n,P.input(xs,zs),G.Bind{N.stage_run(),X.value(xs,X.Flagged{False{},zs}),C.base(xs,ys,i)}},
        Nat.is_lt(i,S.rows(zs)),W.element(S.Exact{},xs,ys,i,zs,False{},same,O.element(xs,ys,i,ok,out,grow))))

def called(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ok: O.Allowed(xs,ys,i)) ->
  B.Self(S.Exact{},xs,ys,i,C.run(S.Exact{},xs,ys,i,nested(xs,ys))):
  +out => inside => +grow => self(xs,ys,i,C.base(xs,ys,i),O.growing(xs,ys,i,ok,out,grow))

def image(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ok: O.Allowed(xs,ys,i)) ->
  B.Picture(S.Exact{},xs,ys,i,C.image(S.Exact{},xs,ys,i,picture(xs,ys,i))):
  other => V.evaluate(image_check(),xs,ys,i,C.base(xs,ys,i),{==},{==},{==},O.picture(xs,ys,i,ok,other))

def result(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ok: O.Allowed(xs,ys,i)) ->
  {G.eval(program(),C.input(xs,ys,i),S.Exact{}) == Rule.result(S.Exact{},xs,ys,i) : S.Value}:
  +p : S.Policy = S.Exact{}
  +a = nested(xs,ys)
  +z = budget(scope(xs,ys,i))
  +c = picture(xs,ys,i)
  +one = C.run(p,xs,ys,i,a)
  +three = C.image(p,xs,ys,i,c)
  Scope.evaluate(program(),C.input(xs,ys,i),p,C.caller(a,z,c),Rule.result(p,xs,ys,i),prepared(xs,ys,i),
    Equal.trans(S.Value,G.execute(C.caller(a,z,c),C.input(xs,ys,i),p),
      B.run(xs,ys,i,one,C.size(p,xs,ys,i,z),three),Rule.result(p,xs,ys,i),C.execute(p,xs,ys,i,a,z,c),
      B.agree(p,xs,ys,i,one,C.size(p,xs,ys,i,z),three,called(xs,ys,i,ok),again(xs,ys,i,ok),image(xs,ys,i,ok))))
