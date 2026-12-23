import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./GuardFrame.bend as A
import ./GuardRule.bend as F
import ./ImageTypeCapture.bend as Scope
import ./ImageTypeFrame.bend as I
import ./ImageTypeRule.bend as X
import ./ImageTypeSource.bend as Y
import ./LayoutSource.bend as L
import ./QueryAgreement.bend as Q
import ./Refine.bend as E
import ./RunFrame.bend as R
import ./RunRule.bend as U
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizePlan.bend as P
import ./SizePolicy.bend as V
import ./StageCapture.bend as C
import ./StageDispatch.bend as B
import ./StageRule.bend as Rule
import ./StageRefine.bend as W

# Only the self reply determines the size budget. The sizing value is
# kept as one word until that reply is known.
def nested(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> G.Expr:
  R.frame(A.program(False{},xs,ys))

def budget(+v: S.Value) -> G.Expr:
  G.Block{Q.tree(S.visits(S.member(S.second(v),5n)),S.visits(S.member(S.second(v),4n)))}

def picture(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> G.Expr:
  G.prepare(N.classify(),I.input(xs,ys,i,C.base(xs,ys,i)))

def scope(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  X.value(xs,U.run(S.Modulo{0n},xs,ys,i))

def sized(+env: G.Env,+v: S.Value) ->
  {G.expand(C.rest(N.size()),G.Bind{N.stage_run(),v,env}) == C.rest(budget(v)) : G.Expr}:
  {==}

def running(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.expand(C.self(N.run()),C.base(xs,ys,i)) == C.self(nested(xs,ys)) : G.Expr}:
  {==}

def called(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+code: G.Expr) ->
  {G.execute(C.self(code),C.base(xs,ys,i),p) == G.execute(code,R.input(xs,ys,i,C.base(xs,ys,i)),p) : S.Value}:
  {==}

# Enter the frame while the nested tree is opaque.
def entered(+code: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.sizing(C.self(code),C.base(xs,ys,i)) ==
   G.execute(code,R.input(xs,ys,i,C.base(xs,ys,i)),S.Modulo{0n}) : S.Value}:
  {==}

def sizing(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.sizing(C.self(nested(xs,ys)),C.base(xs,ys,i)) == scope(xs,ys,i) : S.Value}:
  Equal.trans(S.Value,G.sizing(C.self(nested(xs,ys)),C.base(xs,ys,i)),
    G.execute(nested(xs,ys),R.input(xs,ys,i,C.base(xs,ys,i)),S.Modulo{0n}),scope(xs,ys,i),
    entered(nested(xs,ys),xs,ys,i),R.source(S.Modulo{0n},xs,ys,i,C.base(xs,ys,i)))

def body(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.expand(C.select(C.grow(N.run(),N.size()),C.other(N.classify())),C.base(xs,ys,i)) ==
   C.select(C.grow(nested(xs,ys),budget(scope(xs,ys,i))),C.other(picture(xs,ys,i))) : G.Expr}:
  +env = C.base(xs,ys,i)
  +v = scope(xs,ys,i)
  C.chosen(env,C.grow(N.run(),N.size()),C.other(N.classify()),
    C.grow(nested(xs,ys),budget(v)),C.other(picture(xs,ys,i)),
    C.grown(env,N.run(),N.size(),nested(xs,ys),budget(v),v,{==},running(xs,ys,i),sizing(xs,ys,i),sized(env,v)),
    C.key(N.classify(),env,I.input(xs,ys,i,env),{==},{==},{==},{==}))

def program() -> G.Expr:
  C.caller(N.run(),N.size(),N.classify())

def prepared(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.prepare(program(),C.input(xs,ys,i)) == C.caller(nested(xs,ys),budget(scope(xs,ys,i)),picture(xs,ys,i)) : G.Expr}:
  C.bound(C.input(xs,ys,i),C.select(C.grow(N.run(),N.size()),C.other(N.classify())),C.base(xs,ys,i),
    C.select(C.grow(nested(xs,ys),budget(scope(xs,ys,i))),C.other(picture(xs,ys,i))),{==},{==},{==},body(xs,ys,i))

# At the second call the budget equals the bounds of the returned rows.
# Settle both counts before the recursive program is unfolded.
def depth(+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>) ->
  {S.visits(S.member(S.second(X.value(xs,X.Flagged{False{},zs})),5n)) == 1n+S.rows(zs) : Nat}:
  {==}

def links(+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>) ->
  {S.visits(S.member(S.second(X.value(xs,X.Flagged{False{},zs})),4n)) == 1n+S.rows(xs) : Nat}:
  {==}

def returned(+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>) ->
  {budget(X.value(xs,X.Flagged{False{},zs})) == G.Block{Q.tree(1n+S.rows(zs),1n+S.rows(xs))} : G.Expr}:
  +v : S.Value = X.value(xs,X.Flagged{False{},zs})
  %depth(xs,zs) : {budget(v) == G.Block{Q.tree(_,1n+S.rows(xs))} : G.Expr}
  %links(xs,zs) : {budget(v) == G.Block{Q.tree(S.visits(S.member(S.second(v),5n)),_)} : G.Expr}
  {==}

def measured(+code: G.Expr,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+j: Nat,+env: G.Env) ->
  {S.bind(S.within(True{},S.word(j)),+k => G.execute(G.Block{code},
     G.Bind{N.size_id(),k,G.Bind{N.size_owner(),P.input(xs,zs),env}},p)) ==
   G.execute(code,P.environment(xs,zs,j,env),p) : S.Value}:
  {==}

def width(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+j: Nat,+env: G.Env,b: Bool) ->
  {S.bind(S.within(b,S.word(j)),+k => G.execute(budget(X.value(xs,X.Flagged{False{},zs})),
     G.Bind{N.size_id(),k,G.Bind{N.size_owner(),P.input(xs,zs),env}},p)) ==
   D.value(xs,Bool.pick(D.Reply,b,X.classify(xs,zs,j,p),D.Failed{})) : S.Value}:
  match b:
    case False{}: {==}
    case True{}:
      %Equal.sym(G.Expr,budget(X.value(xs,X.Flagged{False{},zs})),G.Block{Q.tree(1n+S.rows(zs),1n+S.rows(xs))},returned(xs,zs)) :
        {S.bind(S.within(True{},S.word(j)),+k => G.execute(_,
          G.Bind{N.size_id(),k,G.Bind{N.size_owner(),P.input(xs,zs),env}},p)) == D.value(xs,X.classify(xs,zs,j,p)) : S.Value}
      Equal.trans(S.Value,
        S.bind(S.within(True{},S.word(j)),+k => G.execute(G.Block{Q.tree(1n+S.rows(zs),1n+S.rows(xs))},
          G.Bind{N.size_id(),k,G.Bind{N.size_owner(),P.input(xs,zs),env}},p)),
        G.execute(Q.tree(1n+S.rows(zs),1n+S.rows(xs)),P.environment(xs,zs,j,env),p),D.value(xs,X.classify(xs,zs,j,p)),
        measured(Q.tree(1n+S.rows(zs),1n+S.rows(xs)),p,xs,zs,j,env),L.size(1n+S.rows(zs),1n+S.rows(xs),p,xs,zs,j,env))

# Read the element with the sizing code opaque.
def element(+code: G.Expr,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+zs: List<&2,List<&2,Nat>>) ->
  {C.size(p,xs,ys,i,code)(X.value(xs,X.Flagged{False{},zs}),P.input(xs,zs)) ==
   S.bind(S.within(Nat.is_lt(i,S.rows(zs)),S.word(S.cell(S.row_at(zs,i),1n))),+k => G.execute(code,
     G.Bind{N.size_id(),k,G.Bind{N.size_owner(),P.input(xs,zs),G.Bind{0n,P.input(xs,zs),
       G.Bind{N.stage_run(),X.value(xs,X.Flagged{False{},zs}),C.base(xs,ys,i)}}}},p)) : S.Value}:
  {==}

def again(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  B.Again(p,xs,ys,i,C.size(p,xs,ys,i,budget(scope(xs,ys,i)))):
  out => inside => grow => +zs => +same =>
    +j = S.cell(S.row_at(zs,i),1n)
    %Equal.sym(X.Reply,U.run(S.Modulo{0n},xs,ys,i),X.Flagged{False{},zs},W.scope(p,xs,ys,i,False{},zs,same)) :
      {C.size(p,xs,ys,i,budget(X.value(xs,_)))(X.value(xs,X.Flagged{False{},zs}),P.input(xs,zs)) ==
       D.value(xs,Rule.element(p,xs,zs,i)) : S.Value}
    Equal.trans(S.Value,
      C.size(p,xs,ys,i,budget(X.value(xs,X.Flagged{False{},zs})))(X.value(xs,X.Flagged{False{},zs}),P.input(xs,zs)),
      S.bind(S.within(Nat.is_lt(i,S.rows(zs)),S.word(j)),+k => G.execute(budget(X.value(xs,X.Flagged{False{},zs})),
        G.Bind{N.size_id(),k,G.Bind{N.size_owner(),P.input(xs,zs),G.Bind{0n,P.input(xs,zs),
          G.Bind{N.stage_run(),X.value(xs,X.Flagged{False{},zs}),C.base(xs,ys,i)}}}},p)),
      D.value(xs,Rule.element(p,xs,zs,i)),
      element(budget(X.value(xs,X.Flagged{False{},zs})),p,xs,ys,i,zs),
      width(p,xs,zs,j,G.Bind{0n,P.input(xs,zs),G.Bind{N.stage_run(),X.value(xs,X.Flagged{False{},zs}),C.base(xs,ys,i)}},
        Nat.is_lt(i,S.rows(zs))))

def self(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  B.Self(p,xs,ys,i,C.run(p,xs,ys,i,nested(xs,ys))):
  out => inside => grow => R.source(p,xs,ys,i,C.base(xs,ys,i))

def image(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  B.Picture(p,xs,ys,i,C.image(p,xs,ys,i,picture(xs,ys,i))):
  other => Y.source(p,xs,ys,i,C.base(xs,ys,i))

def result(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.eval(program(),C.input(xs,ys,i),p) == Rule.result(p,xs,ys,i) : S.Value}:
  +a = nested(xs,ys)
  +z = budget(scope(xs,ys,i))
  +c = picture(xs,ys,i)
  +one = C.run(p,xs,ys,i,a)
  +three = C.image(p,xs,ys,i,c)
  Scope.evaluate(program(),C.input(xs,ys,i),p,C.caller(a,z,c),Rule.result(p,xs,ys,i),prepared(xs,ys,i),
    Equal.trans(S.Value,G.execute(C.caller(a,z,c),C.input(xs,ys,i),p),
      B.run(xs,ys,i,one,C.size(p,xs,ys,i,z),three),Rule.result(p,xs,ys,i),C.execute(p,xs,ys,i,a,z,c),
      B.agree(p,xs,ys,i,one,C.size(p,xs,ys,i,z),three,self(p,xs,ys,i),again(p,xs,ys,i),image(p,xs,ys,i))))
