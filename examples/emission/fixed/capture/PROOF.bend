import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./Model.bend as Model
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def parts(+prefix: List<&2,Nat>,+kind: Nat,+id: Nat,+zero: Bool) -> P.Parts:
  +p6 : P.Parts = P.PlainName{prefix,id,P.ClosingCall{L.data()}}
  +p5 : P.Parts = P.PlainCalled{L.type_name(),kind,P.PlainBytes{L.close_cast(),P.PlainBytes{L.pinned(),p6}}}
  +p4 : P.Parts = P.PlainName{prefix,id,P.PlainBytes{L.open_cast(),p5}}
  +p3 : P.Parts = P.PlainEither{zero,[49n],[48n],P.PlainBytes{L.define(),p4}}
  +p2 : P.Parts = P.PlainCalled{L.type_name(),kind,P.PlainBytes{L.comma(),p3}}
  P.PlainBytes{L.declare(),P.PlainName{prefix,id,P.PlainBytes{L.begins(),p2}}}

def L.emit(xs,type_id,prefix,id,zero):
  +kind = B.low(64n,type_id)
  +number = B.low(64n,id)
  +t = P.masked(64n,type_id)
  +n = P.masked(64n,id)
  P.appended(parts(prefix,kind,number,zero),xs,Nil{},(n,(t,(n,(t,(n,Unit{}))))))

def Safety.total(xs,type_id,prefix,id,zero):
  +xs = xs
  +type_id = type_id
  +prefix = prefix
  +id = id
  +zero = zero
  (S.Buffer{xs,L.fixed(prefix,B.low(64n,type_id),B.low(64n,id),zero)},L.emit(xs,type_id,prefix,id,zero))

# One statement of the source: the same value before it gives the same
# value after it. The buffer stays a variable, so no text is copied.
def chained(y: S.Value,-f: @+v:S.Value -> S.Value,-g: @+v:S.Value -> S.Value,
          rest: @+w:S.Value -> {f(w) == g(w) : S.Value}) -> {S.chain(y,f) == S.chain(y,g) : S.Value}:
  match y:
    case S.Fault{}: {==}
    case S.Good{+a}: rest(S.Good{a})

def joined(-x: S.Value,+y: S.Value,-f: @+v:S.Value -> S.Value,-g: @+v:S.Value -> S.Value,same: {x == y : S.Value},
          rest: @+w:S.Value -> {f(w) == g(w) : S.Value}) -> {S.chain(x,f) == S.chain(y,g) : S.Value}:
  %Equal.sym(S.Value,x,y,same) : {S.chain(_,f) == S.chain(y,g) : S.Value}
  chained(y,f,g,rest)

def binding(y: S.Value,-f: @+v:S.Value -> S.Value,-g: @+v:S.Value -> S.Value,
          rest: @+w:S.Value -> {f(w) == g(w) : S.Value}) -> {S.bind(y,f) == S.bind(y,g) : S.Value}:
  match y:
    case S.Fault{}: {==}
    case S.Good{+a}: rest(S.Good{a})

def bound(-x: S.Value,+y: S.Value,-f: @+v:S.Value -> S.Value,-g: @+v:S.Value -> S.Value,same: {x == y : S.Value},
          rest: @+w:S.Value -> {f(w) == g(w) : S.Value}) -> {S.bind(x,f) == S.bind(y,g) : S.Value}:
  %Equal.sym(S.Value,x,y,same) : {S.bind(_,f) == S.bind(y,g) : S.Value}
  binding(y,f,g,rest)

# The captured tree in named parts. Only the loop that writes a number is
# unrolled, and its number of turns is fixed.
def text_code(x: G.Expr,y: G.Expr) -> G.Expr: G.Call{1n,G.Let{5n,x,G.Let{6n,y,C.body1()}}}
def number_code() -> G.Expr:
  G.expand(G.Call{3n,G.Let{10n,G.Name{7n},G.Let{11n,G.Name{9n},C.body3()}}},G.EmptyEnv{})
def id_body() -> G.Expr:
  G.Block{G.Let{7n,text_code(G.Name{7n},G.Name{8n}),G.Let{7n,number_code(),G.Name{7n}}}}
def id_code(x: G.Expr,y: G.Expr,z: G.Expr) -> G.Expr:
  G.Call{2n,G.Let{7n,x,G.Let{8n,y,G.Let{9n,z,id_body()}}}}
def type_body() -> G.Expr:
  G.Block{G.Let{16n,id_code(G.Name{16n},G.Literal{[103n,95n,116n]},G.Name{17n}),G.Name{16n}}}
def type_code() -> G.Expr:
  G.Call{4n,G.Let{16n,G.Name{0n},G.Let{17n,G.Name{1n},type_body()}}}
def tree14() -> G.Expr: G.Name{0n}
def tree13() -> G.Expr: G.Let{0n,text_code(G.Name{0n},G.Literal{[46n,100n,97n,116n,97n,41n,10n]}),tree14()}
def tree12() -> G.Expr: G.Let{0n,id_code(G.Name{0n},G.Name{2n},G.Name{3n}),tree13()}
def tree11() -> G.Expr: G.Let{0n,text_code(G.Name{0n},G.Literal{[103n,95n,102n,105n,120n,101n,100n,95n]}),tree12()}
def tree10() -> G.Expr: G.Let{0n,text_code(G.Name{0n},G.Literal{[42n,41n]}),tree11()}
def tree9() -> G.Expr: G.Let{0n,type_code(),tree10()}
def tree8() -> G.Expr: G.Let{0n,text_code(G.Name{0n},G.Literal{[32n,40n,42n,40n]}),tree9()}
def tree7() -> G.Expr: G.Let{0n,id_code(G.Name{0n},G.Name{2n},G.Name{3n}),tree8()}
def tree6() -> G.Expr: G.Let{0n,text_code(G.Name{0n},G.Literal{[41n,59n,10n,35n,100n,101n,102n,105n,110n,101n,32n]}),tree7()}
def tree5() -> G.Expr: G.Let{0n,G.If{G.Name{4n},G.Block{G.Let{0n,text_code(G.Name{0n},G.Literal{[49n]}),G.Name{0n}}},G.Block{G.Let{0n,text_code(G.Name{0n},G.Literal{[48n]}),G.Name{0n}}}},tree6()}
def tree4() -> G.Expr: G.Let{0n,text_code(G.Name{0n},G.Literal{[41n,44n]}),tree5()}
def tree3() -> G.Expr: G.Let{0n,type_code(),tree4()}
def tree2() -> G.Expr: G.Let{0n,text_code(G.Name{0n},G.Literal{[32n,95n,95n,97n,116n,116n,114n,105n,98n,117n,116n,101n,95n,95n,40n,40n,99n,108n,101n,97n,110n,117n,112n,40n,103n,95n,102n,105n,120n,101n,100n,95n,114n,101n,108n,101n,97n,115n,101n,41n,41n,41n,61n,103n,95n,102n,105n,120n,101n,100n,95n,98n,101n,103n,105n,110n,40n,115n,105n,122n,101n,111n,102n,40n]}),tree3()}
def tree1() -> G.Expr: G.Let{0n,id_code(G.Name{0n},G.Name{2n},G.Name{3n}),tree2()}
def tree0() -> G.Expr: G.Let{0n,text_code(G.Name{0n},G.Literal{[71n,70n,105n,120n,101n,100n,32n,103n,95n,102n,105n,120n,101n,100n,95n]}),tree1()}
def model14(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) -> S.Value: v
def model13(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) -> S.Value:
  S.chain(Model.fn641112(v,S.view([46n,100n,97n,116n,97n,41n,10n])),+w => model14(w,type_id,prefix,id,zero))
def model12(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) -> S.Value:
  S.chain(Model.fn641311(v,prefix,id),+w => model13(w,type_id,prefix,id,zero))
def model11(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) -> S.Value:
  S.chain(Model.fn641112(v,S.view([103n,95n,102n,105n,120n,101n,100n,95n])),+w => model12(w,type_id,prefix,id,zero))
def model10(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) -> S.Value:
  S.chain(Model.fn641112(v,S.view([42n,41n])),+w => model11(w,type_id,prefix,id,zero))
def model9(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) -> S.Value:
  S.chain(Model.fn641331(v,type_id),+w => model10(w,type_id,prefix,id,zero))
def model8(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) -> S.Value:
  S.chain(Model.fn641112(v,S.view([32n,40n,42n,40n])),+w => model9(w,type_id,prefix,id,zero))
def model7(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) -> S.Value:
  S.chain(Model.fn641311(v,prefix,id),+w => model8(w,type_id,prefix,id,zero))
def model6(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) -> S.Value:
  S.chain(Model.fn641112(v,S.view([41n,59n,10n,35n,100n,101n,102n,105n,110n,101n,32n])),+w => model7(w,type_id,prefix,id,zero))
def model5(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) -> S.Value:
  S.bind(S.choose(zero,S.chain(Model.fn641112(v,S.view([49n])),+w => w),S.chain(Model.fn641112(v,S.view([48n])),+w => w)),+w => model6(w,type_id,prefix,id,zero))
def model4(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) -> S.Value:
  S.chain(Model.fn641112(v,S.view([41n,44n])),+w => model5(w,type_id,prefix,id,zero))
def model3(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) -> S.Value:
  S.chain(Model.fn641331(v,type_id),+w => model4(w,type_id,prefix,id,zero))
def model2(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) -> S.Value:
  S.chain(Model.fn641112(v,S.view([32n,95n,95n,97n,116n,116n,114n,105n,98n,117n,116n,101n,95n,95n,40n,40n,99n,108n,101n,97n,110n,117n,112n,40n,103n,95n,102n,105n,120n,101n,100n,95n,114n,101n,108n,101n,97n,115n,101n,41n,41n,41n,61n,103n,95n,102n,105n,120n,101n,100n,95n,98n,101n,103n,105n,110n,40n,115n,105n,122n,101n,111n,102n,40n])),+w => model3(w,type_id,prefix,id,zero))
def model1(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) -> S.Value:
  S.chain(Model.fn641311(v,prefix,id),+w => model2(w,type_id,prefix,id,zero))
def model0(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) -> S.Value:
  S.chain(Model.fn641112(v,S.view([71n,70n,105n,120n,101n,100n,32n,103n,95n,102n,105n,120n,101n,100n,95n])),+w => model1(w,type_id,prefix,id,zero))

def named(+xs: List<&2,Nat>,+type_id: Nat,+prefix: List<&2,Nat>,+id: Nat,+zero: Bool) ->
  {G.Block{tree0()} == G.prepare(C.tree(),C.inputs(xs,type_id,prefix,id,zero)) : G.Expr}:
  {==}

# One lemma for each callee. Every value is a variable, so nothing runs.
def behind(-v: S.Value,+x: S.Value,-y: S.Value,same: {x == y : S.Value}) -> {S.seq(v,x) == S.seq(v,y) : S.Value}:
  %same : {S.seq(v,x) == S.seq(v,_) : S.Value}
  {==}

def number_step(+w: S.Value,+a: S.Value,+p: S.Value,+v: S.Value,+env: G.Env) ->
  {Model.fn641126(w,v) == G.execute(number_code(),G.Bind{7n,w,G.Bind{9n,v,G.Bind{8n,p,G.Bind{7n,a,env}}}},S.Exact{}) : S.Value}:
  {==}

def id_step(+a: S.Value,+p: S.Value,+v: S.Value,+env: G.Env) ->
  {Model.fn641311(a,p,v) == S.seq(a,S.seq(p,S.seq(v,G.execute(id_body(),G.Bind{9n,v,G.Bind{8n,p,G.Bind{7n,a,env}}},S.Exact{})))) : S.Value}:
  +x = S.chain(Model.fn641112(a,p),+w => S.chain(Model.fn641126(w,v),+u => u))
  +y = G.execute(id_body(),G.Bind{9n,v,G.Bind{8n,p,G.Bind{7n,a,env}}},S.Exact{})
  behind(a,S.seq(p,S.seq(v,x)),S.seq(p,S.seq(v,y)),behind(p,S.seq(v,x),S.seq(v,y),behind(v,x,y,
    joined(Model.fn641112(a,p),G.execute(text_code(G.Name{7n},G.Name{8n}),G.Bind{9n,v,G.Bind{8n,p,G.Bind{7n,a,env}}},S.Exact{}),
      +w => S.chain(Model.fn641126(w,v),+u => u),
      +w => G.execute(G.Let{7n,number_code(),G.Name{7n}},G.Bind{7n,w,G.Bind{9n,v,G.Bind{8n,p,G.Bind{7n,a,env}}}},S.Exact{}),
      {==},+w => joined(Model.fn641126(w,v),G.execute(number_code(),G.Bind{7n,w,G.Bind{9n,v,G.Bind{8n,p,G.Bind{7n,a,env}}}},S.Exact{}),
        +u => u,+u => G.execute(G.Name{7n},G.Bind{7n,u,G.Bind{7n,w,G.Bind{9n,v,G.Bind{8n,p,G.Bind{7n,a,env}}}}},S.Exact{}),number_step(w,a,p,v,env),+u => {==})))))

# The call of a function binds its arguments. The body is a variable here.
def id_bound(+e: G.Expr,+env: G.Env) ->
  {S.seq(G.lookup(env,0n),S.seq(G.lookup(env,2n),S.seq(G.lookup(env,3n),G.execute(e,G.Bind{9n,G.lookup(env,3n),G.Bind{8n,G.lookup(env,2n),G.Bind{7n,G.lookup(env,0n),env}}},S.Exact{})))) == G.execute(G.Call{2n,G.Let{7n,G.Name{0n},G.Let{8n,G.Name{2n},G.Let{9n,G.Name{3n},e}}}},env,S.Exact{}) : S.Value}:
  {==}

def inner_bound(+e: G.Expr,+a: S.Value,+v: S.Value,+env: G.Env) ->
  {S.seq(a,S.seq(S.view([103n,95n,116n]),S.seq(v,G.execute(e,G.Bind{9n,v,G.Bind{8n,S.view([103n,95n,116n]),G.Bind{7n,a,G.Bind{17n,v,G.Bind{16n,a,env}}}}},S.Exact{})))) == G.execute(G.Call{2n,G.Let{7n,G.Name{16n},G.Let{8n,G.Literal{[103n,95n,116n]},G.Let{9n,G.Name{17n},e}}}},G.Bind{17n,v,G.Bind{16n,a,env}},S.Exact{}) : S.Value}:
  {==}

def type_bound(+e: G.Expr,+env: G.Env) ->
  {S.seq(G.lookup(env,0n),S.seq(G.lookup(env,1n),G.execute(e,G.Bind{17n,G.lookup(env,1n),G.Bind{16n,G.lookup(env,0n),env}},S.Exact{}))) ==
   G.execute(G.Call{4n,G.Let{16n,G.Name{0n},G.Let{17n,G.Name{1n},e}}},env,S.Exact{}) : S.Value}:
  {==}

def id_run(+env: G.Env) ->
  {Model.fn641311(G.lookup(env,0n),G.lookup(env,2n),G.lookup(env,3n)) == G.execute(id_code(G.Name{0n},G.Name{2n},G.Name{3n}),env,S.Exact{}) : S.Value}:
  Equal.trans(S.Value,Model.fn641311(G.lookup(env,0n),G.lookup(env,2n),G.lookup(env,3n)),S.seq(G.lookup(env,0n),S.seq(G.lookup(env,2n),S.seq(G.lookup(env,3n),G.execute(id_body(),G.Bind{9n,G.lookup(env,3n),G.Bind{8n,G.lookup(env,2n),G.Bind{7n,G.lookup(env,0n),env}}},S.Exact{})))),
    G.execute(id_code(G.Name{0n},G.Name{2n},G.Name{3n}),env,S.Exact{}),id_step(G.lookup(env,0n),G.lookup(env,2n),G.lookup(env,3n),env),id_bound(id_body(),env))

def id_at(+a: S.Value,+p: S.Value,+v: S.Value,+env: G.Env,ha: {G.lookup(env,0n) == a : S.Value},hp: {G.lookup(env,2n) == p : S.Value},hv: {G.lookup(env,3n) == v : S.Value}) ->
  {Model.fn641311(a,p,v) == G.execute(id_code(G.Name{0n},G.Name{2n},G.Name{3n}),env,S.Exact{}) : S.Value}:
  %ha : {Model.fn641311(_,p,v) == G.execute(id_code(G.Name{0n},G.Name{2n},G.Name{3n}),env,S.Exact{}) : S.Value}
  %hp : {Model.fn641311(G.lookup(env,0n),_,v) == G.execute(id_code(G.Name{0n},G.Name{2n},G.Name{3n}),env,S.Exact{}) : S.Value}
  %hv : {Model.fn641311(G.lookup(env,0n),G.lookup(env,2n),_) == G.execute(id_code(G.Name{0n},G.Name{2n},G.Name{3n}),env,S.Exact{}) : S.Value}
  id_run(env)

def inner(+a: S.Value,+v: S.Value,+env: G.Env) ->
  {Model.fn641311(a,S.view([103n,95n,116n]),v) == G.execute(id_code(G.Name{16n},G.Literal{[103n,95n,116n]},G.Name{17n}),G.Bind{17n,v,G.Bind{16n,a,env}},S.Exact{}) : S.Value}:
  Equal.trans(S.Value,Model.fn641311(a,S.view([103n,95n,116n]),v),S.seq(a,S.seq(S.view([103n,95n,116n]),S.seq(v,G.execute(id_body(),G.Bind{9n,v,G.Bind{8n,S.view([103n,95n,116n]),G.Bind{7n,a,G.Bind{17n,v,G.Bind{16n,a,env}}}}},S.Exact{})))),
    G.execute(id_code(G.Name{16n},G.Literal{[103n,95n,116n]},G.Name{17n}),G.Bind{17n,v,G.Bind{16n,a,env}},S.Exact{}),id_step(a,S.view([103n,95n,116n]),v,G.Bind{17n,v,G.Bind{16n,a,env}}),inner_bound(id_body(),a,v,env))

def type_step(+a: S.Value,+v: S.Value,+env: G.Env) ->
  {Model.fn641331(a,v) == S.seq(a,S.seq(v,G.execute(type_body(),G.Bind{17n,v,G.Bind{16n,a,env}},S.Exact{}))) : S.Value}:
  +x = S.chain(Model.fn641311(a,S.view([103n,95n,116n]),v),+w => w)
  +y = G.execute(type_body(),G.Bind{17n,v,G.Bind{16n,a,env}},S.Exact{})
  behind(a,S.seq(v,x),S.seq(v,y),behind(v,x,y,
    joined(Model.fn641311(a,S.view([103n,95n,116n]),v),G.execute(id_code(G.Name{16n},G.Literal{[103n,95n,116n]},G.Name{17n}),G.Bind{17n,v,G.Bind{16n,a,env}},S.Exact{}),
      +w => w,+w => G.execute(G.Name{16n},G.Bind{16n,w,G.Bind{17n,v,G.Bind{16n,a,env}}},S.Exact{}),inner(a,v,env),+w => {==})))

def type_at(+a: S.Value,+v: S.Value,+env: G.Env,ha: {G.lookup(env,0n) == a : S.Value},hv: {G.lookup(env,1n) == v : S.Value}) ->
  {Model.fn641331(a,v) == G.execute(type_code(),env,S.Exact{}) : S.Value}:
  %ha : {Model.fn641331(_,v) == G.execute(type_code(),env,S.Exact{}) : S.Value}
  %hv : {Model.fn641331(G.lookup(env,0n),_) == G.execute(type_code(),env,S.Exact{}) : S.Value}
  Equal.trans(S.Value,Model.fn641331(G.lookup(env,0n),G.lookup(env,1n)),S.seq(G.lookup(env,0n),S.seq(G.lookup(env,1n),G.execute(type_body(),G.Bind{17n,G.lookup(env,1n),G.Bind{16n,G.lookup(env,0n),env}},S.Exact{}))),
    G.execute(type_code(),env,S.Exact{}),type_step(G.lookup(env,0n),G.lookup(env,1n),env),type_bound(type_body(),env))

def text_at(+a: S.Value,+l: List<&2,Nat>,+env: G.Env,ha: {G.lookup(env,0n) == a : S.Value}) ->
  {Model.fn641112(a,S.view(l)) == G.execute(text_code(G.Name{0n},G.Literal{l}),env,S.Exact{}) : S.Value}:
  %ha : {Model.fn641112(_,S.view(l)) == G.execute(text_code(G.Name{0n},G.Literal{l}),env,S.Exact{}) : S.Value}
  {==}

def whole(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) ->
  {model0(v,type_id,prefix,id,zero) == G.execute(tree0(),G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}},S.Exact{}) : S.Value}:
  joined(Model.fn641112(v,S.view([71n,70n,105n,120n,101n,100n,32n,103n,95n,102n,105n,120n,101n,100n,95n])),G.execute(text_code(G.Name{0n},G.Literal{[71n,70n,105n,120n,101n,100n,32n,103n,95n,102n,105n,120n,101n,100n,95n]}),G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}},S.Exact{}),
    +w => model1(w,type_id,prefix,id,zero),+w => G.execute(tree1(),G.Bind{0n,w,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}},S.Exact{}),
    text_at(v,[71n,70n,105n,120n,101n,100n,32n,103n,95n,102n,105n,120n,101n,100n,95n],G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}},{==}),+w1 =>
  joined(Model.fn641311(w1,prefix,id),G.execute(id_code(G.Name{0n},G.Name{2n},G.Name{3n}),G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}},S.Exact{}),
    +w => model2(w,type_id,prefix,id,zero),+w => G.execute(tree2(),G.Bind{0n,w,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}},S.Exact{}),
    id_at(w1,prefix,id,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}},{==},{==},{==}),+w2 =>
  joined(Model.fn641112(w2,S.view([32n,95n,95n,97n,116n,116n,114n,105n,98n,117n,116n,101n,95n,95n,40n,40n,99n,108n,101n,97n,110n,117n,112n,40n,103n,95n,102n,105n,120n,101n,100n,95n,114n,101n,108n,101n,97n,115n,101n,41n,41n,41n,61n,103n,95n,102n,105n,120n,101n,100n,95n,98n,101n,103n,105n,110n,40n,115n,105n,122n,101n,111n,102n,40n])),G.execute(text_code(G.Name{0n},G.Literal{[32n,95n,95n,97n,116n,116n,114n,105n,98n,117n,116n,101n,95n,95n,40n,40n,99n,108n,101n,97n,110n,117n,112n,40n,103n,95n,102n,105n,120n,101n,100n,95n,114n,101n,108n,101n,97n,115n,101n,41n,41n,41n,61n,103n,95n,102n,105n,120n,101n,100n,95n,98n,101n,103n,105n,110n,40n,115n,105n,122n,101n,111n,102n,40n]}),G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}},S.Exact{}),
    +w => model3(w,type_id,prefix,id,zero),+w => G.execute(tree3(),G.Bind{0n,w,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}},S.Exact{}),
    text_at(w2,[32n,95n,95n,97n,116n,116n,114n,105n,98n,117n,116n,101n,95n,95n,40n,40n,99n,108n,101n,97n,110n,117n,112n,40n,103n,95n,102n,105n,120n,101n,100n,95n,114n,101n,108n,101n,97n,115n,101n,41n,41n,41n,61n,103n,95n,102n,105n,120n,101n,100n,95n,98n,101n,103n,105n,110n,40n,115n,105n,122n,101n,111n,102n,40n],G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}},{==}),+w3 =>
  joined(Model.fn641331(w3,type_id),G.execute(type_code(),G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}},S.Exact{}),
    +w => model4(w,type_id,prefix,id,zero),+w => G.execute(tree4(),G.Bind{0n,w,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}},S.Exact{}),
    type_at(w3,type_id,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}},{==},{==}),+w4 =>
  joined(Model.fn641112(w4,S.view([41n,44n])),G.execute(text_code(G.Name{0n},G.Literal{[41n,44n]}),G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}},S.Exact{}),
    +w => model5(w,type_id,prefix,id,zero),+w => G.execute(tree5(),G.Bind{0n,w,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}},S.Exact{}),
    text_at(w4,[41n,44n],G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}},{==}),+w5 =>
  bound(S.choose(zero,S.chain(Model.fn641112(w5,S.view([49n])),+w => w),S.chain(Model.fn641112(w5,S.view([48n])),+w => w)),G.execute(G.If{G.Name{4n},G.Block{G.Let{0n,text_code(G.Name{0n},G.Literal{[49n]}),G.Name{0n}}},G.Block{G.Let{0n,text_code(G.Name{0n},G.Literal{[48n]}),G.Name{0n}}}},G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}},S.Exact{}),
    +w => model6(w,type_id,prefix,id,zero),+w => G.execute(tree6(),G.Bind{0n,w,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}},S.Exact{}),
    {==},+w6 =>
  joined(Model.fn641112(w6,S.view([41n,59n,10n,35n,100n,101n,102n,105n,110n,101n,32n])),G.execute(text_code(G.Name{0n},G.Literal{[41n,59n,10n,35n,100n,101n,102n,105n,110n,101n,32n]}),G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}},S.Exact{}),
    +w => model7(w,type_id,prefix,id,zero),+w => G.execute(tree7(),G.Bind{0n,w,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}},S.Exact{}),
    text_at(w6,[41n,59n,10n,35n,100n,101n,102n,105n,110n,101n,32n],G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}},{==}),+w7 =>
  joined(Model.fn641311(w7,prefix,id),G.execute(id_code(G.Name{0n},G.Name{2n},G.Name{3n}),G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}},S.Exact{}),
    +w => model8(w,type_id,prefix,id,zero),+w => G.execute(tree8(),G.Bind{0n,w,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}},S.Exact{}),
    id_at(w7,prefix,id,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}},{==},{==},{==}),+w8 =>
  joined(Model.fn641112(w8,S.view([32n,40n,42n,40n])),G.execute(text_code(G.Name{0n},G.Literal{[32n,40n,42n,40n]}),G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}},S.Exact{}),
    +w => model9(w,type_id,prefix,id,zero),+w => G.execute(tree9(),G.Bind{0n,w,G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}}},S.Exact{}),
    text_at(w8,[32n,40n,42n,40n],G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}},{==}),+w9 =>
  joined(Model.fn641331(w9,type_id),G.execute(type_code(),G.Bind{0n,w9,G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}}},S.Exact{}),
    +w => model10(w,type_id,prefix,id,zero),+w => G.execute(tree10(),G.Bind{0n,w,G.Bind{0n,w9,G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}}}},S.Exact{}),
    type_at(w9,type_id,G.Bind{0n,w9,G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}}},{==},{==}),+w10 =>
  joined(Model.fn641112(w10,S.view([42n,41n])),G.execute(text_code(G.Name{0n},G.Literal{[42n,41n]}),G.Bind{0n,w10,G.Bind{0n,w9,G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}}}},S.Exact{}),
    +w => model11(w,type_id,prefix,id,zero),+w => G.execute(tree11(),G.Bind{0n,w,G.Bind{0n,w10,G.Bind{0n,w9,G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}}}}},S.Exact{}),
    text_at(w10,[42n,41n],G.Bind{0n,w10,G.Bind{0n,w9,G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}}}},{==}),+w11 =>
  joined(Model.fn641112(w11,S.view([103n,95n,102n,105n,120n,101n,100n,95n])),G.execute(text_code(G.Name{0n},G.Literal{[103n,95n,102n,105n,120n,101n,100n,95n]}),G.Bind{0n,w11,G.Bind{0n,w10,G.Bind{0n,w9,G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}}}}},S.Exact{}),
    +w => model12(w,type_id,prefix,id,zero),+w => G.execute(tree12(),G.Bind{0n,w,G.Bind{0n,w11,G.Bind{0n,w10,G.Bind{0n,w9,G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}}}}}},S.Exact{}),
    text_at(w11,[103n,95n,102n,105n,120n,101n,100n,95n],G.Bind{0n,w11,G.Bind{0n,w10,G.Bind{0n,w9,G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}}}}},{==}),+w12 =>
  joined(Model.fn641311(w12,prefix,id),G.execute(id_code(G.Name{0n},G.Name{2n},G.Name{3n}),G.Bind{0n,w12,G.Bind{0n,w11,G.Bind{0n,w10,G.Bind{0n,w9,G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}}}}}},S.Exact{}),
    +w => model13(w,type_id,prefix,id,zero),+w => G.execute(tree13(),G.Bind{0n,w,G.Bind{0n,w12,G.Bind{0n,w11,G.Bind{0n,w10,G.Bind{0n,w9,G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}}}}}}},S.Exact{}),
    id_at(w12,prefix,id,G.Bind{0n,w12,G.Bind{0n,w11,G.Bind{0n,w10,G.Bind{0n,w9,G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}}}}}},{==},{==},{==}),+w13 =>
  joined(Model.fn641112(w13,S.view([46n,100n,97n,116n,97n,41n,10n])),G.execute(text_code(G.Name{0n},G.Literal{[46n,100n,97n,116n,97n,41n,10n]}),G.Bind{0n,w13,G.Bind{0n,w12,G.Bind{0n,w11,G.Bind{0n,w10,G.Bind{0n,w9,G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}}}}}}},S.Exact{}),
    +w => model14(w,type_id,prefix,id,zero),+w => G.execute(tree14(),G.Bind{0n,w,G.Bind{0n,w13,G.Bind{0n,w12,G.Bind{0n,w11,G.Bind{0n,w10,G.Bind{0n,w9,G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}}}}}}}},S.Exact{}),
    text_at(w13,[46n,100n,97n,116n,97n,41n,10n],G.Bind{0n,w13,G.Bind{0n,w12,G.Bind{0n,w11,G.Bind{0n,w10,G.Bind{0n,w9,G.Bind{0n,w8,G.Bind{0n,w7,G.Bind{0n,w6,G.Bind{0n,w5,G.Bind{0n,w4,G.Bind{0n,w3,G.Bind{0n,w2,G.Bind{0n,w1,G.Bind{4n,zero,G.Bind{3n,id,G.Bind{2n,prefix,G.Bind{1n,type_id,G.Bind{0n,v,G.EmptyEnv{}}}}}}}}}}}}}}}}}}},{==}),+w14 =>
  {==}))))))))))))))

def begun(+v: S.Value,+type_id: S.Value,+prefix: S.Value,+id: S.Value,+zero: S.Value) ->
  {Model.fn641521(v,type_id,prefix,id,zero) == S.seq(v,S.seq(type_id,S.seq(prefix,S.seq(id,S.seq(zero,model0(v,type_id,prefix,id,zero)))))) : S.Value}:
  {==}

# The five arguments are values, so binding them stops nothing.
def pass(+a: S.Atom,+b: S.Atom,+c: S.Atom,+d: S.Atom,+e: S.Atom,+r: S.Value) ->
  {S.seq(S.Good{a},S.seq(S.Good{b},S.seq(S.Good{c},S.seq(S.Good{d},S.seq(S.Good{e},r))))) == r : S.Value}:
  {==}
def blocked(+e: G.Expr,+env: G.Env) -> {G.execute(e,env,S.Exact{}) == G.execute(G.Block{e},env,S.Exact{}) : S.Value}: {==}

def bound_inputs(+xs: List<&2,Nat>,+type_id: Nat,+prefix: List<&2,Nat>,+id: Nat,+zero: Bool) ->
  {G.Bind{4n,S.Good{S.Bit{zero}},G.Bind{3n,S.Good{S.Word{S.bits64(id)}},G.Bind{2n,S.Good{S.View{0n,S.count(prefix),prefix}},G.Bind{1n,S.Good{S.Word{S.bits64(type_id)}},G.Bind{0n,S.Good{S.Buffer{xs,Nil{}}},G.EmptyEnv{}}}}}} == C.inputs(xs,type_id,prefix,id,zero) : G.Env}:
  {==}

def ran(+a: S.Atom,+b: S.Atom,+c: S.Atom,+d: S.Atom,+e: S.Atom) ->
  {Model.fn641521(S.Good{a},S.Good{b},S.Good{c},S.Good{d},S.Good{e}) ==
   G.execute(G.Block{tree0()},G.Bind{4n,S.Good{e},G.Bind{3n,S.Good{d},G.Bind{2n,S.Good{c},G.Bind{1n,S.Good{b},G.Bind{0n,S.Good{a},G.EmptyEnv{}}}}}},S.Exact{}) : S.Value}:
  Equal.trans(S.Value,Model.fn641521(S.Good{a},S.Good{b},S.Good{c},S.Good{d},S.Good{e}),
    model0(S.Good{a},S.Good{b},S.Good{c},S.Good{d},S.Good{e}),G.execute(G.Block{tree0()},G.Bind{4n,S.Good{e},G.Bind{3n,S.Good{d},G.Bind{2n,S.Good{c},G.Bind{1n,S.Good{b},G.Bind{0n,S.Good{a},G.EmptyEnv{}}}}}},S.Exact{}),
    Equal.trans(S.Value,Model.fn641521(S.Good{a},S.Good{b},S.Good{c},S.Good{d},S.Good{e}),
      S.seq(S.Good{a},S.seq(S.Good{b},S.seq(S.Good{c},S.seq(S.Good{d},S.seq(S.Good{e},model0(S.Good{a},S.Good{b},S.Good{c},S.Good{d},S.Good{e})))))),
      model0(S.Good{a},S.Good{b},S.Good{c},S.Good{d},S.Good{e}),
      begun(S.Good{a},S.Good{b},S.Good{c},S.Good{d},S.Good{e}),
      pass(a,b,c,d,e,model0(S.Good{a},S.Good{b},S.Good{c},S.Good{d},S.Good{e}))),
    Equal.trans(S.Value,model0(S.Good{a},S.Good{b},S.Good{c},S.Good{d},S.Good{e}),
      G.execute(tree0(),G.Bind{4n,S.Good{e},G.Bind{3n,S.Good{d},G.Bind{2n,S.Good{c},G.Bind{1n,S.Good{b},G.Bind{0n,S.Good{a},G.EmptyEnv{}}}}}},S.Exact{}),G.execute(G.Block{tree0()},G.Bind{4n,S.Good{e},G.Bind{3n,S.Good{d},G.Bind{2n,S.Good{c},G.Bind{1n,S.Good{b},G.Bind{0n,S.Good{a},G.EmptyEnv{}}}}}},S.Exact{}),
      whole(S.Good{a},S.Good{b},S.Good{c},S.Good{d},S.Good{e}),blocked(tree0(),G.Bind{4n,S.Good{e},G.Bind{3n,S.Good{d},G.Bind{2n,S.Good{c},G.Bind{1n,S.Good{b},G.Bind{0n,S.Good{a},G.EmptyEnv{}}}}}})))

def translation(+xs: List<&2,Nat>,+type_id: Nat,+prefix: List<&2,Nat>,+id: Nat,+zero: Bool) ->
  {Model.run(xs,type_id,prefix,id,zero) == G.eval(C.tree(),C.inputs(xs,type_id,prefix,id,zero),S.Exact{}) : S.Value}:
  %named(xs,type_id,prefix,id,zero) : {Model.run(xs,type_id,prefix,id,zero) == G.execute(_,C.inputs(xs,type_id,prefix,id,zero),S.Exact{}) : S.Value}
  %bound_inputs(xs,type_id,prefix,id,zero) : {Model.run(xs,type_id,prefix,id,zero) == G.execute(G.Block{tree0()},_,S.Exact{}) : S.Value}
  ran(S.Buffer{xs,Nil{}},S.Word{S.bits64(type_id)},S.View{0n,S.count(prefix),prefix},S.Word{S.bits64(id)},S.Bit{zero})
