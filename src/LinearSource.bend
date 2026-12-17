import Base
import ./Capture.bend as C
import ./Chains.bend as Ch
import ./Goose.bend as G
import ./LinearDecision.bend as D
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./PathUse.bend as U
import ./WalkAgreement.bend as A

def combine(b: Bool, c: Bool, +i: Nat, +x: S.Value, +y: S.Value, eq: {x == y : S.Value}) ->
  {S.choose(S.choose(S.bit(b),S.bit(c),S.bit(False{})),x,S.word(i)) ==
   Bool.pick(S.Value,Bool.and(b,c),y,S.word(i)) : S.Value}:
  match b c:
    case True{} True{}:
      eq
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def second(test: S.Gate, inside: Bool, row: List<&2,Nat>) -> S.Value:
  match test:
    case S.TagIs{k,False{},tag}:
      S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(S.cell(row,k))),S.word(tag))
    case S.BitSet{k,b}:
      flags = S.within(inside,S.word(S.cell(row,k)))
      S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},flags,S.power(b)),S.word(0n))
    case _:
      S.Fault{}

def first(sign: Cmp, inside: Bool, tag: Nat) -> S.Value:
  wide = S.widen32(S.within(inside,S.word(tag)))
  S.choose(S.bit(Cmp.is_ge(sign)),S.binary(S.Eq{},S.Exact{},wide,S.word(18n)),S.bit(False{}))

def compare(sign: Cmp, inside: Bool, +row: List<&2,Nat>, +i: Nat, +v: S.Value,
            f: @+x:S.Value -> S.Value, ih: {f(S.word(S.link(True{},S.cell(row,7n)))) == v : S.Value}) ->
  {S.choose(S.binary(S.And{},S.Exact{},first(sign,inside,S.cell(row,2n)),second(D.test(),inside,row)),
    S.bind(S.widen32(S.within(inside,S.word(S.cell(row,7n)))),f),S.word(i)) ==
   Ch.select(Cmp.is_lt(sign),inside,S.follows(D.gate(),i,row),i,v) : S.Value}:
  match sign inside:
    case LT{} _:
      {==}
    case EQ{} False{}:
      {==}
    case GT{} False{}:
      {==}
    case EQ{} True{}:
      combine(Nat.is_eq(S.link(True{},S.cell(row,2n)),18n),S.follows(D.test(),i,row),i,
        f(S.word(S.link(True{},S.cell(row,7n)))),v,ih)
    case GT{} True{}:
      combine(Nat.is_eq(S.link(True{},S.cell(row,2n)),18n),S.follows(D.test(),i,row),i,
        f(S.word(S.link(True{},S.cell(row,7n)))),v,ih)

def input(xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.blank())

def context(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat) -> G.Env:
  G.Bind{4n,S.word(i),G.Bind{3n,input(xs),C.inputs(xs,ys,zs,i)}}

def model(n: Nat, xs: List<&2,List<&2,Nat>>, i: Nat, j: Nat) -> S.Value:
  Model.walk2(n,input(xs),S.word(i),S.word(j))

def connect(n: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat) ->
  {model(n,xs,i,j) == D.follow(n,xs,j) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +row = S.row_at(xs,j)
      +next = S.link(True{},S.cell(row,7n))
      compare(Z.compare(j,0n),Nat.is_lt(j,S.rows(xs)),row,j,D.follow(k,xs,next),
        +v => Model.walk2(k,input(xs),S.word(i),v),connect(k,xs,i,next))

def unrolled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,+p: S.Policy) -> S.Value:
  G.execute(A.loop(1n+S.rows(xs)),G.Bind{5n,S.word(i),context(xs,ys,zs,i)},p)

def rest(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{G.Let{slot,walk,body}}: body
    case _: G.Abort{}

def after(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,+v: S.Value,+p: S.Policy) -> S.Value:
  S.seq(v,G.execute(rest(C.tree()),G.Bind{6n,v,C.inputs(xs,ys,zs,i)},p))

def starts(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,zs,i),p) == after(xs,ys,zs,i,model(1n+S.rows(xs),xs,i,i),p) : S.Value}:
  %A.translate(1n+S.rows(xs),context(xs,ys,zs,i),S.word(i),p) :
    {G.eval(C.tree(),C.inputs(xs,ys,zs,i),p) == after(xs,ys,zs,i,_,p) : S.Value}
  {==}

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {L.run(xs,ys,zs,i) == G.eval(C.tree(),C.inputs(xs,ys,zs,i),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,zs,i),S.Exact{}),L.run(xs,ys,zs,i),
    starts(xs,ys,zs,i,S.Exact{}))

def column(+xs: List<&2,List<&2,Nat>>,v: S.Value,k: Nat) -> S.Value:
  S.apply(~S.column,S.table(xs),S.apply(~S.pair,v,S.word(k)))

def selected(storage: Bool,+v: S.Value,linear: S.Value) -> S.Value:
  match storage:
    case True{}:
      S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},v,S.word(0n)),
        S.invert(S.binary(S.Ne{},S.Exact{},linear,S.word(0n))))
    case False{}:
      S.choose(S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),
        S.binary(S.Ne{},S.Exact{},linear,S.word(0n))),v,S.boundary(True{},0n))

def use(storage: Bool,ys: List<&2,List<&2,Nat>>,+v: S.Value) -> S.Value:
  S.seq(v,selected(storage,v,column(ys,v,14n)))

def mode(storage: Bool,+sign: Cmp,inside: Bool,+v: Nat,+x: Nat) -> S.Value:
  +linear = S.within(inside,S.word(x))
  +active = S.binary(S.Ne{},S.Exact{},linear,S.word(0n))
  Bool.pick(S.Value,storage,S.choose(S.bit(Cmp.is_lt(sign)),S.bit(True{}),S.invert(active)),
      S.choose(S.choose(S.bit(Cmp.is_ge(sign)),active,S.bit(False{})),S.word(v),S.boundary(True{},0n)))

def known(storage: Bool,active: Bool,i: Nat) ->
  {Bool.pick(S.Value,storage,S.bit(Bool.not(active)),S.choose(S.bit(active),S.word(i),S.boundary(True{},0n))) ==
   D.variable(storage,i,active) : S.Value}:
  match storage active:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def verdict(storage: Bool,sign: Cmp,inside: Bool,+v: Nat,+x: Nat) ->
  {mode(storage,sign,inside,v,x) ==
   D.check(storage,Cmp.is_lt(sign),inside,v,Bool.not(Nat.is_eq(x,0n))) : S.Value}:
  match storage sign inside:
    case True{} LT{} _: {==}
    case False{} LT{} _: {==}
    case True{} EQ{} False{}: {==}
    case True{} GT{} False{}: {==}
    case False{} EQ{} False{}: {==}
    case False{} GT{} False{}: {==}
    case True{} EQ{} True{}: {==}
    case True{} GT{} True{}: {==}
    case False{} EQ{} True{}: known(False{},Bool.not(Nat.is_eq(x,0n)),v)
    case False{} GT{} True{}: known(False{},Bool.not(Nat.is_eq(x,0n)),v)

def hit(storage: Bool,+ys: List<&2,List<&2,Nat>>,+v: Nat) ->
  {use(storage,ys,S.word(v)) == D.entry(storage,ys,v) : S.Value}:
  match storage:
    case True{}: verdict(True{},Z.compare(v,0n),Nat.is_lt(v,S.rows(ys)),v,S.cell(S.row_at(ys,v),14n))
    case False{}: verdict(False{},Z.compare(v,0n),Nat.is_lt(v,S.rows(ys)),v,S.cell(S.row_at(ys,v),14n))

def got(negative: Bool,past: Bool,inside: Bool,v: Nat) -> S.Value:
  S.choose(S.choose(S.bit(negative),S.bit(True{}),S.bit(past)),S.boundary(True{},0n),S.within(inside,S.word(v)))

def miss(storage: Bool,+ys: List<&2,List<&2,Nat>>) ->
  {use(storage,ys,S.boundary(True{},0n)) == D.other(storage,True{}) : S.Value}:
  match storage:
    case True{}: {==}
    case False{}: {==}

def found(+storage: Bool,negative: Bool,past: Bool,inside: Bool,+ys: List<&2,List<&2,Nat>>,+v: Nat) ->
  {use(storage,ys,got(negative,past,inside,v)) ==
   D.lookup(storage,negative,past,inside,D.entry(storage,ys,v)) : S.Value}:
  match negative past inside:
    case True{} _ _: miss(storage,ys)
    case False{} True{} _: miss(storage,ys)
    case False{} False{} False{}: {==}
    case False{} False{} True{}: hit(storage,ys,v)

def fetch(+zs: List<&2,List<&2,Nat>>,+symbol: S.Value) -> S.Value:
  S.seq(symbol,S.choose(S.binary(S.Or{},S.Exact{},
    S.binary(S.SignedLt{},S.Exact{},symbol,S.word(0n)),
    S.binary(S.SignedGe{},S.Exact{},symbol,S.word(S.rows(zs)))),
    S.boundary(True{},0n),column(zs,symbol,0n)))

def named(storage: Bool,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+symbol: Nat) ->
  {use(storage,ys,fetch(zs,S.word(symbol))) == D.name(storage,ys,zs,symbol) : S.Value}:
  found(storage,Cmp.is_lt(Z.compare(symbol,0n)),Cmp.is_ge(Z.compare(symbol,S.rows(zs))),
    Nat.is_lt(symbol,S.rows(zs)),ys,S.cell(S.row_at(zs,symbol),0n))

def candidate(storage: Bool,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+sym: S.Value) -> S.Value:
  match storage:
    case True{}: use(True{},ys,fetch(zs,S.widen32(sym)))
    case False{}: S.bind(sym,+v => use(False{},ys,fetch(zs,S.widen32(v))))

def branch(storage: Bool,negative: Bool,+inside: Bool,raw: Nat,+found: S.Value) -> S.Value:
  match storage:
    case True{}:
      S.choose(S.bit(negative),S.bit(False{}),
        S.bind(S.within(inside,S.word(raw)),+v =>
          S.choose(S.binary(S.Eq{},S.Exact{},S.widen32(v),S.word(17n)),found,
            S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.widen32(v),S.word(21n)),
              S.binary(S.Eq{},S.Exact{},S.widen32(v),S.word(22n))))))
    case False{}:
      S.choose(S.choose(S.bit(negative),S.bit(True{}),
        S.binary(S.Ne{},S.Exact{},S.widen32(S.within(inside,S.word(raw))),S.word(17n))),
        S.boundary(True{},0n),found)

def choose_node(storage: Bool,active: Bool,a: Bool,b: Bool,+left: S.Value,+right: S.Value,
                p: {left == right : S.Value}) ->
  {Bool.pick(S.Value,storage,S.choose(S.bit(active),left,S.choose(S.bit(a),S.bit(True{}),S.bit(b))),
             S.choose(S.bit(Bool.not(active)),S.boundary(True{},0n),left)) ==
   Bool.pick(S.Value,active,right,D.other(storage,Bool.or(a,b))) : S.Value}:
  match storage active a:
    case False{} True{} _: p
    case False{} False{} _: {==}
    case True{} True{} _: p
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}

def code(+storage: Bool,negative: Bool,inside: Bool,+raw: Nat,+symbol: Nat,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>) ->
  {branch(storage,negative,inside,raw,candidate(storage,ys,zs,S.within(inside,S.word(symbol)))) ==
   D.classify(storage,negative,inside,S.link(True{},raw),D.name(storage,ys,zs,S.link(True{},symbol))) : S.Value}:
  match storage negative inside:
    case True{} True{} _: {==}
    case False{} True{} _: {==}
    case True{} False{} False{}: {==}
    case False{} False{} False{}: {==}
    case True{} False{} True{}:
      +k = S.link(True{},raw)
      +s = S.link(True{},symbol)
      choose_node(True{},Nat.is_eq(k,17n),Nat.is_eq(k,21n),Nat.is_eq(k,22n),
        use(True{},ys,fetch(zs,S.word(s))),D.name(True{},ys,zs,s),named(True{},ys,zs,s))
    case False{} False{} True{}:
      +k = S.link(True{},raw)
      +s = S.link(True{},symbol)
      choose_node(False{},Nat.is_eq(k,17n),Nat.is_eq(k,21n),Nat.is_eq(k,22n),
        use(False{},ys,fetch(zs,S.word(s))),D.name(False{},ys,zs,s),named(False{},ys,zs,s))

def choice(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,+j: Nat,+p: S.Policy) ->
  {after(xs,ys,zs,i,S.word(j),p) == D.terminal(L.storage(),xs,ys,zs,j) : S.Value}:
  match p:
    case S.Exact{}:
      +row = S.row_at(xs,j)
      code(L.storage(),Cmp.is_lt(Z.compare(j,0n)),Nat.is_lt(j,S.rows(xs)),S.cell(row,2n),S.cell(row,11n),ys,zs)
    case S.Modulo{m}:
      +row = S.row_at(xs,j)
      code(L.storage(),Cmp.is_lt(Z.compare(j,0n)),Nat.is_lt(j,S.rows(xs)),S.cell(row,2n),S.cell(row,11n),ys,zs)

def continuation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,+v: Maybe<&2,Nat>,+p: S.Policy) ->
  {after(xs,ys,zs,i,U.value(v),p) == D.finish(L.storage(),xs,ys,zs,U.value(v)) : S.Value}:
  match v:
    case None{}: {==}
    case Some{j}: choice(xs,ys,zs,i,j,p)

def complete(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,+p: S.Policy,+v: S.Value, result: U.End(v)) ->
  {after(xs,ys,zs,i,v,p) == D.finish(L.storage(),xs,ys,zs,v) : S.Value}:
  (j,ok) = result
  +j = j
  %Equal.sym(S.Value,v,U.value(j),ok) : {after(xs,ys,zs,i,_,p) == D.finish(L.storage(),xs,ys,zs,_) : S.Value}
  continuation(xs,ys,zs,i,j,p)

def answer(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,+p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,zs,i),p) == D.result(L.storage(),xs,ys,zs,i) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,zs,i),p),after(xs,ys,zs,i,model(n,xs,i,i),p),
      starts(xs,ys,zs,i,p)) : {_ == D.result(L.storage(),xs,ys,zs,i) : S.Value}
  %Equal.sym(S.Value,model(n,xs,i,i),D.endpoint(xs,i),connect(n,xs,i,i)) :
    {after(xs,ys,zs,i,_,p) == D.result(L.storage(),xs,ys,zs,i) : S.Value}
  complete(xs,ys,zs,i,p,D.endpoint(xs,i),U.end(n,xs,7n,True{},D.gate(),i))

def decision(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {L.run(xs,ys,zs,i) == D.result(L.storage(),xs,ys,zs,i) : S.Value}:
  Equal.trans(S.Value,L.run(xs,ys,zs,i),G.eval(C.tree(),C.inputs(xs,ys,zs,i),S.Exact{}),
              D.result(L.storage(),xs,ys,zs,i),translation(xs,ys,zs,i),answer(xs,ys,zs,i,S.Exact{}))
