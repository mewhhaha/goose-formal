import Base
import ./FlatScanEntry.bend as E
import ./FlatScanRule.bend as Z
import ./Goose.bend as G
import ./Model.bend as M
import ./Semantics.bend as S
import ./Signed.bend as H
import ./TailRule.bend as K

# The source short fold keeps the receiver, cursor and both flags
# in slot 193. Its stop bit is the inverse of the model's continue bit.
def state(j: Nat,b: Bool,ok: Bool) -> S.Value:
  S.apply(~S.pair,S.word(j),S.apply(~S.pair,S.bit(b),S.bit(ok)))

def owner(xs: K.Rows(),ys: K.Rows(),j: Nat,b: Bool,ok: Bool) -> S.Value:
  S.apply(~S.pair,E.record(xs,ys),state(j,b,ok))

def reply(source: Bool,xs: K.Rows(),ys: K.Rows(),+j: Nat,b: Bool,+stop: Bool) -> S.Value:
  match source:
    case True{}: S.apply(~S.pair,S.apply(~S.pair,S.bit(stop),owner(xs,ys,j,b,Bool.not(stop))),S.word(j))
    case False{}: S.apply(~S.pair,S.bit(Bool.not(stop)),owner(xs,ys,j,b,Bool.not(stop)))

def answer(source: Bool,xs: K.Rows(),ys: K.Rows(),j: Nat,b: Bool,+ok: Bool) -> S.Value:
  match source:
    case True{}: S.apply(~S.pair,S.bit(Bool.not(ok)),owner(xs,ys,j,b,ok))
    case False{}: S.apply(~S.pair,S.binary(S.And{},S.Exact{},S.bit(ok),S.bit(b)),E.record(xs,ys))

def value(source: Bool,xs: K.Rows(),a: Z.Action) -> S.Value:
  match a:
    case Z.Finished{j,b,ok,ys}: answer(source,xs,ys,j,b,ok)
    case _: S.Fault{}

def gate() -> G.Expr:
  G.Binary{S.SignedGe32{},G.Name{30n},G.Integer{0n}}

def test(j: Nat) -> Bool:
  Cmp.is_ge(H.compare32(j,0n))

def fold(n: Nat,x: G.Expr) -> G.Expr:
  G.short_fold(n,193n,30n,194n,195n,gate(),G.Share{x})

def tail(n: Nat,x: G.Expr) -> G.Expr:
  G.Let{30n,G.Second{G.Name{195n}},
  G.Let{194n,G.First{G.First{G.Name{195n}}},
  G.Let{193n,G.Second{G.First{G.Name{195n}}},
    G.If{G.Name{194n},G.Pair{G.Name{194n},G.Name{193n}},fold(n,x)}}}}

# The first turn initializes the two flags separately. On a continued
# turn the short fold binds all three slots from the same field reply.
type Context is Data:
  Initial{env: G.Env}
  Resumed{env: G.Env}

def scope(c: Context,xs: K.Rows(),ys: K.Rows(),+j: Nat,+b: Bool) -> G.Env:
  match c:
    case Initial{e}:
      G.Bind{194n,S.bit(False{}),G.Bind{193n,owner(xs,ys,j,b,True{}),G.Bind{32n,S.bit(True{}),
        G.Bind{31n,S.bit(b),G.Bind{30n,S.word(j),e}}}}}
    case Resumed{e}:
      G.Bind{193n,owner(xs,ys,j,b,True{}),G.Bind{194n,S.bit(False{}),G.Bind{30n,S.word(j),e}}}

def actual(source: Bool,n: Nat,x: G.Expr,p: S.Policy,c: Context,xs: K.Rows(),ys: K.Rows(),i: Nat,j: Nat,b: Bool) -> S.Value:
  match source:
    case True{}: G.execute(G.Block{fold(n,x)},scope(c,xs,ys,j,b),p)
    case False{}: M.walk0(n,E.record(xs,ys),S.word(i),state(j,b,True{}))

def move(source: Bool,x: G.Expr,p: S.Policy,e: G.Env,xs: K.Rows(),ys: K.Rows(),i: Nat,j: Nat,b: Bool) -> S.Value:
  match source:
    case True{}: G.execute(x,e,p)
    case False{}: M.move0(E.record(xs,ys),S.word(i),S.word(j),S.bit(b),S.bit(True{}))

def after(source: Bool,n: Nat,x: G.Expr,p: S.Policy,e: G.Env,+i: Nat,v: S.Value) -> S.Value:
  match source:
    case True{}: S.chain(v,+next => G.execute(tail(n,x),G.Bind{195n,next,e},p))
    case False{}:
      S.chain(v,+next => S.choose(S.first(next),
        M.walk0(n,S.first(S.second(next)),S.word(i),S.second(S.second(next))),
        M.done0(S.first(S.second(next)),S.word(i),S.second(S.second(next)))))

def turn(+source: Bool,n: Nat,x: G.Expr,p: S.Policy,e: G.Env,xs: K.Rows(),ys: K.Rows(),i: Nat,+j: Nat,b: Bool,v: S.Value) -> S.Value:
  S.choose(S.bit(test(j)),after(source,n,x,p,e,i,v),answer(source,xs,ys,j,b,True{}))

def unroll(+source: Bool,+n: Nat,+x: G.Expr,+p: S.Policy,+c: Context,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+j: Nat,+b: Bool) ->
  {actual(source,1n+n,x,p,c,xs,ys,i,j,b) == turn(source,n,x,p,scope(c,xs,ys,j,b),xs,ys,i,j,b,
    move(source,x,p,scope(c,xs,ys,j,b),xs,ys,i,j,b)) : S.Value}:
  match source p c:
    case False{} _ _: {==}
    case True{} S.Exact{} Initial{e}: {==}
    case True{} S.Modulo{m} Initial{e}: {==}
    case True{} S.Exact{} Resumed{e}: {==}
    case True{} S.Modulo{m} Resumed{e}: {==}

def stop(+source: Bool,+n: Nat,+x: G.Expr,+p: S.Policy,+e: G.Env,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+j: Nat,+b: Bool) ->
  {after(source,n,x,p,e,i,reply(source,xs,ys,j,b,True{})) == answer(source,xs,ys,j,b,False{}) : S.Value}:
  match source:
    case False{}: {==}
    case True{}: {==}

def again(+source: Bool,+n: Nat,+x: G.Expr,+p: S.Policy,+e: G.Env,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+j: Nat,+b: Bool) ->
  {after(source,n,x,p,e,i,reply(source,xs,ys,j,b,False{})) ==
   actual(source,n,x,p,Resumed{G.Bind{195n,reply(source,xs,ys,j,b,False{}),e}},xs,ys,i,j,b) : S.Value}:
  match source:
    case False{}: {==}
    case True{}: {==}
