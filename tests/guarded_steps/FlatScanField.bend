import Base
import ./FlatScanColdSource.bend as C
import ./FlatScanEntry.bend as E
import ./FlatScanFold.bend as F
import ./Goose.bend as G
import ./Model.bend as M
import ./Semantics.bend as S
import ./TailRule.bend as K

# Keep the reference calls as an explicit branch. Neither padding
# nor the scalar and rejecting paths evaluate it. The field pointer
# advances before either decision, including on a break.
def column(table: Nat,key: Nat,ord: Nat) -> G.Expr:
  G.Column{G.Member{0n,table},G.Pair{G.Name{key},G.Integer{ord}}}

def reply(stop: Bool) -> G.Expr:
  G.Pair{G.Pair{G.Boolean{stop},G.Pair{G.Name{0n},
    G.Pair{G.Name{30n},G.Pair{G.Name{31n},G.Name{32n}}}}},G.Name{30n}}

def active() -> G.Expr:
  G.Binary{S.And{},G.Binary{S.And{},
    G.Binary{S.Eq{},column(5n,34n,0n),G.Constant{2n,7n}},
    G.Binary{S.SignedGe{},column(5n,34n,11n),G.Integer{0n}}},
    G.Binary{S.SignedGe{},column(5n,34n,13n),G.Integer{0n}}}

def reject() -> G.Expr:
  G.Binary{S.And{},G.Binary{S.Ne{},column(5n,34n,0n),G.Constant{1n,3n}},
    G.Binary{S.Ne{},column(5n,34n,0n),G.Constant{17n,2n}}}

def code(ref: G.Expr) -> G.Expr:
  C.unpack(C.load(G.If{
    G.Binary{S.Ne{},G.Binary{S.BitAnd{64n},column(4n,33n,1n),G.NamedPower{9n,19n}},G.Integer{0n}},
    reply(False{}),
    G.Let{34n,G.Let{34n,G.Widen32{column(4n,33n,10n)},
      G.Second{G.Pair{G.Index{G.Member{0n,5n},G.Name{34n}},G.Name{34n}}}},
      G.If{active(),ref,G.If{reject(),G.Let{32n,G.Boolean{False{}},reply(True{})},reply(False{})}}}}))

def read(r: S.Value,table: Nat,j: S.Value,ord: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,table),S.apply(~S.pair,j,S.word(ord)))

def take(r: S.Value,table: Nat,key: S.Value) -> S.Value:
  S.bind(S.widen32(key),+at => S.second(S.apply(~S.pair,S.apply(~S.index,S.member(r,table),at),at)))

def pair(x: S.Value,y: S.Value) -> S.Value:
  S.apply(~S.pair,x,y)

def both(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def element(+r: S.Value,k: S.Value) -> S.Value:
  read(r,5n,k,1n)

# The lowered reference branch has four distinct call sites. In
# particular the final comparison loads from the frame's new receiver.
def change(v: S.Value) -> S.Value:
  S.chain(v,+u => S.bind(S.second(u),+w => pair(S.invert(S.first(u)),w)))

def frame(+r: S.Value,+k: S.Value) -> S.Value:
  S.chain(M.callee5(r,element(r,k)),+v => S.bind(S.second(v),+w =>
    pair(S.binary(S.Ne{},S.Exact{},S.first(v),read(w,5n,element(w,k),7n)),w)))

def width(+r: S.Value,k: S.Value) -> S.Value:
  S.chain(M.callee4(r,element(r,k)),+v => S.bind(S.second(v),+w =>
    pair(S.binary(S.Ne{},S.Exact{},S.first(v),S.word(0n)),w)))

def fixed(+r: S.Value,+k: S.Value) -> S.Value:
  S.chain(change(M.callee3(r,element(r,k))),+v => S.bind(S.second(v),+w =>
    S.choose(S.first(v),pair(S.bit(True{}),w),width(w,k))))

def failure(+r: S.Value,+k: S.Value) -> S.Value:
  S.chain(change(M.callee2(r,element(r,k))),+v => S.bind(S.second(v),+w =>
    S.choose(S.first(v),S.chain(fixed(w,k),+a => S.bind(S.second(a),+z =>
      S.choose(S.first(a),pair(S.bit(True{}),z),frame(z,k)))),pair(S.bit(False{}),w))))

def answer(source: Bool,r: S.Value,+next: S.Value,b: Bool,+stop: Bool) -> S.Value:
  match source:
    case True{}: pair(pair(S.bit(stop),pair(r,pair(next,pair(S.bit(b),S.bit(Bool.not(stop)))))),next)
    case False{}: pair(S.bit(Bool.not(stop)),pair(r,pair(next,pair(S.bit(b),S.bit(Bool.not(stop))))))

def reference(r: S.Value,k: S.Value,+next: S.Value,b: Bool) -> S.Value:
  S.chain(failure(r,k),+v => S.bind(S.second(v),+w =>
    S.choose(S.first(v),answer(False{},w,next,b,True{}),answer(False{},w,next,True{},False{}))))

def env(e: G.Env,r: S.Value,j: Nat,b: Bool,at: S.Value,next: S.Value,k: S.Value) -> G.Env:
  G.Bind{34n,k,G.Bind{30n,next,G.Bind{33n,at,G.Bind{32n,S.bit(True{}),
    G.Bind{31n,S.bit(b),G.Bind{30n,S.word(j),G.Bind{0n,r,e}}}}}}}

def branch(source: Bool,x: G.Expr,p: S.Policy,e: G.Env,r: S.Value,j: Nat,b: Bool,at: S.Value,next: S.Value,k: S.Value) -> S.Value:
  match source:
    case True{}: G.execute(x,env(e,r,j,b,at,next,k),p)
    case False{}: reference(r,k,next,b)

def ref(a: S.Value,b: S.Value,c: S.Value) -> S.Value:
  both(both(S.binary(S.Eq{},S.Exact{},a,S.word(7n)),
    S.binary(S.SignedGe{},S.Exact{},b,S.word(0n))),S.binary(S.SignedGe{},S.Exact{},c,S.word(0n)))

def bad(+kind: S.Value) -> S.Value:
  both(S.binary(S.Ne{},S.Exact{},kind,S.word(3n)),S.binary(S.Ne{},S.Exact{},kind,S.word(2n)))

def select(+source: Bool,+r: S.Value,+b: Bool,+next: S.Value,+kind: S.Value,len: S.Value,pool: S.Value,call: S.Value) -> S.Value:
  S.choose(ref(kind,len,pool),call,
    S.choose(bad(kind),answer(source,r,next,b,True{}),answer(source,r,next,b,False{})))

def loaded(+source: Bool,x: G.Expr,p: S.Policy,e: G.Env,+r: S.Value,j: Nat,+b: Bool,at: S.Value,+next: S.Value,key: S.Value) -> S.Value:
  S.bind(key,+k => select(source,r,b,next,read(r,5n,k,0n),read(r,5n,k,11n),read(r,5n,k,13n),
    branch(source,x,p,e,r,j,b,at,next,k)))

def skip(flag: S.Value) -> S.Value:
  S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},flag,S.power(19n)),S.word(0n))

def shifted(+source: Bool,x: G.Expr,p: S.Policy,e: G.Env,+r: S.Value,j: Nat,+b: Bool,at: S.Value,+next: S.Value,
            flag: S.Value,key: S.Value) -> S.Value:
  S.choose(skip(flag),answer(source,r,next,b,False{}),loaded(source,x,p,e,r,j,b,at,next,take(r,5n,key)))

def outer(source: Bool,x: G.Expr,p: S.Policy,e: G.Env,+r: S.Value,j: Nat,b: Bool,key: S.Value) -> S.Value:
  S.bind(key,+at => S.bind(read(r,4n,at,6n),+next =>
    shifted(source,x,p,e,r,j,b,at,next,read(r,4n,at,1n),read(r,4n,at,10n))))

def expand(+source: Bool,+x: G.Expr,+p: S.Policy,+c: F.Context,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+j: Nat,+b: Bool) ->
  {F.move(source,code(x),p,F.scope(c,xs,ys,j,b),xs,ys,i,j,b) ==
   outer(source,x,p,F.scope(c,xs,ys,j,b),E.record(xs,ys),j,b,take(E.record(xs,ys),4n,S.word(j))) : S.Value}:
  match source p c:
    case False{} _ _: {==}
    case True{} S.Exact{} F.Initial{e}: {==}
    case True{} S.Modulo{m} F.Initial{e}: {==}
    case True{} S.Exact{} F.Resumed{e}: {==}
    case True{} S.Modulo{m} F.Resumed{e}: {==}
