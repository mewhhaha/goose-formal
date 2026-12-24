import Base
import ./Bits.bend as B
import ./ByteWord.bend as Y
import ./Capture.bend as C
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./StoredNumber.bend as N
import ./TextCalls.bend as T

def given(+types: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +id: Nat,
          allowed: {G.eval(Requires.entry(),C.inputs(types,xs,id),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  N.Known(Nat.is_lt(S.bits64(id),S.rows(types)),L.pool(types,id)):
  N.known(Nat.is_lt(S.bits64(id),S.rows(types)),L.pool(types,id),allowed)

# A word is negative when its top bit is set.
def sign(+high: Bool, +c: Nat) -> {Cmp.is_ge(Z.order(high,False{},c,0n)) == Bool.not(high) : Bool}:
  match high:
    case True{}: {==}
    case False{}: Y.least(c)

def parts(+c: Nat) -> P.Parts:
  P.PlainName{L.prefix(),c,P.ClosingCall{[40n,41n]}}

# The body after the read of the pool.
def shown(+xs: List<&2,Nat>, +v: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),
    S.chain(Model.callee0(S.buffer(xs),S.view(L.prefix()),v),+a => S.chain(Model.callee1(a,S.view([40n,41n])),+b => b)),
    S.chain(Model.callee1(S.buffer(xs),S.view([48n])),+b => b))

def chosen(+high: Bool, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +yes: S.Value, +no: S.Value,
           one: {yes == P.result(xs,ys) : S.Value}, other: {no == P.result(xs,[48n]) : S.Value}) ->
  {S.choose(S.bit(Bool.not(high)),yes,no) == P.result(xs,Bool.pick(List<&2,Nat>,high,[48n],ys)) : S.Value}:
  match high:
    case True{}: other
    case False{}: one

def written(+xs: List<&2,Nat>, +c: Nat, fits: {B.low(64n,c) == c : Nat}) ->
  {shown(xs,S.word(c)) == P.result(xs,L.origin(c)) : S.Value}:
  +yes = P.run(parts(c),P.result(xs,Nil{}))
  +no = P.run(P.ClosingCall{[48n]},P.result(xs,Nil{}))
  %Equal.sym(Bool,Cmp.is_ge(Z.order(Z.high(63n,c),False{},c,0n)),Bool.not(Z.high(63n,c)),sign(Z.high(63n,c),c)) :
    {S.choose(S.bit(_),yes,no) == P.result(xs,L.origin(c)) : S.Value}
  chosen(Z.high(63n,c),xs,P.text(parts(c)),yes,no,
    P.appended(parts(c),xs,Nil{},(fits,Unit{})),P.appended(P.ClosingCall{[48n]},xs,Nil{},Unit{}))

def L.emit(types,xs,id,inside,fits):
  +types = types
  +xs = xs
  +id = id
  +c = L.pool(types,id)
  %Equal.sym(Bool,Nat.is_lt(S.bits64(id),S.rows(types)),True{},inside) :
    {S.seq(S.within(_,S.word(c)),shown(xs,S.within(_,S.word(c)))) == P.result(xs,L.origin(c)) : S.Value}
  written(xs,c,fits)

def emitted(+types: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +id: Nat,
            known: N.Known(Nat.is_lt(S.bits64(id),S.rows(types)),L.pool(types,id))) ->
  {Model.run(types,xs,id) == P.result(xs,L.origin(L.pool(types,id))) : S.Value}:
  (inside,fits) = known
  L.emit(types,xs,id,inside,fits)

def Safety.total(types,xs,id,allowed):
  +types = types
  +xs = xs
  +id = id
  (S.Buffer{xs,L.origin(L.pool(types,id))},emitted(types,xs,id,given(types,xs,id,allowed)))

def Safety.satisfiable():
  ([Nil{}],(Nil{},(0n,{==})))

# The bodies of cc_text and cc_id in the captured tree. The loop over the
# digits of a number is unfolded, as in the evaluation of the whole tree.
def text() -> T.Callee:
  T.Callee{2n,7n,8n,0n,C.body2()}

def name() -> T.Callee:
  T.Callee{1n,4n,5n,6n,G.expand(C.body1(),G.EmptyEnv{})}

def says(+xs: List<&2,Nat>, +env: G.Env, +a: S.Atom) -> T.Says(text(),env,a,xs):
  {==}

def labels(+x: Nat, +env: G.Env, +a: S.Atom) -> T.Labels(name(),env,a,L.prefix(),x):
  {==}

# The pool is in slot 3.
def named(+c: Nat) -> T.Calls:
  T.NameCall{T.FixedWords{L.prefix()},3n,c,T.LastText{T.FixedWords{[40n,41n]}}}

def zero() -> T.Calls:
  T.LastText{T.FixedWords{[48n]}}

def env(+types: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +id: Nat, +v: S.Value) -> G.Env:
  G.Bind{3n,v,C.inputs(types,xs,id)}

# What follows the read of the pool.
def after(+c: Nat) -> G.Expr:
  G.Return{G.If{G.Binary{S.SignedGe{},G.Name{3n},G.Integer{0n}},
    G.Block{T.tree(1n,text(),name(),named(c))},G.Block{T.tree(1n,text(),name(),zero())}}}

def spelled(+types: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +id: Nat, +c: Nat) ->
  {G.Block{G.Let{3n,G.Column{G.Member{0n,5n},G.Pair{G.Name{2n},G.Integer{13n}}},after(c)}} ==
   G.prepare(C.tree(),C.inputs(types,xs,id)) : G.Expr}:
  {==}

def branches(+types: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +id: Nat, +c: Nat) ->
  {shown(xs,S.word(c)) == G.execute(after(c),env(types,xs,id,S.word(c)),S.Exact{}) : S.Value}:
  +e = env(types,xs,id,S.word(c))
  +start = P.result(xs,Nil{})
  +yes = G.execute(T.tree(1n,text(),name(),named(c)),e,S.Exact{})
  +no = G.execute(T.tree(1n,text(),name(),zero()),e,S.Exact{})
  +test = S.binary(S.SignedGe{},S.Exact{},S.word(c),S.word(0n))
  +goal = shown(xs,S.word(c))
  %Equal.sym(S.Value,yes,P.run(T.parts(named(c)),start),
     T.agree(text(),name(),named(c),e,1n,S.Buffer{xs,Nil{}},{==},
       (+e => +a => labels(c,e,a),(Unit{},(({==},{==}),({==},({==},(+e => +a => says([40n,41n],e,a),Unit{})))))))) :
    {goal == S.choose(test,_,no) : S.Value}
  %Equal.sym(S.Value,no,P.run(T.parts(zero()),start),
     T.agree(text(),name(),zero(),e,1n,S.Buffer{xs,Nil{}},{==},(+e => +a => says([48n],e,a),Unit{}))) :
    {goal == S.choose(test,P.run(T.parts(named(c)),start),_) : S.Value}
  {==}

# A row that is missing ends both in a fault.
def read(+inside: Bool, +types: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +id: Nat, +c: Nat) ->
  {S.seq(S.within(inside,S.word(c)),shown(xs,S.within(inside,S.word(c)))) ==
   S.seq(S.within(inside,S.word(c)),G.execute(after(c),env(types,xs,id,S.within(inside,S.word(c))),S.Exact{})) : S.Value}:
  match inside:
    case True{}: branches(types,xs,id,c)
    case False{}: {==}

def translation(+types: List<&2,List<&2,Nat>>, +xs: List<&2,Nat>, +id: Nat) ->
  {Model.run(types,xs,id) == G.eval(C.tree(),C.inputs(types,xs,id),S.Exact{}) : S.Value}:
  +c = L.pool(types,id)
  %spelled(types,xs,id,c) :
    {Model.run(types,xs,id) == G.execute(_,C.inputs(types,xs,id),S.Exact{}) : S.Value}
  read(Nat.is_lt(S.bits64(id),S.rows(types)),types,xs,id,c)
