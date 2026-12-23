import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalParts.bend as P
import ./AppendSteps.bend as Steps
import ./DecimalSigned.bend as D
import ./Goose.bend as G
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./LAWS.bend as L
import ./Safety.bend as Safety

def Masks(+a: Nat,+b: Nat) -> Type:
  {B.low(64n,b) == b : Nat} & {B.low(64n,b) == b : Nat} & {B.low(64n,S.difference(64n,a,b)) == S.difference(64n,a,b) : Nat}

def masks(+live: Nat,+mark: Nat) -> Masks(B.low(64n,live),B.low(64n,mark)):
  (P.masked(64n,mark),P.masked(64n,mark),P.reduced(64n,live,B.low(64n,mark)))

def written(+kept: Bool,+xs: List<&2,Nat>,+a: Nat,+b: Nat,fit: Masks(a,b)) ->
  {S.choose(S.bit(kept),S.buffer(xs),P.run(L.call(a,b),S.buffer(xs))) == P.result(xs,L.restored(kept,a,b)) : S.Value}:
  match kept:
    case True{}: {==}
    case False{}:
      (first,second,gap) = fit
      P.appended(L.call(a,b),xs,Nil{},(first,gap,second,Unit{}))

# The source subtraction faults unless it fits. Keep its test apart
# from the comparison.
def called(+fits: Bool,+xs: List<&2,Nat>,+a: Nat,+b: Nat) -> S.Value:
  S.chain(P.put(S.buffer(xs),L.restore()),+v => S.chain(D.number(v,b),+v => S.chain(P.put(v,[44n]),+v =>
    S.chain(Model.callee1(v,S.checked(fits,S.difference(64n,a,b))),+v =>
      P.run(P.PlainBytes{L.watermarks(),P.PlainNumber{b,P.ClosingBytes{[41n,59n,10n]}}},v)))))

def admitted(+kept: Bool,+fits: Bool,+xs: List<&2,Nat>,+a: Nat,+b: Nat,fit: Masks(a,b),
             ok: T.Active(S.choose(S.bit(kept),S.bit(True{}),S.bit(fits)))) ->
  {S.choose(S.bit(kept),S.buffer(xs),called(fits,xs,a,b)) == P.result(xs,L.restored(kept,a,b)) : S.Value}:
  match kept fits:
    case True{} _: {==}
    case False{} True{}: written(False{},xs,a,b,fit)
    case False{} False{}: match ok:

# The appends of the source before it is known that the difference fits.
def appends(+xs: List<&2,Nat>,+a: Nat,+b: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_le(Z.compare(a,b))),S.buffer(xs),called(S.safe(S.Minus{},63n,a,b),xs,a,b))

# The extracted model and the captured tree are each compared with those
# appends. Comparing them with each other repeats the number writer for
# every later number.
def modelled(+xs: List<&2,Nat>,+live: Nat,+mark: Nat) ->
  {Model.run(xs,live,mark) == appends(xs,B.low(64n,live),B.low(64n,mark)) : S.Value}:
  {==}

# The words are already reduced here, so the reduction is not repeated.
def env(xs: List<&2,Nat>,a: Nat,b: Nat) -> G.Env:
  G.Bind{1n,S.word(b),G.Bind{0n,S.put(0n,S.buffer(xs),S.put(12n,S.word(a),S.blank())),G.EmptyEnv{}}}

# The same program with a wrapping subtraction, which never faults.
def count() -> G.Expr:
  G.Binary{S.WrapSub{64n},G.Member{0n,12n},G.Name{1n}}

def signed() -> G.Expr:
  G.Compute{S.Minus{},False{},G.Member{0n,12n},G.Name{1n}}

def text(+body: G.Expr,+bytes: List<&2,Nat>) -> G.Expr:
  G.Call{1n,G.Let{3n,G.Name{2n},G.Let{4n,G.Literal{bytes},body}}}

def number(+body: G.Expr,+value: G.Expr) -> G.Expr:
  G.Call{2n,G.Let{5n,G.Name{2n},G.Let{6n,value,body}}}

def program(+copy: G.Expr,+digits: G.Expr,+released: G.Expr) -> G.Expr:
  G.Block{G.Let{2n,G.Member{0n,0n},
    G.If{G.Binary{S.SignedLe{},G.Member{0n,12n},G.Name{1n}},G.Block{G.Return{G.Name{2n}}},
      G.Let{2n,text(copy,L.restore()),G.Let{2n,number(digits,G.Name{1n}),
        G.Let{2n,text(copy,[44n]),G.Let{2n,number(digits,released),
          G.Let{2n,text(copy,L.watermarks()),G.Let{2n,number(digits,G.Name{1n}),text(copy,[41n,59n,10n])}}}}}}}}}

def tree() -> G.Expr:
  program(C.body1(),C.body2(),count())

# Both programs expand the loop of the number and nothing else.
def expanded(+released: G.Expr,+inputs: G.Env) -> G.Expr:
  program(G.expand(C.body1(),inputs),G.expand(C.body2(),inputs),released)

def shape(+inputs: G.Env) -> {G.prepare(C.tree(),inputs) == expanded(signed(),inputs) : G.Expr}:
  {==}

def wrapped(+inputs: G.Env) -> {G.prepare(tree(),inputs) == expanded(count(),inputs) : G.Expr}:
  {==}

def kept(+a: Nat,+b: Nat) -> Bool:
  Cmp.is_le(Z.compare(a,b))

def exact(+xs: List<&2,Nat>,+a: Nat,+b: Nat) ->
  {G.eval(tree(),env(xs,a,b),S.Exact{}) == S.choose(S.bit(kept(a,b)),S.buffer(xs),P.run(L.call(a,b),S.buffer(xs))) : S.Value}:
  {==}

def bound(+v: S.Value,+rest: G.Env) -> G.Env:
  G.Bind{2n,v,rest}

# The program with its subtraction set apart. The called bodies stay
# variables, so neither runs twice.
def staged(+copy: G.Expr,+digits: G.Expr,+fits: Bool,+xs: List<&2,Nat>,+a: Nat,+b: Nat) -> S.Value:
  +p : S.Policy = S.Exact{}
  +e0 = bound(S.buffer(xs),env(xs,a,b))
  S.choose(S.bit(kept(a,b)),S.buffer(xs),
    S.chain(G.execute(text(copy,L.restore()),e0,p),+v1 =>
    S.chain(G.execute(number(digits,G.Name{1n}),bound(v1,e0),p),+v2 =>
    S.chain(G.execute(text(copy,[44n]),bound(v2,bound(v1,e0)),p),+v3 =>
    S.chain(S.bind(v3,+w => S.bind(S.checked(fits,S.difference(64n,a,b)),+d =>
        G.execute(digits,G.Bind{6n,d,G.Bind{5n,w,bound(v3,bound(v2,bound(v1,e0)))}},p))),+v4 =>
      G.execute(G.Let{2n,text(copy,L.watermarks()),G.Let{2n,number(digits,G.Name{1n}),text(copy,[41n,59n,10n])}},
        bound(v4,bound(v3,bound(v2,bound(v1,e0)))),p))))))

def fit(+a: Nat,+b: Nat) -> Bool:
  S.safe(S.Minus{},63n,a,b)

def separate(+copy: G.Expr,+digits: G.Expr,+xs: List<&2,Nat>,+a: Nat,+b: Nat) ->
  {G.execute(program(copy,digits,signed()),env(xs,a,b),S.Exact{}) == staged(copy,digits,fit(a,b),xs,a,b) : S.Value}:
  {==}

def wrapping(+copy: G.Expr,+digits: G.Expr,+xs: List<&2,Nat>,+a: Nat,+b: Nat) ->
  {staged(copy,digits,True{},xs,a,b) == G.execute(program(copy,digits,count()),env(xs,a,b),S.Exact{}) : S.Value}:
  {==}

def appends_when(+fits: Bool,+xs: List<&2,Nat>,+a: Nat,+b: Nat) -> S.Value:
  S.choose(S.bit(kept(a,b)),S.buffer(xs),called(fits,xs,a,b))

def split(+fits: Bool,+xs: List<&2,Nat>,+a: Nat,+b: Nat) ->
  {staged(G.expand(C.body1(),env(xs,a,b)),G.expand(C.body2(),env(xs,a,b)),fits,xs,a,b) == appends_when(fits,xs,a,b) : S.Value}:
  match fits:
    case False{}: {==}
    case True{}:
      +inputs = env(xs,a,b)
      +copy = G.expand(C.body1(),inputs)
      +digits = G.expand(C.body2(),inputs)
      +run = G.execute(program(copy,digits,count()),inputs,S.Exact{})
      Equal.trans(S.Value,staged(copy,digits,True{},xs,a,b),run,appends_when(True{},xs,a,b),wrapping(copy,digits,xs,a,b),
        Equal.trans(S.Value,run,G.eval(tree(),inputs,S.Exact{}),appends_when(True{},xs,a,b),
          Equal.sym(S.Value,G.eval(tree(),inputs,S.Exact{}),run,Steps.prepared(tree(),expanded(count(),inputs),inputs,S.Exact{},wrapped(inputs))),
          exact(xs,a,b)))

def reduced(+xs: List<&2,Nat>,+a: Nat,+b: Nat) -> {G.eval(C.tree(),env(xs,a,b),S.Exact{}) == appends(xs,a,b) : S.Value}:
  +inputs = env(xs,a,b)
  +copy = G.expand(C.body1(),inputs)
  +digits = G.expand(C.body2(),inputs)
  +p : S.Policy = S.Exact{}
  +run = G.execute(program(copy,digits,signed()),inputs,p)
  +apart = staged(copy,digits,fit(a,b),xs,a,b)
  Equal.trans(S.Value,G.eval(C.tree(),inputs,p),run,appends(xs,a,b),Steps.prepared(C.tree(),expanded(signed(),inputs),inputs,p,shape(inputs)),
    Equal.trans(S.Value,run,apart,appends(xs,a,b),separate(copy,digits,xs,a,b),split(fit(a,b),xs,a,b)))

def captured(+xs: List<&2,Nat>,+live: Nat,+mark: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,live,mark),S.Exact{}) == appends(xs,B.low(64n,live),B.low(64n,mark)) : S.Value}:
  Steps.moved(C.tree(),env(xs,B.low(64n,live),B.low(64n,mark)),C.inputs(xs,live,mark),S.Exact{},appends(xs,B.low(64n,live),B.low(64n,mark)),
    {==},reduced(xs,B.low(64n,live),B.low(64n,mark)))

def translation(+xs: List<&2,Nat>,+live: Nat,+mark: Nat) ->
  {Model.run(xs,live,mark) == G.eval(C.tree(),C.inputs(xs,live,mark),S.Exact{}) : S.Value}:
  +tree = G.eval(C.tree(),C.inputs(xs,live,mark),S.Exact{})
  +run = appends(xs,B.low(64n,live),B.low(64n,mark))
  Equal.trans(S.Value,Model.run(xs,live,mark),run,tree,modelled(xs,live,mark),Equal.sym(S.Value,tree,run,captured(xs,live,mark)))

def L.emit(xs,live,mark,ok):
  +a = B.low(64n,live)
  +b = B.low(64n,mark)
  +kept = Cmp.is_le(Z.compare(a,b))
  +fits = S.safe(S.Minus{},63n,a,b)
  admitted(kept,fits,xs,a,b,masks(live,mark),T.yes(S.choose(S.bit(kept),S.bit(True{}),S.bit(fits)),ok))

def Safety.total(xs,live,mark,ok):
  +xs = xs
  +live = live
  +mark = mark
  +a = B.low(64n,live)
  +b = B.low(64n,mark)
  (S.Buffer{xs,L.restored(Cmp.is_le(Z.compare(a,b)),a,b)},L.emit(xs,live,mark,ok))

def Safety.satisfiable():
  (Nil{},(0n,(0n,{==})))
