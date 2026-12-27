import Base
import ./FlatScanField.bend as A
import ./FlatScanArmMode.bend as P
import ./Goose.bend as G
import ./Model.bend as M
import ./Semantics.bend as S
import ./TailRule.bend as K

# The image and fixed-storage results are inverted before the guard
# chooses its next query. Width zero reaches the frame comparison.
def guard(+n: Nat,code: G.Expr,body: G.Expr) -> G.Expr:
  G.Let{n,G.Share{code},G.Let{0n,G.Second{G.Name{n}},body}}

def negate(+n: Nat,code: G.Expr) -> G.Expr:
  guard(n,code,G.Pair{G.Not{G.First{G.Name{n}}},G.Name{0n}})

def done(b: Bool) -> G.Expr:
  G.Pair{G.Boolean{b},G.Name{0n}}

def compare(frame: G.Expr) -> G.Expr:
  guard(191n,frame,G.Pair{G.Binary{S.Ne{},G.First{G.Name{191n}},
    G.Column{G.Member{0n,5n},G.Pair{A.column(5n,34n,1n),G.Integer{7n}}}},G.Name{0n}})

def nonzero(width: G.Expr) -> G.Expr:
  guard(88n,width,G.Pair{G.Binary{S.Ne{},G.First{G.Name{88n}},G.Integer{0n}},G.Name{0n}})

def sized(fixed: G.Expr,width: G.Expr,frame: G.Expr) -> G.Expr:
  guard(89n,guard(70n,negate(69n,fixed),G.If{G.First{G.Name{70n}},done(True{}),nonzero(width)}),
    G.If{G.First{G.Name{89n}},done(True{}),compare(frame)})

def body(image: G.Expr,fixed: G.Expr,width: G.Expr,frame: G.Expr) -> G.Expr:
  guard(192n,guard(51n,negate(50n,image),G.If{G.First{G.Name{51n}},sized(fixed,width,frame),done(False{})}),
    G.If{G.First{G.Name{192n}},G.Let{32n,G.Boolean{False{}},A.reply(True{})},G.Let{31n,G.Boolean{True{}},A.reply(False{})}})

# Project the four subexpressions without duplicating long patterns
# for numeric slot names. The shape equality below checks every let,
# including its exact slot and the new binding for the receiver.
def shared(expr: G.Expr) -> G.Expr:
  match expr:
    case G.Let{_,G.Share{x},_}: x
    case _: G.Abort{}

def yes(expr: G.Expr) -> G.Expr:
  match expr:
    case G.Let{_,_,G.Let{_,_,G.If{_,x,_}}}: x
    case _: G.Abort{}

def no(expr: G.Expr) -> G.Expr:
  match expr:
    case G.Let{_,_,G.Let{_,_,G.If{_,_,x}}}: x
    case _: G.Abort{}

def image(expr: G.Expr) -> G.Expr:
  shared(shared(shared(expr)))

def fixed(expr: G.Expr) -> G.Expr:
  shared(shared(shared(yes(shared(expr)))))

def width(expr: G.Expr) -> G.Expr:
  shared(no(shared(yes(shared(expr)))))

def frame(expr: G.Expr) -> G.Expr:
  shared(no(yes(shared(expr))))

def shape(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  {P.code(xs,ys,id) ==
   body(image(P.code(xs,ys,id)),fixed(P.code(xs,ys,id)),
        width(P.code(xs,ys,id)),frame(P.code(xs,ys,id))) : G.Expr}:
  {==}

# The lowered program threads the record explicitly. In the captured
# program the binding for slot zero shadows the preceding record.
def renew(e: G.Env,n: Nat,v: S.Value,w: S.Value) -> G.Env:
  G.Bind{0n,w,G.Bind{n,v,e}}

def first(s: Bool,x: G.Expr,p: S.Policy,e: G.Env,+r: S.Value,k: Nat) -> S.Value:
  match s:
    case True{}: G.execute(x,e,p)
    case False{}: M.callee2(r,A.element(r,S.word(k)))

def second(s: Bool,x: G.Expr,p: S.Policy,e: G.Env,+r: S.Value,k: Nat) -> S.Value:
  match s:
    case True{}: G.execute(x,e,p)
    case False{}: M.callee3(r,A.element(r,S.word(k)))

def third(s: Bool,x: G.Expr,p: S.Policy,e: G.Env,+r: S.Value,k: Nat) -> S.Value:
  match s:
    case True{}: G.execute(x,e,p)
    case False{}: M.callee4(r,A.element(r,S.word(k)))

def fourth(s: Bool,x: G.Expr,p: S.Policy,e: G.Env,+r: S.Value,k: Nat) -> S.Value:
  match s:
    case True{}: G.execute(x,e,p)
    case False{}: M.callee5(r,A.element(r,S.word(k)))

def last(+k: Nat,v: S.Value) -> S.Value:
  S.chain(v,+u => S.bind(S.second(u),+w => A.pair(
    S.binary(S.Ne{},S.Exact{},S.first(u),A.read(w,5n,A.element(w,S.word(k)),7n)),w)))

def wide(v: S.Value) -> S.Value:
  S.chain(v,+u => S.bind(S.second(u),+w => A.pair(S.binary(S.Ne{},S.Exact{},S.first(u),S.word(0n)),w)))

def after_fixed(+s: Bool,+wd: G.Expr,+p: S.Policy,+e: G.Env,+k: Nat,incoming: S.Value) -> S.Value:
  S.chain(A.change(incoming),+v => S.bind(S.second(v),+w =>
    S.choose(S.first(v),A.pair(S.bit(True{}),w),wide(third(s,wd,p,renew(e,70n,v,w),w,k)))))

def storage(+s: Bool,fx: G.Expr,+wd: G.Expr,+p: S.Policy,+e: G.Env,r: S.Value,+k: Nat) -> S.Value:
  after_fixed(s,wd,p,e,k,second(s,fx,p,e,r,k))

def after_size(+s: Bool,+fr: G.Expr,+p: S.Policy,+e: G.Env,+k: Nat,incoming: S.Value) -> S.Value:
  S.chain(incoming,+v => S.bind(S.second(v),+w =>
    S.choose(S.first(v),A.pair(S.bit(True{}),w),last(k,fourth(s,fr,p,renew(e,89n,v,w),w,k)))))

def backing(+s: Bool,fx: G.Expr,wd: G.Expr,+fr: G.Expr,+p: S.Policy,+e: G.Env,r: S.Value,+k: Nat) -> S.Value:
  after_size(s,fr,p,e,k,storage(s,fx,wd,p,e,r,k))

def after_image(+s: Bool,+fx: G.Expr,+wd: G.Expr,+fr: G.Expr,+p: S.Policy,+e: G.Env,+k: Nat,incoming: S.Value) -> S.Value:
  S.chain(A.change(incoming),+v => S.bind(S.second(v),+w =>
    S.choose(S.first(v),backing(s,fx,wd,fr,p,renew(e,51n,v,w),w,k),A.pair(S.bit(False{}),w))))

def failed(+s: Bool,im: G.Expr,+fx: G.Expr,+wd: G.Expr,+fr: G.Expr,+p: S.Policy,+e: G.Env,r: S.Value,+k: Nat) -> S.Value:
  after_image(s,fx,wd,fr,p,e,k,first(s,im,p,e,r,k))

def answer(+s: Bool,+next: Nat,+b: Bool,v: S.Value) -> S.Value:
  S.chain(v,+u => S.bind(S.second(u),+w => S.choose(S.first(u),
    A.answer(s,w,S.word(next),b,True{}),A.answer(s,w,S.word(next),True{},False{}))))

def expand(+s: Bool,+im: G.Expr,+fx: G.Expr,+wd: G.Expr,+fr: G.Expr,+p: S.Policy,+e: G.Env,+r: S.Value,
           +j: Nat,+b: Bool,+id: Nat,+next: Nat,+k: Nat) ->
  {A.branch(s,body(im,fx,wd,fr),p,e,r,j,b,S.word(id),S.word(next),S.word(k)) ==
   answer(s,next,b,failed(s,im,fx,wd,fr,p,A.env(e,r,j,b,S.word(id),S.word(next),S.word(k)),r,k)) : S.Value}:
  match s p:
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} _: {==}
