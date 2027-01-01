import Base
import ./Bits.bend as B
import ./BitCarry.bend as A
import ./BitModel.bend as V
import ./BitRounds.bend as T
import ./Capture.bend as C
import ./CarryRounds.bend as Q
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z

def names(a: Nat,b: Nat,x: Nat,y: Nat,r: Nat,t: G.Env) -> G.Env:
  G.Bind{4n,S.word(r),G.Bind{3n,S.word(y),G.Bind{2n,S.word(x),G.Bind{1n,S.word(b),G.Bind{0n,S.word(a),t}}}}}

def frame(+r: Nat,+x: Nat,t: G.Env) -> G.Env:
  G.Bind{8n,S.word(x),G.Bind{7n,S.word(r),G.Bind{6n,S.word(x),G.Bind{5n,S.word(r),t}}}}

# Loop preparation resolves the inner recurrence under its own
# parameter lets. It cannot consume one of the outer loop's visits.
def inline(n: Nat) -> G.Expr:
  G.Call{1n,G.Let{5n,G.Name{4n},G.Let{6n,G.Name{2n},G.Block{
    G.Let{7n,G.Name{5n},G.Let{8n,G.Name{6n},
    G.Let{5n,G.Name{5n},G.Let{6n,G.Name{6n},G.Let{7n,G.Name{7n},G.Let{8n,G.Name{8n},
    G.Expanded{G.descend(n,0n,A.body())}}}}}}}}}}}

def sum(n: Nat,a: Nat,b: Nat,x: Nat,y: Nat,r: Nat,t: G.Env,p: S.Policy) -> S.Value:
  G.execute(inline(n),names(a,b,x,y,r,t),p)

def called(+n: Nat,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+r: Nat,+t: G.Env,+p: S.Policy) ->
  {sum(n,a,b,x,y,r,t,p) == Q.run(n,r,x) : S.Value}:
  A.source(n,r,x,r,x,frame(r,x,names(a,b,x,y,r,t)),p)

def added(+k: Nat,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+r: Nat,+t: G.Env,+p: S.Policy,limit: {k == 65n : Nat},fx: Z.Below(x,Z.weight(64n)),fr: Z.Below(r,Z.weight(64n))) ->
  {sum(k,a,b,x,y,r,t,p) == S.word(S.sum(64n,r,x)) : S.Value}:
  Equal.trans(S.Value,sum(k,a,b,x,y,r,t,p),Q.run(k,r,x),S.word(S.sum(64n,r,x)),
    called(k,a,b,x,y,r,t,p),
    %Equal.sym(Nat,k,65n,limit) : {Q.run(_,r,x) == S.word(S.sum(64n,r,x)) : S.Value}
    A.ordinary(r,x,fr,fx))

def advance() -> G.Expr:
  G.Let{2n,G.Binary{S.ShiftLeft{64n},G.Name{2n},G.Integer{1n}},
    G.Let{3n,G.Shr{G.Name{3n},G.Integer{1n}},
      G.Let{0n,G.Name{0n},G.Let{1n,G.Name{1n},G.Let{2n,G.Name{2n},
      G.Let{3n,G.Name{3n},G.Let{4n,G.Name{4n},G.Recur{}}}}}}}}

def body(k: Nat) -> G.Expr:
  G.If{G.Binary{S.Ne{},G.Name{3n},G.Integer{0n}},
    G.If{G.Binary{S.Ne{},G.Binary{S.BitAnd{64n},G.Name{3n},G.Integer{1n}},G.Integer{0n}},
      G.Let{4n,inline(k),advance()},advance()},
    G.Return{G.Name{4n}}}

def loop(n: Nat,k: Nat,a: Nat,b: Nat,x: Nat,y: Nat,r: Nat,t: G.Env,p: S.Policy) -> S.Value:
  G.execute(G.descend(n,0n,body(k)),names(a,b,x,y,r,t),p)

def rest(x: Nat,y: Nat,t: G.Env) -> G.Env:
  G.Bind{3n,S.word(y),G.Bind{2n,S.word(x),t}}

# The caller stores the result over the first argument of the inline
# call. Keep the continuation under chain until that value is known.
def after(n: Nat,k: Nat,t: G.Env,p: S.Policy,v: S.Value) -> S.Value:
  S.chain(v,+r => G.execute(G.plug(advance(),0n,G.descend(n,0n,body(k))),G.Bind{4n,r,t},p))

def evaluated(n: Nat,+k: Nat,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+r: Nat,+t: G.Env,+p: S.Policy,
              +limit: {k == 65n : Nat},fx: Z.Below(x,Z.weight(64n)),fr: Z.Below(r,Z.weight(64n)) & Z.Below(r,Z.weight(64n))) ->
  {loop(n,k,a,b,x,y,r,t,p) == T.run(n,x,y,r) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      (here,later) = fr
      +u = S.sum(64n,r,x)
      +v = sum(k,a,b,x,y,r,t,p)
      +d = Z.twice(x)
      +z = S.bits64(d)
      +h = B.half(y)
      +env = names(a,b,x,y,r,t)
      +plain = rest(z,h,env)
      +full = rest(z,h,G.Bind{4n,S.word(u),env})
      T.next(j,x,y,r,after(j,k,env,p,v),loop(j,k,a,b,z,h,r,plain,p),
        %Equal.sym(S.Value,v,S.word(u),added(k,a,b,x,y,r,t,p,limit,fx,here)) :
          {after(j,k,env,p,_) == T.run(j,z,h,u) : S.Value}
        evaluated(j,k,a,b,z,h,u,full,p,limit,V.fits(d),V.both(u,T.sum_fits(64n,r,x))),
        evaluated(j,k,a,b,z,h,r,plain,p,limit,V.fits(d),V.both(r,later)))

def start(+a: Nat,+b: Nat,+p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(a,b),p) == T.run(65n,S.bits64(a),S.bits64(b),0n) : S.Value}:
  +x = S.bits64(a)
  +y = S.bits64(b)
  +n = S.after_known(x,65n)
  %A.count(x,65n) : {G.eval(C.tree(),C.inputs(a,b),p) == T.run(_,x,y,0n) : S.Value}
  evaluated(n,65n,x,y,x,y,0n,names(x,y,x,y,0n,G.EmptyEnv{}),p,{==},V.fits(a),(Unit{},Unit{}))
