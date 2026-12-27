import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./DiagnosticCode.bend as Q
import ./DiagnosticRows.bend as R
import ./Fragments.bend as E

# Inspect both early guards. A successful branch to the end of the
# outer block still runs the actual frame restoration and final read.
# Supply any answer for the continuation that initializes the rows.
def args(p: Nat,+xs: List<&2,Nat>,q: Nat,+ys: List<&2,Nat>,limit: Nat) -> W.Locals:
  W.SetAt{2n,W.Long{limit},W.SetAt{1n,W.Packed{q,S.count(ys),ys},
    W.SetAt{0n,W.DirectSlice{p,S.count(xs),xs},W.BaseLocals{}}}}

def input(xs: List<&2,Nat>,ys: List<&2,Nat>,limit: Nat) -> G.Env:
  G.Bind{2n,S.word(limit),G.Bind{1n,S.view(ys),G.Bind{0n,S.view(xs),G.EmptyEnv{}}}}

def selected(f: W.Flow,+m: Nat,+rest: S.Value) -> S.Value:
  match f:
    case W.Fork{bit,yes,no}: S.choose(S.bit(bit),selected(yes,m,rest),selected(no,m,rest))
    case W.Jump{0n,ls,st}: W.observe(W.limited_in(Q.restore(),W.Run{ls,W.EmptyStack{},st},m,10n,3120n))
    case W.Run{ls,W.EmptyStack{},st}: rest
    case _: S.Fault{}

def machine(p: Nat,xs: List<&2,Nat>,q: Nat,ys: List<&2,Nat>,limit: Nat,+m: Nat,rest: S.Value) -> S.Value:
  +ls = R.bases(args(p,xs,q,ys,limit))
  selected(W.limited_in(Q.checks(),W.Run{ls,W.EmptyStack{},R.start()},m,10n,3120n),m,rest)

def source(xs: List<&2,Nat>,ys: List<&2,Nat>,limit: Nat,m: Nat,rest: S.Value) -> S.Value:
  G.eval(E.initial(G.Name{19n}),G.Bind{19n,rest,input(xs,ys,limit)},S.Modulo{m})

def le(c: Cmp,answer: S.Value,rest: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_le(c)),rest,answer)

def exits(c: Cmp,+answer: S.Value,+rest: S.Value) ->
  {le(c,answer,rest) == S.choose(S.bit(Cmp.is_gt(c)),answer,rest) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def absolute(sign: Cmp,d: Nat,r: Nat,+limit: Nat,+answer: S.Value,+rest: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),le(Z.compare(d,limit),answer,rest),le(Z.compare(r,limit),answer,rest))

def signed(sign: Cmp,d: Nat,r: Nat,limit: Nat,answer: S.Value,rest: S.Value,m: Nat) -> S.Value:
  +v = S.choose(S.bit(Cmp.is_lt(sign)),S.word(r),S.word(d))
  S.seq(v,S.choose(S.binary(S.SignedGt{},S.Modulo{m},v,S.word(limit)),answer,rest))

def distance(+sign: Cmp,+d: Nat,+r: Nat,+limit: Nat,+answer: S.Value,+rest: S.Value,m: Nat) ->
  {absolute(sign,d,r,limit,answer,rest) == signed(sign,d,r,limit,answer,rest,m) : S.Value}:
  match sign:
    case LT{}: exits(Z.compare(r,limit),answer,rest)
    case EQ{}: exits(Z.compare(d,limit),answer,rest)
    case GT{}: exits(Z.compare(d,limit),answer,rest)

def either(x: Bool,y: Bool,a: Cmp,b: Cmp,+m: Nat) -> S.Value:
  +empty = S.binary(S.Or{},S.Modulo{m},S.bit(x),S.bit(y))
  +left = S.binary(S.Or{},S.Modulo{m},empty,S.bit(Cmp.is_gt(a)))
  S.binary(S.Or{},S.Modulo{m},left,S.bit(Cmp.is_gt(b)))

def checks(x: Bool,y: Bool,a: Cmp,b: Cmp,+answer: S.Value,rest: S.Value) -> S.Value:
  +next = S.choose(S.bit(Cmp.is_gt(a)),answer,le(b,answer,rest))
  S.choose(S.bit(x),answer,S.choose(S.bit(y),answer,next))

def lengths(+x: Bool,+y: Bool,+a: Cmp,+b: Cmp,+answer: S.Value,+rest: S.Value,m: Nat) ->
  {checks(x,y,a,b,answer,rest) == S.choose(either(x,y,a,b,m),answer,rest) : S.Value}:
  match x y a:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} GT{}: {==}
    case False{} False{} LT{}: exits(b,answer,rest)
    case False{} False{} EQ{}: exits(b,answer,rest)

def guards(p: Nat,+xs: List<&2,Nat>,q: Nat,+ys: List<&2,Nat>,+limit: Nat,+m: Nat,+rest: S.Value) ->
  {machine(p,xs,q,ys,limit,m,rest) == source(xs,ys,limit,m,rest) : S.Value}:
  +a = S.count(xs)
  +b = S.count(ys)
  +d = S.difference(64n,a,b)
  +r = S.difference(64n,0n,d)
  +sign = Z.compare(d,0n)
  +answer = S.word(S.sum(64n,limit,1n))
  +zero = Nat.is_eq(a,0n)
  +empty = Nat.is_eq(b,0n)
  +left = Z.compare(a,64n)
  +right = Z.compare(b,64n)
  %Equal.sym(S.Value,absolute(sign,d,r,limit,answer,rest),signed(sign,d,r,limit,answer,rest,m),
    distance(sign,d,r,limit,answer,rest,m)) :
    {checks(zero,empty,left,right,answer,_) == source(xs,ys,limit,m,rest) : S.Value}
  lengths(zero,empty,left,right,answer,signed(sign,d,r,limit,answer,rest,m),m)
