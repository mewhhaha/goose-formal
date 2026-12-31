import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./DiagnosticCode.bend as Q
import ./DiagnosticRows.bend as R
import ./DiagnosticSource.bend as A
import ./DiagnosticGuards.bend as G
import ./TripInitial.bend as I
import ./Modular.bend as M

# Give the dispatcher one concrete instruction after the two guards.
# It can now forward both continuations of a fork without unfolding
# any of the stores that initialize the first array.
def resume(tail:W.Code) -> W.Code:
  W.Step{W.Get{23n},tail}

def original(tail:W.Code) -> W.Code:
  R.before(T.prefix(),R.before(Q.bases(),W.Block{R.before(Q.checks(),resume(tail)),Q.restore()}))

def route(+tail:W.Code,p:Nat,xs:List<&2,Nat>,q:Nat,ys:List<&2,Nat>,limit:Nat,m:Nat) -> S.Value:
  +ls = G.args(p,xs,q,ys,limit)
  +start : W.Flow = W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}
  W.observe(W.looped_within(original(tail),start,m,3120n))

def later(tail:W.Code,ls:W.Locals,+m:Nat) -> S.Value:
  +raw = W.looped_within(resume(tail),I.initial(ls),m,3120n)
  W.observe(W.looped_within(Q.restore(),W.leave(raw),m,3120n))

def environment(p:Nat,+xs:List<&2,Nat>,q:Nat,+ys:List<&2,Nat>,limit:Nat,d:Nat) -> W.Locals:
  +ls = R.bases(G.args(p,xs,q,ys,limit))
  W.SetAt{6n,W.Long{d},W.SetAt{5n,W.Long{S.count(ys)},W.SetAt{4n,W.Long{S.count(xs)},ls}}}

# The negative branch writes slot 6 again. It changes no argument
# and does not affect the address of any of the three rows.
def negated(ls:W.Locals,r:Nat) -> W.Locals: W.SetAt{6n,W.Long{r},ls}

def over(limit:Nat) -> S.Value: S.word(S.sum(64n,limit,1n))

def passed(sign:Cmp,d:Nat,r:Nat,+limit:Nat,+yes:S.Value,+no:S.Value) -> S.Value:
  +answer = over(limit)
  S.choose(S.bit(Cmp.is_ge(sign)),G.le(Z.compare(d,limit),answer,yes),G.le(Z.compare(r,limit),answer,no))

def charged(+tail:W.Code,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+m:Nat,+d:Nat,+r:Nat) -> S.Value:
  +ls = environment(p,xs,q,ys,limit,d)
  passed(Z.compare(d,0n),d,r,limit,later(tail,ls,m),later(tail,negated(ls,r),m))

def lengths(+xs:List<&2,Nat>,+ys:List<&2,Nat>,limit:Nat,rest:S.Value) -> S.Value:
  +a = S.count(xs)
  +b = S.count(ys)
  G.checks(Nat.is_eq(a,0n),Nat.is_eq(b,0n),Z.compare(a,64n),Z.compare(b,64n),over(limit),rest)

def machine(+tail:W.Code,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+m:Nat) ->
  {route(tail,p,xs,q,ys,limit,m) ==
   lengths(xs,ys,limit,charged(tail,p,xs,q,ys,limit,m,S.difference(64n,S.count(xs),S.count(ys)),
           S.difference(64n,0n,S.difference(64n,S.count(xs),S.count(ys))))) : S.Value}:
  {==}

def rows(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,d:S.Value,m:Nat) -> S.Value:
  +zero = A.table(W.AllZero{})
  M.loop0_3(m,S.allowed(64n,S.word(limit)),S.view(xs),S.view(ys),S.word(limit),
            S.word(S.count(xs)),S.word(S.count(ys)),d,zero,zero,zero,S.word(0n),S.word(S.sum(64n,S.count(ys),1n)))

def check(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+m:Nat,v:S.Value) -> S.Value:
  S.bind(v,+d => S.choose(S.binary(S.SignedGt{},S.Modulo{m},d,S.word(limit)),over(limit),rows(xs,ys,limit,d,m)))

def normalized(xs:List<&2,Nat>,ys:List<&2,Nat>,limit:Nat,m:Nat,sign:Cmp,d:Nat,r:Nat) -> S.Value:
  check(xs,ys,limit,m,S.choose(S.bit(Cmp.is_lt(sign)),S.word(r),S.word(d)))

def source(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+m:Nat,rest:S.Value) -> S.Value:
  +a = S.count(xs)
  +b = S.count(ys)
  S.choose(G.either(Nat.is_eq(a,0n),Nat.is_eq(b,0n),Z.compare(a,64n),Z.compare(b,64n),m),over(limit),rest)

def projection(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+m:Nat) ->
  {source(xs,ys,limit,m,normalized(xs,ys,limit,m,Z.compare(S.difference(64n,S.count(xs),S.count(ys)),0n),
          S.difference(64n,S.count(xs),S.count(ys)),S.difference(64n,0n,S.difference(64n,S.count(xs),S.count(ys))))) ==
   M.fn89472(m,S.view(xs),S.view(ys),S.word(limit)) : S.Value}:
  {==}

def branch(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+m:Nat,sign:Cmp,+d:Nat,+r:Nat,+a:S.Value,+b:S.Value,
           pos:{a == rows(xs,ys,limit,S.word(d),m) : S.Value},neg:{b == rows(xs,ys,limit,S.word(r),m) : S.Value}) ->
  {passed(sign,d,r,limit,a,b) == normalized(xs,ys,limit,m,sign,d,r) : S.Value}:
  match sign:
    case LT{}:
      %Equal.sym(S.Value,b,rows(xs,ys,limit,S.word(r),m),neg) :
        {G.le(Z.compare(r,limit),over(limit),_) == check(xs,ys,limit,m,S.word(r)) : S.Value}
      G.exits(Z.compare(r,limit),over(limit),rows(xs,ys,limit,S.word(r),m))
    case EQ{}:
      %Equal.sym(S.Value,a,rows(xs,ys,limit,S.word(d),m),pos) :
        {G.le(Z.compare(d,limit),over(limit),_) == check(xs,ys,limit,m,S.word(d)) : S.Value}
      G.exits(Z.compare(d,limit),over(limit),rows(xs,ys,limit,S.word(d),m))
    case GT{}:
      %Equal.sym(S.Value,a,rows(xs,ys,limit,S.word(d),m),pos) :
        {G.le(Z.compare(d,limit),over(limit),_) == check(xs,ys,limit,m,S.word(d)) : S.Value}
      G.exits(Z.compare(d,limit),over(limit),rows(xs,ys,limit,S.word(d),m))

def together(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+m:Nat,+a:S.Value,+b:S.Value,
             ok:{a == b : S.Value}) ->
  {lengths(xs,ys,limit,a) == source(xs,ys,limit,m,b) : S.Value}:
  +i = S.count(xs)
  +j = S.count(ys)
  %Equal.sym(S.Value,a,b,ok) : {lengths(xs,ys,limit,_) == source(xs,ys,limit,m,b) : S.Value}
  G.lengths(Nat.is_eq(i,0n),Nat.is_eq(j,0n),Z.compare(i,64n),Z.compare(j,64n),over(limit),b,m)

def reduce(+tail:W.Code,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+m:Nat,
           positive:@+d:Nat ->
             {later(tail,environment(p,xs,q,ys,limit,d),m) == rows(xs,ys,limit,S.word(d),m) : S.Value},
           negative:@+d:Nat -> @+r:Nat ->
             {later(tail,negated(environment(p,xs,q,ys,limit,d),r),m) == rows(xs,ys,limit,S.word(r),m) : S.Value}) ->
  {route(tail,p,xs,q,ys,limit,m) == M.fn89472(m,S.view(xs),S.view(ys),S.word(limit)) : S.Value}:
  +d = S.difference(64n,S.count(xs),S.count(ys))
  +r = S.difference(64n,0n,d)
  +ls = environment(p,xs,q,ys,limit,d)
  +a = charged(tail,p,xs,q,ys,limit,m,d,r)
  +b = normalized(xs,ys,limit,m,Z.compare(d,0n),d,r)
  %Equal.sym(S.Value,route(tail,p,xs,q,ys,limit,m),lengths(xs,ys,limit,a),machine(tail,p,xs,q,ys,limit,m)) :
    {_ == M.fn89472(m,S.view(xs),S.view(ys),S.word(limit)) : S.Value}
  %projection(xs,ys,limit,m) : {lengths(xs,ys,limit,a) == _ : S.Value}
  together(xs,ys,limit,m,a,b,
    branch(xs,ys,limit,m,Z.compare(d,0n),d,r,later(tail,ls,m),later(tail,negated(ls,r),m),positive(d),negative(d,r)))
