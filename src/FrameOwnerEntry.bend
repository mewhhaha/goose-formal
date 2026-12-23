import Base
import ./Bounds.bend as A
import ./ByteBound.bend as B
import ./ByteClass.bend as D
import ./ByteTests.bend as T
import ./FrameOwner.bend as M
import ./FrameOwnerCall.bend as Q
import ./FrameOwnerSafety.bend as F
import ./Goose.bend as G
import ./Requires.bend as R
import ./Revision.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z

# The entry condition walks the same chain, on the tables as they are
# before the first call.
def part(t: G.Expr,k: Nat) -> G.Expr:
  match t:
    case G.Walk{r,u,v,test,stop,found,step,finish}:
      match k:
        case 0n: test
        case 1n: stop
        case 2n: found
        case 3n: step
        case _: finish
    case _: G.Abort{}

def loop(n: Nat) -> G.Expr:
  +t = R.entry()
  G.walk(n,1n,part(t,0n),part(t,1n),part(t,2n),part(t,3n),part(t,4n))

def seen(k: Nat,r: S.Value,v: S.Value) -> S.Value:
  G.execute(part(R.entry(),k),G.Bind{1n,v,G.Bind{0n,r,G.EmptyEnv{}}},S.Exact{})

def round(+r: S.Value,+v: S.Value,next: @+v:S.Value -> S.Value) -> S.Value:
  S.choose(seen(0n,r,v),S.choose(seen(1n,r,v),S.bit(False{}),S.bind(seen(3n,r,v),next)),S.bit(True{}))

def test(+sign: Cmp,+size: Cmp,+here: Bool,+kind: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(sign)),S.binary(S.And{},S.Exact{},S.bit(Cmp.is_lt(size)),
    S.binary(S.Eq{},S.Exact{},S.within(here,S.word(kind)),S.word(8n))))

def same(+sign: Cmp,+size: Cmp,+here: Bool,+kind: Nat) ->
  {test(sign,size,here,kind) == S.binary(S.Eq{},S.Exact{},
    S.choose(S.choose(S.bit(Cmp.is_lt(sign)),S.bit(True{}),S.bit(Cmp.is_ge(size))),S.word(0n),S.within(here,S.word(kind))),S.word(8n)) : S.Value}:
  match sign size here:
    case LT{} _ _: {==}
    case EQ{} LT{} True{}: {==}
    case EQ{} LT{} False{}: {==}
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} LT{} True{}: {==}
    case GT{} LT{} False{}: {==}
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}

def tested(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) ->
  {seen(0n,Q.input(xs,ys),S.word(j)) == S.bit(F.record(ys,j)) : S.Value}:
  +n = S.rows(ys)
  Equal.trans(S.Value,seen(0n,Q.input(xs,ys),S.word(j)),M.record(ys,j),S.bit(F.record(ys,j)),
    same(Z.compare(j,0n),Z.compare(j,n),Nat.is_lt(j,n),D.cell(ys,j,0n)),F.recorded(ys,j))

# The requirement of the call is one bit, also when it does not hold.
def live(+neg: Bool,+below: Bool,+path: Bool) ->
  {S.binary(S.And{},S.Exact{},S.choose(S.bit(neg),S.bit(True{}),S.bit(below)),S.bit(path)) ==
   S.bit(Bool.and(Bool.or(neg,below),path)) : S.Value}:
  match neg below:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def bits(+early: Bool,+here: Bool,+safe: Bool,+d: Nat,+first: Nat,+xs: List<&2,List<&2,Nat>>) ->
  {B.condition(early,here,safe,d,first,xs) ==
   S.bit(Bool.or(early,Bool.and(here,Bool.and(safe,Bool.and(B.decl(d,S.rows(xs)),B.path(xs,first)))))) : S.Value}:
  match early here safe:
    case True{} _ _: {==}
    case False{} False{} _: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: live(Cmp.is_lt(Z.compare(d,0n)),Nat.is_lt(d,S.rows(xs)),B.path(xs,first))

def bounds(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) -> Bool:
  F.bounds(xs,j,S.rows(ys),D.cell(ys,j,3n),D.cell(ys,j,4n))

def stop(allowed: S.Value,+here: Bool,+t: Nat,n: Nat) -> S.Value:
  +at = S.within(here,S.word(t))
  S.invert(S.binary(S.And{},S.Exact{},allowed,S.binary(S.Or{},S.Exact{},
    S.binary(S.SignedLt{},S.Exact{},at,S.word(0n)),S.binary(S.Lt{},S.Exact{},at,S.word(n)))))

def step(+xs: List<&2,List<&2,Nat>>,+here: Bool,+t: Nat) -> S.Value:
  +at = S.within(here,S.word(t))
  S.choose(S.binary(S.SignedLt{},S.Exact{},at,S.word(0n)),at,S.widen32(T.fetch(S.table(xs),at,10n)))

def decided(-P: Type,+e: Bool,+neg: Bool,+at: Bool,+t: Nat,+c: Nat,-next: @+v:S.Value -> S.Value,
            ok: {S.choose(S.invert(S.binary(S.And{},S.Exact{},S.bit(e),S.choose(S.bit(neg),S.bit(True{}),S.bit(at)))),S.bit(False{}),
              S.bind(S.choose(S.bit(neg),S.word(t),S.widen32(S.within(at,S.word(c)))),next)) == S.bit(True{}) : S.Value},
            leaf: {e == True{} : Bool} -> {neg == True{} : Bool} -> P,
            more: {e == True{} : Bool} -> {at == True{} : Bool} -> {next(S.word(S.link(True{},c))) == S.bit(True{}) : S.Value} -> P) -> P:
  match e neg at:
    case False{} _ _: F.impossible(P,E.bound(False{},ok))
    case True{} True{} _: leaf({==},{==})
    case True{} False{} False{}: F.impossible(P,E.bound(False{},ok))
    case True{} False{} True{}: more({==},{==},ok)

def followed(-P: Type,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,-next: @+v:S.Value -> S.Value,
             here: {Nat.is_lt(j,S.rows(ys)) == True{} : Bool},
             ok: {S.choose(seen(1n,Q.input(xs,ys),S.word(j)),S.bit(False{}),S.bind(seen(3n,Q.input(xs,ys),S.word(j)),next)) == S.bit(True{}) : S.Value},
             leaf: {bounds(xs,ys,j) == True{} : Bool} -> {Cmp.is_lt(Z.compare(M.tail(ys,j),0n)) == True{} : Bool} -> P,
             more: {bounds(xs,ys,j) == True{} : Bool} -> {Nat.is_lt(M.tail(ys,j),S.rows(xs)) == True{} : Bool} ->
               {next(S.word(M.after(xs,ys,j))) == S.bit(True{}) : S.Value} -> P) -> P:
  +t = M.tail(ys,j)
  +n = S.rows(xs)
  +a : {S.choose(stop(B.allowed(xs,ys,j),Nat.is_lt(j,S.rows(ys)),t,n),S.bit(False{}),
      S.bind(step(xs,Nat.is_lt(j,S.rows(ys)),t),next)) == S.bit(True{}) : S.Value} = ok
  +b : {S.choose(stop(B.allowed(xs,ys,j),True{},t,n),S.bit(False{}),S.bind(step(xs,True{},t),next)) == S.bit(True{}) : S.Value} =
    %here : {S.choose(stop(B.allowed(xs,ys,j),_,t,n),S.bit(False{}),S.bind(step(xs,_,t),next)) == S.bit(True{}) : S.Value} a
  c : {S.choose(stop(S.bit(bounds(xs,ys,j)),True{},t,n),S.bit(False{}),S.bind(step(xs,True{},t),next)) == S.bit(True{}) : S.Value} =
    %bits(D.early(j),Nat.is_lt(j,S.rows(ys)),S.safe(S.Plus{},63n,j,1n),D.cell(ys,j,3n),D.cell(ys,j,4n),xs) :
      {S.choose(stop(_,True{},t,n),S.bit(False{}),S.bind(step(xs,True{},t),next)) == S.bit(True{}) : S.Value} b
  decided(P,bounds(xs,ys,j),Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,n),t,D.cell(xs,t,10n),next,c,leaf,more)

def off(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,rec: {F.record(ys,j) == False{} : Bool}) ->
  {F.ready(1n+k,xs,ys,j) == True{} : Bool}:
  +t = M.tail(ys,j)
  %Equal.sym(Bool,F.record(ys,j),False{},rec) :
    {Bool.or(Bool.not(_),Bool.and(bounds(xs,ys,j),Bool.or(Cmp.is_lt(Z.compare(t,0n)),
      Bool.and(Nat.is_lt(t,S.rows(xs)),F.ready(k,xs,ys,M.after(xs,ys,j)))))) == True{} : Bool}
  {==}

def settled(+b: Bool) -> {Bool.or(Bool.not(b),True{}) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def on(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,
       e: {bounds(xs,ys,j) == True{} : Bool},
       tail: {Bool.or(Cmp.is_lt(Z.compare(M.tail(ys,j),0n)),Bool.and(Nat.is_lt(M.tail(ys,j),S.rows(xs)),
         F.ready(k,xs,ys,M.after(xs,ys,j)))) == True{} : Bool}) ->
  {F.ready(1n+k,xs,ys,j) == True{} : Bool}:
  +t = M.tail(ys,j)
  %Equal.sym(Bool,bounds(xs,ys,j),True{},e) :
    {Bool.or(Bool.not(F.record(ys,j)),Bool.and(_,Bool.or(Cmp.is_lt(Z.compare(t,0n)),
      Bool.and(Nat.is_lt(t,S.rows(xs)),F.ready(k,xs,ys,M.after(xs,ys,j)))))) == True{} : Bool}
  %Equal.sym(Bool,Bool.or(Cmp.is_lt(Z.compare(t,0n)),Bool.and(Nat.is_lt(t,S.rows(xs)),F.ready(k,xs,ys,M.after(xs,ys,j)))),True{},tail) :
    {Bool.or(Bool.not(F.record(ys,j)),_) == True{} : Bool}
  settled(F.record(ys,j))

def either(+a: Bool,+b: Bool,+c: Bool,x: {b == True{} : Bool},y: {c == True{} : Bool}) -> {Bool.or(a,Bool.and(b,c)) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}:
      %Equal.sym(Bool,b,True{},x) : {Bool.and(_,c) == True{} : Bool}
      y

def first(+a: Bool,+b: Bool,x: {a == True{} : Bool}) -> {Bool.or(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},x) : {Bool.or(_,b) == True{} : Bool}
  {==}

def admitted(+r: Bool,-P: Type,-v: S.Value,ok: {S.choose(S.bit(r),v,S.bit(True{})) == S.bit(True{}) : S.Value},
             no: {r == False{} : Bool} -> P,yes: {r == True{} : Bool} -> {v == S.bit(True{}) : S.Value} -> P) -> P:
  match r:
    case True{}: yes({==},ok)
    case False{}: no({==})

def Flagged(v: S.Value) -> Type:
  match v:
    case S.Fault{}: Unit
    case S.Good{_}: Empty

def faulted(ok: {S.Fault{} == S.bit(True{}) : S.Value}) -> {False{} == True{} : Bool}:
  F.never({False{} == True{} : Bool},%ok : Flagged(_) Unit{})

def walk(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+env: G.Env,
         +rec: {G.lookup(env,0n) == Q.input(xs,ys) : S.Value},+key: {G.lookup(env,1n) == S.word(j) : S.Value},
         ok: {G.execute(loop(n),env,S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {F.ready(n,xs,ys,j) == True{} : Bool}:
  match n:
    case 0n: F.impossible({False{} == True{} : Bool},faulted(ok))
    case 1n+ +k:
      +t = M.tail(ys,j)
      +r = Q.input(xs,ys)
      +a : {round(G.lookup(env,0n),G.lookup(env,1n),+w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{})) == S.bit(True{}) : S.Value} = ok
      +b : {round(r,S.word(j),+w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{})) == S.bit(True{}) : S.Value} =
        %rec : {round(_,S.word(j),+w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{})) == S.bit(True{}) : S.Value}
        %key : {round(G.lookup(env,0n),_,+w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{})) == S.bit(True{}) : S.Value} a
      +body = S.choose(seen(1n,r,S.word(j)),S.bit(False{}),
        S.bind(seen(3n,r,S.word(j)),+w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{})))
      c : {S.choose(S.bit(F.record(ys,j)),body,S.bit(True{})) == S.bit(True{}) : S.Value} =
        %tested(xs,ys,j) : {S.choose(_,body,S.bit(True{})) == S.bit(True{}) : S.Value} b
      admitted(F.record(ys,j),{F.ready(1n+k,xs,ys,j) == True{} : Bool},body,c,
        no => off(xs,ys,j,k,no),
        yes => rest => followed({F.ready(1n+k,xs,ys,j) == True{} : Bool},xs,ys,j,
          +w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{}),F.inside(ys,j,F.truth(F.record(ys,j),yes)),rest,
          e => neg => on(xs,ys,j,k,e,first(Cmp.is_lt(Z.compare(t,0n)),Bool.and(Nat.is_lt(t,S.rows(xs)),F.ready(k,xs,ys,M.after(xs,ys,j))),neg)),
          e => at => go => on(xs,ys,j,k,e,either(Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,S.rows(xs)),F.ready(k,xs,ys,M.after(xs,ys,j)),at,
            walk(k,xs,ys,M.after(xs,ys,j),G.Bind{1n,S.word(M.after(xs,ys,j)),env},rec,{==},go)))))

# The captured condition grants every visit of the walk.
def entry(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,
          ok: {G.eval(R.entry(),G.Bind{28n,S.bit(f),G.Bind{1n,S.word(i),G.Bind{0n,Q.input(xs,ys),G.EmptyEnv{}}}},S.Exact{}) ==
            S.bit(True{}) : S.Value}) ->
  {F.ready(1n+S.rows(xs),xs,ys,i) == True{} : Bool}:
  +env : G.Env = G.Bind{28n,S.bit(f),G.Bind{1n,S.word(i),G.Bind{0n,Q.input(xs,ys),G.EmptyEnv{}}}}
  walk(1n+S.rows(xs),xs,ys,i,env,{==},{==},ok)
