import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./LAWS.bend as L
import ./GuardedPath.bend as H
import ./LinkedGuard.bend as J
import ./VisitAgreement.bend as V

def one(+n: Nat, +bound: Nat, +env: G.Env, p: S.Policy) ->
  {G.execute(V.loop(1n+n,bound),env,p) ==
   V.round(env,G.execute(V.loop(n,bound),V.back(env),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def translate(n: Nat, +bound: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(V.loop(n,bound),env,p) == M.walk(n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n),G.lookup(env,3n),G.lookup(env,4n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %translate(k,bound,V.back(env),p) :
        {G.execute(V.loop(1n+k,bound),env,p) == V.round(env,_) : S.Value}
      one(k,bound,env,p)

def evaluated(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +owner: Nat, +token: Nat, p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i,owner,token),p) ==
   V.before(C.inputs(xs,ys,i,owner,token),G.execute(V.loop(1n+S.rows(xs),1n+S.rows(xs)),V.start(C.inputs(xs,ys,i,owner,token)),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +owner: Nat, +token: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i,owner,token),p) == M.run(xs,ys,i,owner,token) : S.Value}:
  +env = C.inputs(xs,ys,i,owner,token)
  %translate(1n+S.rows(xs),1n+S.rows(xs),V.start(env),p) :
    {G.eval(C.tree(),env,p) == V.before(env,_) : S.Value}
  evaluated(xs,ys,i,owner,token,p)

def program(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(11n,S.table(ys),S.blank()))

def select(+hit: Bool, +value: Nat, +v: S.Value) ->
  {S.choose(S.bit(hit),S.word(value),v) == Bool.pick(S.Value,hit,S.word(value),v) : S.Value}:
  match hit:
    case True{}: {==}
    case False{}: {==}

def choose(+neg: Bool, +inside: Bool, +parent: Nat, +owner: Nat, +token: Nat, +value: Nat,
           next: @+v:S.Value -> S.Value, +out: S.Value, ok: {next(S.word(parent)) == out : S.Value}) ->
  {S.choose(S.bit(neg),S.word(token),S.bind(S.within(inside,S.word(parent)),+p =>
    S.choose(S.binary(S.Eq{},S.Exact{},p,S.word(owner)),S.word(value),S.bind(p,next)))) ==
   L.found(neg,inside,Nat.is_eq(parent,owner),token,value,out) : S.Value}:
  match neg inside:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}:
      +v = next(S.word(parent))
      +hit = Nat.is_eq(parent,owner)
      %ok : {S.choose(S.bit(hit),S.word(value),v) == L.found(False{},True{},hit,token,value,_) : S.Value}
      select(hit,value,v)

def check(+symbol: S.Value, ys: List<&2,List<&2,Nat>>, owner: Nat, token: Nat, value: S.Value, next: @+v:S.Value -> S.Value) -> S.Value:
  parent = S.apply(~S.column,S.table(ys),S.apply(~S.pair,S.widen32(symbol),S.word(7n)))
  S.choose(S.binary(S.SignedLt32{},S.Exact{},symbol,S.word(0n)),S.word(token),
    S.bind(parent,+p => S.choose(S.binary(S.Eq{},S.Exact{},p,S.word(owner)),S.widen32(value),S.bind(p,next))))

def read(+sign: Cmp, +inside: Bool, +j: Nat, +ys: List<&2,List<&2,Nat>>, +owner: Nat, +token: Nat, +value: Nat,
         next: @+v:S.Value -> S.Value, +out: S.Value, ok: {next(S.word(L.parent(ys,j))) == out : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.bind(S.within(inside,S.word(j)),
     +sym => check(sym,ys,owner,token,S.within(inside,S.word(value)),next)),S.word(token)) ==
   L.step(Cmp.is_lt(sign),inside,token,L.found(Cmp.is_lt(Z.compare32(j,0n)),Nat.is_lt(D.wide(j),S.rows(ys)),
    Nat.is_eq(L.parent(ys,j),owner),token,D.wide(value),out)) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: choose(Cmp.is_lt(Z.compare32(j,0n)),Nat.is_lt(D.wide(j),S.rows(ys)),L.parent(ys,j),owner,token,D.wide(value),next,out,ok)
    case GT{} True{}: choose(Cmp.is_lt(Z.compare32(j,0n)),Nat.is_lt(D.wide(j),S.rows(ys)),L.parent(ys,j),owner,token,D.wide(value),next,out,ok)

def prove(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +owner: Nat, +token: Nat, +original: Nat) ->
  {M.walk(n,program(xs,ys),S.put(70n,S.word(original),S.blank()),S.word(owner),S.word(token),S.word(i)) ==
   L.scan(n,xs,ys,i,owner,token) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +j = L.symbol(xs,i)
      +p = L.parent(ys,j)
      read(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),j,ys,owner,token,D.value(xs,i,3n),
        +v => M.walk(k,program(xs,ys),S.put(70n,S.word(original),S.blank()),S.word(owner),S.word(token),v),
        L.scan(k,xs,ys,p,owner,token),prove(k,xs,ys,p,owner,token,original))

def agreement(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +owner: Nat, +token: Nat) ->
  {M.run(xs,ys,i,owner,token) == L.result(xs,ys,i,owner,token) : S.Value}:
  prove(1n+S.rows(xs),xs,ys,i,owner,token,i)

def valid(n: Nat, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat, owner: Nat) -> Bool:
  S.crossing(n,xs,11n,True{},ys,7n,False{},owner,i)

def safe(+neg: Bool, +inside: Bool, +stop: Bool, +bound: Bool, +hit: Bool, +rest: Bool,
         +token: Nat, +value: Nat, +out: S.Value,
         ok: A.Truth(Bool.or(neg,Bool.and(inside,Bool.or(stop,Bool.and(bound,Bool.or(hit,rest)))))),
         go: A.Truth(rest) -> H.Total(True{},out)) ->
  H.Total(True{},L.step(neg,inside,token,L.found(stop,bound,hit,token,value,out))):
  match neg inside stop bound hit:
    case True{} _ _ _ _: (S.Word{token},{==})
    case False{} False{} _ _ _: match ok:
    case False{} True{} True{} _ _: (S.Word{token},{==})
    case False{} True{} False{} False{} _: match ok:
    case False{} True{} False{} True{} True{}: (S.Word{value},{==})
    case False{} True{} False{} True{} False{}: go(ok)

def finite(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +owner: Nat, +token: Nat, ok: A.Truth(valid(n,xs,ys,i,owner))) ->
  H.Total(True{},L.scan(n,xs,ys,i,owner,token)):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +j = L.symbol(xs,i)
      +p = L.parent(ys,j)
      +neg = Cmp.is_lt(Z.compare(i,0n))
      +inside = Nat.is_lt(i,S.rows(xs))
      +bound = Nat.is_lt(D.wide(j),S.rows(ys))
      +hit = Nat.is_eq(p,owner)
      +value = D.wide(D.value(xs,i,3n))
      +out = L.scan(k,xs,ys,p,owner,token)
      %Equal.sym(Cmp,Z.compare32(j,0n),Z.compare(D.wide(j),0n),J.zero(j)) :
        H.Total(True{},L.step(neg,inside,token,L.found(Cmp.is_lt(_),bound,hit,token,value,out)))
      safe(neg,inside,Cmp.is_lt(Z.compare(D.wide(j),0n)),bound,hit,valid(k,xs,ys,p,owner),token,value,out,ok,
        tail => finite(k,xs,ys,p,owner,token,tail))
