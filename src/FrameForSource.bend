import Base
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Cursor32.bend as D
import ./LAWS.bend as L
import ./Bits.bend as Bit
import ./GuardedPath.bend as H
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./VisitAgreement.bend as V

def one(+n: Nat, +bound: Nat, +env: G.Env, p: S.Policy) ->
  {G.execute(V.loop(1n+n,bound),env,p) ==
   V.round(env,G.execute(V.loop(n,bound),V.back(env),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def translate(n: Nat, +bound: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(V.loop(n,bound),env,p) == M.walk(n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n),G.lookup(env,3n),G.lookup(env,4n),G.lookup(env,5n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %translate(k,bound,V.back(env),p) :
        {G.execute(V.loop(1n+k,bound),env,p) == V.round(env,_) : S.Value}
      one(k,bound,env,p)

def evaluated(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat, +key: Nat, p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,f,island,key),p) ==
   V.before(C.inputs(xs,ys,f,island,key),G.execute(V.loop(1n+S.rows(ys),1n+S.rows(ys)),V.start(C.inputs(xs,ys,f,island,key)),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat, +key: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,f,island,key),p) == M.run(xs,ys,f,island,key) : S.Value}:
  +env = C.inputs(xs,ys,f,island,key)
  %translate(1n+S.rows(ys),1n+S.rows(ys),V.start(env),p) :
    {G.eval(C.tree(),env,p) == V.before(env,_) : S.Value}
  evaluated(xs,ys,f,island,key,p)

def state(ys: List<&2,List<&2,Nat>>, f: Nat, island: Nat) -> S.Value:
  S.put(9n,S.table(ys),S.put(140n,S.word(f),S.put(155n,S.word(island),S.blank())))

def choose(+hit: Bool, +stop: Bool, +f: Nat, +i: Nat, +more: S.Value, +answer: S.Value,
           ok: {more == answer : S.Value}) ->
  {S.choose(S.bit(hit),S.word(i),S.choose(S.bit(stop),S.word(f),more)) ==
   L.step(True{},True{},hit,stop,f,i,answer) : S.Value}:
  match hit stop:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: ok

def branch(+positive: Bool, +inside: Bool, +row: List<&2,Nat>, +owner: Nat, +f: Nat,
           +island: Nat, +i: Nat, next: @+v:S.Value -> S.Value, +out: S.Value,
           ok: {next(S.word(S.cell(row,1n))) == out : S.Value}) ->
  {S.choose(S.bit(positive),S.bind(S.within(inside,S.Good{S.Row{row}}),
    +r => S.choose(S.binary(S.Eq{},S.Exact{},S.member(r,0n),S.word(owner)),S.word(i),
      S.choose(S.bit(Nat.is_eq(i,island)),S.word(f),S.bind(S.member(r,1n),next)))),S.word(f)) ==
   L.step(positive,inside,Nat.is_eq(S.cell(row,0n),owner),Nat.is_eq(i,island),f,i,out) : S.Value}:
  match positive inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      choose(Nat.is_eq(S.cell(row,0n),owner),Nat.is_eq(i,island),f,i,next(S.word(S.cell(row,1n))),out,ok)

def prove(n: Nat, +p: S.Value, +symbol: S.Value, +sym: S.Value, +ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat, +owner: Nat, +i: Nat) ->
  {M.walk(n,p,state(ys,f,island),symbol,sym,S.word(owner),S.word(i)) ==
   L.scan(n,ys,f,island,owner,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      branch(Cmp.is_gt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(ys)),S.row_at(ys,i),owner,f,island,i,
        +v => M.walk(k,p,state(ys,f,island),symbol,sym,S.word(owner),v),
        L.scan(k,ys,f,island,owner,D.value(ys,i,1n)),prove(k,p,symbol,sym,ys,f,island,owner,D.value(ys,i,1n)))

def root(+global: Bool, +neg: Bool, +value: S.Value, +out: S.Value, ok: {value == out : S.Value}) ->
  {S.choose(S.choose(S.bit(global),S.bit(True{}),S.bit(neg)),S.word(0n),value) == L.decide(global,neg,out) : S.Value}:
  match global neg:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: ok

def pick(+sym: S.Value, p: S.Value, l: S.Value, symbol: S.Value, n: Nat, f: Nat) -> S.Value:
  +owner = S.member(sym,7n)
  +global = S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.member(sym,5n),S.word(2n)),S.word(0n))
  S.seq(sym,S.seq(owner,S.choose(S.binary(S.Or{},S.Exact{},global,
    S.binary(S.SignedLt{},S.Exact{},owner,S.word(0n))),S.word(0n),M.walk(n,p,l,symbol,sym,owner,S.word(f)))))

def answer(+inside: Bool, +r: List<&2,Nat>, +ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat,
           +p: S.Value, +symbol: S.Value) ->
  {pick(S.within(inside,S.Good{S.Row{r}}),p,state(ys,f,island),symbol,1n+S.rows(ys),f) ==
   S.within(inside,L.decide(Nat.is_ne(Bit.masked(64n,S.cell(r,5n),2n),0n),Cmp.is_lt(Z.compare(S.cell(r,7n),0n)),
     L.scan(1n+S.rows(ys),ys,f,island,S.cell(r,7n),f))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +owner = S.cell(r,7n)
      +sym : S.Value = S.Good{S.Row{r}}
      +n : Nat = 1n+S.rows(ys)
      root(Nat.is_ne(Bit.masked(64n,S.cell(r,5n),2n),0n),Cmp.is_lt(Z.compare(owner,0n)),
        M.walk(n,p,state(ys,f,island),symbol,sym,S.word(owner),S.word(f)),L.scan(n,ys,f,island,owner,f),
        prove(n,p,symbol,sym,ys,f,island,owner,f))

def agreement(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat, +key: Nat) ->
  {M.run(xs,ys,f,island,key) == L.result(xs,ys,f,island,key) : S.Value}:
  answer(Nat.is_lt(key,S.rows(xs)),S.row_at(xs,key),ys,f,island,S.put(11n,S.table(xs),S.blank()),S.word(key))

def found(+hit: Bool, +stop: Bool, +f: Nat, +i: Nat, +rest: S.Value, proof: H.Total(True{},rest)) ->
  H.Total(True{},L.step(True{},True{},hit,stop,f,i,rest)):
  match hit stop:
    case True{} _: (S.Word{i},{==})
    case False{} True{}: (S.Word{f},{==})
    case False{} False{}: proof

def safe(+sign: Cmp, +inside: Bool, +seen: Bool, +valid: Bool, +hit: Bool, +stop: Bool, +f: Nat, +i: Nat,
         +rest: S.Value, ok: A.Truth(Bool.or(Cmp.is_le(sign),Bool.and(inside,
           Bool.and(Bool.not(seen),Bool.or(Bool.not(Cmp.is_gt(sign)),valid))))),
         go: A.Truth(valid) -> H.Total(True{},rest)) ->
  H.Total(True{},L.step(Cmp.is_gt(sign),inside,hit,stop,f,i,rest)):
  match sign inside seen:
    case LT{} _ _: (S.Word{f},{==})
    case EQ{} _ _: (S.Word{f},{==})
    case GT{} False{} _: match ok:
    case GT{} True{} True{}: match ok:
    case GT{} True{} False{}: found(hit,stop,f,i,rest,go(ok))

def valid(n: Nat, ys: List<&2,List<&2,Nat>>, ids: List<&2,Nat>, i: Nat) -> Bool:
  S.acyclic(n,ys,1n,False{},S.AboveZero{},ids,i)

def finite(n: Nat, +ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat, +owner: Nat, +ids: List<&2,Nat>, +i: Nat,
           ok: A.Truth(valid(n,ys,ids,i))) ->
  H.Total(True{},L.scan(n,ys,f,island,owner,i)):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +j = D.value(ys,i,1n)
      safe(Z.compare(i,0n),Nat.is_lt(i,S.rows(ys)),S.seen(ids,i),valid(k,ys,i <> ids,j),
        Nat.is_eq(D.value(ys,i,0n),owner),Nat.is_eq(i,island),f,i,L.scan(k,ys,f,island,owner,j),
        ok,path => finite(k,ys,f,island,owner,i <> ids,j,path))

def impossible(v: S.Value, early: Bool, ok: A.Truth(False{})) ->
  H.Total(True{},S.within(False{},Bool.pick(S.Value,early,S.word(0n),v))):
  match ok:

def complete(+inside: Bool, +path: Bool, +early: Bool, +v: S.Value,
             ok: {S.choose(S.bit(inside),S.bit(path),S.bit(False{})) == S.bit(True{}) : S.Value},
             go: A.Truth(path) -> H.Total(True{},v)) ->
  H.Total(True{},S.within(inside,Bool.pick(S.Value,early,S.word(0n),v))):
  match inside early:
    case False{} _: impossible(v,early,D.truth(False{},ok))
    case True{} True{}: (S.Word{0n},{==})
    case True{} False{}: go(D.truth(path,ok))
