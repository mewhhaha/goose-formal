import Base
import ./GuardedPath.bend as H
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./LAWS.bend as L

def body(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.Let{_,_,G.Ranked{_,_,_,body}}}: body
    case _: G.Abort{}

def loop(fuel: Nat, links: Nat) -> G.Expr:
  G.descend(fuel,links,body(C.tree()))

def read(record: S.Value, v: S.Value) -> S.Value:
  S.apply(~S.index,S.member(record,4n),v)

def check(+row: S.Value, more: S.Value) -> S.Value:
  +kind = S.widen32(S.member(row,2n))
  S.choose(S.binary(S.Eq{},S.Exact{},kind,S.word(17n)),S.bit(True{}),
    S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(18n)),
      S.binary(S.Eq{},S.Exact{},S.member(row,0n),S.word(23n))),S.bit(True{}),
      S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Ne{},S.Exact{},kind,S.word(21n)),
        S.binary(S.Ne{},S.Exact{},kind,S.word(22n))),S.bit(False{}),
        S.seq(S.widen32(S.member(row,7n)),more))))

def round(record: S.Value, +v: S.Value, more: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),
    S.bind(read(record,v), +r => check(r,more)),S.bit(False{}))

def one(+n: Nat, +bound: Nat, +env: G.Env, +v: S.Value, p: S.Policy) ->
  {G.execute(loop(1n+n,bound),G.Bind{2n,v,env},p) ==
   round(G.lookup(env,0n),v,G.execute(loop(n,bound),
     G.Bind{2n,S.widen32(S.member(read(G.lookup(env,0n),v),7n)),
       G.Bind{3n,read(G.lookup(env,0n),v),G.Bind{2n,v,env}}},p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def translate(n: Nat, +bound: Nat, +env: G.Env, +v: S.Value, +p: S.Policy) ->
  {G.execute(loop(n,bound),G.Bind{2n,v,env},p) ==
   M.walk(n,G.lookup(env,0n),G.lookup(env,1n),v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +r = read(G.lookup(env,0n),v)
      %translate(k,bound,G.Bind{3n,r,G.Bind{2n,v,env}},S.widen32(S.member(r,7n)),p) :
        {G.execute(loop(1n+k,bound),G.Bind{2n,v,env},p) == round(G.lookup(env,0n),v,_) : S.Value}
      one(k,bound,env,v,p)

def entry(xs: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  M.fn320811(S.put(4n,S.table(xs),S.blank()),S.word(i))

def source(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,i),p) == entry(xs,i) : S.Value}:
  translate(1n+S.rows(xs),1n+S.rows(xs),C.inputs(xs,i),S.word(i),p)

def choice(+name: Bool, +unary: Bool, +mul: Bool, +member: Bool, +index: Bool, +more: S.Value) ->
  {S.choose(S.bit(name),S.bit(True{}),S.choose(S.choose(S.bit(unary),S.bit(mul),S.bit(False{})),S.bit(True{}),
    S.choose(S.choose(S.bit(Bool.not(member)),S.bit(Bool.not(index)),S.bit(False{})),S.bit(False{}),more))) ==
   Bool.pick(S.Value,Bool.or(name,Bool.and(unary,mul)),S.bit(True{}),
     Bool.pick(S.Value,Bool.or(member,index),more,S.bit(False{}))) : S.Value}:
  match name unary mul member index:
    case True{} _ _ _ _: {==}
    case False{} True{} True{} _ _: {==}
    case False{} True{} False{} True{} _: {==}
    case False{} True{} False{} False{} True{}: {==}
    case False{} True{} False{} False{} False{}: {==}
    case False{} False{} _ True{} _: {==}
    case False{} False{} _ False{} True{}: {==}
    case False{} False{} _ False{} False{}: {==}

def row(+r: List<&2,Nat>, +more: S.Value) ->
  {check(S.Good{S.Row{r}},more) == L.decide(D.wide(S.cell(r,2n)),S.cell(r,0n),more) : S.Value}:
  +tag = D.wide(S.cell(r,2n))
  choice(Nat.is_eq(tag,17n),Nat.is_eq(tag,18n),Nat.is_eq(S.cell(r,0n),23n),
    Nat.is_eq(tag,21n),Nat.is_eq(tag,22n),more)

def at(+sign: Cmp, +inside: Bool, +r: List<&2,Nat>, next: @+v:S.Value -> S.Value, +out: S.Value,
       ok: {next(S.word(D.wide(S.cell(r,7n)))) == out : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.bind(S.within(inside,S.Good{S.Row{r}}),
    +v => check(v,next(S.widen32(S.member(v,7n))))),S.bit(False{})) ==
   L.step(Cmp.is_lt(sign),inside,r,out) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}:
      %ok : {check(S.Good{S.Row{r}},next(S.word(D.wide(S.cell(r,7n))))) == L.step(False{},True{},r,_) : S.Value}
      row(r,next(S.word(D.wide(S.cell(r,7n)))))
    case GT{} True{}:
      %ok : {check(S.Good{S.Row{r}},next(S.word(D.wide(S.cell(r,7n))))) == L.step(False{},True{},r,_) : S.Value}
      row(r,next(S.word(D.wide(S.cell(r,7n)))))

def prove(n: Nat, +xs: List<&2,List<&2,Nat>>, +original: Nat, +i: Nat) ->
  {M.walk(n,S.put(4n,S.table(xs),S.blank()),S.word(original),S.word(i)) == L.scan(n,xs,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      at(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i),
        +v => M.walk(k,S.put(4n,S.table(xs),S.blank()),S.word(original),v),L.scan(k,xs,L.link(xs,i)),
        prove(k,xs,original,L.link(xs,i)))

def agreement(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {entry(xs,i) == L.result(xs,i) : S.Value}:
  prove(1n+S.rows(xs),xs,i,i)

def gate() -> S.Gate:
  S.Either{S.TagIs{2n,True{},21n},S.TagIs{2n,True{},22n}}

def safe(+neg: Bool, +inside: Bool, +hit: Bool, +active: Bool, +seen: Bool, +rest: Bool, +out: S.Value,
         ok: A.Truth(Bool.or(neg,Bool.and(inside,Bool.and(Bool.not(seen),Bool.or(Bool.not(active),rest))))),
         go: A.Truth(rest) -> H.Total(False{},out)) ->
  H.Total(False{},Bool.pick(S.Value,neg,S.bit(False{}),S.within(inside,Bool.pick(S.Value,hit,S.bit(True{}),
    Bool.pick(S.Value,active,out,S.bit(False{})))))):
  match neg inside hit active seen:
    case True{} _ _ _ _: (False{},{==})
    case False{} False{} _ _ _: match ok:
    case False{} True{} True{} _ _: (True{},{==})
    case False{} True{} False{} False{} _: (False{},{==})
    case False{} True{} False{} True{} True{}: match ok:
    case False{} True{} False{} True{} False{}: go(ok)

def finite(n: Nat, +xs: List<&2,List<&2,Nat>>, +ids: List<&2,Nat>, +i: Nat,
           ok: A.Truth(S.acyclic(n,xs,7n,True{},gate(),ids,i))) ->
  H.Total(False{},L.scan(n,xs,i)):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +j = L.link(xs,i)
      +tag = D.wide(D.value(xs,i,2n))
      safe(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),
        L.hit(tag,D.value(xs,i,0n)),L.follow(tag),S.seen(ids,i),S.acyclic(k,xs,7n,True{},gate(),i <> ids,j),
        L.scan(k,xs,j),ok,path => finite(k,xs,i <> ids,j,path))
