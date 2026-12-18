import Base
import ./LinkedGuard.bend as J
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./LAWS.bend as L
import ./GuardedPath.bend as H
import ./TypeQuery.bend as K
import ./VisitAgreement.bend as V

def one(+n: Nat, +bound: Nat, +env: G.Env, p: S.Policy) ->
  {G.execute(V.loop(1n+n,bound),env,p) ==
   V.forks(env,G.execute(V.loop(n,bound),V.back(env),p),G.execute(V.loop(n,bound),V.other(env),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def translate(n: Nat, +bound: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(V.loop(n,bound),env,p) == M.walk(n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %translate(k,bound,V.back(env),p) :
        {G.execute(V.loop(1n+k,bound),env,p) ==
         V.forks(env,_,M.walk(k,G.lookup(env,0n),G.lookup(env,1n),G.lookup(V.other(env),2n))) : S.Value}
      %translate(k,bound,V.other(env),p) :
        {G.execute(V.loop(1n+k,bound),env,p) ==
         V.forks(env,G.execute(V.loop(k,bound),V.back(env),p),_) : S.Value}
      one(k,bound,env,p)

def evaluated(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) ==
   V.before(C.inputs(xs,ys,i),G.execute(V.loop(1n+S.rows(xs),1n+S.rows(xs)),V.start(C.inputs(xs,ys,i)),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) == M.fn582394(S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),S.word(i)) : S.Value}:
  +env = C.inputs(xs,ys,i)
  %translate(1n+S.rows(xs),1n+S.rows(xs),V.start(env),p) :
    {G.eval(C.tree(),env,p) == V.before(env,_) : S.Value}
  evaluated(xs,ys,i,p)

def program(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))

def entry(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  M.fn582394(program(xs,ys),S.word(i))

def word(+b: Bool, +v: Nat) ->
  {S.Good{Bool.pick(S.Atom,b,S.Word{v},S.Word{0n})} == S.word(Bool.pick(Nat,b,v,0n)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def query(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat) ->
  {M.fn465354(program(xs,ys),S.word(id)) == S.word(L.kind(ys,id)) : S.Value}:
  +n = S.rows(ys)
  +value = D.value(ys,id,0n)
  %word(L.eligible(id,n),value) : {M.fn465354(program(xs,ys),S.word(id)) == _ : S.Value}
  K.lookup_safe(Z.high(63n,id),Z.high(63n,n),id,n,value,S.Word{0n})

def other(+v: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},
    S.binary(S.Ne{},S.Exact{},v,S.word(3n)),S.binary(S.Ne{},S.Exact{},v,S.word(4n))),
    S.binary(S.Ne{},S.Exact{},v,S.word(2n)))

def classes(+a: Bool, +b: Bool, +c: Bool, +yes: S.Value, +no: S.Value) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.choose(S.bit(Bool.not(a)),S.bit(Bool.not(b)),S.bit(False{})),
    S.bit(Bool.not(c))),no,yes) ==
   Bool.pick(S.Value,Bool.or(a,Bool.or(b,c)),yes,no) : S.Value}:
  match a b c:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def class(+tag: Nat, +yes: S.Value, +no: S.Value) ->
  {S.choose(other(S.word(tag)),no,yes) == Bool.pick(S.Value,L.scalar(tag),yes,no) : S.Value}:
  classes(Nat.is_eq(tag,3n),Nat.is_eq(tag,4n),Nat.is_eq(tag,2n),yes,no)

def check(+value: S.Value, size: S.Value, child: S.Value, +more: S.Value) -> S.Value:
  S.bind(value,+k => S.choose(other(k),
    S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},k,S.word(7n)),
      S.binary(S.SignedLt{},S.Exact{},size,S.word(0n))),
      S.bind(child,+v => S.choose(other(v),S.bit(False{}),more)),S.bit(False{})),more))

def union(+a: Bool, +ref: Bool, +neg: Bool, +b: Bool, +more: S.Value) ->
  {Bool.pick(S.Value,a,more,S.choose(S.choose(S.bit(ref),S.bit(neg),S.bit(False{})),
    Bool.pick(S.Value,b,more,S.bit(False{})),S.bit(False{}))) ==
   Bool.pick(S.Value,Bool.or(a,Bool.and(ref,Bool.and(neg,b))),more,S.bit(False{})) : S.Value}:
  match a ref neg:
    case True{} _ _: {==}
    case False{} False{} _: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}

def both(+k: Nat, +size: Nat, +elem: Nat, +more: S.Value) ->
  {check(S.word(k),S.word(size),S.word(elem),more) ==
   Bool.pick(S.Value,L.accept(k,Cmp.is_lt(Z.compare(size,0n)),elem),more,S.bit(False{})) : S.Value}:
  +ref = Nat.is_eq(k,7n)
  +neg = Cmp.is_lt(Z.compare(size,0n))
  +gate = S.choose(S.bit(ref),S.bit(neg),S.bit(False{}))
  +yes = S.choose(other(S.word(elem)),S.bit(False{}),more)
  +no = S.choose(gate,yes,S.bit(False{}))
  +out = Bool.pick(S.Value,L.accept(k,neg,elem),more,S.bit(False{}))
  %Equal.sym(S.Value,S.choose(other(S.word(k)),no,more),Bool.pick(S.Value,L.scalar(k),more,no),
    class(k,more,no)) : {_ == out : S.Value}
  %Equal.sym(S.Value,yes,Bool.pick(S.Value,L.scalar(elem),more,S.bit(False{})),class(elem,more,S.bit(False{}))) :
    {Bool.pick(S.Value,L.scalar(k),more,S.choose(gate,_,S.bit(False{}))) == out : S.Value}
  union(L.scalar(k),ref,neg,L.scalar(elem),more)

def cell(+neg: Bool, +huge: Bool, +inside: Bool, +kind: Nat, +size: Nat, +elem: Nat,
         +id: Nat, child: @+v:S.Value -> S.Value, +more: S.Value, equal: {child(S.word(id)) == S.word(elem) : S.Value}) ->
  {check(S.word(Bool.pick(Nat,K.valid(neg,huge,inside),kind,0n)),S.within(inside,S.word(size)),
     child(S.within(inside,S.word(id))),more) ==
   Bool.pick(S.Value,L.accept(Bool.pick(Nat,K.valid(neg,huge,inside),kind,0n),
     Cmp.is_lt(Z.compare(size,0n)),elem),more,S.bit(False{})) : S.Value}:
  match neg huge inside:
    case True{} _ False{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} False{}: {==}
    case True{} _ True{}: {==}
    case False{} True{} True{}: {==}
    case False{} False{} True{}:
      %Equal.sym(S.Value,child(S.word(id)),S.word(elem),equal) :
        {check(S.word(kind),S.word(size),_,more) ==
         Bool.pick(S.Value,L.accept(kind,Cmp.is_lt(Z.compare(size,0n)),elem),more,S.bit(False{})) : S.Value}
      both(kind,size,elem,more)

def param(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, more: S.Value) -> S.Value:
  +p = program(xs,ys)
  +inside = Nat.is_lt(id,S.rows(ys))
  check(M.fn465354(p,S.word(id)),S.within(inside,S.word(D.value(ys,id,11n))),
    M.fn465354(p,S.within(inside,S.word(D.value(ys,id,1n)))),more)

def decide(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +more: S.Value) ->
  {param(xs,ys,id,more) == Bool.pick(S.Value,L.parameter(ys,id),more,S.bit(False{})) : S.Value}:
  +size = S.rows(ys)
  +inside = Nat.is_lt(id,size)
  +elem = D.value(ys,id,1n)
  +p = program(xs,ys)
  %Equal.sym(S.Value,M.fn465354(p,S.word(id)),S.word(L.kind(ys,id)),query(xs,ys,id)) :
    {check(_,S.within(inside,S.word(D.value(ys,id,11n))),M.fn465354(p,S.within(inside,S.word(elem))),more) ==
     Bool.pick(S.Value,L.parameter(ys,id),more,S.bit(False{})) : S.Value}
  cell(Z.high(63n,id),Z.high(63n,size),inside,D.value(ys,id,0n),D.value(ys,id,11n),
    L.kind(ys,elem),elem,+v => M.fn465354(p,v),more,query(xs,ys,elem))

def attempt(xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: S.Value, more: S.Value) -> S.Value:
  +p = program(xs,ys)
  check(M.fn465354(p,id),S.apply(~S.column,S.table(ys),S.apply(~S.pair,id,S.word(11n))),
    M.fn465354(p,S.apply(~S.column,S.table(ys),S.apply(~S.pair,id,S.word(1n)))),more)

def iteration(+sign: Cmp, +inside: Bool, +id: Nat, +link: Nat, +xs: List<&2,List<&2,Nat>>,
              +ys: List<&2,List<&2,Nat>>, next: @+v:S.Value -> S.Value, +out: S.Value,
              ok: {next(S.word(link)) == out : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.bind(S.within(inside,S.word(id)),
    +v => attempt(xs,ys,S.widen32(v),S.bind(S.within(inside,S.word(link)),next))),S.bit(True{})) ==
   L.step(Cmp.is_lt(sign),inside,L.parameter(ys,D.wide(id)),out) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}:
      %ok : {param(xs,ys,D.wide(id),next(S.word(link))) == L.step(False{},True{},L.parameter(ys,D.wide(id)),_) : S.Value}
      decide(xs,ys,D.wide(id),next(S.word(link)))
    case GT{} True{}:
      %ok : {param(xs,ys,D.wide(id),next(S.word(link))) == L.step(False{},True{},L.parameter(ys,D.wide(id)),_) : S.Value}
      decide(xs,ys,D.wide(id),next(S.word(link)))

def prove(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {M.walk(n,program(xs,ys),S.word(i),S.word(j)) == L.scan(n,xs,ys,j) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +link = L.link(xs,j)
      iteration(Z.compare32(j,0n),Nat.is_lt(D.wide(j),S.rows(xs)),D.value(xs,D.wide(j),10n),link,xs,ys,
        +v => M.walk(k,program(xs,ys),S.word(i),v),L.scan(k,xs,ys,link),prove(k,xs,ys,i,link))

def start(+inside: Bool, +first: Nat, next: @+v:S.Value -> S.Value, +out: S.Value,
          ok: {next(S.word(first)) == out : S.Value}) ->
  {S.bind(S.within(inside,S.word(first)),next) == S.within(inside,out) : S.Value}:
  match inside:
    case True{}: ok
    case False{}: {==}

def agreement(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {entry(xs,ys,i) == L.result(xs,ys,i) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +first = D.value(xs,i,4n)
  start(Nat.is_lt(i,S.rows(xs)),first,+v => M.walk(n,program(xs,ys),S.word(i),v),
    L.scan(n,xs,ys,first),prove(n,xs,ys,i,first))

def valid(n: Nat, xs: List<&2,List<&2,Nat>>, ids: List<&2,Nat>, j: Nat) -> Bool:
  S.acyclic(n,xs,6n,True{},S.Always{},ids,D.wide(j))

def safe(+neg: Bool, +inside: Bool, +seen: Bool, +pass: Bool, +rest: Bool, +out: S.Value,
         ok: A.Truth(Bool.or(neg,Bool.and(inside,Bool.and(Bool.not(seen),rest)))),
         go: A.Truth(rest) -> H.Total(False{},out)) ->
  H.Total(False{},L.step(neg,inside,pass,out)):
  match neg inside seen pass:
    case True{} _ _ _: (True{},{==})
    case False{} False{} _ _: match ok:
    case False{} True{} True{} _: match ok:
    case False{} True{} False{} False{}: (False{},{==})
    case False{} True{} False{} True{}: go(ok)

def finite(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ids: List<&2,Nat>, +j: Nat,
           ok: A.Truth(valid(n,xs,ids,j))) ->
  H.Total(False{},L.scan(n,xs,ys,j)):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +i = D.wide(j)
      +link = L.link(xs,j)
      +test = L.parameter(ys,L.id(xs,j))
      +tail = L.scan(k,xs,ys,link)
      %Equal.sym(Cmp,Z.compare32(j,0n),Z.compare(i,0n),J.zero(j)) :
        H.Total(False{},L.step(Cmp.is_lt(_),Nat.is_lt(i,S.rows(xs)),test,tail))
      safe(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.seen(ids,i),test,valid(k,xs,i <> ids,link),
        tail,ok,proof => finite(k,xs,ys,i <> ids,link,proof))

def impossible(v: S.Value, ok: A.Truth(False{})) -> H.Total(False{},S.within(False{},v)):
  match ok:

def total(+inside: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +first: Nat,
          ok: {S.choose(S.bit(inside),
            S.check_path(S.widen32(S.within(inside,S.word(first))),S.table(xs),6n,True{},S.Always{}),
            S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  H.Total(False{},S.within(inside,L.scan(1n+S.rows(xs),xs,ys,first))):
  match inside:
    case False{}: impossible(L.scan(1n+S.rows(xs),xs,ys,first),D.truth(False{},ok))
    case True{}:
      +n : Nat = 1n+S.rows(xs)
      finite(n,xs,ys,[],first,D.truth(valid(n,xs,[],first),ok))
