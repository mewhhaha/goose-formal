import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./LAWS.bend as L
import ./Bits.bend as Bit
import ./GuardedPath.bend as H
import ./VisitAgreement.bend as V

def one(+n: Nat, +bound: Nat, +env: G.Env, p: S.Policy) ->
  {G.execute(V.loop(1n+n,bound),env,p) ==
   V.round(env,G.execute(V.loop(n,bound),V.back(env),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def translate(n: Nat, +bound: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(V.loop(n,bound),env,p) == M.walk(n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n),G.lookup(env,3n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %translate(k,bound,V.back(env),p) :
        {G.execute(V.loop(1n+k,bound),env,p) == V.round(env,_) : S.Value}
      one(k,bound,env,p)

def evaluated(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) ==
   V.before(C.inputs(xs,ys,i),G.execute(V.loop(1n+S.rows(xs),1n+S.rows(xs)),V.start(C.inputs(xs,ys,i)),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) == M.fn212661(S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),S.word(i)) : S.Value}:
  +env = C.inputs(xs,ys,i)
  %translate(1n+S.rows(xs),1n+S.rows(xs),V.start(env),p) :
    {G.eval(C.tree(),env,p) == V.before(env,_) : S.Value}
  evaluated(xs,ys,i,p)

def program(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))

def entry(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  M.fn212661(program(xs,ys),S.word(i))

def test(+row: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},
    S.binary(S.BitAnd{64n},S.Exact{},S.member(row,1n),S.power(19n)),S.word(0n)),
    S.binary(S.SignedGt32{},S.Exact{},S.member(row,13n),S.word(0n)))

def keep(+zero: Bool, +sign: Cmp, +v: S.Value) ->
  {S.choose(S.choose(S.bit(zero),S.bit(True{}),S.bit(Cmp.is_gt(sign))),S.bit(False{}),v) ==
   Bool.pick(S.Value,Bool.and(Bool.not(zero),Cmp.is_le(sign)),v,S.bit(False{})) : S.Value}:
  match zero sign:
    case True{} _: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}

def field(+row: List<&2,Nat>, +v: S.Value) ->
  {S.choose(test(S.Good{S.Row{row}}),S.bit(False{}),v) ==
   Bool.pick(S.Value,L.empty(row),v,S.bit(False{})) : S.Value}:
  keep(Nat.is_eq(Bit.single(19n,S.cell(row,1n)),0n),Z.compare32(S.cell(row,13n),0n),v)

def read(+sign: Cmp, +inside: Bool, +r: List<&2,Nat>, next: @+v:S.Value -> S.Value, +out: S.Value,
         ok: {next(S.word(D.wide(S.cell(r,6n)))) == out : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.bind(S.within(inside,S.Good{S.Row{r}}),
    +v => S.choose(test(v),S.bit(False{}),S.bind(S.widen32(S.member(v,6n)),next))),S.bit(True{})) ==
   L.step(Cmp.is_lt(sign),inside,L.empty(r),out) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}:
      +value = next(S.word(D.wide(S.cell(r,6n))))
      %ok : {S.choose(test(S.Good{S.Row{r}}),S.bit(False{}),value) == L.step(False{},True{},L.empty(r),_) : S.Value}
      field(r,value)
    case GT{} True{}:
      +value = next(S.word(D.wide(S.cell(r,6n))))
      %ok : {S.choose(test(S.Good{S.Row{r}}),S.bit(False{}),value) == L.step(False{},True{},L.empty(r),_) : S.Value}
      field(r,value)

def prove(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: S.Value, +t: S.Value, +i: Nat) ->
  {M.walk(n,program(xs,ys),id,t,S.word(i)) == L.scan(n,xs,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      read(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i),
        +v => M.walk(k,program(xs,ys),id,t,v),L.scan(k,xs,L.link(xs,i)),prove(k,xs,ys,id,t,L.link(xs,i)))

def array(+a: Bool, +b: Bool, +c: Bool, +d: Bool) ->
  {S.binary(S.And{},S.Exact{},S.choose(S.bit(a),S.choose(S.bit(b),S.bit(True{}),S.bit(c)),S.bit(False{})),S.bit(d)) ==
   S.bit(Bool.and(a,Bool.and(Bool.or(b,c),d))) : S.Value}:
  match a b c:
    case False{} _ _: {==}
    case True{} True{} _: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}

def stop(+a: Bool, +b: Bool, +c: Bool, +v: S.Value) ->
  {S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.choose(S.bit(a),S.bit(True{}),S.bit(b)),S.bit(c)),v) ==
   S.choose(S.bit(Bool.or(a,Bool.or(b,c))),S.bit(True{}),v) : S.Value}:
  match a b c:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def compare(+inside: Bool, +tag: Nat) ->
  {S.binary(S.Ne{},S.Exact{},S.widen32(S.within(inside,S.word(tag))),S.word(8n)) ==
   S.within(inside,S.bit(Nat.is_ne(D.wide(tag),8n))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}: {==}

def choose(+zero: Bool, +skip: Bool, +valid: Bool, +hit: Bool, +v: S.Value) ->
  {S.choose(S.bit(zero),S.bit(True{}),S.choose(
     S.choose(S.bit(skip),S.bit(True{}),S.within(valid,S.bit(Bool.not(hit)))),S.bit(False{}),v)) ==
   L.classify(zero,skip,valid,hit,v) : S.Value}:
  match zero skip valid hit:
    case True{} _ _ _: {==}
    case False{} True{} _ _: {==}
    case False{} False{} False{} _: {==}
    case False{} False{} True{} False{}: {==}
    case False{} False{} True{} True{}: {==}

def decision(+xs: List<&2,List<&2,Nat>>, +t: List<&2,Nat>, v: S.Value) -> S.Value:
  +tag = S.cell(t,0n)
  +arr = S.cell(t,9n)
  +d = S.cell(t,3n)
  +a = S.choose(S.bit(Nat.is_eq(tag,5n)),S.choose(S.bit(Nat.is_eq(arr,0n)),S.bit(True{}),S.bit(Nat.is_eq(arr,2n))),S.bit(False{}))
  +b = S.choose(S.bit(Nat.is_ne(tag,8n)),S.bit(True{}),S.bit(Cmp.is_lt(Z.compare(d,0n))))
  +c = S.binary(S.Or{},S.Exact{},b,S.bit(Cmp.is_lt(Z.compare(S.cell(t,7n),0n))))
  +variant = S.binary(S.Ne{},S.Exact{},S.widen32(S.within(Nat.is_lt(d,S.rows(xs)),S.word(D.value(xs,d,2n)))),S.word(8n))
  S.choose(S.binary(S.And{},S.Exact{},a,S.bit(Nat.is_eq(S.cell(t,2n),0n))),S.bit(True{}),
    S.choose(S.binary(S.Or{},S.Exact{},c,variant),S.bit(False{}),v))

def classify(+xs: List<&2,List<&2,Nat>>, +t: List<&2,Nat>, +v: S.Value) ->
  {decision(xs,t,v) == L.lookup(xs,t,v) : S.Value}:
  +tag = S.cell(t,0n)
  +arr = S.cell(t,9n)
  +d = S.cell(t,3n)
  +inside = Nat.is_lt(d,S.rows(xs))
  +node = D.value(xs,d,2n)
  +variant = S.binary(S.Ne{},S.Exact{},S.widen32(S.within(inside,S.word(node))),S.word(8n))
  +zero = L.array(t)
  +skip = L.skip(t)
  +guard = S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},
    S.choose(S.bit(Nat.is_ne(tag,8n)),S.bit(True{}),S.bit(Cmp.is_lt(Z.compare(d,0n)))),
    S.bit(Cmp.is_lt(Z.compare(S.cell(t,7n),0n)))),variant)
  %choose(zero,skip,inside,Nat.is_eq(D.wide(node),8n),v) :
    {decision(xs,t,v) == _ : S.Value}
  %compare(inside,node) :
    {decision(xs,t,v) == S.choose(S.bit(zero),S.bit(True{}),S.choose(
       S.choose(S.bit(skip),S.bit(True{}),_),S.bit(False{}),v)) : S.Value}
  %stop(Nat.is_ne(tag,8n),Cmp.is_lt(Z.compare(d,0n)),Cmp.is_lt(Z.compare(S.cell(t,7n),0n)),variant) :
    {decision(xs,t,v) == S.choose(S.bit(zero),S.bit(True{}),S.choose(_,S.bit(False{}),v)) : S.Value}
  %array(Nat.is_eq(tag,5n),Nat.is_eq(arr,0n),Nat.is_eq(arr,2n),Nat.is_eq(S.cell(t,2n),0n)) :
    {decision(xs,t,v) == S.choose(_,S.bit(True{}),S.choose(guard,S.bit(False{}),v)) : S.Value}
  {==}

def attempt(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat, +t: S.Value) -> S.Value:
  +tag = S.member(t,0n)
  +arr = S.member(t,9n)
  +decl = S.member(t,3n)
  +v = S.apply(~S.column,S.table(xs),S.apply(~S.pair,decl,S.word(2n)))
  +zero = S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},tag,S.word(5n)),
    S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},arr,S.word(0n)),
      S.binary(S.Eq{},S.Exact{},arr,S.word(2n)))),S.binary(S.Eq{},S.Exact{},S.member(t,2n),S.word(0n)))
  +skip = S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},
    S.binary(S.Ne{},S.Exact{},tag,S.word(8n)),S.binary(S.SignedLt{},S.Exact{},decl,S.word(0n))),
    S.binary(S.SignedLt{},S.Exact{},S.member(t,7n),S.word(0n))),S.binary(S.Ne{},S.Exact{},S.widen32(v),S.word(8n)))
  S.choose(zero,S.bit(True{}),S.choose(skip,S.bit(False{}),
    S.bind(S.member(t,4n),+j => M.walk(1n+S.rows(xs),program(xs,ys),S.word(i),t,j))))

def answer(+neg: Bool, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +t: List<&2,Nat>) ->
  {S.choose(S.bit(neg),S.bit(False{}),S.bind(S.within(inside,S.Good{S.Row{t}}),+v => attempt(xs,ys,i,v))) ==
   L.start(neg,inside,L.lookup(xs,t,L.scan(1n+S.rows(xs),xs,S.cell(t,4n)))) : S.Value}:
  match neg inside:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}:
      +n : Nat = 1n+S.rows(xs)
      +r : S.Value = S.Good{S.Row{t}}
      +j = S.cell(t,4n)
      %prove(n,xs,ys,S.word(i),r,j) : {attempt(xs,ys,i,r) == L.lookup(xs,t,_) : S.Value}
      classify(xs,t,M.walk(n,program(xs,ys),S.word(i),r,S.word(j)))

def agreement(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {entry(xs,ys,i) == L.result(xs,ys,i) : S.Value}:
  answer(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(ys)),xs,ys,i,S.row_at(ys,i))


def valid(n: Nat, xs: List<&2,List<&2,Nat>>, ids: List<&2,Nat>, j: Nat) -> Bool:
  S.acyclic(n,xs,6n,True{},S.Always{},ids,j)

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

def finite(n: Nat, +xs: List<&2,List<&2,Nat>>, +ids: List<&2,Nat>, +j: Nat,
           ok: A.Truth(valid(n,xs,ids,j))) ->
  H.Total(False{},L.scan(n,xs,j)):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +i = j
      +link = L.link(xs,i)
      +test = L.empty(S.row_at(xs,i))
      +tail = L.scan(k,xs,link)
      safe(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.seen(ids,i),test,valid(k,xs,i <> ids,link),
        tail,ok,proof => finite(k,xs,i <> ids,link,proof))

def rule(+x: Bool, +y: Bool, +z: Bool, +yes: Bool, +path: Bool) ->
  {S.choose(S.bit(x),S.bit(True{}),S.choose(S.bit(y),S.bit(True{}),S.choose(S.bit(z),S.bit(True{}),
     S.choose(S.bit(yes),S.bit(path),S.bit(False{}))))) ==
   S.bit(Bool.or(Bool.or(x,Bool.or(y,z)),Bool.and(yes,path))) : S.Value}:
  match x y z yes:
    case True{} _ _ _: {==}
    case False{} True{} _ _: {==}
    case False{} False{} True{} _: {==}
    case False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{}: {==}

def enough(+zero: Bool, +skip: Bool, +inside: Bool, +variant: Bool, +path: Bool, +v: S.Value,
           ok: A.Truth(Bool.or(skip,Bool.and(inside,path))), go: A.Truth(path) -> H.Total(False{},v)) ->
  H.Total(False{},L.classify(zero,skip,inside,variant,v)):
  match zero skip inside variant:
    case True{} _ _ _: (True{},{==})
    case False{} True{} _ _: (False{},{==})
    case False{} False{} False{} _: match ok:
    case False{} False{} True{} False{}: (False{},{==})
    case False{} False{} True{} True{}: go(ok)

def condition(neg: Bool, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +t: List<&2,Nat>) -> S.Value:
  +tag = S.within(inside,S.word(S.cell(t,0n)))
  +decl = S.within(inside,S.word(S.cell(t,3n)))
  +size = S.within(inside,S.word(S.cell(t,7n)))
  +first = S.within(inside,S.word(S.cell(t,4n)))
  S.choose(S.bit(neg),S.bit(True{}),S.choose(S.bit(inside),
    S.binary(S.Or{},S.Exact{},S.binary(S.Ne{},S.Exact{},tag,S.word(8n)),
      S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},decl,S.word(0n)),
        S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},size,S.word(0n)),
          S.binary(S.And{},S.Exact{},S.binary(S.Lt{},S.Exact{},decl,S.word(S.rows(xs))),
            S.check_path(first,S.table(xs),6n,True{},S.Always{}))))),S.bit(False{})))

def impossible(v: S.Value, bad: A.Truth(False{})) -> H.Total(False{},v):
  match bad:

def total(+neg: Bool, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +t: List<&2,Nat>,
          ok: {condition(neg,inside,xs,t) == S.bit(True{}) : S.Value}) ->
  H.Total(False{},L.start(neg,inside,L.lookup(xs,t,L.scan(1n+S.rows(xs),xs,S.cell(t,4n))))):
  match neg inside:
    case True{} _: (False{},{==})
    case False{} False{}:
      impossible(S.Fault{},D.truth(False{},ok))
    case False{} True{}:
      +n : Nat = 1n+S.rows(xs)
      +decl = S.cell(t,3n)
      +i = S.cell(t,4n)
      +fits = Nat.is_lt(decl,S.rows(xs))
      +path = valid(n,xs,[],i)
      +allowed = Bool.or(L.skip(t),Bool.and(fits,path))
      +checked = rule(Nat.is_ne(S.cell(t,0n),8n),Cmp.is_lt(Z.compare(decl,0n)),
        Cmp.is_lt(Z.compare(S.cell(t,7n),0n)),fits,path)
      enough(L.array(t),L.skip(t),fits,Nat.is_eq(D.wide(D.value(xs,decl,2n)),8n),path,L.scan(n,xs,i),
        D.truth(allowed,%checked : {_ == S.bit(True{}) : S.Value} ok),proof => finite(n,xs,[],i,proof))
