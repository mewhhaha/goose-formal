import Base
import ./Bits.bend as Bit
import ./Bounds.bend as A
import ./Capture.bend as C
import ./Contracts.bend as Calls
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./LAWS.bend as L
import ./GuardedPath.bend as H
import ./LinkedGuard.bend as J
import ./ListLinks.bend as Links
import ./MemoRows.bend as Rows
import ./Model.bend as M
import ./NSName.bend as Y
import ./Names.bend as N
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TokenRanges.bend as O

# The statements after the loop, for both the model and the source. They
# only differ in how the last program is passed to the returned pair.
def set(+p: S.Value, sym: S.Value, column: Nat, v: S.Value) -> S.Value:
  S.update(S.apply(~S.revise,S.member(p,11n),S.apply(~S.pair,sym,S.apply(~S.pair,S.word(column),v))),p,11n)

def node(p: S.Value, at: S.Value, k: Nat) -> S.Value:
  S.apply(~S.column,S.member(p,4n),S.apply(~S.pair,S.widen32(at),S.word(k)))

def flagged(v: S.Value, mask: Nat) -> S.Value:
  S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},v,S.word(mask)),S.word(0n))

def constant(+p: S.Value, owner: S.Value, at: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},flagged(node(p,at,1n),2n),
    flagged(S.apply(~S.column,S.member(p,5n),S.apply(~S.pair,owner,S.word(5n))),4n))

def lock(+p: S.Value, +sym: S.Value, owner: S.Value, at: S.Value) -> S.Value:
  S.choose(constant(p,owner,at),set(p,sym,5n,S.binary(S.AndNot64{},S.Exact{},
    S.apply(~S.column,S.member(p,11n),S.apply(~S.pair,sym,S.word(5n))),S.word(8n))),p)

def answer(model: Bool, +p: S.Value) -> S.Value:
  match model:
    case True{}: S.chain(p,+v => S.apply(~S.pair,S.bit(True{}),v))
    case False{}: S.seq(p,S.apply(~S.pair,S.bit(True{}),p))

def writes(+model: Bool, +p: S.Value, +sym: S.Value, +owner: S.Value, +at: S.Value) -> S.Value:
  S.chain(set(p,sym,13n,S.widen32(at)),+v =>
    S.chain(set(v,sym,1n,S.widen32(node(v,at,10n))),+w => answer(model,lock(w,sym,owner,at))))

def finish(+model: Bool, +p: S.Value, +sym: S.Value, +owner: S.Value, +at: S.Value) -> S.Value:
  S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt32{},S.Exact{},at,S.word(0n)),
      S.binary(S.SignedLt32{},S.Exact{},node(p,at,10n),S.word(0n))),
    S.apply(~S.pair,S.bit(False{}),p),writes(model,p,sym,owner,at))

def put(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +k: Nat, +v: Nat,
        live: {Nat.is_lt(sym,S.rows(ss)) == True{} : Bool}) ->
  {set(L.record(data,xs,ys,ts,ss),S.word(sym),k,S.word(v)) == L.record(data,xs,ys,ts,S.replaced(ss,sym,k,v)) : S.Value}:
  %Links.allowed(ss,sym,k,v,live) :
    {set(L.record(data,xs,ys,ts,ss),S.word(sym),k,S.word(v)) == S.update(_,L.record(data,xs,ys,ts,ss),11n) : S.Value}
  {==}

def kept(+ss: List<&2,List<&2,Nat>>, +sym: Nat, +k: Nat, +v: Nat, live: {Nat.is_lt(sym,S.rows(ss)) == True{} : Bool}) ->
  {Nat.is_lt(sym,S.rows(S.replaced(ss,sym,k,v))) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(S.replaced(ss,sym,k,v)),S.rows(ss),Rows.length(ss,sym,k,v)) :
    {Nat.is_lt(sym,_) == True{} : Bool}
  live

def locking(a: Bool, b: Bool, +q: S.Value, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat,
            yes: {q == L.record(data,xs,ys,ts,L.locked(True{},ss,sym)) : S.Value}) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b)),q,L.record(data,xs,ys,ts,ss)) ==
    L.record(data,xs,ys,ts,L.locked(Bool.or(a,b),ss,sym)) : S.Value}:
  match a b:
    case True{} _: yes
    case False{} True{}: yes
    case False{} False{}: {==}

def change(+p: S.Value, sym: Nat, old: Nat, b: Bool) -> S.Value:
  set(p,S.word(sym),5n,S.binary(S.AndNot64{},S.Exact{},S.within(b,S.word(old)),S.word(8n)))

def locks(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat, +i: Nat,
          +live: {Nat.is_lt(sym,S.rows(ss)) == True{} : Bool}, owned: {Nat.is_lt(owner,S.rows(ts)) == True{} : Bool}, here: {Nat.is_lt(D.wide(i),S.rows(ys)) == True{} : Bool}) ->
  {lock(L.record(data,xs,ys,ts,ss),S.word(sym),S.word(owner),S.word(i)) ==
    L.record(data,xs,ys,ts,L.locked(L.constant(S.row_at(ys,D.wide(i)),S.row_at(ts,owner)),ss,sym)) : S.Value}:
  +p = L.record(data,xs,ys,ts,ss)
  +field = S.cell(S.row_at(ys,D.wide(i)),1n)
  +kind = S.cell(S.row_at(ts,owner),5n)
  +old = S.cell(S.row_at(ss,sym),5n)
  +goal = L.record(data,xs,ys,ts,L.locked(L.constant(S.row_at(ys,D.wide(i)),S.row_at(ts,owner)),ss,sym))
  %Equal.sym(Bool,Nat.is_lt(D.wide(i),S.rows(ys)),True{},here) :
    {S.choose(S.binary(S.Or{},S.Exact{},flagged(S.within(_,S.word(field)),2n),
        flagged(S.within(Nat.is_lt(owner,S.rows(ts)),S.word(kind)),4n)),change(p,sym,old,Nat.is_lt(sym,S.rows(ss))),p) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_lt(owner,S.rows(ts)),True{},owned) :
    {S.choose(S.binary(S.Or{},S.Exact{},flagged(S.word(field),2n),
        flagged(S.within(_,S.word(kind)),4n)),change(p,sym,old,Nat.is_lt(sym,S.rows(ss))),p) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_lt(sym,S.rows(ss)),True{},live) :
    {S.choose(S.binary(S.Or{},S.Exact{},flagged(S.word(field),2n),flagged(S.word(kind),4n)),change(p,sym,old,_),p) == goal : S.Value}
  locking(Nat.is_ne(Bit.masked(64n,field,2n),0n),Nat.is_ne(Bit.masked(64n,kind,4n),0n),change(p,sym,old,True{}),data,xs,ys,ts,ss,sym,
    put(data,xs,ys,ts,ss,sym,5n,Bit.and_not(64n,old,8n),live))

def answered(model: Bool, +p: S.Value) -> {answer(model,p) == S.seq(p,S.apply(~S.pair,S.bit(True{}),p)) : S.Value}:
  match model p:
    case True{} S.Good{x}: {==}
    case True{} S.Fault{}: {==}
    case False{} _: {==}

def written(+model: Bool, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat, +i: Nat,
            +live: {Nat.is_lt(sym,S.rows(ss)) == True{} : Bool}, owned: {Nat.is_lt(owner,S.rows(ts)) == True{} : Bool}, +here: {Nat.is_lt(D.wide(i),S.rows(ys)) == True{} : Bool}) ->
  {writes(model,L.record(data,xs,ys,ts,ss),S.word(sym),S.word(owner),S.word(i)) ==
    L.pair(True{},data,xs,ys,ts,L.locked(L.constant(S.row_at(ys,D.wide(i)),S.row_at(ts,owner)),L.bound(ss,sym,i,S.cell(S.row_at(ys,D.wide(i)),10n)),sym)) : S.Value}:
  +j = D.wide(i)
  +kind = S.cell(S.row_at(ys,j),10n)
  +one = S.replaced(ss,sym,13n,j)
  +two = S.replaced(one,sym,1n,D.wide(kind))
  +p = L.record(data,xs,ys,ts,ss)
  +q = L.record(data,xs,ys,ts,one)
  +r = L.record(data,xs,ys,ts,two)
  +s = S.word(sym)
  +o = S.word(owner)
  +at = S.word(i)
  +field = S.row_at(ys,j)
  +last = L.record(data,xs,ys,ts,L.locked(L.constant(field,S.row_at(ts,owner)),two,sym))
  +goal = L.pair(True{},data,xs,ys,ts,L.locked(L.constant(field,S.row_at(ts,owner)),two,sym))
  +live1 = kept(ss,sym,13n,j,live)
  +live2 = kept(one,sym,1n,D.wide(kind),live1)
  %Equal.sym(S.Value,set(p,s,13n,S.word(j)),q,put(data,xs,ys,ts,ss,sym,13n,j,live)) :
    {S.chain(_,+v => S.chain(set(v,s,1n,S.widen32(node(v,at,10n))),+w => answer(model,lock(w,s,o,at)))) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(ys)),True{},here) :
    {S.chain(set(q,s,1n,S.widen32(S.within(_,S.word(kind)))),+w => answer(model,lock(w,s,o,at))) == goal : S.Value}
  %Equal.sym(S.Value,set(q,s,1n,S.word(D.wide(kind))),r,put(data,xs,ys,ts,one,sym,1n,D.wide(kind),live1)) :
    {S.chain(_,+w => answer(model,lock(w,s,o,at))) == goal : S.Value}
  %Equal.sym(S.Value,lock(r,s,o,at),last,locks(data,xs,ys,ts,two,sym,owner,i,live2,owned,here)) :
    {answer(model,_) == goal : S.Value}
  answered(model,last)

def exiting(neg: Bool, +no: S.Value, +w: S.Value, +out: S.Value, ok: {w == out : S.Value}) ->
  {S.choose(S.bit(neg),no,w) == Bool.pick(S.Value,neg,no,out) : S.Value}:
  match neg:
    case True{}: {==}
    case False{}: ok

def exits(neg: Bool, inside: Bool, +kind: Nat, +no: S.Value, +w: S.Value, +out: S.Value,
          ok: {inside == True{} : Bool} -> {w == out : S.Value}) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.bit(neg),S.binary(S.SignedLt32{},S.Exact{},S.within(inside,S.word(kind)),S.word(0n))),no,w) ==
   Bool.pick(S.Value,neg,no,S.within(inside,Bool.pick(S.Value,Cmp.is_lt(Z.compare32(kind,0n)),no,out))) : S.Value}:
  match neg inside:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}: exiting(Cmp.is_lt(Z.compare32(kind,0n)),no,w,out,ok({==}))

def finished(+model: Bool, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat, +i: Nat,
             +live: {Nat.is_lt(sym,S.rows(ss)) == True{} : Bool}, +owned: {Nat.is_lt(owner,S.rows(ts)) == True{} : Bool}) ->
  {finish(model,L.record(data,xs,ys,ts,ss),S.word(sym),S.word(owner),S.word(i)) == L.settle(data,xs,ys,ts,ss,sym,owner,i) : S.Value}:
  +field = S.row_at(ys,D.wide(i))
  +w = writes(model,L.record(data,xs,ys,ts,ss),S.word(sym),S.word(owner),S.word(i))
  exits(Cmp.is_lt(Z.compare32(i,0n)),Nat.is_lt(D.wide(i),S.rows(ys)),S.cell(field,10n),L.pair(False{},data,xs,ys,ts,ss),w,
    L.pair(True{},data,xs,ys,ts,L.locked(L.constant(field,S.row_at(ts,owner)),L.bound(ss,sym,i,S.cell(field,10n)),sym)),
    here => written(model,data,xs,ys,ts,ss,sym,owner,i,live,owned,here))


# The model, or the captured tree with or without callee contracts.
type Mode is Data:
  Model{}
  Source{checked: Bool, policy: S.Policy}

def tree(checked: Bool) -> G.Expr:
  Bool.pick(G.Expr,checked,Calls.enforce(C.tree(),Requires.rules()),C.tree())

def policy(checked: Bool, p: S.Policy) -> S.Policy:
  Bool.pick(S.Policy,checked,S.Exact{},p)

def rooted(checked: Bool) -> G.Expr:
  Bool.pick(G.Expr,checked,Calls.guard(Requires.rules(),1n,Calls.enforce(C.body1(),Requires.rules())),C.body1())

def root(mode: Mode, +p: S.Value, +v: S.Value, env: G.Env) -> S.Value:
  match mode:
    case Model{}: M.fn21026(p,v)
    case Source{+checked,policy1}: S.seq(p,S.seq(v,G.execute(rooted(checked),G.Bind{5n,v,G.Bind{4n,p,env}},policy(checked,policy1))))

def structure(neg: Bool, inside: Bool, eligible: Bool, here: Bool, usable: Bool) -> S.Value:
  Bool.pick(S.Value,neg,S.bit(False{}),S.within(inside,
    Bool.pick(S.Value,eligible,S.within(here,S.bit(usable)),S.bit(False{}))))

def both(a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def rule(neg: Bool, +inside: Bool, kind: Bool, sign: Bool, here: Bool) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.bit(neg),both(S.bit(inside),S.binary(S.Or{},S.Exact{},
    S.invert(both(S.within(inside,S.bit(kind)),S.within(inside,S.bit(sign)))),S.within(inside,S.bit(here)))))

def queried(neg: Bool, +inside: Bool, kind: Bool, sign: Bool, +here: Bool, tag: Nat, flags: Nat) -> S.Value:
  S.choose(S.bit(neg),S.bit(False{}),S.seq(S.within(inside,S.bit(True{})),
    both(both(both(S.bit(kind),S.bit(sign)),S.binary(S.Eq{},S.Exact{},S.widen32(S.within(here,S.word(tag))),S.word(5n))),
      S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.within(here,S.word(flags)),S.power(43n)),S.word(0n)))))

def bits(a: Bool, b: Bool) -> {both(S.bit(a),S.bit(b)) == S.bit(Bool.and(a,b)) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} _: {==}

def query(neg: Bool, inside: Bool, kind: Bool, sign: Bool, here: Bool, +tag: Nat, +flags: Nat) ->
  {queried(neg,inside,kind,sign,here,tag,flags) ==
    structure(neg,inside,Bool.and(kind,sign),here,Bool.and(Nat.is_eq(D.wide(tag),5n),Nat.is_ne(Bit.single(43n,flags),0n))) : S.Value}:
  match neg inside kind sign here:
    case True{} _ _ _ _: {==}
    case False{} False{} _ _ _: {==}
    case False{} True{} False{} _ _: {==}
    case False{} True{} True{} False{} _: {==}
    case False{} True{} True{} True{} False{}: {==}
    case False{} True{} True{} True{} True{}: bits(Nat.is_eq(D.wide(tag),5n),Nat.is_ne(Bit.single(43n,flags),0n))

def protected(neg: Bool, inside: Bool, kind: Bool, sign: Bool, here: Bool, +tag: Nat, +flags: Nat) ->
  {S.choose(rule(neg,inside,kind,sign,here),queried(neg,inside,kind,sign,here,tag,flags),S.Fault{}) ==
    queried(neg,inside,kind,sign,here,tag,flags) : S.Value}:
  match neg inside kind sign here:
    case True{} _ _ _ _: {==}
    case False{} False{} _ _ _: {==}
    case False{} True{} False{} _ _: {==}
    case False{} True{} True{} False{} _: {==}
    case False{} True{} True{} True{} False{}: {==}
    case False{} True{} True{} True{} True{}: {==}

def compare(op: S.Op, a: S.Value, b: Nat) -> S.Value:
  S.binary(op,S.Exact{},a,S.word(b))

# The same query before the type row is known to exist.
def reading(neg: Bool, +r: S.Value, +ys: List<&2,List<&2,Nat>>) -> S.Value:
  +at = S.member(r,3n)
  S.choose(S.bit(neg),S.bit(False{}),S.seq(r,
    both(both(both(compare(S.Eq{},S.member(r,0n),8n),compare(S.SignedGe{},at,0n)),
        compare(S.Eq{},S.widen32(S.apply(~S.column,S.table(ys),S.apply(~S.pair,at,S.word(2n)))),5n)),
      compare(S.Ne{},S.binary(S.BitAnd{64n},S.Exact{},S.apply(~S.column,S.table(ys),S.apply(~S.pair,at,S.word(1n))),S.power(43n)),0n))))

def ruling(neg: Bool, +inside: Bool, row: List<&2,Nat>, limit: Nat) -> S.Value:
  +row = row
  +at = S.within(inside,S.word(S.cell(row,3n)))
  S.binary(S.Or{},S.Exact{},S.bit(neg),both(S.bit(inside),S.binary(S.Or{},S.Exact{},
    S.invert(both(compare(S.Eq{},S.within(inside,S.word(S.cell(row,0n))),8n),compare(S.SignedGe{},at,0n))),
    compare(S.Lt{},at,limit))))

def loaded(neg: Bool, inside: Bool, +row: List<&2,Nat>, +ys: List<&2,List<&2,Nat>>) -> S.Value:
  +at = S.cell(row,3n)
  queried(neg,inside,L.structure(row),Cmp.is_ge(Z.compare(at,0n)),Nat.is_lt(at,S.rows(ys)),
    S.cell(S.row_at(ys,at),2n),S.cell(S.row_at(ys,at),1n))

def reads(+neg: Bool, inside: Bool, +row: List<&2,Nat>, +ys: List<&2,List<&2,Nat>>) ->
  {reading(neg,S.within(inside,S.Good{S.Row{row}}),ys) == loaded(neg,inside,row,ys) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def checks(neg: Bool, inside: Bool, +row: List<&2,Nat>, +ys: List<&2,List<&2,Nat>>) ->
  {S.choose(ruling(neg,inside,row,S.rows(ys)),reading(neg,S.within(inside,S.Good{S.Row{row}}),ys),S.Fault{}) ==
    loaded(neg,inside,row,ys) : S.Value}:
  match neg inside:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}:
      +at = S.cell(row,3n)
      protected(False{},True{},L.structure(row),Cmp.is_ge(Z.compare(at,0n)),Nat.is_lt(at,S.rows(ys)),
        S.cell(S.row_at(ys,at),2n),S.cell(S.row_at(ys,at),1n))

def reduces(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +owner: Nat, +env: G.Env, mode: Mode) ->
  {root(mode,L.record(data,xs,ys,ts,ss),S.word(owner),env) ==
    loaded(L.negative(owner),Nat.is_lt(owner,S.rows(ts)),S.row_at(ts,owner),ys) : S.Value}:
  match mode:
    case Model{}: reads(L.negative(owner),Nat.is_lt(owner,S.rows(ts)),S.row_at(ts,owner),ys)
    case Source{False{},S.Exact{}}: reads(L.negative(owner),Nat.is_lt(owner,S.rows(ts)),S.row_at(ts,owner),ys)
    case Source{False{},S.Modulo{m}}: reads(L.negative(owner),Nat.is_lt(owner,S.rows(ts)),S.row_at(ts,owner),ys)
    case Source{True{},_}: checks(L.negative(owner),Nat.is_lt(owner,S.rows(ts)),S.row_at(ts,owner),ys)


# The walk. Its guard, exit test, link and exit statements are the
# captured ones, and every visit resizes the comparison.
type Part is Data:
  Guard{}
  Stop{}
  Found{}
  Link{}
  Rest{}

def pick(which: Part, guard: G.Expr, stop: G.Expr, found: G.Expr, link: G.Expr, rest: G.Expr) -> G.Expr:
  match which:
    case Guard{}: guard
    case Stop{}: stop
    case Found{}: found
    case Link{}: link
    case Rest{}: rest

def find(e: G.Expr, which: Part) -> G.Expr:
  match e:
    case G.Block{x}: find(x,which)
    case G.If{_,_,no}: find(no,which)
    case G.Let{_,_,G.Walk{r,t,s,guard,stop,found,link,rest}}: pick(which,guard,stop,found,link,rest)
    case G.Let{_,_,rest}: find(rest,which)
    case _: G.Abort{}

def loop(+checked: Bool, n: Nat) -> G.Expr:
  G.walk(n,7n,find(tree(checked),Guard{}),find(tree(checked),Stop{}),find(tree(checked),Found{}),
    find(tree(checked),Link{}),find(tree(checked),Rest{}))

def cycle(+checked: Bool, n: Nat, +env: G.Env, p: S.Policy) -> S.Value:
  G.execute(G.rank_scopes(loop(checked,n),env),env,policy(checked,p))

def callee(checked: Bool, +env: G.Env, p: S.Policy) -> S.Value:
  Bool.pick(S.Value,checked,Y.compare(env),Y.run(env,p))

def invoke(checked: Bool, +p: S.Value, +a: S.Value, +b: S.Value, env: G.Env, how: S.Policy) -> S.Value:
  base : G.Env = G.Bind{2n+Y.first(),b,G.Bind{1n+Y.first(),a,G.Bind{Y.first(),p,env}}}
  S.seq(p,S.seq(a,S.seq(b,callee(checked,base,how))))

def name(p: S.Value, sym: S.Value) -> S.Value:
  S.apply(~S.column,S.member(p,11n),S.apply(~S.pair,sym,S.word(0n)))

def named(p: S.Value, at: S.Value) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},node(p,at,1n),S.power(19n)),S.word(0n))

def visit(at: S.Value, candidate: S.Value, test: S.Value, +out: S.Value, more: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe32{},S.Exact{},at,S.word(0n)),S.choose(both(candidate,test),out,more),out)

def pass(+checked: Bool, +p: S.Value, +one: S.Value, +two: S.Value, +owner: S.Value, +at: S.Value, +env: G.Env, how: S.Policy, more: S.Value) -> S.Value:
  visit(at,named(p,at),invoke(checked,p,S.widen32(node(p,at,3n)),name(p,two),env,how),
    finish(False{},p,one,owner,at),S.seq(node(p,at,6n),more))

def turn(+checked: Bool, +n: Nat, +env: G.Env, +how: S.Policy) ->
  {cycle(checked,1n+n,env,how) ==
    pass(checked,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n),G.lookup(env,3n),G.lookup(env,7n),env,how,
      cycle(checked,n,G.Bind{7n,node(G.lookup(env,0n),G.lookup(env,7n),6n),env},how)) : S.Value}:
  match checked how:
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{m}: {==}
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}


def rest(ys: List<&2,List<&2,Nat>>, ts: List<&2,List<&2,Nat>>, ss: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{4n,S.Table{ys},S.Field{5n,S.Table{ts},S.Field{11n,S.Table{ss},S.EmptyRecord{}}}}

def settle(v: S.Value, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat) -> S.Value:
  L.resume(v,j => L.settle(data,xs,ys,ts,ss,sym,owner,j))

def clear(inside: Bool, flags: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.within(inside,S.word(flags)),S.power(19n)),S.word(0n))

def decide(sign: Cmp, candidate: Bool, ok: Bool, test: Bool, +i: Nat, +out: S.Value, +more: S.Value, +rest: S.Value,
           +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat,
           found: {out == L.settle(data,xs,ys,ts,ss,sym,owner,i) : S.Value},
           skip: {more == settle(rest,data,xs,ys,ts,ss,sym,owner) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.choose(both(S.bit(candidate),S.within(ok,S.bit(test))),out,more),out) ==
    settle(L.step(Cmp.is_lt(sign),True{},i,L.visit(candidate,S.within(ok,S.bit(test)),i,rest)),data,xs,ys,ts,ss,sym,owner) : S.Value}:
  match sign candidate ok test:
    case LT{} _ _ _: found
    case EQ{} False{} _ _: skip
    case EQ{} True{} False{} _: {==}
    case EQ{} True{} True{} True{}: found
    case EQ{} True{} True{} False{}: skip
    case GT{} False{} _ _: skip
    case GT{} True{} False{} _: {==}
    case GT{} True{} True{} True{}: found
    case GT{} True{} True{} False{}: skip

def outside(sign: Cmp, +i: Nat, +flags: Nat, +test: S.Value, +out: S.Value, +more: S.Value, +v: S.Value,
            +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat,
            found: {out == L.settle(data,xs,ys,ts,ss,sym,owner,i) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.choose(both(clear(False{},flags),test),out,more),out) ==
    settle(L.step(Cmp.is_lt(sign),False{},i,v),data,xs,ys,ts,ss,sym,owner) : S.Value}:
  match sign:
    case LT{}: found
    case EQ{}: {==}
    case GT{}: {==}

def supported(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +id: Nat, +token: Nat) -> Bool:
  N.safe(Nat.is_eq(id,token),S.count(data),N.load(xs,id),N.load(xs,token))

def matching(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +id: Nat, +token: Nat) -> Bool:
  N.answer(Nat.is_eq(id,token),data,N.load(xs,id),N.load(xs,token))

def inspected(inside: Bool, +i: Nat, +flags: Nat, +id: Nat, +token: Nat, +test: S.Value, +out: S.Value, +more: S.Value, +v: S.Value,
              +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat,
              +found: {out == L.settle(data,xs,ys,ts,ss,sym,owner,i) : S.Value},
              name: {inside == True{} : Bool} -> {test == L.spelling(data,xs,id,token) : S.Value},
              skip: {inside == True{} : Bool} -> {more == settle(v,data,xs,ys,ts,ss,sym,owner) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(Z.compare32(i,0n))),S.choose(both(clear(inside,flags),test),out,more),out) ==
    settle(L.step(Cmp.is_lt(Z.compare32(i,0n)),inside,i,L.visit(Nat.is_eq(Bit.single(19n,flags),0n),L.spelling(data,xs,id,token),i,v)),data,xs,ys,ts,ss,sym,owner) : S.Value}:
  match inside:
    case False{}:
      outside(Z.compare32(i,0n),i,flags,test,out,more,L.visit(Nat.is_eq(Bit.single(19n,flags),0n),L.spelling(data,xs,id,token),i,v),data,xs,ys,ts,ss,sym,owner,found)
    case True{}:
      %Equal.sym(S.Value,test,L.spelling(data,xs,id,token),name({==})) :
        {S.choose(S.bit(Cmp.is_ge(Z.compare32(i,0n))),S.choose(both(clear(True{},flags),_),out,more),out) ==
          settle(L.step(Cmp.is_lt(Z.compare32(i,0n)),True{},i,L.visit(Nat.is_eq(Bit.single(19n,flags),0n),L.spelling(data,xs,id,token),i,v)),data,xs,ys,ts,ss,sym,owner) : S.Value}
      decide(Z.compare32(i,0n),Nat.is_eq(Bit.single(19n,flags),0n),supported(data,xs,id,token),matching(data,xs,id,token),i,out,more,v,data,xs,ys,ts,ss,sym,owner,found,skip({==}))

def compare_names(mode: Mode, +p: S.Value, +a: S.Value, +b: S.Value, +env: G.Env) -> S.Value:
  match mode:
    case Model{}: M.fn18718(p,a,b)
    case Source{checked,how}: invoke(checked,p,a,b,env,how)

def spelled(mode: Mode, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +id: Nat, +token: Nat, +env: G.Env) ->
  {compare_names(mode,L.record(data,xs,ys,ts,ss),S.word(id),S.word(token),env) == L.spelling(data,xs,id,token) : S.Value}:
  match mode:
    case Model{}:
      %N.reduced(Nat.is_eq(id,token),data,N.load(xs,id),N.load(xs,token),N.ready(xs,id),N.ready(xs,token)) :
        {M.fn18718(L.record(data,xs,ys,ts,ss),S.word(id),S.word(token)) == _ : S.Value}
      Y.shallow(data,xs,rest(ys,ts,ss),id,token)
    case Source{False{},how}:
      %N.reduced(Nat.is_eq(id,token),data,N.load(xs,id),N.load(xs,token),N.ready(xs,id),N.ready(xs,token)) :
        {invoke(False{},L.record(data,xs,ys,ts,ss),S.word(id),S.word(token),env,how) == _ : S.Value}
      Y.exact(how,data,xs,rest(ys,ts,ss),id,token,env)
    case Source{True{},how}:
      %N.reduced(Nat.is_eq(id,token),data,N.load(xs,id),N.load(xs,token),N.ready(xs,id),N.ready(xs,token)) :
        {invoke(True{},L.record(data,xs,ys,ts,ss),S.word(id),S.word(token),env,how) == _ : S.Value}
      Y.call(data,xs,rest(ys,ts,ss),id,token,env)

# The two operands are read first. Both rows exist on this path.
def reading_names(+mode: Mode, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +i: Nat, +env: G.Env,
                  live: {Nat.is_lt(sym,S.rows(ss)) == True{} : Bool}, here: {Nat.is_lt(D.wide(i),S.rows(ys)) == True{} : Bool}) ->
  {compare_names(mode,L.record(data,xs,ys,ts,ss),S.widen32(node(L.record(data,xs,ys,ts,ss),S.word(i),3n)),name(L.record(data,xs,ys,ts,ss),S.word(sym)),env) ==
    L.spelling(data,xs,D.wide(S.cell(S.row_at(ys,D.wide(i)),3n)),S.cell(S.row_at(ss,sym),0n)) : S.Value}:
  +p = L.record(data,xs,ys,ts,ss)
  +id = S.cell(S.row_at(ys,D.wide(i)),3n)
  +token = S.cell(S.row_at(ss,sym),0n)
  +goal = L.spelling(data,xs,D.wide(id),token)
  %Equal.sym(Bool,Nat.is_lt(D.wide(i),S.rows(ys)),True{},here) :
    {compare_names(mode,p,S.widen32(S.within(_,S.word(id))),S.within(Nat.is_lt(sym,S.rows(ss)),S.word(token)),env) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_lt(sym,S.rows(ss)),True{},live) :
    {compare_names(mode,p,S.word(D.wide(id)),S.within(_,S.word(token)),env) == goal : S.Value}
  spelled(mode,data,xs,ys,ts,ss,D.wide(id),token,env)

def one(+mode: Mode, +model: Bool, +k: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat, +i: Nat, +env: G.Env, +more: S.Value,
        +live: {Nat.is_lt(sym,S.rows(ss)) == True{} : Bool}, +owned: {Nat.is_lt(owner,S.rows(ts)) == True{} : Bool},
        next: {Nat.is_lt(D.wide(i),S.rows(ys)) == True{} : Bool} -> {more == settle(L.find(k,data,xs,ys,S.cell(S.row_at(ss,sym),0n),S.cell(S.row_at(ys,D.wide(i)),6n)),data,xs,ys,ts,ss,sym,owner) : S.Value}) ->
  {visit(S.word(i),named(L.record(data,xs,ys,ts,ss),S.word(i)),
      compare_names(mode,L.record(data,xs,ys,ts,ss),S.widen32(node(L.record(data,xs,ys,ts,ss),S.word(i),3n)),name(L.record(data,xs,ys,ts,ss),S.word(sym)),env),
      finish(model,L.record(data,xs,ys,ts,ss),S.word(sym),S.word(owner),S.word(i)),more) ==
    settle(L.find(1n+k,data,xs,ys,S.cell(S.row_at(ss,sym),0n),i),data,xs,ys,ts,ss,sym,owner) : S.Value}:
  +p = L.record(data,xs,ys,ts,ss)
  +field = S.row_at(ys,D.wide(i))
  +token = S.cell(S.row_at(ss,sym),0n)
  inspected(Nat.is_lt(D.wide(i),S.rows(ys)),i,S.cell(field,1n),D.wide(S.cell(field,3n)),token,
    compare_names(mode,p,S.widen32(node(p,S.word(i),3n)),name(p,S.word(sym)),env),
    finish(model,p,S.word(sym),S.word(owner),S.word(i)),more,L.find(k,data,xs,ys,token,S.cell(field,6n)),data,xs,ys,ts,ss,sym,owner,
    finished(model,data,xs,ys,ts,ss,sym,owner,i,live,owned),here => reading_names(mode,data,xs,ys,ts,ss,sym,i,env,live,here),next)

def linked(+k: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat, +i: Nat,
           ih: {M.walk(k,L.record(data,xs,ys,ts,ss),S.word(sym),S.word(sym),S.word(owner),S.word(S.cell(S.row_at(ys,D.wide(i)),6n))) ==
                 settle(L.find(k,data,xs,ys,S.cell(S.row_at(ss,sym),0n),S.cell(S.row_at(ys,D.wide(i)),6n)),data,xs,ys,ts,ss,sym,owner) : S.Value},
           here: {Nat.is_lt(D.wide(i),S.rows(ys)) == True{} : Bool}) ->
  {S.bind(node(L.record(data,xs,ys,ts,ss),S.word(i),6n),+v => M.walk(k,L.record(data,xs,ys,ts,ss),S.word(sym),S.word(sym),S.word(owner),v)) ==
    settle(L.find(k,data,xs,ys,S.cell(S.row_at(ss,sym),0n),S.cell(S.row_at(ys,D.wide(i)),6n)),data,xs,ys,ts,ss,sym,owner) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(D.wide(i),S.rows(ys)),True{},here) :
    {S.bind(S.within(_,S.word(S.cell(S.row_at(ys,D.wide(i)),6n))),+v => M.walk(k,L.record(data,xs,ys,ts,ss),S.word(sym),S.word(sym),S.word(owner),v)) ==
      settle(L.find(k,data,xs,ys,S.cell(S.row_at(ss,sym),0n),S.cell(S.row_at(ys,D.wide(i)),6n)),data,xs,ys,ts,ss,sym,owner) : S.Value}
  ih

def modelled(n: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat, +i: Nat, +live: {Nat.is_lt(sym,S.rows(ss)) == True{} : Bool}, +owned: {Nat.is_lt(owner,S.rows(ts)) == True{} : Bool}) ->
  {M.walk(n,L.record(data,xs,ys,ts,ss),S.word(sym),S.word(sym),S.word(owner),S.word(i)) ==
    settle(L.find(n,data,xs,ys,S.cell(S.row_at(ss,sym),0n),i),data,xs,ys,ts,ss,sym,owner) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      one(Model{},True{},k,data,xs,ys,ts,ss,sym,owner,i,G.EmptyEnv{},
        S.bind(node(L.record(data,xs,ys,ts,ss),S.word(i),6n),+v => M.walk(k,L.record(data,xs,ys,ts,ss),S.word(sym),S.word(sym),S.word(owner),v)),live,owned,
        here => linked(k,data,xs,ys,ts,ss,sym,owner,i,modelled(k,data,xs,ys,ts,ss,sym,owner,S.cell(S.row_at(ys,D.wide(i)),6n),live,owned),here))

# The environment grows by one cursor binding per visit.
def rebind(+checked: Bool, +n: Nat, +env: G.Env, +how: S.Policy, +p: S.Value, +one1: S.Value, +two: S.Value, +owner: S.Value, +at: S.Value,
           e0: {G.lookup(env,0n) == p : S.Value}, e1: {G.lookup(env,1n) == one1 : S.Value}, e2: {G.lookup(env,2n) == two : S.Value},
           e3: {G.lookup(env,3n) == owner : S.Value}, e7: {G.lookup(env,7n) == at : S.Value}) ->
  {cycle(checked,1n+n,env,how) ==
    pass(checked,p,one1,two,owner,at,env,how,cycle(checked,n,G.Bind{7n,node(p,at,6n),env},how)) : S.Value}:
  +goal = cycle(checked,1n+n,env,how)
  %e7 : {goal == pass(checked,p,one1,two,owner,_,env,how,cycle(checked,n,G.Bind{7n,node(p,_,6n),env},how)) : S.Value}
  +at1 = G.lookup(env,7n)
  %e3 : {goal == pass(checked,p,one1,two,_,at1,env,how,cycle(checked,n,G.Bind{7n,node(p,at1,6n),env},how)) : S.Value}
  +own1 = G.lookup(env,3n)
  %e2 : {goal == pass(checked,p,one1,_,own1,at1,env,how,cycle(checked,n,G.Bind{7n,node(p,at1,6n),env},how)) : S.Value}
  +two1 = G.lookup(env,2n)
  %e1 : {goal == pass(checked,p,_,two1,own1,at1,env,how,cycle(checked,n,G.Bind{7n,node(p,at1,6n),env},how)) : S.Value}
  +sym1 = G.lookup(env,1n)
  %e0 : {goal == pass(checked,_,sym1,two1,own1,at1,env,how,cycle(checked,n,G.Bind{7n,node(_,at1,6n),env},how)) : S.Value}
  turn(checked,n,env,how)

def advanced(+checked: Bool, +k: Nat, +env: G.Env, +how: S.Policy, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat, +i: Nat,
             ih: {cycle(checked,k,G.Bind{7n,S.word(S.cell(S.row_at(ys,D.wide(i)),6n)),env},how) ==
                   settle(L.find(k,data,xs,ys,S.cell(S.row_at(ss,sym),0n),S.cell(S.row_at(ys,D.wide(i)),6n)),data,xs,ys,ts,ss,sym,owner) : S.Value},
             here: {Nat.is_lt(D.wide(i),S.rows(ys)) == True{} : Bool}) ->
  {S.seq(node(L.record(data,xs,ys,ts,ss),S.word(i),6n),cycle(checked,k,G.Bind{7n,node(L.record(data,xs,ys,ts,ss),S.word(i),6n),env},how)) ==
    settle(L.find(k,data,xs,ys,S.cell(S.row_at(ss,sym),0n),S.cell(S.row_at(ys,D.wide(i)),6n)),data,xs,ys,ts,ss,sym,owner) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(D.wide(i),S.rows(ys)),True{},here) :
    {S.seq(S.within(_,S.word(S.cell(S.row_at(ys,D.wide(i)),6n))),cycle(checked,k,G.Bind{7n,S.within(_,S.word(S.cell(S.row_at(ys,D.wide(i)),6n))),env},how)) ==
      settle(L.find(k,data,xs,ys,S.cell(S.row_at(ss,sym),0n),S.cell(S.row_at(ys,D.wide(i)),6n)),data,xs,ys,ts,ss,sym,owner) : S.Value}
  ih

def captured(n: Nat, +checked: Bool, +env: G.Env, +how: S.Policy, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat, +i: Nat, +live: {Nat.is_lt(sym,S.rows(ss)) == True{} : Bool}, +owned: {Nat.is_lt(owner,S.rows(ts)) == True{} : Bool},
             +e0: {G.lookup(env,0n) == L.record(data,xs,ys,ts,ss) : S.Value}, +e1: {G.lookup(env,1n) == S.word(sym) : S.Value},
             +e2: {G.lookup(env,2n) == S.word(sym) : S.Value}, +e3: {G.lookup(env,3n) == S.word(owner) : S.Value},
             e7: {G.lookup(env,7n) == S.word(i) : S.Value}) ->
  {cycle(checked,n,env,how) == settle(L.find(n,data,xs,ys,S.cell(S.row_at(ss,sym),0n),i),data,xs,ys,ts,ss,sym,owner) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +p = L.record(data,xs,ys,ts,ss)
      +next = S.cell(S.row_at(ys,D.wide(i)),6n)
      %one(Source{checked,how},False{},k,data,xs,ys,ts,ss,sym,owner,i,env,
          S.seq(node(p,S.word(i),6n),cycle(checked,k,G.Bind{7n,node(p,S.word(i),6n),env},how)),live,owned,
          here => advanced(checked,k,env,how,data,xs,ys,ts,ss,sym,owner,i,
            captured(k,checked,G.Bind{7n,S.word(next),env},how,data,xs,ys,ts,ss,sym,owner,next,live,owned,e0,e1,e2,e3,{==}),here)) :
        {cycle(checked,1n+k,env,how) == _ : S.Value}
      rebind(checked,k,env,how,p,S.word(sym),S.word(sym),S.word(owner),S.word(i),e0,e1,e2,e3,e7)


# The statements before the walk, one value at a time.
def cell(p: S.Value, table: Nat, at: S.Value, k: Nat) -> S.Value:
  S.apply(~S.column,S.member(p,table),S.apply(~S.pair,at,S.word(k)))

def scope(+p: S.Value, sym: Nat, s: S.Value, owner: S.Value) -> G.Env:
  G.Bind{3n,owner,G.Bind{2n,s,G.Bind{1n,S.word(sym),G.Bind{0n,p,G.EmptyEnv{}}}}}

def walk(mode: Mode, n: Nat, +p: S.Value, +sym: Nat, s: S.Value, owner: S.Value, at: S.Value) -> S.Value:
  match mode:
    case Model{}: M.walk(n,p,S.word(sym),s,owner,at)
    case Source{checked,how}: cycle(checked,n,G.Bind{7n,at,scope(p,sym,s,owner)},how)

def first(mode: Mode, n: Nat, +p: S.Value, +sym: Nat, +s: S.Value, +owner: S.Value, +at: S.Value) -> S.Value:
  S.seq(at,walk(mode,n,p,sym,s,owner,at))

def negated(v: S.Value) -> S.Value:
  S.binary(S.SignedLt{},S.Exact{},v,S.word(0n))

def second(+mode: Mode, +n: Nat, +p: S.Value, +sym: Nat, +s: S.Value, +owner: S.Value) -> S.Value:
  S.seq(owner,S.choose(S.binary(S.Or{},S.Exact{},S.invert(root(mode,p,owner,scope(p,sym,s,owner))),negated(cell(p,5n,owner,7n))),
    S.apply(~S.pair,S.bit(False{}),p),first(mode,n,p,sym,s,owner,cell(p,4n,cell(p,5n,owner,3n),4n))))

def third(+mode: Mode, +n: Nat, +p: S.Value, +sym: Nat, +s: S.Value, +parent: S.Value, component: S.Value) -> S.Value:
  S.choose(S.binary(S.Or{},S.Exact{},negated(parent),S.binary(S.SignedGe{},S.Exact{},component,S.word(0n))),
    S.apply(~S.pair,S.bit(True{}),p),second(mode,n,p,sym,s,cell(p,11n,parent,1n)))

def fourth(+mode: Mode, +n: Nat, +p: S.Value, +sym: Nat, +s: S.Value) -> S.Value:
  S.seq(s,third(mode,n,p,sym,s,cell(p,11n,s,12n),cell(p,11n,s,13n)))

def selected(inside: Bool, row: List<&2,Nat>, sym: Nat) -> S.Value:
  S.second(S.apply(~S.pair,S.within(inside,S.Good{S.Row{row}}),S.word(sym)))


def run(mode: Mode, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat) -> S.Value:
  match mode:
    case Model{}: M.run(data,xs,ys,ts,ss,sym)
    case Source{+checked,how}: G.eval(tree(checked),C.inputs(data,xs,ys,ts,ss,sym),policy(checked,how))

def begins(mode: Mode, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat) ->
  {run(mode,data,xs,ys,ts,ss,sym) == fourth(mode,1n+S.rows(ys),L.record(data,xs,ys,ts,ss),sym,selected(Nat.is_lt(sym,S.rows(ss)),S.row_at(ss,sym),sym)) : S.Value}:
  match mode:
    case Model{}: {==}
    case Source{False{},S.Exact{}}: {==}
    case Source{False{},S.Modulo{m}}: {==}
    case Source{True{},S.Exact{}}: {==}
    case Source{True{},S.Modulo{m}}: {==}

def walked(mode: Mode, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat, +i: Nat, +live: {Nat.is_lt(sym,S.rows(ss)) == True{} : Bool}, +owned: {Nat.is_lt(owner,S.rows(ts)) == True{} : Bool}) ->
  {walk(mode,1n+S.rows(ys),L.record(data,xs,ys,ts,ss),sym,S.word(sym),S.word(owner),S.word(i)) ==
    settle(L.find(1n+S.rows(ys),data,xs,ys,S.cell(S.row_at(ss,sym),0n),i),data,xs,ys,ts,ss,sym,owner) : S.Value}:
  match mode:
    case Model{}: modelled(1n+S.rows(ys),data,xs,ys,ts,ss,sym,owner,i,live,owned)
    case Source{checked,how}:
      captured(1n+S.rows(ys),checked,G.Bind{7n,S.word(i),scope(L.record(data,xs,ys,ts,ss),sym,S.word(sym),S.word(owner))},how,data,xs,ys,ts,ss,sym,owner,i,live,owned,
        {==},{==},{==},{==},{==})

def small(neg: Bool, +no: S.Value, +f: S.Value, +out: S.Value, same: {f == out : S.Value}) ->
  {S.choose(S.bit(neg),no,f) == Bool.pick(S.Value,Bool.not(neg),out,no) : S.Value}:
  match neg:
    case True{}: {==}
    case False{}: same

def usable(neg: Bool, inside: Bool, eligible: Bool, here: Bool, usable: Bool, +size: Nat, +no: S.Value, +f: S.Value, +out: S.Value,
           same: {inside == True{} : Bool} -> {here == True{} : Bool} -> {f == out : S.Value}) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.invert(structure(neg,inside,eligible,here,usable)),negated(S.within(inside,S.word(size)))),no,f) ==
    L.owned(neg,inside,no,L.member(eligible,here,Bool.and(usable,Bool.not(L.negative(size))),no,out)) : S.Value}:
  match neg inside eligible here usable:
    case True{} _ _ _ _: {==}
    case False{} False{} _ _ _: {==}
    case False{} True{} False{} _ _: {==}
    case False{} True{} True{} False{} _: {==}
    case False{} True{} True{} True{} False{}: {==}
    case False{} True{} True{} True{} True{}: small(L.negative(size),no,f,out,same({==})({==}))

def answer_from(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat) -> S.Value:
  settle(L.find(1n+S.rows(ys),data,xs,ys,S.cell(S.row_at(ss,sym),0n),S.cell(S.row_at(ys,S.cell(S.row_at(ts,owner),3n)),4n)),data,xs,ys,ts,ss,sym,owner)

def reached(+mode: Mode, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat, live: {Nat.is_lt(sym,S.rows(ss)) == True{} : Bool}, +owned: {Nat.is_lt(owner,S.rows(ts)) == True{} : Bool},
            here: {Nat.is_lt(S.cell(S.row_at(ts,owner),3n),S.rows(ys)) == True{} : Bool}) ->
  {first(mode,1n+S.rows(ys),L.record(data,xs,ys,ts,ss),sym,S.word(sym),S.word(owner),cell(L.record(data,xs,ys,ts,ss),4n,cell(L.record(data,xs,ys,ts,ss),5n,S.word(owner),3n),4n)) ==
    answer_from(data,xs,ys,ts,ss,sym,owner) : S.Value}:
  +p = L.record(data,xs,ys,ts,ss)
  +n : Nat = 1n+S.rows(ys)
  +s = S.word(sym)
  +j = S.cell(S.row_at(ts,owner),3n)
  +i = S.cell(S.row_at(ys,j),4n)
  +goal = answer_from(data,xs,ys,ts,ss,sym,owner)
  %Equal.sym(Bool,Nat.is_lt(owner,S.rows(ts)),True{},owned) :
    {first(mode,n,p,sym,s,S.word(owner),cell(p,4n,S.within(_,S.word(j)),4n)) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(ys)),True{},here) :
    {first(mode,n,p,sym,s,S.word(owner),S.within(_,S.word(i))) == goal : S.Value}
  walked(mode,data,xs,ys,ts,ss,sym,owner,i,live,owned)

def seconds(+mode: Mode, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat, +live: {Nat.is_lt(sym,S.rows(ss)) == True{} : Bool}) ->
  {second(mode,1n+S.rows(ys),L.record(data,xs,ys,ts,ss),sym,S.word(sym),S.word(owner)) ==
    L.owned(L.negative(owner),Nat.is_lt(owner,S.rows(ts)),L.pair(False{},data,xs,ys,ts,ss),
      L.member(Bool.and(L.structure(S.row_at(ts,owner)),Cmp.is_ge(Z.compare(S.cell(S.row_at(ts,owner),3n),0n))),
        Nat.is_lt(S.cell(S.row_at(ts,owner),3n),S.rows(ys)),
        Bool.and(L.rooted(S.row_at(ys,S.cell(S.row_at(ts,owner),3n))),Bool.not(L.negative(S.cell(S.row_at(ts,owner),7n)))),
        L.pair(False{},data,xs,ys,ts,ss),answer_from(data,xs,ys,ts,ss,sym,owner))) : S.Value}:
  +p = L.record(data,xs,ys,ts,ss)
  +n : Nat = 1n+S.rows(ys)
  +s = S.word(sym)
  +kind = S.row_at(ts,owner)
  +j = S.cell(kind,3n)
  +field = S.row_at(ys,j)
  +neg = L.negative(owner)
  +inside = Nat.is_lt(owner,S.rows(ts))
  +tag = L.structure(kind)
  +sign = Cmp.is_ge(Z.compare(j,0n))
  +here = Nat.is_lt(j,S.rows(ys))
  +no = L.pair(False{},data,xs,ys,ts,ss)
  +f = first(mode,n,p,sym,s,S.word(owner),cell(p,4n,cell(p,5n,S.word(owner),3n),4n))
  +size = S.cell(kind,7n)
  +goal = L.owned(neg,inside,no,L.member(Bool.and(tag,sign),here,Bool.and(L.rooted(field),Bool.not(L.negative(size))),no,answer_from(data,xs,ys,ts,ss,sym,owner)))
  %Equal.sym(S.Value,root(mode,p,S.word(owner),scope(p,sym,s,S.word(owner))),loaded(neg,inside,kind,ys),
      reduces(data,xs,ys,ts,ss,owner,scope(p,sym,s,S.word(owner)),mode)) :
    {S.choose(S.binary(S.Or{},S.Exact{},S.invert(_),negated(S.within(inside,S.word(size)))),no,f) == goal : S.Value}
  %Equal.sym(S.Value,loaded(neg,inside,kind,ys),structure(neg,inside,Bool.and(tag,sign),here,L.rooted(field)),
      query(neg,inside,tag,sign,here,S.cell(field,2n),S.cell(field,1n))) :
    {S.choose(S.binary(S.Or{},S.Exact{},S.invert(_),negated(S.within(inside,S.word(size)))),no,f) == goal : S.Value}
  usable(neg,inside,Bool.and(tag,sign),here,L.rooted(field),size,no,f,answer_from(data,xs,ys,ts,ss,sym,owner),
    owned => found => reached(mode,data,xs,ys,ts,ss,sym,owner,live,owned,found))

def thirds(a: Bool, b: Bool, inside: Bool, +mode: Mode, +n: Nat, +p: S.Value, +sym: Nat, +owner: Nat, +yes: S.Value, +out: S.Value,
           same: {second(mode,n,p,sym,S.word(sym),S.word(owner)) == out : S.Value}) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b)),yes,second(mode,n,p,sym,S.word(sym),S.within(inside,S.word(owner)))) ==
    L.pending(Bool.or(a,b),yes,inside,out) : S.Value}:
  match a b inside:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} False{}: {==}
    case False{} False{} True{}: same

def fourths(inside: Bool, +row: List<&2,Nat>, +mode: Mode, +n: Nat, +p: S.Value, +sym: Nat, +out: S.Value,
            same: {inside == True{} : Bool} -> {fourth(mode,n,p,sym,S.word(sym)) == out : S.Value}) ->
  {fourth(mode,n,p,sym,selected(inside,row,sym)) == S.within(inside,out) : S.Value}:
  match inside:
    case True{}: same({==})
    case False{}: {==}

def entered(+mode: Mode, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +live: {Nat.is_lt(sym,S.rows(ss)) == True{} : Bool}) ->
  {fourth(mode,1n+S.rows(ys),L.record(data,xs,ys,ts,ss),sym,S.word(sym)) ==
    L.pending(Bool.or(L.negative(S.cell(S.row_at(ss,sym),12n)),Cmp.is_ge(Z.compare(S.cell(S.row_at(ss,sym),13n),0n))),L.pair(True{},data,xs,ys,ts,ss),
      Nat.is_lt(S.cell(S.row_at(ss,sym),12n),S.rows(ss)),
      second(mode,1n+S.rows(ys),L.record(data,xs,ys,ts,ss),sym,S.word(sym),S.word(S.cell(S.row_at(ss,S.cell(S.row_at(ss,sym),12n)),1n)))) : S.Value}:
  +p = L.record(data,xs,ys,ts,ss)
  +n : Nat = 1n+S.rows(ys)
  +row = S.row_at(ss,sym)
  +parent = S.cell(row,12n)
  +component = S.cell(row,13n)
  +owner = S.cell(S.row_at(ss,parent),1n)
  +a = L.negative(parent)
  +b = Cmp.is_ge(Z.compare(component,0n))
  +yes = L.pair(True{},data,xs,ys,ts,ss)
  +out = second(mode,n,p,sym,S.word(sym),S.word(owner))
  %Equal.sym(Bool,Nat.is_lt(sym,S.rows(ss)),True{},live) :
    {third(mode,n,p,sym,S.word(sym),S.within(_,S.word(parent)),S.within(_,S.word(component))) ==
      L.pending(Bool.or(a,b),yes,Nat.is_lt(parent,S.rows(ss)),out) : S.Value}
  thirds(a,b,Nat.is_lt(parent,S.rows(ss)),mode,n,p,sym,owner,yes,out,{==})

def after_symbol(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat) -> S.Value:
  +row = S.row_at(ss,sym)
  +parent = S.cell(row,12n)
  +owner = S.cell(S.row_at(ss,parent),1n)
  +kind = S.row_at(ts,owner)
  +j = S.cell(kind,3n)
  +no = L.pair(False{},data,xs,ys,ts,ss)
  L.pending(Bool.or(L.negative(parent),Cmp.is_ge(Z.compare(S.cell(row,13n),0n))),L.pair(True{},data,xs,ys,ts,ss),Nat.is_lt(parent,S.rows(ss)),
    L.owned(L.negative(owner),Nat.is_lt(owner,S.rows(ts)),no,
      L.member(Bool.and(L.structure(kind),Cmp.is_ge(Z.compare(j,0n))),Nat.is_lt(j,S.rows(ys)),
        Bool.and(L.rooted(S.row_at(ys,j)),Bool.not(L.negative(S.cell(kind,7n)))),no,answer_from(data,xs,ys,ts,ss,sym,owner))))

def closed(+mode: Mode, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +live: {Nat.is_lt(sym,S.rows(ss)) == True{} : Bool}) ->
  {fourth(mode,1n+S.rows(ys),L.record(data,xs,ys,ts,ss),sym,S.word(sym)) == after_symbol(data,xs,ys,ts,ss,sym) : S.Value}:
  +row = S.row_at(ss,sym)
  +parent = S.cell(row,12n)
  +owner = S.cell(S.row_at(ss,parent),1n)
  %seconds(mode,data,xs,ys,ts,ss,sym,owner,live) :
    {fourth(mode,1n+S.rows(ys),L.record(data,xs,ys,ts,ss),sym,S.word(sym)) ==
      L.pending(Bool.or(L.negative(parent),Cmp.is_ge(Z.compare(S.cell(row,13n),0n))),L.pair(True{},data,xs,ys,ts,ss),Nat.is_lt(parent,S.rows(ss)),_) : S.Value}
  entered(mode,data,xs,ys,ts,ss,sym,live)

# The model and both source trees agree with the stated result.
def agreement(+mode: Mode, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat) ->
  {run(mode,data,xs,ys,ts,ss,sym) == L.result(data,xs,ys,ts,ss,sym) : S.Value}:
  +inside = Nat.is_lt(sym,S.rows(ss))
  %fourths(inside,S.row_at(ss,sym),mode,1n+S.rows(ys),L.record(data,xs,ys,ts,ss),sym,after_symbol(data,xs,ys,ts,ss,sym),live => closed(mode,data,xs,ys,ts,ss,sym,live)) :
    {run(mode,data,xs,ys,ts,ss,sym) == _ : S.Value}
  begins(mode,data,xs,ys,ts,ss,sym)


# Every accepted input has an answer.
def conj(a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def disj(a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},a,b)

def positive(v: S.Value) -> S.Value:
  S.binary(S.SignedGe{},S.Exact{},v,S.word(0n))

def ranged(v: S.Value, p: S.Value, k: Nat) -> S.Value:
  S.binary(S.Lt{},S.Exact{},v,S.length(S.member(p,k)))

def needs_path(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +j: S.Value) -> S.Value:
  conj(ranged(j,L.record(data,xs,ys,ts,ss),4n),conj(S.bit(O.valid(xs,S.count(data))),
    S.check_path(S.widen32(cell(L.record(data,xs,ys,ts,ss),4n,j,4n)),S.table(ys),6n,True{},S.Always{})))

def needs_kind(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +owner: S.Value) -> S.Value:
  +p = L.record(data,xs,ys,ts,ss)
  disj(negated(owner),conj(ranged(owner,p,5n),
    disj(S.invert(conj(S.binary(S.Eq{},S.Exact{},cell(p,5n,owner,0n),S.word(8n)),positive(cell(p,5n,owner,3n)))),
      needs_path(data,xs,ys,ts,ss,cell(p,5n,owner,3n)))))

def needs_owner(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +parent: S.Value, component: S.Value) -> S.Value:
  +p = L.record(data,xs,ys,ts,ss)
  disj(disj(negated(parent),positive(component)),conj(ranged(parent,p,11n),needs_kind(data,xs,ys,ts,ss,cell(p,11n,parent,1n))))

def never_same(+x: S.Value, bad: A.Truth(False{})) -> {x == S.bit(True{}) : S.Value}:
  match bad:

def never(+v: S.Value, bad: A.Truth(False{})) -> H.Total(True{},v):
  match bad:

def first_of(+a: Bool, +x: S.Value, ok: {conj(S.bit(a),x) == S.bit(True{}) : S.Value}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: O.impossible(False{},D.truth(False{},ok))

def rest_of(+a: Bool, +x: S.Value, ok: {conj(S.bit(a),x) == S.bit(True{}) : S.Value}) -> {x == S.bit(True{}) : S.Value}:
  match a:
    case True{}: ok
    case False{}: never_same(x,D.truth(False{},ok))

def T(v: S.Value) -> Type:
  H.Total(True{},v)

def paired(b: Bool, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>) -> T(L.pair(b,data,xs,ys,ts,ss)):
  match b:
    case True{}: (S.Pair{S.Bit{True{}},S.Field{0n,S.View{0n,S.count(data),data},S.Field{3n,S.Table{xs},rest(ys,ts,ss)}}},{==})
    case False{}: (S.Pair{S.Bit{False{}},S.Field{0n,S.View{0n,S.count(data),data},S.Field{3n,S.Table{xs},rest(ys,ts,ss)}}},{==})

def pends(+a: Bool, +b: Bool, +inside: Bool, +yes: S.Value, +v: S.Value, +x: S.Value, done: T(yes),
          ok: {disj(disj(S.bit(a),S.bit(b)),conj(S.bit(inside),x)) == S.bit(True{}) : S.Value},
          go: {inside == True{} : Bool} -> {x == S.bit(True{}) : S.Value} -> T(v)) -> T(L.pending(Bool.or(a,b),yes,inside,v)):
  match a b inside:
    case True{} _ _: done
    case False{} True{} _: done
    case False{} False{} False{}: never(S.within(False{},v),D.truth(False{},ok))
    case False{} False{} True{}: go({==})(ok)

def owns(+neg: Bool, +inside: Bool, +no: S.Value, +v: S.Value, +x: S.Value, done: T(no),
         ok: {disj(S.bit(neg),conj(S.bit(inside),x)) == S.bit(True{}) : S.Value},
         go: {inside == True{} : Bool} -> {x == S.bit(True{}) : S.Value} -> T(v)) -> T(L.owned(neg,inside,no,v)):
  match neg inside:
    case True{} _: done
    case False{} False{}: never(S.within(False{},v),D.truth(False{},ok))
    case False{} True{}: go({==})(ok)

def members(+tag: Bool, +sign: Bool, +inside: Bool, +usable: Bool, +no: S.Value, +v: S.Value, +x: S.Value, done: T(no),
            ok: {disj(S.invert(conj(S.bit(tag),S.bit(sign))),conj(S.bit(inside),x)) == S.bit(True{}) : S.Value},
            go: {inside == True{} : Bool} -> {x == S.bit(True{}) : S.Value} -> T(v)) -> T(L.member(Bool.and(tag,sign),inside,usable,no,v)):
  match tag sign inside usable:
    case False{} _ _ _: done
    case True{} False{} _ _: done
    case True{} True{} False{} _: never(S.Fault{},D.truth(False{},ok))
    case True{} True{} True{} False{}: done
    case True{} True{} True{} True{}: go({==})(ok)

# The walk ends at the first match or at the negative link. The search
# cannot run out of fuel, because the chain has no cycle.
def closes(+sign: Cmp, +inside: Bool, +declared: Bool, +no: S.Value, +yes: S.Value, a: T(no), b: T(yes),
           ok: A.Truth(Bool.or(Cmp.is_lt(sign),inside))) ->
  T(Bool.pick(S.Value,Cmp.is_lt(sign),no,S.within(inside,Bool.pick(S.Value,declared,no,yes)))):
  match sign inside declared:
    case LT{} _ _: a
    case EQ{} False{} _: match ok:
    case GT{} False{} _: match ok:
    case EQ{} True{} True{}: a
    case GT{} True{} True{}: a
    case EQ{} True{} False{}: b
    case GT{} True{} False{}: b

def settles(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat, +i: Nat, ok: A.Truth(Bool.or(Cmp.is_lt(Z.compare32(i,0n)),Nat.is_lt(D.wide(i),S.rows(ys))))) ->
  T(L.settle(data,xs,ys,ts,ss,sym,owner,i)):
  +field = S.row_at(ys,D.wide(i))
  +after = L.locked(L.constant(field,S.row_at(ts,owner)),L.bound(ss,sym,i,S.cell(field,10n)),sym)
  closes(Z.compare32(i,0n),Nat.is_lt(D.wide(i),S.rows(ys)),Cmp.is_lt(Z.compare32(S.cell(field,10n),0n)),L.pair(False{},data,xs,ys,ts,ss),
    L.pair(True{},data,xs,ys,ts,after),paired(False{},data,xs,ys,ts,ss),paired(True{},data,xs,ys,ts,after),ok)

def visits(+candidate: Bool, +test: Bool, +i: Nat, +more: S.Value, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat,
           here: T(L.settle(data,xs,ys,ts,ss,sym,owner,i)), next: T(settle(more,data,xs,ys,ts,ss,sym,owner))) ->
  T(settle(L.visit(candidate,S.bit(test),i,more),data,xs,ys,ts,ss,sym,owner)):
  match candidate test:
    case False{} _: next
    case True{} True{}: here
    case True{} False{}: next

def steps(+sign: Cmp, +inside: Bool, +seen: Bool, +rest: Bool, +i: Nat, +v: S.Value, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat,
          ok: A.Truth(Bool.or(Cmp.is_lt(sign),Bool.and(inside,Bool.and(Bool.not(seen),rest)))),
          stop: A.Truth(Bool.or(Cmp.is_lt(sign),inside)) -> T(L.settle(data,xs,ys,ts,ss,sym,owner,i)),
          go: {inside == True{} : Bool} -> A.Truth(rest) -> T(settle(v,data,xs,ys,ts,ss,sym,owner))) ->
  T(settle(L.step(Cmp.is_lt(sign),inside,i,v),data,xs,ys,ts,ss,sym,owner)):
  match sign inside seen:
    case LT{} _ _: stop(Unit{})
    case EQ{} False{} _: match ok:
    case GT{} False{} _: match ok:
    case EQ{} True{} True{}: match ok:
    case GT{} True{} True{}: match ok:
    case EQ{} True{} False{}: go({==})(ok)
    case GT{} True{} False{}: go({==})(ok)

def always(+sign: Cmp) -> A.Truth(Bool.or(Cmp.is_lt(sign),True{})):
  match sign:
    case LT{}: Unit{}
    case EQ{}: Unit{}
    case GT{}: Unit{}

def bounded(+sign: Cmp, +inside: Bool, live: {inside == True{} : Bool}) -> A.Truth(Bool.or(Cmp.is_lt(sign),inside)):
  %Equal.sym(Bool,inside,True{},live) : A.Truth(Bool.or(Cmp.is_lt(sign),_)) always(sign)

def finite(n: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat, +i: Nat, +ids: List<&2,Nat>, +views: {O.valid(xs,S.count(data)) == True{} : Bool},
           ok: A.Truth(S.acyclic(n,ys,6n,True{},S.Always{},ids,D.wide(i)))) ->
  T(settle(L.find(n,data,xs,ys,S.cell(S.row_at(ss,sym),0n),i),data,xs,ys,ts,ss,sym,owner)):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +j = D.wide(i)
      +field = S.row_at(ys,j)
      +link = S.cell(field,6n)
      +token = S.cell(S.row_at(ss,sym),0n)
      +id = D.wide(S.cell(field,3n))
      +rest = S.acyclic(k,ys,6n,True{},S.Always{},j <> ids,D.wide(link))
      +inside = Nat.is_lt(j,S.rows(ys))
      +seen = S.seen(ids,j)
      +more = L.find(k,data,xs,ys,token,link)
      steps(Z.compare32(i,0n),inside,seen,rest,i,L.visit(L.named(field),L.spelling(data,xs,id,token),i,more),data,xs,ys,ts,ss,sym,owner,
        %Equal.sym(Cmp,Z.compare32(i,0n),Z.compare(j,0n),J.zero(i)) :
          A.Truth(Bool.or(Cmp.is_lt(_),Bool.and(inside,Bool.and(Bool.not(seen),rest)))) ok,
        proof => settles(data,xs,ys,ts,ss,sym,owner,i,proof),
        live => proof =>
          %Equal.sym(Bool,supported(data,xs,id,token),True{},O.safe(xs,S.count(data),id,token,views)) :
            T(settle(L.visit(L.named(field),S.within(_,S.bit(matching(data,xs,id,token))),i,more),data,xs,ys,ts,ss,sym,owner))
          visits(L.named(field),matching(data,xs,id,token),i,more,data,xs,ys,ts,ss,sym,owner,
            settles(data,xs,ys,ts,ss,sym,owner,i,bounded(Z.compare32(i,0n),inside,live)),
            finite(k,data,xs,ys,ts,ss,sym,owner,link,j <> ids,views,proof)))


def searches(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat, +declaration: Nat,
             live: {Nat.is_lt(declaration,S.rows(ys)) == True{} : Bool},
             ok: {conj(S.bit(O.valid(xs,S.count(data))),S.check_path(S.widen32(cell(L.record(data,xs,ys,ts,ss),4n,S.word(declaration),4n)),S.table(ys),6n,True{},S.Always{})) == S.bit(True{}) : S.Value}) ->
  T(settle(L.find(1n+S.rows(ys),data,xs,ys,S.cell(S.row_at(ss,sym),0n),S.cell(S.row_at(ys,declaration),4n)),data,xs,ys,ts,ss,sym,owner)):
  +i = S.cell(S.row_at(ys,declaration),4n)
  +views = O.valid(xs,S.count(data))
  +path = S.check_path(S.widen32(cell(L.record(data,xs,ys,ts,ss),4n,S.word(declaration),4n)),S.table(ys),6n,True{},S.Always{})
  +ok = ok
  finite(1n+S.rows(ys),data,xs,ys,ts,ss,sym,owner,i,[],first_of(views,path,ok),
    D.truth(S.acyclic(1n+S.rows(ys),ys,6n,True{},S.Always{},[],D.wide(i)),
      %live : {S.check_path(S.widen32(S.within(_,S.word(i))),S.table(ys),6n,True{},S.Always{}) == S.bit(True{}) : S.Value} rest_of(views,path,ok)))

def owners(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, +owner: Nat, ok: {needs_kind(data,xs,ys,ts,ss,S.word(owner)) == S.bit(True{}) : S.Value}) ->
  T(L.owned(L.negative(owner),Nat.is_lt(owner,S.rows(ts)),L.pair(False{},data,xs,ys,ts,ss),
      L.member(Bool.and(L.structure(S.row_at(ts,owner)),Cmp.is_ge(Z.compare(S.cell(S.row_at(ts,owner),3n),0n))),
        Nat.is_lt(S.cell(S.row_at(ts,owner),3n),S.rows(ys)),
        Bool.and(L.rooted(S.row_at(ys,S.cell(S.row_at(ts,owner),3n))),Bool.not(L.negative(S.cell(S.row_at(ts,owner),7n)))),
        L.pair(False{},data,xs,ys,ts,ss),answer_from(data,xs,ys,ts,ss,sym,owner)))):
  +p = L.record(data,xs,ys,ts,ss)
  +kind = S.row_at(ts,owner)
  +j = S.cell(kind,3n)
  +no = L.pair(False{},data,xs,ys,ts,ss)
  +views = S.bit(O.valid(xs,S.count(data)))
  +path = conj(views,S.check_path(S.widen32(cell(p,4n,S.word(j),4n)),S.table(ys),6n,True{},S.Always{}))
  +tag = S.cell(kind,0n)
  +inside = Nat.is_lt(owner,S.rows(ts))
  +usable = Bool.and(L.rooted(S.row_at(ys,j)),Bool.not(L.negative(S.cell(kind,7n))))
  +sign = Cmp.is_ge(Z.compare(j,0n))
  +v = L.member(Bool.and(L.structure(kind),sign),Nat.is_lt(j,S.rows(ys)),usable,no,answer_from(data,xs,ys,ts,ss,sym,owner))
  owns(L.negative(owner),inside,no,v,
    disj(S.invert(conj(S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(tag)),S.word(8n)),positive(S.within(inside,S.word(j))))),
      needs_path(data,xs,ys,ts,ss,S.within(inside,S.word(j)))),
    paired(False{},data,xs,ys,ts,ss),ok,
    live => proof =>
      members(L.structure(kind),sign,Nat.is_lt(j,S.rows(ys)),usable,no,answer_from(data,xs,ys,ts,ss,sym,owner),path,paired(False{},data,xs,ys,ts,ss),
        %live : {disj(S.invert(conj(S.binary(S.Eq{},S.Exact{},S.within(_,S.word(tag)),S.word(8n)),positive(S.within(_,S.word(j))))),needs_path(data,xs,ys,ts,ss,S.within(_,S.word(j)))) == S.bit(True{}) : S.Value} proof,
        here => rest => searches(data,xs,ys,ts,ss,sym,owner,j,here,rest)))

def symbols(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat, ok: {needs_owner(data,xs,ys,ts,ss,S.word(S.cell(S.row_at(ss,sym),12n)),S.word(S.cell(S.row_at(ss,sym),13n))) == S.bit(True{}) : S.Value}) ->
  T(after_symbol(data,xs,ys,ts,ss,sym)):
  +row = S.row_at(ss,sym)
  +parent = S.cell(row,12n)
  +inside = Nat.is_lt(parent,S.rows(ss))
  +owner = S.cell(S.row_at(ss,parent),1n)
  +kind = S.row_at(ts,owner)
  +j = S.cell(kind,3n)
  +no = L.pair(False{},data,xs,ys,ts,ss)
  pends(L.negative(parent),Cmp.is_ge(Z.compare(S.cell(row,13n),0n)),inside,L.pair(True{},data,xs,ys,ts,ss),
    L.owned(L.negative(owner),Nat.is_lt(owner,S.rows(ts)),no,
      L.member(Bool.and(L.structure(kind),Cmp.is_ge(Z.compare(j,0n))),Nat.is_lt(j,S.rows(ys)),
        Bool.and(L.rooted(S.row_at(ys,j)),Bool.not(L.negative(S.cell(kind,7n)))),no,answer_from(data,xs,ys,ts,ss,sym,owner))),
    needs_kind(data,xs,ys,ts,ss,S.within(inside,S.word(owner))),paired(True{},data,xs,ys,ts,ss),ok,
    live => proof => owners(data,xs,ys,ts,ss,sym,owner,%live : {needs_kind(data,xs,ys,ts,ss,S.within(_,S.word(owner))) == S.bit(True{}) : S.Value} proof))

def total(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat,
          allowed: {conj(S.bit(Nat.is_lt(sym,S.rows(ss))),needs_owner(data,xs,ys,ts,ss,S.within(Nat.is_lt(sym,S.rows(ss)),S.word(S.cell(S.row_at(ss,sym),12n))),S.within(Nat.is_lt(sym,S.rows(ss)),S.word(S.cell(S.row_at(ss,sym),13n))))) == S.bit(True{}) : S.Value}) ->
  T(L.result(data,xs,ys,ts,ss,sym)):
  +allowed = allowed
  +inside = Nat.is_lt(sym,S.rows(ss))
  +parent = S.cell(S.row_at(ss,sym),12n)
  +component = S.cell(S.row_at(ss,sym),13n)
  +x = needs_owner(data,xs,ys,ts,ss,S.within(inside,S.word(parent)),S.within(inside,S.word(component)))
  +live : {inside == True{} : Bool} = first_of(inside,x,allowed)
  %Equal.sym(Bool,inside,True{},live) : T(S.within(_,after_symbol(data,xs,ys,ts,ss,sym)))
  symbols(data,xs,ys,ts,ss,sym,%live : {needs_owner(data,xs,ys,ts,ss,S.within(_,S.word(parent)),S.within(_,S.word(component))) == S.bit(True{}) : S.Value} rest_of(inside,x,allowed))

