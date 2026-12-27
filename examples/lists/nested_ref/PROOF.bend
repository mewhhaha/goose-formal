import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Capture.bend as C
import ./Countdown.bend as Count
import ./Goose.bend as G
import ./LAWS.bend as Laws
import ./LinkedGuard.bend as Link
import ./LoopAgreement.bend as Agreement
import ./Model.bend as M
import ./PathBound.bend as P
import ./Requires.bend as Requires
import ./Residue.bend as N
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./Visits.bend as V
import ./WorkList.bend as L
import ./WorkSearch.bend as K

# A lookup in the local array of visited syntax nodes.

def Rows() -> Data:
  List<&2,List<&2,Nat>>

def Hit(b: Bool) -> S.Value:
  S.choose(S.bit(b),S.Good{S.Pair{S.Bit{True{}},S.Bit{False{}}}},S.Good{S.Pair{S.Bit{False{}},S.Word{0n}}})

def seen(xs: Rows(), x: Nat, i: Nat) -> Bool:
  S.seen(L.names(K.skip(xs,i)),x)

def search_test(+inside: Bool, c: Nat, x: Nat, more: S.Value) -> S.Value:
  +old = S.within(inside,S.word(c))
  S.choose(S.bit(inside),S.seq(old,S.choose(S.binary(S.Eq{},S.Exact{},old,S.word(x)),Hit(True{}),more)),Hit(False{}))

def settle(eq: Bool, +rest: Bool) ->
  {S.choose(S.bit(eq),Hit(True{}),Hit(rest)) == Hit(Bool.or(eq,rest)) : S.Value}:
  match eq:
    case True{}: {==}
    case False{}: {==}

# The search exits immediately with the enclosing result on a match.
# Only a miss returns control to the push.
def turn(+xs: Rows(), +x: Nat, +i: Nat, inside: Bool, +test: {Nat.is_lt(i,S.rows(xs)) == inside : Bool},
         +more: S.Value, next: V.Yes(inside) -> {more == Hit(seen(xs,x,Nat.add(i,1n))) : S.Value}) ->
  {search_test(inside,S.cell(S.row_at(xs,i),0n),x,more) == Hit(seen(xs,x,i)) : S.Value}:
  match inside:
    case False{}:
      %Equal.sym(Rows(),K.skip(xs,i),Nil{},K.past(xs,i,test)) :
        {Hit(False{}) == Hit(S.seen(L.names(_),x)) : S.Value}
      {==}
    case True{}:
      +eq = Nat.is_eq(S.cell(S.row_at(xs,i),0n),x)
      +at = Nat.add(i,1n)
      +tail = seen(xs,x,at)
      %Equal.sym(S.Value,more,Hit(tail),next({==})) :
        {S.choose(S.bit(eq),Hit(True{}),_) == Hit(seen(xs,x,i)) : S.Value}
      %Equal.sym(Rows(),K.skip(xs,i),S.row_at(xs,i) <> K.skip(xs,at),K.here(xs,i,test)) :
        {S.choose(S.bit(eq),Hit(True{}),Hit(tail)) == Hit(S.seen(L.names(_),x)) : S.Value}
      settle(eq,tail)

def search(rounds: Nat, p: S.Value, start: S.Value, xs: Rows(), x: Nat, at: S.Value) -> S.Value:
  M.loop0_1(rounds,p,start,S.word(x),S.table(xs),at)

def later(+r: Nat, +p: S.Value, +start: S.Value, +xs: Rows(), +x: Nat, +i: Nat, +n: Nat, step: K.Ahead(r,i,n),
          ih: {Nat.add(Nat.add(i,1n),r) == n : Nat} ->
            {search(1n+r,p,start,xs,x,S.word(Nat.add(i,1n))) == Hit(seen(xs,x,Nat.add(i,1n))) : S.Value}) ->
  {search(1n+r,p,start,xs,x,K.next(i)) == Hit(seen(xs,x,Nat.add(i,1n))) : S.Value}:
  (left,exact) = step
  %Equal.sym(S.Value,K.next(i),S.word(Nat.add(i,1n)),exact) :
    {search(1n+r,p,start,xs,x,_) == Hit(seen(xs,x,Nat.add(i,1n))) : S.Value}
  ih(left)

def scan(rest: Nat, +p: S.Value, +start: S.Value, +xs: Rows(), +x: Nat, +i: Nat, +n: Nat, +small: K.Clear(n),
         +count: L.Counted(n,xs), +left: {Nat.add(i,rest) == n : Nat}) ->
  {search(1n+rest,p,start,xs,x,S.word(i)) == Hit(seen(xs,x,i)) : S.Value}:
  match rest:
    case 0n:
      turn(xs,x,i,Nat.is_lt(i,S.rows(xs)),{==},S.Fault{},
        +on => Empty.absurd({S.Fault{} == Hit(seen(xs,x,Nat.add(i,1n))) : S.Value},K.stuck(i,n,K.reach(n,xs,i,on,count),left)))
    case 1n+ +r:
      turn(xs,x,i,Nat.is_lt(i,S.rows(xs)),{==},search(1n+r,p,start,xs,x,K.next(i)),
        on => later(r,p,start,xs,x,i,n,K.ahead(r,i,n,small,left),+l => scan(r,p,start,xs,x,Nat.add(i,1n),n,small,count,l)))

def searched(+p: S.Value, +start: S.Value, +xs: Rows(), +x: Nat, +n: Nat, +small: K.Clear(n),
             +count: L.Counted(n,xs)) ->
  {search(1n+n,p,start,xs,x,S.word(0n)) == Hit(S.seen(L.names(xs),x)) : S.Value}:
  %K.all(xs) : {search(1n+n,p,start,xs,x,S.word(0n)) == Hit(S.seen(L.names(_),x)) : S.Value}
  scan(n,p,start,xs,x,0n,n,small,count,{==})

# Entry conditions for every node, including names with a negative symbol.

def Yes(v: S.Value) -> Data:
  {v == S.bit(True{}) : S.Value}

def bound(+i: Nat, n: Nat) -> Bool:
  Bool.or(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,n))

def wide(x: Nat) -> Nat:
  B.extend(31n,32n,x)

def symbol(+r: List<&2,Nat>, limit: Nat) -> Bool:
  Bool.or(Bool.not(Nat.is_eq(wide(S.cell(r,2n)),38n)),bound(wide(S.cell(r,11n)),limit))

def rec(nodes: Rows(), types: Rows(), symbols: Rows()) -> S.Value:
  S.put(4n,S.table(nodes),S.put(5n,S.table(types),S.put(11n,S.table(symbols),S.blank())))

def env(p: S.Value, x: Nat, i: S.Value, tail: G.Env) -> G.Env:
  G.Bind{2n,i,G.Bind{1n,S.word(x),G.Bind{0n,p,tail}}}

def body(n: Nat, e: G.Expr) -> G.Expr:
  match n e:
    case 0n G.Let{_,_,G.Let{_,_,G.Let{_,_,G.LimitedRows{_,_,test}}}}: test
    case 1n+k G.Binary{_,_,tail}: body(k,tail)
    case _ _: G.Abort{}

# Only a type name uses the symbol as a symbol row. Other kinds may
# store a node or another number in that field.
def each(k: Nat, p: S.Value, x: Nat, i: S.Value, tail: G.Env) -> S.Value:
  G.execute(G.descend(k,0n,body(5n,Requires.entry())),env(p,x,i,tail),S.Exact{})

def test(+inside: Bool, k: Nat, x: Nat, n: Nat) -> S.Value:
  kind = S.binary(S.Eq{},S.Exact{},T.field(inside,k),S.word(38n))
  +i = T.field(inside,x)
  neg = S.binary(S.SignedLt{},S.Exact{},i,S.word(0n))
  S.choose(kind,S.binary(S.Or{},S.Exact{},neg,S.binary(S.Lt{},S.Exact{},i,S.word(n))),S.bit(True{}))

def selected(at: Bool, neg: Bool, low: Bool, +more: S.Value,
           ok: Yes(S.choose(S.choose(S.bit(at),S.choose(S.bit(neg),S.bit(True{}),S.bit(low)),S.bit(True{})),more,S.bit(False{})))) ->
  V.Yes(Bool.or(Bool.not(at),Bool.or(neg,low))) & Yes(more):
  match at neg low:
    case False{} _ _: ({==},ok)
    case True{} True{} _: ({==},ok)
    case True{} False{} True{}: ({==},ok)
    case True{} False{} False{}:
      Empty.absurd(V.Yes(False{}) & Yes(more),T.yes(S.bit(False{}),ok))

def loaded(+row: List<&2,Nat>, +n: Nat, +more: S.Value, inside: Bool, on: V.Yes(inside),
           ok: Yes(S.choose(test(inside,S.cell(row,2n),S.cell(row,11n),n),more,S.bit(False{})))) ->
  V.Yes(symbol(row,n)) & Yes(more):
  match inside:
    case False{}: Empty.absurd(V.Yes(symbol(row,n)) & Yes(more),V.never(on))
    case True{}:
      +x = wide(S.cell(row,11n))
      selected(Nat.is_eq(wide(S.cell(row,2n)),38n),Cmp.is_lt(Z.compare(x,0n)),Nat.is_lt(x,n),more,ok)

def tested(+row: List<&2,Nat>, +n: Nat, +more: S.Value, +inside: Bool, +on: V.Yes(inside),
           active: Bool, yes: V.Yes(active),
           ok: Yes(S.choose(S.bit(active),S.choose(test(inside,S.cell(row,2n),S.cell(row,11n),n),
             more,S.bit(False{})),S.bit(True{})))) ->
  V.Yes(symbol(row,n)) & Yes(more):
  match active:
    case False{}: Empty.absurd(V.Yes(symbol(row,n)) & Yes(more),V.never(yes))
    case True{}: loaded(row,n,more,inside,on,ok)

def fewer(+i: Nat, +d: Nat, +n: Nat, below: V.Yes(Nat.is_lt(Nat.add(i,d),n))) -> V.Yes(Nat.is_lt(i,n)):
  match i d n:
    case 0n _ 0n: Empty.absurd(V.Yes(False{}),V.never(K.nothing(Nat.add(0n,d),below)))
    case 0n _ 1n+_: {==}
    case 1n+ +j _ 0n: Empty.absurd(V.Yes(False{}),V.never(below))
    case 1n+ +j _ 1n+ +m: fewer(j,d,m,below)

def active(+i: Nat, +n: Nat, +small: K.Clear(n), +inside: V.Yes(Nat.is_lt(i,n))) ->
  V.Yes(Cmp.is_lt(Z.compare(i,n))):
  low = N.below(i,n,L.truth(Nat.is_lt(i,n),inside))
  %Equal.sym(Cmp,Z.compare(i,n),Nat.cmp(i,n),K.signed(i,n,K.lower(i,n,small,low),small)) :
    V.Yes(Cmp.is_lt(_))
  inside

def iteration(+r: Nat, +ns: Rows(), +ts: Rows(), +ss: Rows(), +x: Nat, +i: Nat, +e: G.Env,
              +small: K.Clear(S.rows(ns)), +inside: V.Yes(Nat.is_lt(i,S.rows(ns))),
              ok: Yes(each(1n+r,rec(ns,ts,ss),x,S.word(i),e))) ->
  V.Yes(symbol(S.row_at(ns,i),S.rows(ss))) &
  Yes(S.seq(K.next(i),each(r,rec(ns,ts,ss),x,K.next(i),env(rec(ns,ts,ss),x,S.word(i),e)))):
  +p = rec(ns,ts,ss)
  +more = S.seq(K.next(i),each(r,p,x,K.next(i),env(p,x,S.word(i),e)))
  tested(S.row_at(ns,i),S.rows(ss),more,Nat.is_lt(i,S.rows(ns)),inside,
    Cmp.is_lt(Z.compare(i,S.rows(ns))),active(i,S.rows(ns),small,inside),ok)

def holds(ns: Rows(), ss: Rows(), i: Nat) -> Data:
  V.Yes(symbol(S.row_at(ns,i),S.rows(ss)))

def advance(-R: Type, +r: Nat, +p: S.Value, +x: Nat, +i: Nat, +e: G.Env, +n: Nat, step: K.Ahead(r,i,n),
            ok: Yes(S.seq(K.next(i),each(1n+r,p,x,K.next(i),e))),
            go: @+a: {Nat.add(Nat.add(i,1n),r) == n : Nat} ->
                @+b: Yes(each(1n+r,p,x,S.word(Nat.add(i,1n)),e)) -> R) -> R:
  (left,exact) = step
  go(left,%exact : Yes(S.seq(_,each(1n+r,p,x,_,e))) ok)

def fact(rest: Nat, +ns: Rows(), +ts: Rows(), +ss: Rows(), +x: Nat, +i: Nat, +e: G.Env, d: Nat,
         +small: K.Clear(S.rows(ns)), +sum: {Nat.add(i,rest) == S.rows(ns) : Nat},
         +ok: Yes(each(1n+rest,rec(ns,ts,ss),x,S.word(i),e)),
         +below: V.Yes(Nat.is_lt(Nat.add(i,d),S.rows(ns)))) -> holds(ns,ss,Nat.add(i,d)):
  match rest d:
    case 0n +j:
      +n = S.rows(ns)
      low = N.below(i,n,L.truth(Nat.is_lt(i,n),fewer(i,j,n,below)))
      Empty.absurd(holds(ns,ss,Nat.add(i,j)),K.stuck(i,n,low,sum))
    case 1n+ +r 0n:
      +p = rec(ns,ts,ss)
      +tail = env(p,x,S.word(i),e)
      here = Pair.fst(holds(ns,ss,i),Yes(S.seq(K.next(i),each(1n+r,p,x,K.next(i),tail))),
        iteration(1n+r,ns,ts,ss,x,i,e,small,fewer(i,0n,S.rows(ns),below),ok))
      %Equal.sym(Nat,Nat.add(i,0n),i,A.right_zero(i)) : holds(ns,ss,_)
      here
    case 1n+ +r 1n+ +j:
      +n = S.rows(ns)
      +p = rec(ns,ts,ss)
      +tail = env(p,x,S.word(i),e)
      later = Pair.snd(holds(ns,ss,i),Yes(S.seq(K.next(i),each(1n+r,p,x,K.next(i),tail))),
        iteration(1n+r,ns,ts,ss,x,i,e,small,fewer(i,1n+j,n,below),ok))
      %Count.shift(i,j) : holds(ns,ss,_)
      advance(holds(ns,ss,Nat.add(Nat.add(i,1n),j)),r,p,x,i,tail,n,K.ahead(r,i,n,small,sum),later,+left => +fwd =>
        fact(r,ns,ts,ss,x,Nat.add(i,1n),tail,j,small,left,fwd,
          %Equal.sym(Nat,Nat.add(Nat.add(i,1n),j),Nat.add(i,1n+j),Count.shift(i,j)) : V.Yes(Nat.is_lt(_,n)) below))

def node(+ns: Rows(), +ts: Rows(), +ss: Rows(), +x: Nat, k: Nat) -> S.Value:
  +p = rec(ns,ts,ss)
  each(k,p,x,S.word(0n),G.Bind{1n,S.word(x),G.Bind{0n,p,G.EmptyEnv{}}})

def Links(+ns: Rows(), +ts: Rows(), +ss: Rows(), x: Nat) -> Type:
  V.Yes(S.targets(ns,7n,True{},S.rows(ns))) &
  V.Yes(S.targets(ns,10n,True{},S.rows(ts))) &
  V.Yes(S.targets(ss,2n,False{},S.rows(ns))) &
  Yes(node(ns,ts,ss,x,1n+S.rows(ns)))

def Checked(+ns: Rows(), +ts: Rows(), +ss: Rows(), +x: Nat) -> Type:
  K.Clear(S.rows(ns)) & V.Yes(bound(x,S.rows(ns))) & Links(ns,ts,ss,x)

def take(-R: Type, a: Bool, +b: S.Value, ok: Yes(S.choose(S.bit(a),b,S.bit(False{}))),
         next: @+first: V.Yes(a) -> @+rest: Yes(b) -> R) -> R:
  match a:
    case True{}: next({==},ok)
    case False{}: Empty.absurd(R,T.yes(S.bit(False{}),ok))

def choice(-R: Type, neg: Bool, +low: Bool, +b: S.Value,
           ok: Yes(S.binary(S.And{},S.Exact{},S.choose(S.bit(neg),S.bit(True{}),S.bit(low)),b)),
           next: @+first: V.Yes(Bool.or(neg,low)) -> @+rest: Yes(b) -> R) -> R:
  match neg:
    case True{}: next({==},ok)
    case False{}: take(R,low,b,ok,next)

def contract(+ns: Rows(), +ts: Rows(), +ss: Rows(), +x: Nat,
             +ok: Yes(G.eval(Requires.entry(),C.inputs(ns,ts,ss,x),S.Exact{}))) ->
  Checked(ns,ts,ss,S.bits64(x)):
  +n = S.rows(ns)
  +a = S.bits64(x)
  +inside = Cmp.is_ge(Z.compare(n,0n))
  +start = S.choose(S.bit(Cmp.is_lt(Z.compare(a,0n))),S.bit(True{}),S.bit(Nat.is_lt(a,n)))
  +left = S.targets(ns,7n,True{},n)
  +tids = S.targets(ns,10n,True{},S.rows(ts))
  +decl = S.targets(ss,2n,False{},n)
  +last = node(ns,ts,ss,a,1n+n)
  +d = S.choose(S.bit(decl),last,S.bit(False{}))
  +t = S.choose(S.bit(tids),d,S.bit(False{}))
  +l = S.choose(S.bit(left),t,S.bit(False{}))
  take(Checked(ns,ts,ss,a),inside,S.binary(S.And{},S.Exact{},start,l),ok,+signed => +one =>
    choice(Checked(ns,ts,ss,a),Cmp.is_lt(Z.compare(a,0n)),Nat.is_lt(a,n),l,one,+init => +two =>
      take(Checked(ns,ts,ss,a),left,t,two,+nodes => +three =>
        take(Checked(ns,ts,ss,a),tids,d,three,+types => +four =>
          take(Checked(ns,ts,ss,a),decl,last,four,+syms => +final =>
            (Count.sign(n,signed),(init,(nodes,(types,(syms,final))))))))))

# A reference node uses a second node and then its type.

def Answer(v: S.Value) -> Type:
  &b: Bool -> {v == S.bit(b) : S.Value}

def no() -> Answer(S.bit(False{})):
  (False{},{==})

def locate(xs: Rows(), +k: Nat, +s: Bool, +limit: Nat, i: Nat, +on: V.Yes(Nat.is_lt(i,S.rows(xs))),
           +ok: V.Yes(S.targets(xs,k,s,limit))) ->
  V.Yes(bound(S.link(s,S.cell(S.row_at(xs,i),k)),limit)):
  match xs i:
    case Nil{} 0n: Empty.absurd(V.Yes(bound(S.link(s,0n),limit)),V.never(on))
    case Nil{} 1n+j: Empty.absurd(V.Yes(bound(S.link(s,0n),limit)),V.never(on))
    case +row <> +rest 0n:
      V.first(bound(S.link(s,S.cell(row,k)),limit),S.targets(rest,k,s,limit),ok)
    case +row <> +rest 1n+ +j:
      locate(rest,k,s,limit,j,on,V.second(bound(S.link(s,S.cell(row,k)),limit),S.targets(rest,k,s,limit),ok))

def fits(c: Cmp, +low: Bool, high: V.Yes(Cmp.is_ge(c)), ok: V.Yes(Bool.or(Cmp.is_lt(c),low))) -> V.Yes(low):
  match c:
    case LT{}: Empty.absurd(V.Yes(low),V.never(high))
    case EQ{}: ok
    case GT{}: ok

def inside32(+x: Nat, +limit: Nat, on: V.Yes(Cmp.is_ge(Z.compare32(x,0n))),
             ok: V.Yes(bound(wide(x),limit))) ->
  V.Yes(Nat.is_lt(wide(x),limit)):
  fits(Z.compare(wide(x),0n),Nat.is_lt(wide(x),limit),%Link.zero(x) : V.Yes(Cmp.is_ge(_)) on,ok)

def read(inside: Bool, +v: S.Value, on: V.Yes(inside)) -> {v == S.within(inside,v) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: Empty.absurd({v == S.Fault{} : S.Value},V.never(on))

def at(+xs: Rows(), +i: Nat, col: Nat) -> S.Value:
  S.within(Nat.is_lt(i,S.rows(xs)),S.word(S.cell(S.row_at(xs,i),col)))

def ref_kind(ts: Rows(), id: S.Value) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.apply(~S.column,S.table(ts),S.apply(~S.pair,S.widen32(id),S.word(0n))),S.word(7n))

def valid_type(+ts: Rows(), +id: Nat, valid: Bool, same: {Cmp.is_ge(Z.compare32(id,0n)) == valid : Bool},
               ok: V.Yes(bound(wide(id),S.rows(ts)))) ->
  Answer(S.choose(S.bit(valid),ref_kind(ts,S.word(id)),S.bit(False{}))):
  match valid:
    case False{}: no()
    case True{}:
      +i = wide(id)
      +tag = S.cell(S.row_at(ts,i),0n)
      %read(Nat.is_lt(i,S.rows(ts)),S.word(tag),inside32(id,S.rows(ts),same,ok)) :
        Answer(S.binary(S.Eq{},S.Exact{},_,S.word(7n)))
      (Nat.is_eq(tag,7n),{==})

def checked(ge: Bool, ts: Rows(), +id: S.Value) -> S.Value:
  test = S.choose(S.bit(ge),S.binary(S.SignedGe32{},S.Exact{},id,S.word(0n)),S.bit(False{}))
  S.binary(S.And{},S.Exact{},test,ref_kind(ts,id))

def reference(+ns: Rows(), +ts: Rows(), +left: Nat, valid: Bool,
              same: {Cmp.is_ge(Z.compare32(left,0n)) == valid : Bool},
              ok: V.Yes(bound(wide(left),S.rows(ns))), types: V.Yes(S.targets(ns,10n,True{},S.rows(ts)))) ->
  Answer(checked(valid,ts,at(ns,wide(left),10n))):
  match valid:
    case False{}: no()
    case True{}:
      +i = wide(left)
      +id = S.cell(S.row_at(ns,i),10n)
      +on = inside32(left,S.rows(ns),same,ok)
      %read(Nat.is_lt(i,S.rows(ns)),S.word(id),on) : Answer(checked(True{},ts,_))
      valid_type(ts,id,Cmp.is_ge(Z.compare32(id,0n)),{==},locate(ns,10n,True{},S.rows(ts),i,on,types))

# An alias reaches its declaration through the symbol table.

def Continue(+m: Nat, +p: S.Value, +start: S.Value, +rows: Rows(), +n: Nat) -> Type:
  @+i: Nat -> @+valid: V.Yes(bound(i,n)) -> Answer(M.loop0_0(m,p,start,S.word(i),S.table(rows)))

def follow(m: Nat, p: S.Value, start: S.Value, rows: Rows(), kind: S.Value, left: S.Value, neg: Bool) -> S.Value:
  wrong = S.binary(S.Ne{},S.Exact{},S.widen32(kind),S.word(9n))
  S.choose(S.choose(S.bit(neg),S.bit(True{}),wrong),S.bit(False{}),
    S.bind(S.widen32(left),+next => M.loop0_0(m,p,start,next,S.table(rows))))

def alias(+m: Nat, +p: S.Value, +start: S.Value, +rows: Rows(), wrong: Bool, +left: Nat, +limit: Nat,
          valid: V.Yes(bound(wide(left),limit)), go: Continue(m,p,start,rows,limit)) ->
  Answer(S.choose(S.bit(wrong),S.bit(False{}),M.loop0_0(m,p,start,S.word(wide(left)),S.table(rows)))):
  match wrong:
    case True{}: no()
    case False{}: go(wide(left),valid)

def declaration(+m: Nat, +p: S.Value, +start: S.Value, +rows: Rows(), +ns: Rows(), +d: Nat, neg: Bool,
                valid: V.Yes(Bool.or(neg,Nat.is_lt(d,S.rows(ns)))),
                links: V.Yes(S.targets(ns,7n,True{},S.rows(ns))), go: Continue(m,p,start,rows,S.rows(ns))) ->
  Answer(follow(m,p,start,rows,at(ns,d,2n),at(ns,d,7n),neg)):
  match neg:
    case True{}: no()
    case False{}:
      +row = S.row_at(ns,d)
      +k = S.cell(row,2n)
      +j = S.cell(row,7n)
      +low = Nat.is_lt(d,S.rows(ns))
      +on = valid
      %read(low,S.word(k),on) : Answer(follow(m,p,start,rows,_,at(ns,d,7n),False{}))
      %read(low,S.word(j),on) : Answer(follow(m,p,start,rows,S.word(k),_,False{}))
      alias(m,p,start,rows,Nat.is_ne(wide(k),9n),j,S.rows(ns),locate(ns,7n,True{},S.rows(ns),d,on,links),go)

def lookup(+m: Nat, +p: S.Value, +start: S.Value, +rows: Rows(), +ns: Rows(), +value: S.Value) -> S.Value:
  S.bind(value,+d => S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},d,S.word(0n)),
    S.binary(S.Ne{},S.Exact{},S.widen32(S.apply(~S.column,S.table(ns),S.apply(~S.pair,d,S.word(2n)))),S.word(9n))),
    S.bit(False{}),S.bind(S.widen32(S.apply(~S.column,S.table(ns),S.apply(~S.pair,d,S.word(7n)))),
      +next => M.loop0_0(m,p,start,next,S.table(rows)))))

def resolve(+m: Nat, +p: S.Value, +start: S.Value, +rows: Rows(), +ns: Rows(), +ss: Rows(), +s: Nat, bad: Bool, neg: Bool,
            valid: V.Yes(Bool.or(bad,Bool.or(neg,Nat.is_lt(s,S.rows(ss))))),
            links: V.Yes(S.targets(ns,7n,True{},S.rows(ns))), syms: V.Yes(S.targets(ss,2n,False{},S.rows(ns))),
            go: Continue(m,p,start,rows,S.rows(ns))) ->
  Answer(S.choose(S.choose(S.bit(bad),S.bit(True{}),S.bit(neg)),S.bit(False{}),
    lookup(m,p,start,rows,ns,at(ss,s,2n)))):
  match bad neg:
    case True{} _: no()
    case False{} True{}: no()
    case False{} False{}:
      +d = S.cell(S.row_at(ss,s),2n)
      +on = valid
      %read(Nat.is_lt(s,S.rows(ss)),S.word(d),on) : Answer(lookup(m,p,start,rows,ns,_))
      declaration(m,p,start,rows,ns,d,Cmp.is_lt(Z.compare(d,0n)),locate(ss,2n,False{},S.rows(ns),s,on,syms),links,go)

def different(a: Nat,b: Nat) -> {Bool.not(Nat.is_eq(a,b)) == Nat.is_ne(a,b) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+ +i 1n+ +j: different(i,j)

def allowed(+k: Nat, +s: Nat, +limit: Nat,
            valid: V.Yes(Bool.or(Bool.not(Nat.is_eq(k,38n)),bound(wide(s),limit)))) ->
  V.Yes(Bool.or(Nat.is_ne(k,38n),Bool.or(Cmp.is_lt(Z.compare32(s,0n)),Nat.is_lt(wide(s),limit)))):
  %different(k,38n) :
    V.Yes(Bool.or(_,Bool.or(Cmp.is_lt(Z.compare32(s,0n)),Nat.is_lt(wide(s),limit))))
  %Equal.sym(Cmp,Z.compare32(s,0n),Z.compare(wide(s),0n),Link.zero(s)) :
    V.Yes(Bool.or(Bool.not(Nat.is_eq(k,38n)),Bool.or(Cmp.is_lt(_),Nat.is_lt(wide(s),limit))))
  valid

# A fresh row consumes one unused syntax node. This also handles cycles.

def visit(+m: Nat, +ns: Rows(), +ts: Rows(), +ss: Rows(), +start: S.Value, +rows: Rows(), +v: S.Value) -> S.Value:
  +kind = S.widen32(S.member(v,2n))
  +left = S.member(v,7n)
  +id = S.apply(~S.column,S.table(ns),S.apply(~S.pair,S.widen32(left),S.word(10n)))
  +symbol = S.member(v,11n)
  decl = S.apply(~S.column,S.table(ss),S.apply(~S.pair,S.widen32(symbol),S.word(2n)))
  S.choose(S.binary(S.Eq{},S.Exact{},kind,S.word(40n)),
    S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.SignedGe32{},S.Exact{},left,S.word(0n)),
      S.binary(S.SignedGe32{},S.Exact{},id,S.word(0n))),ref_kind(ts,id)),
    S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.Ne{},S.Exact{},kind,S.word(38n)),
      S.binary(S.SignedLt32{},S.Exact{},symbol,S.word(0n))),S.bit(False{}),
      lookup(m,rec(ns,ts,ss),start,rows,ns,decl)))

def select(b: Bool, +one: S.Value, +two: S.Value, yes: Answer(one), no: Answer(two)) ->
  Answer(S.choose(S.bit(b),one,two)):
  match b:
    case True{}: yes
    case False{}: no

def visited(+m: Nat, +ns: Rows(), +ts: Rows(), +ss: Rows(), +start: S.Value, +rows: Rows(), +i: Nat,
            +on: V.Yes(Nat.is_lt(i,S.rows(ns))), +links: V.Yes(S.targets(ns,7n,True{},S.rows(ns))),
            types: V.Yes(S.targets(ns,10n,True{},S.rows(ts))), syms: V.Yes(S.targets(ss,2n,False{},S.rows(ns))),
            name: holds(ns,ss,i), go: Continue(m,rec(ns,ts,ss),start,rows,S.rows(ns))) ->
  Answer(visit(m,ns,ts,ss,start,rows,S.Good{S.Row{S.row_at(ns,i)}})):
  +row = S.row_at(ns,i)
  +k = wide(S.cell(row,2n))
  +left = S.cell(row,7n)
  +s = S.cell(row,11n)
  +valid = Cmp.is_ge(Z.compare32(left,0n))
  +neg = Cmp.is_lt(Z.compare32(s,0n))
  +other = Nat.is_ne(k,38n)
  +p = rec(ns,ts,ss)
  select(Nat.is_eq(k,40n),checked(valid,ts,at(ns,wide(left),10n)),
    S.choose(S.choose(S.bit(other),S.bit(True{}),S.bit(neg)),S.bit(False{}),lookup(m,p,start,rows,ns,at(ss,wide(s),2n))),
    reference(ns,ts,left,valid,{==},locate(ns,7n,True{},S.rows(ns),i,on,links),types),
    resolve(m,p,start,rows,ns,ss,wide(s),other,neg,allowed(k,s,S.rows(ss),name),links,syms,go))

def pushed(xs: Rows(), i: Nat) -> Rows():
  S.extend_cells(xs,[S.Scalar{i}])

def process(+m: Nat, +ns: Rows(), +ts: Rows(), +ss: Rows(), +start: S.Value, +rows: Rows(), +i: Nat) -> S.Value:
  S.bind(S.within(Nat.is_lt(i,S.rows(ns)),S.Good{S.Row{S.row_at(ns,i)}}),+v => visit(m,ns,ts,ss,start,rows,v))

def scanned(value: S.Value, more: S.Value) -> S.Value:
  S.bind(value,+found => S.choose(S.first(found),S.second(found),more))

def result(b: Bool, +v: S.Value, go: @+fresh: V.Yes(Bool.not(b)) -> Answer(v)) ->
  Answer(scanned(Hit(b),v)):
  match b:
    case True{}: no()
    case False{}: go({==})

def handle(+m: Nat, +ns: Rows(), +ts: Rows(), +ss: Rows(), +start: S.Value, +xs: Rows(), +i: Nat, live: Bool,
           test: {Cmp.is_ge(Z.compare(i,0n)) == live : Bool},
           +small: K.Clear(S.rows(ns)), +count: L.Counted(S.rows(ns),xs), +good: V.Yes(bound(i,S.rows(ns))),
           next: @+below: V.Yes(Nat.is_lt(i,S.rows(ns))) -> @+fresh: L.Counted(S.rows(ns),pushed(xs,i)) ->
             Answer(process(m,ns,ts,ss,start,pushed(xs,i),i))) ->
  Answer(S.choose(S.bit(live),scanned(search(1n+S.rows(ns),rec(ns,ts,ss),start,xs,i,S.word(0n)),
    process(m,ns,ts,ss,start,pushed(xs,i),i)),S.bit(False{}))):
  match live:
    case False{}: no()
    case True{}:
      +on = fits(Z.compare(i,0n),Nat.is_lt(i,S.rows(ns)),test,good)
      +p = rec(ns,ts,ss)
      +v = process(m,ns,ts,ss,start,pushed(xs,i),i)
      +hit = S.seen(L.names(xs),i)
      %Equal.sym(S.Value,search(1n+S.rows(ns),p,start,xs,i,S.word(0n)),Hit(hit),searched(p,start,xs,i,S.rows(ns),small,count)) :
        Answer(scanned(_,v))
      result(hit,v,+fresh => next(on,L.counted(S.rows(ns),xs,i,on,fresh,count)))

def next_row(n: Nat) -> V.Yes(Nat.is_lt(n,1n+n)):
  match n:
    case 0n: {==}
    case 1n+ +k: next_row(k)

def impossible(+n: Nat, +xs: Rows(), +i: Nat, sum: {Nat.add(S.rows(xs),0n) == n : Nat},
               count: L.Counted(n,pushed(xs,i))) -> Empty:
  K.stuck(S.rows(xs),n,L.room(n,pushed(xs,i),S.rows(xs),
    %Equal.sym(Nat,S.rows(pushed(xs,i)),1n+S.rows(xs),L.longer(xs,i)) : V.Yes(Nat.is_lt(S.rows(xs),_))
    next_row(S.rows(xs)),count),sum)

def after(+n: Nat, +xs: Rows(), +i: Nat, +r: Nat, sum: {Nat.add(S.rows(xs),1n+r) == n : Nat}) ->
  {Nat.add(S.rows(pushed(xs,i)),r) == n : Nat}:
  %Equal.sym(Nat,S.rows(pushed(xs,i)),1n+S.rows(xs),L.longer(xs,i)) : {Nat.add(_,r) == n : Nat}
  %Equal.sym(Nat,Nat.add(1n+S.rows(xs),r),Nat.add(S.rows(xs),1n+r),L.shift(S.rows(xs),r)) : {_ == n : Nat}
  sum

# A fresh row consumes exactly one round. The extra round permits
# returning on a repeated row even if it is the last possible row.
def rounds(rest: Nat, +ns: Rows(), +ts: Rows(), +ss: Rows(), +x: Nat, +xs: Rows(), +i: Nat,
           +small: K.Clear(S.rows(ns)), +links: V.Yes(S.targets(ns,7n,True{},S.rows(ns))),
           +types: V.Yes(S.targets(ns,10n,True{},S.rows(ts))), +syms: V.Yes(S.targets(ss,2n,False{},S.rows(ns))),
           +checked: Yes(node(ns,ts,ss,x,1n+S.rows(ns))), +valid: V.Yes(bound(i,S.rows(ns))),
           +sum: {Nat.add(S.rows(xs),rest) == S.rows(ns) : Nat}, +count: L.Counted(S.rows(ns),xs)) ->
  Answer(M.loop0_0(1n+rest,rec(ns,ts,ss),S.word(x),S.word(i),S.table(xs))):
  match rest:
    case 0n:
      handle(0n,ns,ts,ss,S.word(x),xs,i,Cmp.is_ge(Z.compare(i,0n)),{==},small,count,valid,+on => +more =>
        Empty.absurd(Answer(process(0n,ns,ts,ss,S.word(x),pushed(xs,i),i)),impossible(S.rows(ns),xs,i,sum,more)))
    case 1n+ +r:
      +p = rec(ns,ts,ss)
      +n = S.rows(ns)
      +tail : G.Env = G.Bind{1n,S.word(x),G.Bind{0n,p,G.EmptyEnv{}}}
      +rows = pushed(xs,i)
      +v : S.Value = S.Good{S.Row{S.row_at(ns,i)}}
      handle(1n+r,ns,ts,ss,S.word(x),xs,i,Cmp.is_ge(Z.compare(i,0n)),{==},small,count,valid,+on => +more =>
        %read(Nat.is_lt(i,n),v,on) : Answer(S.bind(_,+row => visit(1n+r,ns,ts,ss,S.word(x),rows,row)))
        visited(1n+r,ns,ts,ss,S.word(x),rows,i,on,links,types,syms,
          fact(n,ns,ts,ss,x,0n,tail,i,small,{==},checked,on),+j => +bound =>
            rounds(r,ns,ts,ss,x,rows,j,small,links,types,syms,checked,bound,after(n,xs,i,r,sum),more)))

def boolean(+v: S.Value, proof: Answer(v)) -> (&b: Bool -> {S.predicate(v) == Some{b} : Maybe<&2,Bool>}):
  (+b,same) = proof
  (b,%Equal.sym(S.Value,v,S.bit(b),same) : {S.predicate(_) == Some{b} : Maybe<&2,Bool>} {==})

def terminates(+ns: Rows(), +ts: Rows(), +ss: Rows(), +x: Nat, valid: Checked(ns,ts,ss,S.bits64(x))) ->
  (&b: Bool -> {M.run(ns,ts,ss,x) == Some{b} : Maybe<&2,Bool>}):
  (small,(init,(links,(types,(syms,checked))))) = valid
  +i = S.bits64(x)
  +n = S.rows(ns)
  boolean(M.fn214119(rec(ns,ts,ss),S.word(i)),rounds(n,ns,ts,ss,i,Nil{},i,small,links,types,syms,checked,init,{==},P.full(n)))

def translation(+ns: Rows(), +ts: Rows(), +ss: Rows(), +x: Nat) ->
  {M.run(ns,ts,ss,x) == S.predicate(G.eval(C.tree(),C.inputs(ns,ts,ss,x),S.Exact{})) : Maybe<&2,Bool>}:
  Agreement.translation(ns,ts,ss,x)

def Laws.defined(ns,ts,ss,x,ok):
  +ns = ns
  +ts = ts
  +ss = ss
  +x = x
  terminates(ns,ts,ss,x,contract(ns,ts,ss,x,ok))

def Safety.total(ns,ts,ss,x,ok):
  Laws.defined(ns,ts,ss,x,ok)

# A name points through symbol 0 to alias 1, which leads back to the name.
def Safety.satisfiable():
  ([[0n,0n,38n,0n,0n,0n,0n,0n,0n,0n,0n,0n],[0n,0n,9n,0n,0n,0n,0n,0n,0n,0n,0n,0n]],([[7n]],([[0n,0n,1n]],(0n,{==}))))
