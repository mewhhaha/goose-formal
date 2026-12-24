import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Goose.bend as G
import ./Capture.bend as C
import ./RootLists.bend as L
import ./RootMachine.bend as M
import ./Wasm.bend as W
import ./RootCopy.bend as P

def test() -> G.Expr: P.gate(P.walk(C.tree()))
def body() -> G.Expr: P.step(P.walk(C.tree()))

def state(+env: G.Env, +owner: S.Value, +a: S.Value, +stop: S.Value, +at: S.Value) -> G.Env:
  G.Bind{12n,at,G.Bind{7n,stop,G.Bind{1n,a,G.Bind{0n,owner,env}}}}

def gate(+env: G.Env, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +at: Nat, +stop: Nat, +m: Nat) ->
  {G.execute(test(),state(env,L.receiver(rows,xs,ys),S.word(a),S.word(stop),S.word(at)),S.Modulo{m}) ==
   S.choose(S.bit(Cmp.is_ge(Z.compare(at,0n))),S.bit(Bool.not(Nat.is_eq(at,stop))),S.bit(False{})) : S.Value}:
  {==}

def field(+inside: Bool, +rows: List<&2,List<&2,Nat>>, +at: Nat, +c: Nat) -> S.Value:
  S.widen32(S.within(inside,S.word(S.cell(S.row_at(rows,at),c))))

# L.add_source for a root and kind that are loaded within the call.
def adding(+head: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +root: S.Value, +kind: S.Value) -> S.Value:
  +same = L.receiver(rows,xs,ys)
  +b = S.apply(~S.narrow,S.word(32n),root)
  +c = S.apply(~S.narrow,S.word(32n),kind)
  +cell = S.apply(~S.row_cell,S.apply(~S.narrow,S.word(32n),head),S.Good{S.PendingRow{Nil{}}})
  +row = S.apply(~S.row_cell,S.word(B.low(32n,a)),S.apply(~S.row_cell,b,S.apply(~S.row_cell,c,cell)))
  +owner = S.update(S.apply(~S.push_row,S.table(rows),row),same,10n)
  +v = B.low(32n,S.rows(rows))
  S.seq(root,S.seq(kind,S.seq(head,S.seq(head,S.seq(b,S.seq(c,S.choose(
    S.apply(~S.listed,S.table(rows),S.apply(~S.pair,S.apply(~S.pair,S.word(3n),head),
      S.apply(~S.pair,S.apply(~S.pair,S.word(1n),b),S.apply(~S.pair,S.apply(~S.pair,S.word(2n),c),S.bit(True{}))))),same,
    S.seq(owner,S.seq(owner,S.choose(S.bit(Cmp.is_ge(Z.compare(a,0n))),L.grow_head(True{},owner,a,v),L.grow_head(False{},owner,L.key_index(a),v)))))))))))

def passed(+head: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +root: S.Value, +kind: S.Value, +link: S.Value) -> S.Value:
  S.seq(root,S.seq(kind,S.apply(~S.pair,adding(head,rows,xs,ys,a,root,kind),link)))

def bodies(+env: G.Env, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +at: Nat, +stop: Nat, +m: Nat) ->
  {G.execute(body(),state(env,L.receiver(rows,xs,ys),S.word(a),S.word(stop),S.word(at)),S.Modulo{m}) ==
   passed(L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,a,
     field(Cmp.is_lt(Nat.cmp(at,S.rows(rows))),rows,at,1n),field(Cmp.is_lt(Nat.cmp(at,S.rows(rows))),rows,at,2n),field(Cmp.is_lt(Nat.cmp(at,S.rows(rows))),rows,at,3n)) : S.Value}:
  {==}

def fetched(+head: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +at: Nat, +inside: Bool) ->
  {passed(head,rows,xs,ys,a,field(inside,rows,at,1n),field(inside,rows,at,2n),field(inside,rows,at,3n)) ==
   S.choose(S.bit(inside),S.apply(~S.pair,L.add_source(head,rows,xs,ys,a,P.column(rows,at,1n),P.column(rows,at,2n)),S.word(P.column(rows,at,3n))),S.Fault{}) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

# What a step reads from any environment.
def seen(+env: G.Env) -> G.Env:
  state(G.EmptyEnv{},G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,7n),G.lookup(env,12n))

def reads(+env: G.Env, +m: Nat) -> {G.execute(body(),env,S.Modulo{m}) == G.execute(body(),seen(env),S.Modulo{m}) : S.Value}:
  {==}

def tests(+env: G.Env, +m: Nat) -> {G.execute(test(),env,S.Modulo{m}) == G.execute(test(),seen(env),S.Modulo{m}) : S.Value}:
  {==}

def At(+env: G.Env, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +at: Nat, +stop: Nat) -> Data:
  {seen(env) == state(G.EmptyEnv{},L.receiver(rows,xs,ys),S.word(a),S.word(stop),S.word(at)) : G.Env}

def rewritten(+e: G.Expr, +one: G.Env, +two: G.Env, +m: Nat, +goal: S.Value, same: {one == two : G.Env}, rest: {G.execute(e,two,S.Modulo{m}) == goal : S.Value}) ->
  {G.execute(e,one,S.Modulo{m}) == goal : S.Value}:
  %Equal.sym(G.Env,one,two,same) : {G.execute(e,_,S.Modulo{m}) == goal : S.Value}
    rest

def joined(+a: S.Value, +b: S.Value, +c: S.Value, one: {a == b : S.Value}, two: {b == c : S.Value}) -> {a == c : S.Value}:
  Equal.trans(S.Value,a,b,c,one,two)

def value(+env: G.Env, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +at: Nat, +stop: Nat, +m: Nat, known: At(env,rows,xs,ys,a,at,stop)) ->
  {G.execute(body(),env,S.Modulo{m}) == S.choose(S.bit(Cmp.is_lt(Nat.cmp(at,S.rows(rows)))),S.apply(~S.pair,P.added(rows,xs,ys,a,at),S.word(P.column(rows,at,3n))),S.Fault{}) : S.Value}:
  +inside = Cmp.is_lt(Nat.cmp(at,S.rows(rows)))
  +head = L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n))
  +goal = S.choose(S.bit(inside),S.apply(~S.pair,P.added(rows,xs,ys,a,at),S.word(P.column(rows,at,3n))),S.Fault{})
  +plain = state(G.EmptyEnv{},L.receiver(rows,xs,ys),S.word(a),S.word(stop),S.word(at))
  joined(G.execute(body(),env,S.Modulo{m}),G.execute(body(),seen(env),S.Modulo{m}),goal,reads(env,m),
    rewritten(body(),seen(env),plain,m,goal,known,
      joined(G.execute(body(),plain,S.Modulo{m}),passed(head,rows,xs,ys,a,field(inside,rows,at,1n),field(inside,rows,at,2n),field(inside,rows,at,3n)),goal,
        bodies(G.EmptyEnv{},rows,xs,ys,a,at,stop,m),fetched(head,rows,xs,ys,a,at,inside))))

def open_gate(+env: G.Env, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +at: Nat, +stop: Nat, +m: Nat, known: At(env,rows,xs,ys,a,at,stop)) ->
  {G.execute(test(),env,S.Modulo{m}) == S.choose(S.bit(Cmp.is_ge(Z.compare(at,0n))),S.bit(Bool.not(Nat.is_eq(at,stop))),S.bit(False{})) : S.Value}:
  +goal = S.choose(S.bit(Cmp.is_ge(Z.compare(at,0n))),S.bit(Bool.not(Nat.is_eq(at,stop))),S.bit(False{}))
  joined(G.execute(test(),env,S.Modulo{m}),G.execute(test(),seen(env),S.Modulo{m}),goal,tests(env,m),
    rewritten(test(),seen(env),state(G.EmptyEnv{},L.receiver(rows,xs,ys),S.word(a),S.word(stop),S.word(at)),m,goal,known,gate(G.EmptyEnv{},rows,xs,ys,a,at,stop,m)))

def step(+open: S.Value, +now: S.Value, +owner: S.Value, +later: S.Value) -> S.Value:
  S.choose(open,S.seq(now,S.seq(S.second(now),S.seq(S.first(now),later))),owner)

def next(+env: G.Env, +m: Nat) -> G.Env:
  +now = G.execute(body(),env,S.Modulo{m})
  G.Bind{0n,S.first(now),G.Bind{12n,S.second(now),G.Bind{25n,now,env}}}

def unrolled(+n: Nat, +env: G.Env, +m: Nat) ->
  {G.execute(G.relay(1n+n,0n,12n,25n,test(),body()),env,S.Modulo{m}) ==
   step(G.execute(test(),env,S.Modulo{m}),G.execute(body(),env,S.Modulo{m}),G.lookup(env,0n),G.execute(G.relay(n,0n,12n,25n,test(),body()),next(env,m),S.Modulo{m})) : S.Value}:
  {==}

# A receiver that a call left behind is read back as itself.
def Whole(+x: S.Value) -> Data:
  {L.settled(x) == x : S.Value}

def again(+x: S.Value, +done: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) ->
  Whole(S.choose(S.bit(done),L.receiver(rows,xs,ys),S.Fault{})):
  match done:
    case True{}: {==}
    case False{}: {==}

def chosen(+one: Bool, +word: Bool, +bit: Bool, +found: Bool, +same: S.Value, +fresh: S.Value, +linked: S.Value,
           a: Whole(same), b: Whole(fresh), c: Whole(linked)) ->
  Whole(S.choose(S.bit(one),fresh,S.choose(S.bit(word),S.choose(S.bit(bit),S.choose(S.bit(found),same,linked),S.Fault{}),S.Fault{}))):
  match one word bit found:
    case True{} _ _ _: b
    case False{} True{} True{} True{}: a
    case False{} True{} True{} False{}: c
    case False{} True{} False{} _: {==}
    case False{} False{} _ _: {==}

def guarded(+one: Bool, +two: Bool, +x: S.Value, known: Whole(x)) -> Whole(S.choose(S.bit(one),S.choose(S.bit(two),x,S.Fault{}),S.Fault{})):
  match one two:
    case True{} True{}: known
    case True{} False{}: {==}
    case False{} _: {==}

def called(+roots: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +address: Nat, +old: W.Slot, +a: Nat, +id: Nat, +m: Nat) -> Whole(L.called(roots,xs,ys,address,old,a,id,m)):
  +j = L.key_index(a)
  +inner = S.choose(S.bit(Cmp.is_lt(Z.compare(a,0n))),
    L.machine(roots,False{},ys,xs,j,B.low(32n,id),M.loop(False{},ys,j,L.symbol_locals(address,old,a,id),m)),
    L.machine(roots,True{},xs,ys,a,B.low(32n,id),M.loop(True{},xs,a,L.node_locals(address,old,a,id),m)))
  again(inner,W.completes(inner),W.table_rows(S.member(inner,10n)),W.table_rows(S.member(inner,11n)),W.table_rows(S.member(inner,12n)))

def appended(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +address: Nat, +old: W.Slot,
             +a: Nat, +b: Nat, +c: Nat, +link: S.Cell, +m: Nat) -> Whole(L.appended(rows,xs,ys,address,old,a,b,c,link,m)):
  +n = S.rows(rows)
  +zs = S.extend_cells(rows,L.fresh_row(a,b,c,link))
  guarded(L.current(n),Nat.is_eq(n,n),L.called(zs,xs,ys,address,old,a,n,m),called(zs,xs,ys,address,old,a,n,m))

def added(+head: S.Value, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Nat) ->
  Whole(L.adding(True{},head,rows,xs,ys,0n,W.Unknown{},0n,0n,0n,a,b,c,0n)):
  +at = W.number_of(head)
  +none : W.Slot = W.Unknown{}
  +found = L.searching(True{},1n+S.rows(rows),at,rows,W.Mutable{0n,0n,none},at,a,b,c,L.active(rows,xs,ys,0n,0n,0n),0n)
  chosen(W.minus_one(head),W.is_word(head),W.is_bit(found),W.bit_of(found),L.receiver(rows,xs,ys),
    L.appended(rows,xs,ys,0n,none,a,b,c,S.Ones{32n},0n),L.appended(rows,xs,ys,0n,none,a,b,c,S.Scalar{B.low(32n,at)},0n),{==},
    appended(rows,xs,ys,0n,none,a,b,c,S.Ones{32n},0n),appended(rows,xs,ys,0n,none,a,b,c,S.Scalar{B.low(32n,at)},0n))

def moved(+x: S.Value, +y: S.Value, same: {x == y : S.Value}, known: Whole(x)) -> Whole(y):
  %same : Whole(_)
    known

def kept(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +at: Nat) -> Whole(P.added(rows,xs,ys,a,at)):
  +j = L.key_index(a)
  +sign = Z.compare(a,0n)
  +head = L.first(xs,ys,a,j,sign)
  +b = P.column(rows,at,1n)
  +c = P.column(rows,at,2n)
  moved(L.adding(True{},head,rows,xs,ys,0n,W.Unknown{},0n,0n,0n,a,b,c,0n),P.added(rows,xs,ys,a,at),
    L.from_head(True{},sign,a,j,rows,xs,ys,0n,W.Unknown{},0n,0n,0n,a,b,c,0n),added(head,rows,xs,ys,a,b,c))

# The value of one step in terms of the tables it leaves.
def first_of(+now: S.Value, +x: S.Atom, +link: Nat, same: {now == S.Good{S.Pair{x,S.Word{link}}} : S.Value}, whole: Whole(S.Good{x})) ->
  {S.first(now) == L.receiver(P.table(S.Good{x},10n),P.table(S.Good{x},11n),P.table(S.Good{x},12n)) : S.Value}:
  %Equal.sym(S.Value,now,S.Good{S.Pair{x,S.Word{link}}},same) :
    {S.first(_) == L.receiver(P.table(S.Good{x},10n),P.table(S.Good{x},11n),P.table(S.Good{x},12n)) : S.Value}
    Equal.sym(S.Value,L.receiver(P.table(S.Good{x},10n),P.table(S.Good{x},11n),P.table(S.Good{x},12n)),S.Good{x},whole)

def second_of(+now: S.Value, +x: S.Atom, +link: Nat, same: {now == S.Good{S.Pair{x,S.Word{link}}} : S.Value}) -> {S.second(now) == S.word(link) : S.Value}:
  %Equal.sym(S.Value,now,S.Good{S.Pair{x,S.Word{link}}},same) : {S.second(_) == S.word(link) : S.Value}
    {==}

def through(+now: S.Value, +x: S.Atom, +link: Nat, +later: S.Value, +goal: S.Value, same: {now == S.Good{S.Pair{x,S.Word{link}}} : S.Value}, rest: {later == goal : S.Value}) ->
  {S.seq(now,S.seq(S.second(now),S.seq(S.first(now),later))) == goal : S.Value}:
  %Equal.sym(S.Value,now,S.Good{S.Pair{x,S.Word{link}}},same) : {S.seq(_,S.seq(S.second(_),S.seq(S.first(_),later))) == goal : S.Value}
    rest

def stopped(+now: S.Value, +later: S.Value, same: {now == S.Fault{} : S.Value}) ->
  {S.seq(now,S.seq(S.second(now),S.seq(S.first(now),later))) == S.Fault{} : S.Value}:
  %Equal.sym(S.Value,now,S.Fault{},same) : {S.seq(_,S.seq(S.second(_),S.seq(S.first(_),later))) == S.Fault{} : S.Value}
    {==}

def turn(+order: Cmp, +same: Bool, +inside: Bool, +v: S.Value, +link: Nat, +now: S.Value, +later: S.Value, +goal: S.Value, +owner: S.Value,
         +here: {now == S.choose(S.bit(inside),S.apply(~S.pair,v,S.word(link)),S.Fault{}) : S.Value}, whole: Whole(v),
         rest: {S.first(now) == L.receiver(P.table(v,10n),P.table(v,11n),P.table(v,12n)) : S.Value} -> {S.second(now) == S.word(link) : S.Value} -> {later == goal : S.Value}) ->
  {step(S.choose(S.bit(Cmp.is_ge(order)),S.bit(Bool.not(same)),S.bit(False{})),now,owner,later) ==
   S.choose(S.bit(Cmp.is_lt(order)),owner,S.choose(S.bit(same),owner,S.choose(S.bit(inside),S.seq(v,goal),S.Fault{}))) : S.Value}:
  match order same inside v:
    case LT{} _ _ _: {==}
    case EQ{} True{} _ _: {==}
    case GT{} True{} _ _: {==}
    case EQ{} False{} False{} _: stopped(now,later,here)
    case GT{} False{} False{} _: stopped(now,later,here)
    case EQ{} False{} True{} S.Fault{}: stopped(now,later,here)
    case GT{} False{} True{} S.Fault{}: stopped(now,later,here)
    case EQ{} False{} True{} S.Good{+x}: through(now,x,link,later,goal,here,rest(first_of(now,x,link,here,whole),second_of(now,x,link,here)))
    case GT{} False{} True{} S.Good{+x}: through(now,x,link,later,goal,here,rest(first_of(now,x,link,here,whole),second_of(now,x,link,here)))

def slot(+env: G.Env, +plain: G.Env, +i: Nat, same: {env == plain : G.Env}) -> {G.lookup(env,i) == G.lookup(plain,i) : S.Value}:
  %same : {G.lookup(env,i) == G.lookup(_,i) : S.Value}
    {==}

def placed(+o: S.Value, +a: S.Value, +stop: S.Value, +at: S.Value, +o1: S.Value, +a1: S.Value, +stop1: S.Value, +at1: S.Value,
           one: {o == o1 : S.Value}, two: {a == a1 : S.Value}, three: {stop == stop1 : S.Value}, four: {at == at1 : S.Value}) ->
  {state(G.EmptyEnv{},o,a,stop,at) == state(G.EmptyEnv{},o1,a1,stop1,at1) : G.Env}:
  %one : {state(G.EmptyEnv{},o,a,stop,at) == state(G.EmptyEnv{},_,a1,stop1,at1) : G.Env}
  %two : {state(G.EmptyEnv{},o,a,stop,at) == state(G.EmptyEnv{},o,_,stop1,at1) : G.Env}
  %three : {state(G.EmptyEnv{},o,a,stop,at) == state(G.EmptyEnv{},o,a,_,at1) : G.Env}
  %four : {state(G.EmptyEnv{},o,a,stop,at) == state(G.EmptyEnv{},o,a,stop,_) : G.Env}
    {==}

def opened(+env: G.Env, +m: Nat, +later: S.Value, +open: S.Value, +owner: S.Value, +goal: S.Value,
           one: {G.execute(test(),env,S.Modulo{m}) == open : S.Value}, two: {G.lookup(env,0n) == owner : S.Value},
           rest: {step(open,G.execute(body(),env,S.Modulo{m}),owner,later) == goal : S.Value}) ->
  {step(G.execute(test(),env,S.Modulo{m}),G.execute(body(),env,S.Modulo{m}),G.lookup(env,0n),later) == goal : S.Value}:
  %Equal.sym(S.Value,G.execute(test(),env,S.Modulo{m}),open,one) : {step(_,G.execute(body(),env,S.Modulo{m}),G.lookup(env,0n),later) == goal : S.Value}
  %Equal.sym(S.Value,G.lookup(env,0n),owner,two) : {step(open,G.execute(body(),env,S.Modulo{m}),_,later) == goal : S.Value}
    rest

def walk(fuel: Nat, +env: G.Env, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +at: Nat, +stop: Nat, +m: Nat,
         +known: At(env,rows,xs,ys,a,at,stop)) ->
  {G.execute(G.relay(fuel,0n,12n,25n,test(),body()),env,S.Modulo{m}) == P.copying(fuel,rows,xs,ys,a,at,stop) : S.Value}:
  match fuel:
    case 0n: {==}
    case 1n+ +n:
      +owner = L.receiver(rows,xs,ys)
      +plain = state(G.EmptyEnv{},owner,S.word(a),S.word(stop),S.word(at))
      +open = S.choose(S.bit(Cmp.is_ge(Z.compare(at,0n))),S.bit(Bool.not(Nat.is_eq(at,stop))),S.bit(False{}))
      +now = G.execute(body(),env,S.Modulo{m})
      +later = G.execute(G.relay(n,0n,12n,25n,test(),body()),next(env,m),S.Modulo{m})
      +v = P.added(rows,xs,ys,a,at)
      +link = P.column(rows,at,3n)
      +goal = P.copying(n,P.table(v,10n),P.table(v,11n),P.table(v,12n),a,link,stop)
      +full = P.copying(1n+n,rows,xs,ys,a,at,stop)
      joined(G.execute(G.relay(1n+n,0n,12n,25n,test(),body()),env,S.Modulo{m}),
        step(G.execute(test(),env,S.Modulo{m}),now,G.lookup(env,0n),later),full,unrolled(n,env,m),
        opened(env,m,later,open,owner,full,open_gate(env,rows,xs,ys,a,at,stop,m,known),slot(seen(env),plain,0n,known),
          turn(Z.compare(at,0n),Nat.is_eq(at,stop),Cmp.is_lt(Nat.cmp(at,S.rows(rows))),v,link,now,later,goal,owner,
            value(env,rows,xs,ys,a,at,stop,m,known),kept(rows,xs,ys,a,at),
            one => two => walk(n,next(env,m),P.table(v,10n),P.table(v,11n),P.table(v,12n),a,link,stop,m,
              placed(S.first(now),G.lookup(env,1n),G.lookup(env,7n),S.second(now),L.receiver(P.table(v,10n),P.table(v,11n),P.table(v,12n)),S.word(a),S.word(stop),S.word(link),
                one,slot(seen(env),plain,1n,known),slot(seen(env),plain,7n,known),two)))))
