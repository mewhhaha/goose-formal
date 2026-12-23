import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./Goose.bend as G
import ./Capture.bend as C
import ./Contracts.bend as Contracts
import ./Requires.bend as Req
import ./RootKeys.bend as K
import ./RootLists.bend as L
import ./RootStore.bend as R
import ./RootRules.bend as Rules
import ./RootCopy.bend as Copy
import ./RootPath.bend as P
import ./RootShare.bend as Share
import ./RootRound.bend as V

# The walk of the function with the conditions of its calls in place.
def tree() -> G.Expr: Contracts.enforce(C.tree(),Req.rules())
def test() -> G.Expr: Copy.gate(Copy.walk(tree()))
def body() -> G.Expr: Copy.step(Copy.walk(tree()))

def state(+env: G.Env, +owner: S.Value, +a: S.Value, +stop: S.Value, +at: S.Value) -> G.Env:
  G.Bind{12n,at,G.Bind{7n,stop,G.Bind{1n,a,G.Bind{0n,owner,env}}}}

def side(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),R.side(xs,n,S.word(i)),R.side(ys,n,K.decoded(i)))

# The condition of check_add_root, and its body with its own calls.
def rule(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +root: S.Value, +kind: S.Value) -> S.Value:
  R.and(S.bit(K.fit(i)),R.and(R.fits(root),R.and(R.fits(kind),R.and(S.bit(K.fit(S.rows(rows))),R.and(S.bit(S.descending(rows,0n,3n,True{})),side(xs,ys,i,S.rows(rows)))))))

def adding(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +root: S.Value, +kind: S.Value) -> S.Value:
  +head = Rules.guarded(Rules.head_rule(i),R.reads(xs,ys,i))
  Rules.model(rows,xs,ys,head,S.cast32(S.Exact{},root),S.cast32(S.Exact{},kind),
    Rules.appended(rows,xs,ys,i,R.cells(S.cast32(S.Exact{},S.word(i)),S.cast32(S.Exact{},root),S.cast32(S.Exact{},kind),S.cast32(S.Exact{},head))))

def added(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +root: S.Value, +kind: S.Value) -> S.Value:
  Rules.guarded(rule(rows,xs,ys,i,root,kind),adding(rows,xs,ys,i,root,kind))

def now(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +at: Nat) -> S.Value:
  +inside = Nat.is_lt(at,S.rows(rows))
  V.calling(V.field(inside,rows,at,1n),V.field(inside,rows,at,2n),V.field(inside,rows,at,3n),added(rows,xs,ys,i,V.field(inside,rows,at,1n),V.field(inside,rows,at,2n)))

def gate(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +at: Nat, +stop: Nat) ->
  {G.execute(test(),state(G.EmptyEnv{},L.receiver(rows,xs,ys),S.word(i),S.word(stop),S.word(at)),S.Exact{}) == V.gate(Z.compare(at,0n),Nat.is_eq(at,stop)) : S.Value}:
  {==}

def bodies(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +at: Nat, +stop: Nat) ->
  {G.execute(body(),state(G.EmptyEnv{},L.receiver(rows,xs,ys),S.word(i),S.word(stop),S.word(at)),S.Exact{}) == now(rows,xs,ys,i,at) : S.Value}:
  {==}

# For the row of an existing link every condition holds.
def held(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +v: S.Value, parts: R.Conjuncts(a,b,c,d,e,v)) ->
  {R.and(S.bit(a),R.and(S.bit(b),R.and(S.bit(c),R.and(S.bit(d),R.and(S.bit(e),v))))) == S.bit(True{}) : S.Value}:
  (one,two,three,four,five,last) = parts
  %Equal.sym(Bool,a,True{},one) : {R.and(S.bit(_),R.and(S.bit(b),R.and(S.bit(c),R.and(S.bit(d),R.and(S.bit(e),v))))) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,b,True{},two) : {R.and(S.bit(_),R.and(S.bit(c),R.and(S.bit(d),R.and(S.bit(e),v)))) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,c,True{},three) : {R.and(S.bit(_),R.and(S.bit(d),R.and(S.bit(e),v))) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,d,True{},four) : {R.and(S.bit(_),R.and(S.bit(e),v)) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,e,True{},five) : {R.and(S.bit(_),v) == S.bit(True{}) : S.Value}
    last

def shaped(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +b: Nat, +c: Nat) ->
  {adding(rows,xs,ys,i,S.word(b),S.word(c)) == Rules.shape(rows,xs,ys,i,b,c,Rules.guarded(Rules.head_rule(i),R.reads(xs,ys,i)),
     Rules.appended(rows,xs,ys,i,Rules.row(Rules.guarded(Rules.head_rule(i),R.reads(xs,ys,i)),i,b,c))) : S.Value}:
  {==}

def plain(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +b: Nat, +c: Nat) ->
  {Rules.shape(rows,xs,ys,i,b,c,R.reads(xs,ys,i),R.appended(rows,xs,ys,i,Rules.row(R.reads(xs,ys,i),i,b,c))) ==
   R.model(rows,xs,ys,i,R.reads(xs,ys,i),S.cast32(S.Exact{},S.word(i)),S.cast32(S.Exact{},S.word(b)),S.cast32(S.Exact{},S.word(c))) : S.Value}:
  {==}

def allowed(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +b: Nat, +c: Nat, +same: R.Index(i,j), +lo: R.Low(i,j),
            +fit: {K.fit(i) == True{} : Bool}, +one: {K.fit(b) == True{} : Bool}, +two: {K.fit(c) == True{} : Bool},
            +count: {K.fit(S.rows(rows)) == True{} : Bool}, +sorted: P.Sorted(rows), +side: R.Selection(xs,ys,i,S.rows(rows))) ->
  {added(rows,xs,ys,i,S.word(b),S.word(c)) == R.after(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),B.low(32n,b),B.low(32n,c)) : S.Value}:
  +goal = R.after(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),B.low(32n,b),B.low(32n,c))
  +head = R.reads(xs,ys,i)
  +kept = Rules.guarded(Rules.head_rule(i),head)
  +full = adding(rows,xs,ys,i,S.word(b),S.word(c))
  +model = R.model(rows,xs,ys,i,head,S.cast32(S.Exact{},S.word(i)),S.cast32(S.Exact{},S.word(b)),S.cast32(S.Exact{},S.word(c)))
  +before = Rules.shape(rows,xs,ys,i,b,c,kept,Rules.appended(rows,xs,ys,i,Rules.row(kept,i,b,c)))
  +after = Rules.shape(rows,xs,ys,i,b,c,head,R.appended(rows,xs,ys,i,Rules.row(head,i,b,c)))
  Equal.trans(S.Value,Rules.guarded(rule(rows,xs,ys,i,S.word(b),S.word(c)),full),full,goal,
    Rules.allowed(rule(rows,xs,ys,i,S.word(b),S.word(c)),full,
      held(K.fit(i),K.fit(b),K.fit(c),K.fit(S.rows(rows)),S.descending(rows,0n,3n,True{}),S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),R.side(xs,S.rows(rows),S.word(i)),R.side(ys,S.rows(rows),K.decoded(i))),(fit,one,two,count,sorted,side))),
    Equal.trans(S.Value,full,before,goal,shaped(rows,xs,ys,i,b,c),
      Equal.trans(S.Value,before,after,goal,Rules.agreed(rows,xs,ys,i,b,c,(fit,one,two,count,sorted,side)),
        Equal.trans(S.Value,after,model,goal,plain(rows,xs,ys,i,b,c),R.finished(rows,xs,ys,i,j,b,c,same,lo,fit,one,two,count,sorted,side)))))

def supplied(+inside: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +at: Nat, +value: S.Value,
             here: {inside == True{} : Bool}, good: V.Whole(value),
             same: {added(rows,xs,ys,i,S.word(Copy.column(rows,at,1n)),S.word(Copy.column(rows,at,2n))) == value : S.Value}) ->
  {V.calling(V.field(inside,rows,at,1n),V.field(inside,rows,at,2n),V.field(inside,rows,at,3n),added(rows,xs,ys,i,V.field(inside,rows,at,1n),V.field(inside,rows,at,2n))) ==
   V.left(value,Copy.column(rows,at,3n)) : S.Value}:
  %Equal.sym(Bool,inside,True{},here) :
    {V.calling(V.field(_,rows,at,1n),V.field(_,rows,at,2n),V.field(_,rows,at,3n),added(rows,xs,ys,i,V.field(_,rows,at,1n),V.field(_,rows,at,2n))) == V.left(value,Copy.column(rows,at,3n)) : S.Value}
  %Equal.sym(S.Value,added(rows,xs,ys,i,S.word(Copy.column(rows,at,1n)),S.word(Copy.column(rows,at,2n))),value,same) :
    {S.apply(~S.pair,_,S.word(Copy.column(rows,at,3n))) == V.left(value,Copy.column(rows,at,3n)) : S.Value}
  %Equal.sym(S.Value,value,L.receiver(Copy.table(value,10n),Copy.table(value,11n),Copy.table(value,12n)),good) : {S.apply(~S.pair,_,S.word(Copy.column(rows,at,3n))) == V.left(value,Copy.column(rows,at,3n)) : S.Value}
    {==}

def visit(+n: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +at: Nat,
          +same: R.Index(i,j), +lo: R.Low(i,j), fit: {K.fit(i) == True{} : Bool}, count: {K.fit(S.rows(rows)) == True{} : Bool},
          sorted: P.Sorted(rows), +side: R.Selection(xs,ys,i,S.rows(rows)), here: P.Visit(n,rows,at)) ->
  {now(rows,xs,ys,i,at) == V.left(V.then(rows,xs,ys,i,j,at),Copy.column(rows,at,3n)) : S.Value}:
  (inside,one,two,rest) = here
  +b = Copy.column(rows,at,1n)
  +c = Copy.column(rows,at,2n)
  supplied(Nat.is_lt(at,S.rows(rows)),rows,xs,ys,i,at,V.then(rows,xs,ys,i,j,at),inside,
    V.whole(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),B.low(32n,b),B.low(32n,c)),
    allowed(rows,xs,ys,i,j,b,c,same,lo,fit,one,two,count,sorted,side))

# What a visit reads from any environment.
def seen(+env: G.Env) -> G.Env:
  state(G.EmptyEnv{},G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,7n),G.lookup(env,12n))

def reads(+env: G.Env) -> {G.execute(body(),env,S.Exact{}) == G.execute(body(),seen(env),S.Exact{}) : S.Value}:
  {==}

def tests(+env: G.Env) -> {G.execute(test(),env,S.Exact{}) == G.execute(test(),seen(env),S.Exact{}) : S.Value}:
  {==}

def At(+env: G.Env, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +at: Nat, +stop: Nat) -> Data:
  {seen(env) == state(G.EmptyEnv{},L.receiver(rows,xs,ys),S.word(i),S.word(stop),S.word(at)) : G.Env}

def rewritten(+e: G.Expr, +one: G.Env, +two: G.Env, +goal: S.Value, same: {one == two : G.Env}, rest: {G.execute(e,two,S.Exact{}) == goal : S.Value}) -> {G.execute(e,one,S.Exact{}) == goal : S.Value}:
  %Equal.sym(G.Env,one,two,same) : {G.execute(e,_,S.Exact{}) == goal : S.Value}
    rest

def value_of(+env: G.Env, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +at: Nat, +stop: Nat, known: At(env,rows,xs,ys,i,at,stop)) -> {G.execute(body(),env,S.Exact{}) == now(rows,xs,ys,i,at) : S.Value}:
  Equal.trans(S.Value,G.execute(body(),env,S.Exact{}),G.execute(body(),seen(env),S.Exact{}),now(rows,xs,ys,i,at),reads(env),
    rewritten(body(),seen(env),state(G.EmptyEnv{},L.receiver(rows,xs,ys),S.word(i),S.word(stop),S.word(at)),now(rows,xs,ys,i,at),known,bodies(rows,xs,ys,i,at,stop)))

def opened(+env: G.Env, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +at: Nat, +stop: Nat, known: At(env,rows,xs,ys,i,at,stop)) -> {G.execute(test(),env,S.Exact{}) == V.gate(Z.compare(at,0n),Nat.is_eq(at,stop)) : S.Value}:
  Equal.trans(S.Value,G.execute(test(),env,S.Exact{}),G.execute(test(),seen(env),S.Exact{}),V.gate(Z.compare(at,0n),Nat.is_eq(at,stop)),tests(env),
    rewritten(test(),seen(env),state(G.EmptyEnv{},L.receiver(rows,xs,ys),S.word(i),S.word(stop),S.word(at)),V.gate(Z.compare(at,0n),Nat.is_eq(at,stop)),known,gate(rows,xs,ys,i,at,stop)))

def next(+env: G.Env, +done: S.Value) -> G.Env:
  G.Bind{0n,S.first(done),G.Bind{12n,S.second(done),G.Bind{25n,done,env}}}

def rounds(+k: Nat) -> G.Expr:
  G.relay(k,0n,12n,25n,test(),body())

def unrolled(+n: Nat, +env: G.Env) ->
  {G.execute(rounds(1n+n),env,S.Exact{}) == V.step(G.execute(test(),env,S.Exact{}),G.execute(body(),env,S.Exact{}),G.lookup(env,0n),
     G.execute(rounds(n),next(env,G.execute(body(),env,S.Exact{})),S.Exact{})) : S.Value}:
  {==}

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

def firsts(+now: S.Value, +value: S.Value, +link: Nat, same: {now == V.left(value,link) : S.Value}) -> {S.first(now) == L.receiver(Copy.table(value,10n),Copy.table(value,11n),Copy.table(value,12n)) : S.Value}:
  %Equal.sym(S.Value,now,V.left(value,link),same) : {S.first(_) == L.receiver(Copy.table(value,10n),Copy.table(value,11n),Copy.table(value,12n)) : S.Value}
    {==}

def seconds(+now: S.Value, +value: S.Value, +link: Nat, same: {now == V.left(value,link) : S.Value}) -> {S.second(now) == S.word(link) : S.Value}:
  %Equal.sym(S.Value,now,V.left(value,link),same) : {S.second(_) == S.word(link) : S.Value}
    {==}

# The environment of the next visit.
def moved(+env: G.Env, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +at: Nat, +stop: Nat, +done: S.Value, +value: S.Value, +link: Nat,
          +known: At(env,rows,xs,ys,i,at,stop), +same: {done == V.left(value,link) : S.Value}) ->
  At(next(env,done),Copy.table(value,10n),Copy.table(value,11n),Copy.table(value,12n),i,link,stop):
  +plain = state(G.EmptyEnv{},L.receiver(rows,xs,ys),S.word(i),S.word(stop),S.word(at))
  placed(S.first(done),G.lookup(env,1n),G.lookup(env,7n),S.second(done),L.receiver(Copy.table(value,10n),Copy.table(value,11n),Copy.table(value,12n)),S.word(i),S.word(stop),S.word(link),
    firsts(done,value,link,same),slot(seen(env),plain,1n,known),slot(seen(env),plain,7n,known),seconds(done,value,link,same))

def Same(+k: Nat, +env: G.Env, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +stop: Nat, +at: Nat) -> Type:
  {G.execute(rounds(k),env,S.Exact{}) == Share.copies(k,Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),at,stop) : S.Value}

def replaced(+one: S.Value, +two: S.Value, +open: S.Value, +shut: S.Value, +now: S.Value, +later: S.Value, +goal: S.Value,
             a: {one == two : S.Value}, b: {open == shut : S.Value}, rest: {V.step(shut,now,two,later) == goal : S.Value}) -> {V.step(open,now,one,later) == goal : S.Value}:
  %Equal.sym(S.Value,one,two,a) : {V.step(open,now,_,later) == goal : S.Value}
  %Equal.sym(S.Value,open,shut,b) : {V.step(_,now,two,later) == goal : S.Value}
    rest

def visited(+n: Nat, +env: G.Env, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +stop: Nat, +at: Nat, +known: At(env,rows,xs,ys,i,at,stop),
            +same: R.Index(i,j), +lo: R.Low(i,j), +fit: {K.fit(i) == True{} : Bool}, +good: {P.good(1n+n,rows,at) == True{} : Bool},
            +room: P.Room(31n,1n+n,S.rows(rows)), +sorted: P.Sorted(rows), +side: R.Selection(xs,ys,i,S.rows(rows)),
            more: At(next(env,G.execute(body(),env,S.Exact{})),Copy.table(V.then(rows,xs,ys,i,j,at),10n),Copy.table(V.then(rows,xs,ys,i,j,at),11n),Copy.table(V.then(rows,xs,ys,i,j,at),12n),i,Copy.column(rows,at,3n),stop) ->
              Share.Next(n,V.then(rows,xs,ys,i,j,at),i,Copy.column(rows,at,3n)) ->
              Same(n,next(env,G.execute(body(),env,S.Exact{})),Copy.table(V.then(rows,xs,ys,i,j,at),10n),Copy.table(V.then(rows,xs,ys,i,j,at),11n),Copy.table(V.then(rows,xs,ys,i,j,at),12n),i,j,stop,Copy.column(rows,at,3n))) ->
  Same(1n+n,env,rows,xs,ys,i,j,stop,at):
  +neg = Z.high(63n,i)
  +link = Copy.column(rows,at,3n)
  +value = V.then(rows,xs,ys,i,j,at)
  +done = G.execute(body(),env,S.Exact{})
  +open = V.gate(Z.compare(at,0n),Nat.is_eq(at,stop))
  +owner = L.receiver(rows,xs,ys)
  +later = G.execute(rounds(n),next(env,done),S.Exact{})
  +goal = Share.copies(n,neg,Copy.table(value,10n),Copy.table(value,11n),Copy.table(value,12n),i,j,B.low(32n,i),link,stop)
  +full = Share.copies(1n+n,neg,rows,xs,ys,i,j,B.low(32n,i),at,stop)
  Equal.trans(S.Value,G.execute(rounds(1n+n),env,S.Exact{}),V.step(G.execute(test(),env,S.Exact{}),done,G.lookup(env,0n),later),full,unrolled(n,env),
    replaced(G.lookup(env,0n),owner,G.execute(test(),env,S.Exact{}),open,done,later,full,
      slot(seen(env),state(G.EmptyEnv{},owner,S.word(i),S.word(stop),S.word(at)),0n,known),opened(env,rows,xs,ys,i,at,stop,known),
      V.turn(Z.compare(at,0n),Nat.is_eq(at,stop),done,value,link,later,goal,owner,
        on => Equal.trans(S.Value,done,now(rows,xs,ys,i,at),V.left(value,link),value_of(env,rows,xs,ys,i,at,stop,known),
          visit(n,rows,xs,ys,i,j,at,same,lo,fit,P.counted(1n+n,S.rows(rows),room),sorted,side,P.visited(Cmp.is_lt(Z.compare(at,0n)),n,rows,at,on,good))),
        on => here => more(moved(env,rows,xs,ys,i,at,stop,done,value,link,known,here),
          V.next(n,rows,xs,ys,i,j,at,same,lo,room,sorted,side,P.visited(Cmp.is_lt(Z.compare(at,0n)),n,rows,at,on,good))))))

def walk(k: Nat, +env: G.Env, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +stop: Nat, +at: Nat, +known: At(env,rows,xs,ys,i,at,stop),
         +same: R.Index(i,j), +lo: R.Low(i,j), +fit: {K.fit(i) == True{} : Bool}, held: Share.Held(k,rows,xs,ys,i,at)) -> Same(k,env,rows,xs,ys,i,j,stop,at):
  match k:
    case 0n: Empty.absurd(Same(0n,env,rows,xs,ys,i,j,stop,at),V.ended(rows,xs,ys,i,at,held))
    case 1n+ +n:
      (good,room,sorted,side) = held
      +value = V.then(rows,xs,ys,i,j,at)
      visited(n,env,rows,xs,ys,i,j,stop,at,known,same,lo,fit,good,room,sorted,side,
        here => kept => walk(n,next(env,G.execute(body(),env,S.Exact{})),Copy.table(value,10n),Copy.table(value,11n),Copy.table(value,12n),i,j,stop,Copy.column(rows,at,3n),here,same,lo,fit,kept))
