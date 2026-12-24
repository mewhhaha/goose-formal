import Base
import ./BINDINGS.bend as N
import ./ClonePlan.bend as L
import ./ImageTypeRule.bend as X
import ./ImageTypeSource.bend as I
import ./LayoutSchedule.bend as O
import ./LinkedGuard.bend as J
import ./Model.bend as M
import ./PrefixCache.bend as K
import ./PrefixLookup.bend as Q
import ./PrefixMember.bend as A
import ./PrefixRecord.bend as P
import ./PrefixRule.bend as R
import ./PrefixStable.bend as E
import ./RegionCacheSource.bend as Y
import ./Semantics.bend as S
import ./SharedSize.bend as B
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeFrame.bend as H
import ./SizeRoot.bend as T

# The independently extracted model computes the same rule. It has the
# same query and visit shape as the source, so both proofs share the
# lemmas on one cache lookup, one record and one member.
def run(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> X.Reply:
  R.run(s,S.Exact{},xs,ys,at)

# The member cursor stays an i32 until it indexes the node table.
def link(j: Nat) -> D.Cursor:
  D.At{S.link(True{},j)}

def Call(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat ->
  {M.query0(s,Y.input(xs,ys),S.word(i)) == X.value(xs,run(s,xs,ys,D.At{i})) : S.Value}

def Walk(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+j: Nat ->
  {M.query0(s,Y.input(xs,ys),S.word(j)) == X.value(xs,run(s,xs,ys,link(j))) : S.Value}

def image() -> A.Query():
  +a => +r => +k => N.image_model(r,k)

def child(+s: S.Schedule) -> A.Query():
  +a => +r => +k => M.query0(s,r,k)

def root() -> A.Query():
  +a => +r => +k => M.callee2(r,k)

def back(rest: S.Schedule,v: S.Value) -> S.Value:
  S.chain(v,+step => S.choose(S.first(S.first(step)),S.first(step),
    S.bind(S.second(step),+next => S.bind(S.second(S.first(step)),+r => M.query0(rest,r,next)))))

def push(+j: S.Value,+i: S.Value,v: S.Value) -> S.Value:
  S.chain(v,+pair => S.bind(S.second(pair),+r =>
    S.apply(~S.pair,pair,S.choose(S.first(pair),j,A.column(r,4n,i,6n)))))

def body(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,ok: Bool) -> S.Value:
  +r = Y.input(xs,ys)
  back(t,S.bind(S.second(S.apply(~S.pair,S.within(ok,S.Good{S.Row{S.row_at(xs,S.link(True{},j))}}),S.word(S.link(True{},j)))),
    +i => push(S.word(j),i,A.member(r,i,N.width(r,A.key(r,i)),image(),child(s)))))

def aligned(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) ->
  {M.query0(S.Visit{s,t},Y.input(xs,ys),S.word(j)) ==
   S.choose(S.bit(Cmp.is_ge(Z.compare32(j,0n))),body(s,t,xs,ys,j,Nat.is_lt(S.link(True{},j),S.rows(xs))),
     X.value(xs,X.Flagged{False{},ys})) : S.Value}:
  {==}

def onward(+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,row: List<&2,Nat>,r: X.Reply) -> X.Reply:
  R.either(r,+zs => run(t,xs,zs,D.At{D.wide(row,6n)}))

def forward(+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+j: Nat,+i: Nat,+r: X.Reply,
            inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},more: Walk(t,xs)) ->
  {back(t,push(S.word(j),S.word(i),X.value(xs,r))) == X.value(xs,onward(t,xs,S.row_at(xs,i),r)) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},ys}: {==}
    case X.Flagged{False{},+ys}:
      +row = S.row_at(xs,i)
      +old = X.value(xs,X.Flagged{False{},ys})
      %Equal.sym(S.Value,A.column(Y.input(xs,ys),4n,S.word(i),6n),S.word(S.cell(row,6n)),A.opened(xs,ys,i,6n,inside)) :
        {back(t,S.apply(~S.pair,old,_)) == X.value(xs,run(t,xs,ys,D.At{D.wide(row,6n)})) : S.Value}
      more(ys,S.cell(row,6n))

def width(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {N.width(Y.input(xs,ys),S.word(i)) == D.value(xs,X.classify(xs,ys,i,S.Exact{})) : S.Value}:
  B.classifies(1n+S.rows(ys),1n+S.rows(xs),xs,ys,i)

def tested(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {N.image_model(Y.input(xs,ys),S.word(i)) == X.value(xs,X.run(S.Exact{},xs,ys,i)) : S.Value}:
  I.raw_model(xs,ys,i,N.image_model(Y.input(xs,ys),S.word(i)),{==})

def joined(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
           +inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool},ih: Call(s,xs)) ->
  {A.joined(N.width(Y.input(xs,ys),A.key(Y.input(xs,ys),S.word(j))),image(),child(s),S.word(j)) ==
   X.value(xs,A.update(s,S.Exact{},xs,j,X.classify(xs,ys,D.wide(S.row_at(xs,j),10n),S.Exact{}))) : S.Value}:
  +k = D.wide(S.row_at(xs,j),10n)
  +r = Y.input(xs,ys)
  +c = X.classify(xs,ys,k,S.Exact{})
  %Equal.sym(S.Value,A.key(r,S.word(j)),S.word(k),A.child_key(xs,ys,j,inside)) :
    {A.joined(N.width(r,_),image(),child(s),S.word(j)) == X.value(xs,A.update(s,S.Exact{},xs,j,c)) : S.Value}
  A.combined(image(),child(s),s,S.Exact{},xs,j,N.width(r,S.word(k)),c,width(xs,ys,k),inside,
    +zs => +v => done => tested(xs,zs,k),+zs => +v => done => ih(zs,k))

def taken(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
          +inside: {Nat.is_lt(S.link(True{},j),S.rows(xs)) == True{} : Bool},ih: Call(s,xs),more: Walk(t,xs)) ->
  {body(s,t,xs,ys,j,True{}) == X.value(xs,onward(t,xs,S.row_at(xs,S.link(True{},j)),
     A.updated(s,S.Exact{},xs,ys,S.link(True{},j),D.active(S.row_at(xs,S.link(True{},j)))))) : S.Value}:
  +i = S.link(True{},j)
  +r = Y.input(xs,ys)
  +row = S.row_at(xs,i)
  +out = A.updated(s,S.Exact{},xs,ys,i,D.active(row))
  +sized = N.width(r,A.key(r,S.word(i)))
  %Equal.sym(S.Value,A.member(r,S.word(i),sized,image(),child(s)),X.value(xs,out),
    A.visited(s,S.Exact{},xs,ys,i,sized,image(),child(s),inside,yes => joined(s,xs,ys,i,inside,ih))) :
    {back(t,push(S.word(j),S.word(i),_)) == X.value(xs,onward(t,xs,row,out)) : S.Value}
  forward(t,xs,j,i,out,inside,more)

def checked(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
            +live: Bool,+inside: Bool,bound: {Nat.is_lt(S.link(True{},j),S.rows(xs)) == inside : Bool},ih: Call(s,xs),more: Walk(t,xs)) ->
  {S.choose(S.bit(live),body(s,t,xs,ys,j,inside),X.value(xs,X.Flagged{False{},ys})) ==
   X.value(xs,Bool.pick(X.Reply,live,Bool.pick(X.Reply,inside,onward(t,xs,S.row_at(xs,S.link(True{},j)),
     A.updated(s,S.Exact{},xs,ys,S.link(True{},j),D.active(S.row_at(xs,S.link(True{},j))))),X.Failed{}),X.Flagged{False{},ys})) : S.Value}:
  match live inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: taken(s,t,xs,ys,j,bound,ih,more)

def visit(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
          ih: Call(s,xs),more: Walk(t,xs)) ->
  {M.query0(S.Visit{s,t},Y.input(xs,ys),S.word(j)) == X.value(xs,run(S.Visit{s,t},xs,ys,link(j))) : S.Value}:
  +i = S.link(True{},j)
  +inside = Nat.is_lt(i,S.rows(xs))
  +old = X.value(xs,X.Flagged{False{},ys})
  +goal = X.value(xs,run(S.Visit{s,t},xs,ys,D.At{i}))
  %Equal.sym(S.Value,M.query0(S.Visit{s,t},Y.input(xs,ys),S.word(j)),
    S.choose(S.bit(Cmp.is_ge(Z.compare32(j,0n))),body(s,t,xs,ys,j,inside),old),aligned(s,t,xs,ys,j)) : {_ == goal : S.Value}
  %Equal.sym(Cmp,Z.compare32(j,0n),Z.compare(i,0n),J.zero(j)) :
    {S.choose(S.bit(Cmp.is_ge(_)),body(s,t,xs,ys,j,inside),old) == goal : S.Value}
  checked(s,t,xs,ys,j,D.nonnegative(i),inside,{==},ih,more)

# The scan answers True at the first match. Otherwise the answer of the
# enclosing query is still the initial False.
def settle(w: S.Value) -> S.Value:
  S.chain(w,+t => S.bind(S.second(t),+r => S.apply(~S.pair,S.choose(S.first(t),S.bit(True{}),S.bit(False{})),r)))

def settled(+xs: List<&2,List<&2,Nat>>,+r: X.Reply) -> {settle(X.value(xs,r)) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},_}: {==}
    case X.Flagged{False{},_}: {==}

def scan(+s: S.Schedule) -> P.Scan():
  +a => +r => +at => +j => settle(M.query0(s,r,j))

def record(+s: S.Schedule,+r: S.Value,+i: S.Value) -> Q.Scope():
  +hit => P.record(N.width(r,i),root(),scan(s),i)

def opened(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {M.query0(S.Query{S.Visit{sub,tail}},Y.input(xs,ys),S.word(i)) ==
   Q.inspect(False{},S.Exact{},xs,ys,i,14n,record(S.Visit{sub,tail},Y.input(xs,ys),S.word(i))) : S.Value}:
  {==}

def rooted(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {M.callee2(Y.input(xs,ys),S.word(i)) == T.result(xs,S.row_at(ys,i),True{}) : S.Value}:
  +row = S.row_at(ys,i)
  +in = Nat.is_lt(i,S.rows(ys))
  +v = M.callee2(Y.input(xs,ys),S.word(i))
  +reads = T.check(xs,ys,i,in)
  %inside : {v == T.result(xs,row,_) : S.Value}
  %Equal.sym(S.Value,v,S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(False{}),reads),{==}) : {_ == T.result(xs,row,in) : S.Value}
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(i,0n)),False{},sign) : {S.choose(S.bit(_),S.bit(False{}),reads) == T.result(xs,row,in) : S.Value}
  T.lookup(xs,ys,i,in)

def kept(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat,
         inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         done: {X.classify(xs,ys,i,S.Exact{}) == D.Sized{D.Class2{},zs} : D.Reply}) -> {Nat.is_lt(i,S.rows(zs)) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),E.sized(H.Count{},S.Exact{},xs,ys,i,D.Class2{},zs,done,{==})) : {Nat.is_lt(i,_) == True{} : Bool}
  inside

def walked(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,more: Walk(s,xs)) ->
  {settle(M.query0(s,Y.input(xs,ys),S.word(S.cell(S.row_at(xs,d),4n)))) == X.value(xs,P.walk(s,S.Exact{},xs,ys,d)) : S.Value}:
  +j = S.cell(S.row_at(xs,d),4n)
  +r = P.walk(s,S.Exact{},xs,ys,d)
  %Equal.sym(S.Value,M.query0(s,Y.input(xs,ys),S.word(j)),X.value(xs,r),more(ys,j)) : {settle(_) == X.value(xs,r) : S.Value}
  settled(xs,r)

def query(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,more: Walk(S.Visit{sub,tail},xs)) ->
  Call(S.Query{S.Visit{sub,tail}},xs):
  +ys => +i =>
    +r = Y.input(xs,ys)
    +p : S.Policy = S.Exact{}
    +s : S.Schedule = S.Visit{sub,tail}
    +c = X.classify(xs,ys,i,p)
    %Equal.sym(S.Value,M.query0(S.Query{s},r,S.word(i)),Q.inspect(False{},p,xs,ys,i,14n,record(s,r,S.word(i))),opened(sub,tail,xs,ys,i)) :
      {_ == X.value(xs,run(S.Query{s},xs,ys,D.At{i})) : S.Value}
    Q.looked(False{},p,xs,ys,i,record(s,r,S.word(i)),R.after(xs,i,c,P.fields(s,p,xs)),out => {==},
      +out => P.computed(root(),scan(s),s,p,xs,i,N.width(r,S.word(i)),c,width(xs,ys,i),
        +zs => +a => +done => rooted(xs,zs,i,Q.positive(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))),out),
          kept(xs,ys,zs,i,Q.inside(i,ys,out),done)),
        +zs => +a => +done => kind => inside => walked(s,xs,zs,S.cell(S.row_at(zs,i),3n),more),
        +zs => +done => kept(xs,ys,zs,i,Q.inside(i,ys,out),done),+zs => {==},+zs => {==}))

def Goal(+s: S.Schedule,query: Bool,+xs: List<&2,List<&2,Nat>>) -> Type:
  match query:
    case True{}: Call(s,xs)
    case False{}: Walk(s,xs)

def induction(+s: S.Schedule,+shape: Bool,+xs: List<&2,List<&2,Nat>>,+valid: {L.valid(s,shape) == True{} : Bool}) -> Goal(s,shape,xs):
  match s shape:
    case S.NoChild{} True{}: +ys => +i => {==}
    case S.Exhausted{} False{}: +ys => +j => {==}
    case S.Query{S.Visit{+sub,+tail}} True{}: query(sub,tail,xs,induction(S.Visit{sub,tail},False{},xs,valid))
    case S.Query{S.NoChild{}} True{}: +ys => +i => {==}
    case S.Query{S.Exhausted{}} True{}: +ys => +i => {==}
    case S.Query{S.Query{t}} True{}: +ys => +i => {==}
    case S.Visit{+sub,+tail} False{}:
      +a = L.valid(sub,True{})
      +b = L.valid(tail,False{})
      +ys => +j => visit(sub,tail,xs,ys,j,induction(sub,True{},xs,O.head(a,b,O.both(a,b,valid))),
        induction(tail,False{},xs,O.tail(a,b,O.both(a,b,valid))))
    case S.NoChild{} False{}: O.absurd(Goal(S.NoChild{},False{},xs),O.impossible(valid))
    case S.Exhausted{} True{}: O.absurd(Goal(S.Exhausted{},True{},xs),O.impossible(valid))
    case S.Query{fields} False{}: O.absurd(Goal(S.Query{fields},False{},xs),O.impossible(valid))
    case S.Visit{sub,tail} True{}: O.absurd(Goal(S.Visit{sub,tail},True{},xs),O.impossible(valid))

def model(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {M.run(xs,ys,i) == R.result(S.Exact{},xs,ys,S.bits64(i)) : S.Value}:
  induction(R.plan(xs,ys),True{},xs,L.schedule(1n+S.rows(ys),S.rows(xs)))(ys,S.bits64(i))
