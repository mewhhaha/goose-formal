import Base
import ./BINDINGS.bend as N
import ./Bits.bend as B
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./Parts.bend as Parts
import ./RowChoice.bend as Ch
import ./RowMatch.bend as M
import ./RowRange.bend as D
import ./RowRead.bend as Read
import ./Semantics.bend as S
import ./Signed.bend as Z

# A search of one table stands before a counting writer. A hit returns
# its number and leaves the record alone.
def body(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{0n,S.Buffer{xs,ys},S.Field{9n,S.Word{n},S.Field{23n,S.Table{t},S.EmptyRecord{}}}}

def entry(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(0n,S.buffer(xs),S.put(9n,S.word(n),S.put(23n,S.table(t),S.blank())))

# Look up a value and return the number beside it, or -1.
def query(+x: Nat) -> M.Query:
  M.Find{0n,x,M.Any{},M.Field{1n},S.Limit{True{},0n}}

def negative(+x: Nat) -> Bool:
  Cmp.is_lt(Z.compare(x,0n))

def search(+p: S.Policy,+t: List<&2,List<&2,Nat>>,+x: Nat) -> S.Value:
  Ch.reject(negative(x),query(x),D.run(1n+S.rows(t),p,False{},0n,S.rows(t),t,query(x)))

# The search in the source, for any environment that names the record
# and the wanted value.
def test() -> G.Expr:
  G.Binary{S.Lt{},G.Name{N.ref_at()},G.Length{G.Member{N.ref_owner(),23n}}}

def row() -> G.Expr:
  G.Index{G.Member{N.ref_owner(),23n},G.Name{N.ref_at()}}

def stop() -> G.Expr:
  G.Let{N.ref_row(),row(),G.Binary{S.Eq{},G.Member{N.ref_row(),0n},G.Name{N.ref_key()}}}

def hit() -> G.Expr:
  G.Let{N.ref_row(),row(),G.Block{G.Return{G.Member{N.ref_row(),1n}}}}

def next() -> G.Expr:
  G.Compute{S.Plus{},False{},G.Name{N.ref_at()},G.Integer{1n}}

def last() -> G.Expr:
  G.Return{G.Boundary{True{},0n}}

def walk(n: Nat,e: G.Env,v: S.Value,p: S.Policy) -> S.Value:
  G.execute(G.walk(n,N.ref_at(),test(),stop(),hit(),next(),last()),G.Bind{N.ref_at(),v,e},p)

def turn(r: S.Value,x: S.Value,v: S.Value,tail: S.Value) -> S.Value:
  +e : G.Env = G.Bind{N.ref_at(),v,G.Bind{N.ref_key(),x,G.Bind{N.ref_owner(),r,G.EmptyEnv{}}}}
  S.choose(G.execute(test(),e,S.Exact{}),S.choose(G.execute(stop(),e,S.Exact{}),G.execute(hit(),e,S.Exact{}),tail),
    G.execute(last(),e,S.Exact{}))

def turned(+n: Nat,+e: G.Env,+v: S.Value,+p: S.Policy) ->
  {walk(1n+n,e,v,p) == turn(G.lookup(e,N.ref_owner()),G.lookup(e,N.ref_key()),v,
   S.bind(S.calculate(S.Plus{},False{},p,v,S.word(1n)),+a => walk(n,G.Bind{N.ref_at(),v,e},a,p))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def strict(ok: Bool,+x: Nat,f: @+v:S.Value -> S.Value) ->
  {S.bind(S.checked(ok,x),f) == S.seq(S.checked(ok,x),f(S.word(x))) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def advance(+i: Nat,+p: S.Policy,f: @+v:S.Value -> S.Value) ->
  {S.bind(D.increment(p,i),f) == S.seq(D.increment(p,i),f(S.word(D.next(i)))) : S.Value}:
  match p:
    case S.Exact{}: strict(S.safe(S.Plus{},63n,i,1n),D.next(i),f)
    case S.Modulo{m}: {==}

def visit(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+rest: S.Value) ->
  {turn(entry(xs,n,t),S.word(x),S.word(i),rest) == D.enter(False{},i,S.rows(t),t,query(x),rest) : S.Value}:
  +q = query(x)
  %Read.agree(False{},q,Nat.is_lt(i,S.rows(t)),S.row_at(t,i),rest,Unit{}) :
    {turn(entry(xs,n,t),S.word(x),S.word(i),rest) ==
     S.choose(S.bit(Cmp.is_lt(D.compare(False{},i,S.rows(t)))),_,S.Good{M.fallback(q)}) : S.Value}
  {==}

def walked(n: Nat,+p: S.Policy,+xs: List<&2,Nat>,+n1: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+e: G.Env,
           +owner: {G.lookup(e,N.ref_owner()) == entry(xs,n1,t) : S.Value},+key: {G.lookup(e,N.ref_key()) == S.word(x) : S.Value}) ->
  {walk(n,e,S.word(i),p) == D.run(n,p,False{},i,S.rows(t),t,query(x)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +v = S.word(i)
      +r = G.lookup(e,N.ref_owner())
      +w = G.lookup(e,N.ref_key())
      +env : G.Env = G.Bind{N.ref_at(),v,e}
      +j = D.next(i)
      +inc = D.increment(p,i)
      +more = walk(k,env,S.word(j),p)
      +tail = D.run(k,p,False{},j,S.rows(t),t,query(x))
      +out = D.enter(False{},i,S.rows(t),t,query(x),S.seq(inc,tail))
      %Equal.sym(S.Value,walk(1n+k,e,v,p),turn(r,w,v,S.bind(inc,+a => walk(k,env,a,p))),turned(k,e,v,p)) : {_ == out : S.Value}
      %Equal.sym(S.Value,S.bind(inc,+a => walk(k,env,a,p)),S.seq(inc,more),advance(i,p,+a => walk(k,env,a,p))) :
        {turn(r,w,v,_) == out : S.Value}
      %Equal.sym(S.Value,more,tail,walked(k,p,xs,n1,t,x,j,env,owner,key)) : {turn(r,w,v,S.seq(inc,_)) == out : S.Value}
      %Equal.sym(S.Value,r,entry(xs,n1,t),owner) : {turn(_,w,v,S.seq(inc,tail)) == out : S.Value}
      %Equal.sym(S.Value,w,S.word(x),key) : {turn(entry(xs,n1,t),_,v,S.seq(inc,tail)) == out : S.Value}
      visit(xs,n1,t,x,i,S.seq(inc,tail))

# The fixed texts: "GRef g_v", "=", "g_ref(&", "g_v" and ");" with a newline.
def front() -> List<&2,Nat>:
  [71n,82n,101n,102n,32n,103n,95n,118n]

def equals() -> List<&2,Nat>:
  [61n]

def address() -> List<&2,Nat>:
  [103n,95n,114n,101n,102n,40n,38n]

def value() -> List<&2,Nat>:
  [103n,95n,118n]

def closing() -> List<&2,Nat>:
  [41n,59n,10n]

def later(+x: Nat) -> P.Parts:
  P.PlainBytes{address(),P.PlainName{value(),x,P.ClosingBytes{closing()}}}

def text(+n: Nat,+x: Nat) -> List<&2,Nat>:
  P.text(P.PlainName{front(),n,P.PlainBytes{equals(),later(x)}})

def written(+xs: List<&2,Nat>,+n: Nat,+next: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> S.Atom:
  S.Pair{S.Word{n},body(xs,text(n,x),next,t)}

# The unfolded source after a miss. The first value is the counted field.
def counting(+next: S.Value,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>) -> S.Value:
  S.bind(S.update(next,entry(xs,n,t),9n),+v0 => S.bind(S.member(v0,0n),+v =>
    S.chain(P.name(v,front(),n),+w => S.chain(P.put(w,equals()),+u => S.apply(~S.pair,S.word(n),S.update(u,v0,0n))))))

def finishing(+got: S.Value,+x: Nat) -> S.Value:
  S.bind(S.second(got),+v0 => S.bind(S.first(got),+id => S.bind(S.member(v0,0n),+a => S.chain(P.put(a,address()),+b =>
    S.chain(P.name(b,value(),x),+c => S.chain(P.put(c,closing()),+d => S.apply(~S.pair,id,S.update(d,v0,0n))))))))

def missed(+next: S.Value,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> S.Value:
  S.bind(counting(next,xs,n,t),+got => finishing(got,x))

def grouped(+ys: List<&2,Nat>,+a: List<&2,Nat>,+b: List<&2,Nat>,+c: List<&2,Nat>) ->
  {S.concat(S.concat(S.concat(ys,a),b),c) == S.concat(ys,S.concat(a,S.concat(b,c))) : List<&2,Nat>}:
  Equal.trans(List<&2,Nat>,S.concat(S.concat(S.concat(ys,a),b),c),S.concat(S.concat(ys,a),S.concat(b,c)),
    S.concat(ys,S.concat(a,S.concat(b,c))),Parts.assoc(S.concat(ys,a),b,c),Parts.assoc(ys,a,S.concat(b,c)))

def began(+n: Nat) -> List<&2,Nat>:
  S.concat(S.concat(front(),S.signed_digits(n)),equals())

def whole(+n: Nat,+x: Nat) ->
  {S.concat(S.concat(S.concat(began(n),address()),S.concat(value(),S.signed_digits(x))),closing()) == text(n,x) : List<&2,Nat>}:
  %Parts.assoc(S.signed_digits(n),equals(),P.text(later(x))) :
    {S.concat(S.concat(S.concat(began(n),address()),S.concat(value(),S.signed_digits(x))),closing()) == S.concat(front(),_) : List<&2,Nat>}
  grouped(began(n),address(),S.concat(value(),S.signed_digits(x)),closing())

# Three more appends and the last store.
def finishes(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,+next: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,fit: {B.low(64n,x) == x : Nat}) ->
  {finishing(S.Good{S.Pair{S.Word{n},body(xs,ys,next,t)}},x) == S.Good{S.Pair{S.Word{n},body(xs,
     S.concat(S.concat(S.concat(ys,address()),S.concat(value(),S.signed_digits(x))),closing()),next,t)}} : S.Value}:
  +a = S.concat(ys,address())
  +b = S.concat(a,S.concat(value(),S.signed_digits(x)))
  +c = S.concat(b,closing())
  +old : S.Value = S.Good{body(xs,ys,next,t)}
  +goal : S.Value = S.Good{S.Pair{S.Word{n},body(xs,c,next,t)}}
  %Equal.sym(S.Value,P.put(P.result(xs,ys),address()),P.result(xs,a),P.placed(xs,ys,address())) :
    {S.chain(_,+b => S.chain(P.name(b,value(),x),+c => S.chain(P.put(c,closing()),+d => S.apply(~S.pair,S.word(n),S.update(d,old,0n))))) == goal : S.Value}
  %Equal.sym(S.Value,P.name(P.result(xs,a),value(),x),P.result(xs,b),P.named(xs,a,value(),x,fit)) :
    {S.chain(_,+c => S.chain(P.put(c,closing()),+d => S.apply(~S.pair,S.word(n),S.update(d,old,0n)))) == goal : S.Value}
  %Equal.sym(S.Value,P.put(P.result(xs,b),closing()),P.result(xs,c),P.placed(xs,b,closing())) :
    {S.chain(_,+d => S.apply(~S.pair,S.word(n),S.update(d,old,0n))) == goal : S.Value}
  {==}

def counts(+xs: List<&2,Nat>,+n: Nat,+next: Nat,+t: List<&2,List<&2,Nat>>,fit: {B.low(64n,n) == n : Nat}) ->
  {counting(S.word(next),xs,n,t) == S.Good{S.Pair{S.Word{n},body(xs,began(n),next,t)}} : S.Value}:
  +a = S.concat(front(),S.signed_digits(n))
  +old : S.Value = S.Good{body(xs,Nil{},next,t)}
  +goal : S.Value = S.Good{S.Pair{S.Word{n},body(xs,began(n),next,t)}}
  %Equal.sym(S.Value,P.name(P.result(xs,Nil{}),front(),n),P.result(xs,a),P.named(xs,Nil{},front(),n,fit)) :
    {S.chain(_,+w => S.chain(P.put(w,equals()),+u => S.apply(~S.pair,S.word(n),S.update(u,old,0n)))) == goal : S.Value}
  %Equal.sym(S.Value,P.put(P.result(xs,a),equals()),P.result(xs,began(n)),P.placed(xs,a,equals())) :
    {S.chain(_,+u => S.apply(~S.pair,S.word(n),S.update(u,old,0n))) == goal : S.Value}
  {==}

def declared(+xs: List<&2,Nat>,+n: Nat,+next: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
             fn: {B.low(64n,n) == n : Nat},fx: {B.low(64n,x) == x : Nat}) ->
  {missed(S.word(next),xs,n,t,x) == S.Good{written(xs,n,next,t,x)} : S.Value}:
  +goal : S.Value = S.Good{written(xs,n,next,t,x)}
  %Equal.sym(S.Value,counting(S.word(next),xs,n,t),S.Good{S.Pair{S.Word{n},body(xs,began(n),next,t)}},counts(xs,n,next,t,fn)) :
    {S.bind(_,+got => finishing(got,x)) == goal : S.Value}
  %whole(n,x) : {finishing(S.Good{S.Pair{S.Word{n},body(xs,began(n),next,t)}},x) == S.Good{S.Pair{S.Word{n},body(xs,_,next,t)}} : S.Value}
  finishes(xs,began(n),n,next,t,x,fx)

# A number from the table is the answer unless it is negative. Then, and
# after a miss, the writer declares a new reference to the value.
def outcome(found: S.Atom,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> S.Atom:
  match found:
    case S.Word{+y}: Bool.pick(S.Atom,negative(y),written(xs,n,S.sum(64n,n,1n),t,x),S.Pair{S.Word{y},body(xs,Nil{},n,t)})
    case _: written(xs,n,S.sum(64n,n,1n),t,x)

def found(+t: List<&2,List<&2,Nat>>,+x: Nat) -> S.Atom:
  Ch.answer(negative(x),0n,S.rows(t),t,query(x))

# What the search can give: a number, a miss or a fault.
def given(+hit: Bool,+y: Nat) -> S.Atom:
  Bool.pick(S.Atom,hit,S.Word{y},S.Limit{True{},0n})

def Number(+a: S.Atom) -> Type:
  (&hit:Bool -> (&y:Nat -> {a == given(hit,y) : S.Atom}))

def Answers(v: S.Value) -> Type:
  match v:
    case S.Fault{}: Unit
    case S.Good{a}: Number(a)

def missing() -> Number(S.Limit{True{},0n}):
  (False{},(0n,{==}))

def number(+y: Nat) -> Number(S.Word{y}):
  (True{},(y,{==}))

def picked(b: Bool,+a: S.Atom,+c: S.Atom,p: Number(a),q: Number(c)) -> Number(Bool.pick(S.Atom,b,a,c)):
  match b:
    case True{}: p
    case False{}: q

def chosen(b: Bool,+v: S.Value,+w: S.Value,p: Answers(v),q: Answers(w)) -> Answers(S.choose(S.bit(b),v,w)):
  match b:
    case True{}: p
    case False{}: q

def inside(b: Bool,+v: S.Value,p: Answers(v)) -> Answers(S.within(b,v)):
  match b:
    case True{}: p
    case False{}: Unit{}

def follows(v: S.Value,+w: S.Value,p: Answers(w)) -> Answers(S.seq(v,w)):
  match v:
    case S.Fault{}: Unit{}
    case S.Good{a}: p

def firsts(k: Nat,+i: Nat,+limit: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> Number(M.first(k,i,limit,t,query(x))):
  match k:
    case 0n: missing()
    case 1n+ +j:
      +rest = M.first(j,1n+i,limit,t,query(x))
      +row = S.row_at(t,i)
      picked(Nat.is_lt(i,limit),M.select(query(x),row,rest),S.Limit{True{},0n},
        picked(M.accepts(query(x),row),S.Word{S.cell(row,1n)},rest,number(S.cell(row,1n)),firsts(j,1n+i,limit,t,x)),missing())

def runs(k: Nat,+p: S.Policy,+i: Nat,+limit: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> Answers(D.run(k,p,False{},i,limit,t,query(x))):
  match k:
    case 0n: Unit{}
    case 1n+ +j:
      +rest = S.seq(D.increment(p,i),D.run(j,p,False{},D.next(i),limit,t,query(x)))
      +row = S.row_at(t,i)
      chosen(Cmp.is_lt(D.compare(False{},i,limit)),S.within(Nat.is_lt(i,S.rows(t)),M.decide(query(x),row,rest)),S.Good{S.Limit{True{},0n}},
        inside(Nat.is_lt(i,S.rows(t)),M.decide(query(x),row,rest),
          chosen(M.accepts(query(x),row),S.Good{S.Word{S.cell(row,1n)}},rest,number(S.cell(row,1n)),
            follows(D.increment(p,i),D.run(j,p,False{},D.next(i),limit,t,query(x)),runs(j,p,D.next(i),limit,t,x)))),missing())

def shaped(+t: List<&2,List<&2,Nat>>,+x: Nat) -> Number(found(t,x)):
  picked(negative(x),S.Limit{True{},0n},M.first(S.rows(t),0n,S.rows(t),t,query(x)),missing(),firsts(S.rows(t),0n,S.rows(t),t,x))

def answers(+p: S.Policy,+t: List<&2,List<&2,Nat>>,+x: Nat) -> Answers(search(p,t,x)):
  chosen(negative(x),S.Good{S.Limit{True{},0n}},D.run(1n+S.rows(t),p,False{},0n,S.rows(t),t,query(x)),missing(),runs(1n+S.rows(t),p,0n,S.rows(t),t,x))

# The source after the search. A number that is not negative leaves.
def continued(v: S.Value,+next: S.Value,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> S.Value:
  S.bind(v,+v2 => S.choose(S.binary(S.SignedGe{},S.Exact{},v2,S.word(0n)),S.apply(~S.pair,v2,entry(xs,n,t)),missed(next,xs,n,t,x)))

def leaves(+order: Cmp,+a: S.Atom,+b: S.Atom) ->
  {S.choose(S.bit(Cmp.is_ge(order)),S.Good{a},S.Good{b}) == S.Good{Bool.pick(S.Atom,Cmp.is_lt(order),b,a)} : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def either(hit: Bool,+y: Nat,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
           fn: {B.low(64n,n) == n : Nat},fx: {B.low(64n,x) == x : Nat}) ->
  {continued(S.Good{given(hit,y)},S.word(S.sum(64n,n,1n)),xs,n,t,x) == S.Good{outcome(given(hit,y),xs,n,t,x)} : S.Value}:
  match hit:
    case True{}:
      +next = S.sum(64n,n,1n)
      +here : S.Atom = S.Pair{S.Word{y},body(xs,Nil{},n,t)}
      %Equal.sym(S.Value,missed(S.word(next),xs,n,t,x),S.Good{written(xs,n,next,t,x)},declared(xs,n,next,t,x,fn,fx)) :
        {S.choose(S.bit(Cmp.is_ge(Z.compare(y,0n))),S.Good{here},_) == S.Good{outcome(S.Word{y},xs,n,t,x)} : S.Value}
      leaves(Z.compare(y,0n),here,written(xs,n,next,t,x))
    case False{}: declared(xs,n,S.sum(64n,n,1n),t,x,fn,fx)

def concluded(+a: S.Atom,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,ok: Number(a),
              fn: {B.low(64n,n) == n : Nat},fx: {B.low(64n,x) == x : Nat}) ->
  {continued(S.Good{a},S.word(S.sum(64n,n,1n)),xs,n,t,x) == S.Good{outcome(a,xs,n,t,x)} : S.Value}:
  (hit,(y,same)) = ok
  %Equal.sym(S.Atom,a,given(hit,y),same) :
    {continued(S.Good{_},S.word(S.sum(64n,n,1n)),xs,n,t,x) == S.Good{outcome(_,xs,n,t,x)} : S.Value}
  either(hit,y,xs,n,t,x,fn,fx)
