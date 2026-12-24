import Base
import ./Append.bend as A
import ./Goose.bend as G
import ./RowBound.bend as H
import ./RowChoice.bend as Ch
import ./RowMatch.bend as F
import ./RowRange.bend as D
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# A step of the index is strict in the number it gives.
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

# A search of a borrowed array decides whether the function returns
# before its push. Only a hit or a miss matters, not the row.
def unique(+x: Nat) -> F.Query:
  F.Find{0n,x,F.Any{},F.Present{},S.Bit{False{}}}

# What one visit of the compiled loop does at row i.
def outcome(order: Cmp, inside: Bool, hit: Bool, +next: Nat) -> W.Visit:
  Bool.pick(W.Visit,Cmp.is_ge(order),W.Past{},
    Bool.pick(W.Visit,inside,Bool.pick(W.Visit,hit,W.Found{},W.Onward{W.Long{next}}),W.Stray{}))

def view(+signed: Bool, +xs: List<&2,List<&2,Nat>>, +x: Nat, +i: Nat) -> W.Visit:
  outcome(D.compare(signed,i,S.rows(xs)),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(S.cell(S.row_at(xs,i),0n),x),D.next(i))

# The compiled loop tests for a mismatch.
def missed(order: Cmp, inside: Bool, hit: Bool, +next: Nat) ->
  {Bool.pick(W.Visit,Cmp.is_ge(order),W.Past{},
     Bool.pick(W.Visit,inside,Bool.pick(W.Visit,Bool.not(hit),W.Onward{W.Long{next}},W.Found{}),W.Stray{})) ==
   outcome(order,inside,hit,next) : W.Visit}:
  match order inside hit:
    case LT{} True{} True{}: {==}
    case LT{} True{} False{}: {==}
    case LT{} False{} _: {==}
    case EQ{} _ _: {==}
    case GT{} _ _: {==}

# With a range, the bounds check of the access comes first.
def guarded(order: Cmp, place: Cmp, hit: Bool, +next: Nat) ->
  {Bool.pick(W.Visit,Cmp.is_ge(order),W.Past{},Bool.pick(W.Visit,Cmp.is_ge(place),W.Stray{},
     Bool.pick(W.Visit,Cmp.is_lt(place),Bool.pick(W.Visit,Bool.not(hit),W.Onward{W.Long{next}},W.Found{}),W.Stray{}))) ==
   outcome(order,Cmp.is_lt(place),hit,next) : W.Visit}:
  match order place hit:
    case LT{} LT{} True{}: {==}
    case LT{} LT{} False{}: {==}
    case LT{} EQ{} _: {==}
    case LT{} GT{} _: {==}
    case EQ{} _ _: {==}
    case GT{} _ _: {==}

def later(+n: Nat, +turn: W.Code, +cursor: Nat, +scope: W.Locals, +state: W.State, +m: Nat, +v: W.Visit) -> S.Value:
  W.after_visit(v,W.search_list(n,turn,cursor,W.next_cursor(v),scope,state,m))

def found(hit: Bool, +rest: S.Value) -> S.Value:
  S.choose(S.bit(Bool.and(hit,True{})),S.Good{S.Bit{True{}}},rest)

def entered(order: Cmp, inside: Bool, hit: Bool, +rest: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(order)),S.within(inside,found(hit,rest)),S.Good{S.Bit{False{}}})

def visit(+n: Nat, +turn: W.Code, +cursor: Nat, +scope: W.Locals, +state: W.State, +m: Nat, order: Cmp, inside: Bool, hit: Bool,
          +next: Nat, +rest: S.Value, same: {W.search_list(n,turn,cursor,W.Long{next},scope,state,m) == rest : S.Value}) ->
  {later(n,turn,cursor,scope,state,m,outcome(order,inside,hit,next)) == entered(order,inside,hit,rest) : S.Value}:
  match order inside hit:
    case LT{} True{} True{}: {==}
    case LT{} True{} False{}: same
    case LT{} False{} _: {==}
    case EQ{} _ _: {==}
    case GT{} _ _: {==}

# Every visit from row i on follows the view above.
def Visits(n: Nat, +turn: W.Code, +cursor: Nat, +scope: W.Locals, +state: W.State, +m: Nat, +signed: Bool,
           +xs: List<&2,List<&2,Nat>>, +x: Nat, +i: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+k:
      {W.visit_list(turn,cursor,W.Long{i},scope,state,m) == view(signed,xs,x,i) : W.Visit} &
      Visits(k,turn,cursor,scope,state,m,signed,xs,x,D.next(i))

# The compiled search for any loop body whose visits are known.
def searched(n: Nat, +turn: W.Code, +cursor: Nat, +scope: W.Locals, +state: W.State, +m: Nat, +signed: Bool,
             +xs: List<&2,List<&2,Nat>>, +x: Nat, +i: Nat, known: Visits(n,turn,cursor,scope,state,m,signed,xs,x,i)) ->
  {W.search_list(n,turn,cursor,W.Long{i},scope,state,m) ==
   D.run(n,S.Modulo{m},signed,i,S.rows(xs),xs,unique(x)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      (step,more) = known
      +rest = D.run(k,S.Modulo{m},signed,D.next(i),S.rows(xs),xs,unique(x))
      %Equal.sym(W.Visit,W.visit_list(turn,cursor,W.Long{i},scope,state,m),view(signed,xs,x,i),step) :
        {later(k,turn,cursor,scope,state,m,_) ==
         entered(D.compare(signed,i,S.rows(xs)),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(S.cell(S.row_at(xs,i),0n),x),rest) : S.Value}
      visit(k,turn,cursor,scope,state,m,D.compare(signed,i,S.rows(xs)),Nat.is_lt(i,S.rows(xs)),
        Nat.is_eq(S.cell(S.row_at(xs,i),0n),x),D.next(i),rest,searched(k,turn,cursor,scope,state,m,signed,xs,x,D.next(i),more))

# The branch after the loop. Only a finished search takes either side.
def branch(+got: S.Value, +keep: S.Value, +push: S.Value) -> S.Value:
  S.choose(S.bit(W.is_bit(got)),S.choose(S.bit(W.bit_of(got)),keep,push),S.Fault{})

def side(got: S.Value, +keep: S.Value, +push: S.Value) -> {branch(got,keep,push) == S.choose(got,keep,push) : S.Value}:
  match got:
    case S.Fault{}: {==}
    case S.Good{S.Bit{True{}}}: {==}
    case S.Good{S.Bit{False{}}}: {==}
    case S.Good{S.Word{a}}: {==}
    case S.Good{S.Limit{a,b}}: {==}
    case S.Good{S.Power{a}}: {==}
    case S.Good{S.Flags{a}}: {==}
    case S.Good{S.Int{a,b}}: {==}
    case S.Good{S.Float{a,b}}: {==}
    case S.Good{S.View{a,b,c}}: {==}
    case S.Good{S.Pair{a,b}}: {==}
    case S.Good{S.Buffer{a,b}}: {==}
    case S.Good{S.Table{a}}: {==}
    case S.Good{S.Row{a}}: {==}
    case S.Good{S.PendingRow{a}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{a,b,c}}: {==}

def pushes(+n: Nat, +push: S.Value) -> S.Value:
  A.settled(Nat.is_eq(n,n),push)

def taken(+got: S.Value, +keep: S.Value, +push: S.Value, +n: Nat) ->
  {branch(got,keep,pushes(n,push)) == S.choose(got,keep,push) : S.Value}:
  %Equal.sym(S.Value,pushes(n,push),push,A.appended(n,push)) :
    {branch(got,keep,_) == S.choose(got,keep,push) : S.Value}
  side(got,keep,push)

# The optimizer tests the bound once more in front of the loop, and a
# start at or past the end goes to the push without entering it.
def rotated(order: Cmp, +inside: Bool, +hit: Bool, +rest: S.Value, +keep: S.Value, +push: S.Value, +n: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(order)),pushes(n,push),branch(entered(order,inside,hit,rest),keep,pushes(n,push))) ==
   S.choose(entered(order,inside,hit,rest),keep,push) : S.Value}:
  match order:
    case LT{}: taken(entered(LT{},inside,hit,rest),keep,push,n)
    case EQ{}: A.appended(n,push)
    case GT{}: A.appended(n,push)

# The outermost loop of a function body.
def loop_of(code: W.Code) -> W.Code:
  match code:
    case W.Step{i,next}: loop_of(next)
    case W.Call{i,n,body,next}: loop_of(next)
    case W.If64{yes,no,next}: loop_of(next)
    case W.Loop{body,next}: body
    case W.Block{body,next}: loop_of(body)
    case _: W.End{}

# The source of both forms. The search over the array starts at zero and
# names the element. The one over a range starts at a parameter.
def cursor(from: Bool) -> Nat:
  Bool.pick(Nat,from,3n,2n)

def wanted(from: Bool) -> Nat:
  Bool.pick(Nat,from,2n,1n)

def test(+from: Bool) -> G.Expr:
  G.Binary{Bool.pick(S.Op,from,S.SignedLt{},S.Lt{}),G.Name{cursor(from)},G.Length{G.Member{0n,0n}}}

def element(+from: Bool) -> G.Expr:
  G.Column{G.Member{0n,0n},G.Pair{G.Name{cursor(from)},G.Integer{0n}}}

def equal(from: Bool) -> G.Expr:
  Bool.pick(G.Expr,from,G.Binary{S.Eq{},element(True{}),G.Name{2n}},
    G.Let{3n,element(False{}),G.Binary{S.Eq{},G.Name{3n},G.Name{1n}}})

def walk(n: Nat, +from: Bool, e: G.Env, v: S.Value, p: S.Policy) -> S.Value:
  G.execute(G.walk(n,cursor(from),test(from),equal(from),G.Boolean{True{}},
    G.Compute{S.Plus{},False{},G.Name{cursor(from)},G.Integer{1n}},G.Boolean{False{}}),G.Bind{cursor(from),v,e},p)

def entry(+r: S.Value, +i: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,0n),S.Good{S.Pair{S.Word{i},S.Word{0n}}})

def turn(from: Bool, +r: S.Value, +x: S.Value, +i: Nat, tail: S.Value) -> S.Value:
  match from:
    case True{}: S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(i),S.length(S.member(r,0n))),
      S.choose(S.binary(S.Eq{},S.Exact{},entry(r,i),x),S.bit(True{}),tail),S.bit(False{}))
    case False{}: S.choose(S.binary(S.Lt{},S.Exact{},S.word(i),S.length(S.member(r,0n))),
      S.choose(S.seq(entry(r,i),S.binary(S.Eq{},S.Exact{},entry(r,i),x)),S.bit(True{}),tail),S.bit(False{}))

def turned(+n: Nat, from: Bool, +e: G.Env, +i: Nat, p: S.Policy) ->
  {walk(1n+n,from,e,S.word(i),p) == turn(from,G.lookup(e,0n),G.lookup(e,wanted(from)),i,
     S.bind(D.increment(p,i),+a => walk(n,from,G.Bind{cursor(from),S.word(i),e},a,p))) : S.Value}:
  match from p:
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{m}: {==}

def owner(+xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(0n,S.table(xs),S.blank())

# A failed read of the element is a fault, never a mismatch.
def tested(from: Bool, +inside: Bool, +cell: Nat, +x: Nat, +rest: S.Value) -> S.Value:
  match from:
    case True{}: S.choose(S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(cell)),S.word(x)),S.bit(True{}),rest)
    case False{}: S.choose(S.seq(S.within(inside,S.word(cell)),
      S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(cell)),S.word(x))),S.bit(True{}),rest)

def found_first(hit: Bool, +rest: S.Value) -> {S.choose(S.bit(hit),S.bit(True{}),rest) == found(hit,rest) : S.Value}:
  match hit:
    case True{}: {==}
    case False{}: {==}

def tests(from: Bool, inside: Bool, +cell: Nat, +x: Nat, +rest: S.Value) ->
  {tested(from,inside,cell,x,rest) == S.within(inside,found(Nat.is_eq(cell,x),rest)) : S.Value}:
  match from inside:
    case True{} True{}: found_first(Nat.is_eq(cell,x),rest)
    case True{} False{}: {==}
    case False{} True{}: found_first(Nat.is_eq(cell,x),rest)
    case False{} False{}: {==}

def visited(from: Bool, +xs: List<&2,List<&2,Nat>>, +x: Nat, +i: Nat, +rest: S.Value) ->
  {turn(from,owner(xs),S.word(x),i,rest) == D.enter(from,i,S.rows(xs),xs,unique(x),rest) : S.Value}:
  match from:
    case True{}:
      %tests(True{},Nat.is_lt(i,S.rows(xs)),S.cell(S.row_at(xs,i),0n),x,rest) :
        {turn(True{},owner(xs),S.word(x),i,rest) ==
         S.choose(S.bit(Cmp.is_lt(D.compare(True{},i,S.rows(xs)))),_,S.Good{S.Bit{False{}}}) : S.Value}
      {==}
    case False{}:
      %tests(False{},Nat.is_lt(i,S.rows(xs)),S.cell(S.row_at(xs,i),0n),x,rest) :
        {turn(False{},owner(xs),S.word(x),i,rest) ==
         S.choose(S.bit(Cmp.is_lt(D.compare(False{},i,S.rows(xs)))),_,S.Good{S.Bit{False{}}}) : S.Value}
      {==}

# The cursor hides neither the array nor the wanted value.
def array_kept(from: Bool, +v: S.Value, +e: G.Env) -> {G.lookup(G.Bind{cursor(from),v,e},0n) == G.lookup(e,0n) : S.Value}:
  match from:
    case True{}: {==}
    case False{}: {==}

def wanted_kept(from: Bool, +v: S.Value, +e: G.Env) ->
  {G.lookup(G.Bind{cursor(from),v,e},wanted(from)) == G.lookup(e,wanted(from)) : S.Value}:
  match from:
    case True{}: {==}
    case False{}: {==}

def walked(n: Nat, +from: Bool, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +i: Nat, +e: G.Env,
           +array: {G.lookup(e,0n) == owner(xs) : S.Value}, +value: {G.lookup(e,wanted(from)) == S.word(x) : S.Value}) ->
  {walk(n,from,e,S.word(i),p) == D.run(n,p,from,i,S.rows(xs),xs,unique(x)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +v = S.word(i)
      +env : G.Env = G.Bind{cursor(from),v,e}
      +j = D.next(i)
      +inc = D.increment(p,i)
      +more = walk(k,from,env,S.word(j),p)
      +tail = D.run(k,p,from,j,S.rows(xs),xs,unique(x))
      +out = D.enter(from,i,S.rows(xs),xs,unique(x),S.seq(inc,tail))
      %Equal.sym(S.Value,walk(1n+k,from,e,v,p),turn(from,G.lookup(e,0n),G.lookup(e,wanted(from)),i,S.bind(inc,+a => walk(k,from,env,a,p))),
        turned(k,from,e,i,p)) : {_ == out : S.Value}
      %Equal.sym(S.Value,S.bind(inc,+a => walk(k,from,env,a,p)),S.seq(inc,more),advance(i,p,+a => walk(k,from,env,a,p))) :
        {turn(from,G.lookup(e,0n),G.lookup(e,wanted(from)),i,_) == out : S.Value}
      %Equal.sym(S.Value,more,tail,walked(k,from,p,xs,x,j,env,
        Equal.trans(S.Value,G.lookup(env,0n),G.lookup(e,0n),owner(xs),array_kept(from,v,e),array),
        Equal.trans(S.Value,G.lookup(env,wanted(from)),G.lookup(e,wanted(from)),S.word(x),wanted_kept(from,v,e),value))) :
        {turn(from,G.lookup(e,0n),G.lookup(e,wanted(from)),i,S.seq(inc,_)) == out : S.Value}
      %Equal.sym(S.Value,G.lookup(e,0n),owner(xs),array) : {turn(from,_,G.lookup(e,wanted(from)),i,S.seq(inc,tail)) == out : S.Value}
      %Equal.sym(S.Value,G.lookup(e,wanted(from)),S.word(x),value) : {turn(from,owner(xs),_,i,S.seq(inc,tail)) == out : S.Value}
      visited(from,xs,x,i,S.seq(inc,tail))

def bound(got: S.Value, +x: S.Value, +tail: S.Value) ->
  {S.choose(S.seq(got,S.binary(S.Eq{},S.Exact{},got,x)),S.bit(True{}),tail) ==
   S.bind(got,+v => S.choose(S.binary(S.Eq{},S.Exact{},v,x),S.bit(True{}),tail)) : S.Value}:
  match got:
    case S.Fault{}: {==}
    case S.Good{a}: {==}

# The generated model binds the element before the test.
def named(+r: S.Value, +x: S.Value, +i: Nat, +tail: S.Value) ->
  {turn(False{},r,x,i,tail) == S.choose(S.binary(S.Lt{},S.Exact{},S.word(i),S.length(S.member(r,0n))),
     S.bind(entry(r,i),+v => S.choose(S.binary(S.Eq{},S.Exact{},v,x),S.bit(True{}),tail)),S.bit(False{})) : S.Value}:
  %bound(entry(r,i),x,tail) : {turn(False{},r,x,i,tail) ==
    S.choose(S.binary(S.Lt{},S.Exact{},S.word(i),S.length(S.member(r,0n))),_,S.bit(False{})) : S.Value}
  {==}

# The answer of a finished search is a flag, and it selects the array.
def answered(n: Nat, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat) -> Ch.bit(F.first(n,i,limit,xs,unique(x))):
  Ch.predicate(n,i,limit,xs,0n,x,F.Any{})

def picked(hit: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) ->
  {S.choose(S.bit(hit),owner(xs),owner(ys)) == owner(Bool.pick(List<&2,List<&2,Nat>>,hit,xs,ys)) : S.Value}:
  match hit:
    case True{}: {==}
    case False{}: {==}

def decided(+got: S.Atom, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, flag: Ch.bit(got)) ->
  {S.choose(S.Good{got},owner(xs),owner(ys)) == owner(Bool.pick(List<&2,List<&2,Nat>>,Ch.flag(got),xs,ys)) : S.Value}:
  %Equal.sym(S.Atom,got,S.Bit{Ch.flag(got)},flag) :
    {S.choose(S.Good{_},owner(xs),owner(ys)) == owner(Bool.pick(List<&2,List<&2,Nat>>,Ch.flag(got),xs,ys)) : S.Value}
  picked(Ch.flag(got),xs,ys)

def least(n: Nat) -> {S.bit(Nat.is_le(n,n)) == S.bit(True{}) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+k: least(k)

# A length below 2^63 fits the cursor.
def fits(+xs: List<&2,List<&2,Nat>>, ok: {S.bit(Bool.not(Z.high(63n,S.rows(xs)))) == S.bit(True{}) : S.Value}) -> D.admitted(S.rows(xs),xs):
  H.checked(S.rows(xs),xs,(ok,least(S.rows(xs))))
