import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Goose.bend as G
import ./Enlarge.bend as E

# A list threaded through rows of one record. Each row adds a number to
# a growing array that is a record of its own.
def extended(+x: Nat) -> Nat:
  B.extend(31n,32n,x)

def cell(+rows: List<&2,List<&2,Nat>>, +at: Nat, +c: Nat) -> Nat:
  extended(S.cell(S.row_at(rows,at),c))

def numbers(+out: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(0n,S.table(out),S.blank())

def with(+out: List<&2,List<&2,Nat>>, +x: Nat) -> List<&2,List<&2,Nat>>:
  S.extend_cells(out,[S.Scalar{x}])

# What both the source and the compiled walk compute. A cursor outside
# the rows, or more visits than there are rows, has no result.
def collect(fuel: Nat, +rows: List<&2,List<&2,Nat>>, +value: Nat, +link: Nat, +at: Nat, +out: List<&2,List<&2,Nat>>) -> S.Value:
  match fuel:
    case 0n: S.Fault{}
    case 1n+n:
      S.choose(S.bit(Cmp.is_lt(Z.compare(at,0n))),numbers(out),
        S.choose(S.bit(Cmp.is_lt(Nat.cmp(at,S.rows(rows)))),
          collect(n,rows,value,link,cell(rows,at,link),with(out,cell(rows,at,value))),S.Fault{}))

# One visit of the source's walk.
def step(+open: S.Value, +now: S.Value, +owner: S.Value, +later: S.Value) -> S.Value:
  S.choose(open,S.seq(now,S.seq(S.second(now),S.seq(S.first(now),later))),owner)

def visited(+inside: Bool, +out: List<&2,List<&2,Nat>>, +x: Nat, +next: Nat) -> S.Value:
  S.choose(S.bit(inside),S.apply(~S.pair,numbers(with(out,x)),S.word(next)),S.Fault{})

def through(+now: S.Value, +out: List<&2,List<&2,Nat>>, +next: Nat, +later: S.Value, +goal: S.Value,
            same: {now == S.apply(~S.pair,numbers(out),S.word(next)) : S.Value}, rest: {later == goal : S.Value}) ->
  {S.seq(now,S.seq(S.second(now),S.seq(S.first(now),later))) == goal : S.Value}:
  %Equal.sym(S.Value,now,S.apply(~S.pair,numbers(out),S.word(next)),same) : {S.seq(_,S.seq(S.second(_),S.seq(S.first(_),later))) == goal : S.Value}
    rest

def stopped(+now: S.Value, +later: S.Value, same: {now == S.Fault{} : S.Value}) ->
  {S.seq(now,S.seq(S.second(now),S.seq(S.first(now),later))) == S.Fault{} : S.Value}:
  %Equal.sym(S.Value,now,S.Fault{},same) : {S.seq(_,S.seq(S.second(_),S.seq(S.first(_),later))) == S.Fault{} : S.Value}
    {==}

def first_of(+now: S.Value, +out: List<&2,List<&2,Nat>>, +next: Nat, same: {now == S.apply(~S.pair,numbers(out),S.word(next)) : S.Value}) ->
  {S.first(now) == numbers(out) : S.Value}:
  %Equal.sym(S.Value,now,S.apply(~S.pair,numbers(out),S.word(next)),same) : {S.first(_) == numbers(out) : S.Value}
    {==}

def second_of(+now: S.Value, +out: List<&2,List<&2,Nat>>, +next: Nat, same: {now == S.apply(~S.pair,numbers(out),S.word(next)) : S.Value}) ->
  {S.second(now) == S.word(next) : S.Value}:
  %Equal.sym(S.Value,now,S.apply(~S.pair,numbers(out),S.word(next)),same) : {S.second(_) == S.word(next) : S.Value}
    {==}

def turn(+order: Cmp, +inside: Bool, +out: List<&2,List<&2,Nat>>, +x: Nat, +next: Nat, +now: S.Value, +later: S.Value, +goal: S.Value,
         +here: {now == visited(inside,out,x,next) : S.Value},
         rest: {S.first(now) == numbers(with(out,x)) : S.Value} -> {S.second(now) == S.word(next) : S.Value} -> {later == goal : S.Value}) ->
  {step(S.bit(Cmp.is_ge(order)),now,numbers(out),later) ==
   S.choose(S.bit(Cmp.is_lt(order)),numbers(out),S.choose(S.bit(inside),goal,S.Fault{})) : S.Value}:
  match order inside:
    case LT{} _: {==}
    case EQ{} False{}: stopped(now,later,here)
    case GT{} False{}: stopped(now,later,here)
    case EQ{} True{}: through(now,with(out,x),next,later,goal,here,rest(first_of(now,with(out,x),next,here),second_of(now,with(out,x),next,here)))
    case GT{} True{}: through(now,with(out,x),next,later,goal,here,rest(first_of(now,with(out,x),next,here),second_of(now,with(out,x),next,here)))

# The source reads its record, the array and the cursor, whatever else is
# in scope.
def frame(+record: S.Value, +out: S.Value, +at: S.Value) -> G.Env:
  G.Bind{6n,at,G.Bind{2n,out,G.Bind{0n,record,G.EmptyEnv{}}}}

def seen(+env: G.Env) -> G.Env:
  frame(G.lookup(env,0n),G.lookup(env,2n),G.lookup(env,6n))

def framed(+r: S.Value, +o: S.Value, +a: S.Value, +o1: S.Value, +a1: S.Value, one: {o == o1 : S.Value}, two: {a == a1 : S.Value}) ->
  {frame(r,o,a) == frame(r,o1,a1) : G.Env}:
  %one : {frame(r,o,a) == frame(r,_,a1) : G.Env}
  %two : {frame(r,o,a) == frame(r,o,_) : G.Env}
    {==}

def slot(+env: G.Env, +plain: G.Env, +i: Nat, same: {env == plain : G.Env}) -> {G.lookup(env,i) == G.lookup(plain,i) : S.Value}:
  %same : {G.lookup(env,i) == G.lookup(_,i) : S.Value}
    {==}

def joined(+a: S.Value, +b: S.Value, +c: S.Value, one: {a == b : S.Value}, two: {b == c : S.Value}) -> {a == c : S.Value}:
  Equal.trans(S.Value,a,b,c,one,two)

def moved(+e: G.Expr, +mode: S.Policy, +one: G.Env, +two: G.Env, +goal: S.Value, same: {one == two : G.Env}, rest: {G.execute(e,two,mode) == goal : S.Value}) ->
  {G.execute(e,one,mode) == goal : S.Value}:
  %Equal.sym(G.Env,one,two,same) : {G.execute(e,_,mode) == goal : S.Value}
    rest

# Appending one by one gives the old elements and then the new ones.
def linked(fuel: Nat, +rows: List<&2,List<&2,Nat>>, +value: Nat, +link: Nat, +at: Nat) -> List<&2,List<&2,Nat>>:
  match fuel:
    case 0n: Nil{}
    case 1n+n: Bool.pick(List<&2,List<&2,Nat>>,Cmp.is_lt(Z.compare(at,0n)),Nil{},[cell(rows,at,value)] <> linked(n,rows,value,link,cell(rows,at,link)))

def shifted(+out: List<&2,List<&2,Nat>>, +x: Nat, +more: List<&2,List<&2,Nat>>) ->
  {S.join_rows(with(out,x),more) == S.join_rows(out,[x] <> more) : List<&2,List<&2,Nat>>}:
  match out:
    case Nil{}: {==}
    case y <> ys:
      %Equal.sym(List<&2,List<&2,Nat>>,S.join_rows(with(ys,x),more),S.join_rows(ys,[x] <> more),shifted(ys,x,more)) :
        {y <> _ == y <> S.join_rows(ys,[x] <> more) : List<&2,List<&2,Nat>>}
        {==}

def ended(+out: List<&2,List<&2,Nat>>) -> {out == S.join_rows(out,Nil{}) : List<&2,List<&2,Nat>>}:
  match out:
    case Nil{}: {==}
    case y <> +ys:
      %ended(ys) : {y <> ys == y <> _ : List<&2,List<&2,Nat>>}
        {==}

def impossible(-a: S.Value, -b: S.Value, bad: {False{} == True{} : Bool}) -> {a == b : S.Value}:
  Empty.absurd({a == b : S.Value},E.conflict(bad))

def grouped(+past: Bool, +inside: Bool, +seen: Bool, +more: Bool, +out: List<&2,List<&2,Nat>>, +x: Nat, +rest: List<&2,List<&2,Nat>>, +later: S.Value,
            ok: {Bool.or(past,Bool.and(inside,Bool.and(Bool.not(seen),more))) == True{} : Bool},
            step: {more == True{} : Bool} -> {later == numbers(S.join_rows(with(out,x),rest)) : S.Value}) ->
  {S.choose(S.bit(past),numbers(out),S.choose(S.bit(inside),later,S.Fault{})) ==
   numbers(S.join_rows(out,Bool.pick(List<&2,List<&2,Nat>>,past,Nil{},[x] <> rest))) : S.Value}:
  match past inside seen:
    case True{} _ _:
      %ended(out) : {numbers(out) == numbers(_) : S.Value}
        {==}
    case False{} False{} _: impossible(S.Fault{},numbers(S.join_rows(out,[x] <> rest)),ok)
    case False{} True{} True{}: impossible(later,numbers(S.join_rows(out,[x] <> rest)),ok)
    case False{} True{} False{}:
      %shifted(out,x,rest) : {later == numbers(_) : S.Value}
        step(ok)

# A list that ends within the rows gives every number exactly once, in order.
def whole(fuel: Nat, +rows: List<&2,List<&2,Nat>>, +value: Nat, +link: Nat, +at: Nat, +out: List<&2,List<&2,Nat>>, +visited: List<&2,Nat>,
          ok: {S.acyclic(fuel,rows,link,True{},S.Always{},visited,at) == True{} : Bool}) ->
  {collect(fuel,rows,value,link,at,out) == numbers(S.join_rows(out,linked(fuel,rows,value,link,at))) : S.Value}:
  match fuel:
    case 0n: impossible(S.Fault{},numbers(S.join_rows(out,Nil{})),ok)
    case 1n+ +n:
      +next = cell(rows,at,link)
      +x = cell(rows,at,value)
      grouped(Cmp.is_lt(Z.compare(at,0n)),Cmp.is_lt(Nat.cmp(at,S.rows(rows))),S.seen(visited,at),
        S.acyclic(n,rows,link,True{},S.Always{},at <> visited,next),out,x,linked(n,rows,value,link,next),collect(n,rows,value,link,next,with(out,x)),ok,
        more => whole(n,rows,value,link,next,with(out,x),at <> visited,more))
