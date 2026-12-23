import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./RowRange.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./PrefixSearch.bend as P
import ./RowWalk.bend as Walk
import ./SlotAppend.bend as A
import ./RowSlot.bend as R
import ./RowPush.bend as Push
import ./GuardRow.bend as Q

def owner(+xs: List<&2,List<&2,Nat>>, +n: Nat) -> S.Value:
  Q.record(S.table(xs),n)

def read(inside: Bool, row: List<&2,Nat>) -> S.Value:
  S.within(inside,S.Good{S.Row{row}})

# The tests of one visited row in the order of the source.
def test(+g: S.Value, +k: S.Value, +f: S.Value, +a: S.Value, +s: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},
    S.binary(S.Eq{},S.Exact{},S.member(g,0n),k),S.binary(S.Eq{},S.Exact{},S.member(g,1n),f)),
    S.binary(S.Eq{},S.Exact{},S.member(g,3n),a)),S.binary(S.Eq{},S.Exact{},S.member(g,4n),s))

def four(+a: Bool, +b: Bool, +c: Bool, +d: Bool) ->
  {S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)),S.bit(c)),S.bit(d)) ==
   S.bit(Bool.and(a,Bool.and(b,Bool.and(c,d)))) : S.Value}:
  match a b c:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def tested(+row: List<&2,Nat>, +k: Nat, +f: Nat, +a: Nat, +s: Nat) ->
  {test(S.Good{S.Row{row}},S.word(k),S.word(f),S.word(a),S.word(s)) == S.bit(P.hit(Q.rule(),[k,f,a,s],row)) : S.Value}:
  four(Nat.is_eq(S.cell(row,0n),k),Nat.is_eq(S.cell(row,1n),f),Nat.is_eq(S.cell(row,3n),a),Nat.is_eq(S.cell(row,4n),s))

def advanced(p: S.Policy, +i: Nat, f: @+v:S.Value -> S.Value) ->
  {S.bind(D.increment(p,i),f) == S.seq(D.increment(p,i),f(S.word(D.next(i)))) : S.Value}:
  match p:
    case S.Exact{}: Walk.strict(S.safe(S.Plus{},63n,i,1n),D.next(i),f)
    case S.Modulo{m}: {==}

# The model searches with all parameters of the function in scope.
def scan(n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +k: Nat, +f: Nat, +r: S.Value, +a: Nat, +s: Nat, +i: S.Value, +v: S.Value) -> S.Value:
  M.search(n,owner(xs,limit),S.word(k),S.word(f),r,S.word(a),S.word(s),i,v)

def visit(inside: Bool, +row: List<&2,Nat>, +k: Nat, +f: Nat, +a: Nat, +s: Nat, +more: S.Value) -> S.Value:
  S.bind(read(inside,row),+g => S.choose(test(g,S.word(k),S.word(f),S.word(a),S.word(s)),S.bit(True{}),more))

def visited(inside: Bool, +row: List<&2,Nat>, +k: Nat, +f: Nat, +a: Nat, +s: Nat, +more: S.Value) ->
  {visit(inside,row,k,f,a,s,more) == P.decide(inside,P.hit(Q.rule(),[k,f,a,s],row),more) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      %tested(row,k,f,a,s) : {visit(True{},row,k,f,a,s,more) == S.choose(_,S.bit(True{}),more) : S.Value}
      {==}

def opened(+n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +k: Nat, +f: Nat, +r: S.Value, +a: Nat, +s: Nat, +j: S.Value, +i: Nat) ->
  {scan(1n+n,xs,limit,k,f,r,a,s,j,S.word(i)) == S.choose(S.bit(Cmp.is_lt(Z.compare(i,limit))),
    visit(Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i),k,f,a,s,S.bind(D.increment(S.Exact{},i),+v => scan(n,xs,limit,k,f,r,a,s,j,v))),S.bit(False{})) : S.Value}:
  {==}

def models(n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +k: Nat, +f: Nat, +r: S.Value, +a: Nat, +s: Nat, +j: S.Value, +i: Nat) ->
  {scan(n,xs,limit,k,f,r,a,s,j,S.word(i)) == P.find(Q.rule(),n,S.Exact{},xs,limit,[k,f,a,s],i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +m:
      +less = S.bit(Cmp.is_lt(Z.compare(i,limit)))
      +inside = Nat.is_lt(i,S.rows(xs))
      +row = S.row_at(xs,i)
      +got = P.hit(Q.rule(),[k,f,a,s],row)
      +inc = D.increment(S.Exact{},i)
      +now = scan(1n+m,xs,limit,k,f,r,a,s,j,S.word(i))
      %models(m,xs,limit,k,f,r,a,s,j,D.next(i)) : {now == S.choose(less,P.decide(inside,got,S.seq(inc,_)),S.bit(False{})) : S.Value}
      %advanced(S.Exact{},i,+v => scan(m,xs,limit,k,f,r,a,s,j,v)) : {now == S.choose(less,P.decide(inside,got,_),S.bit(False{})) : S.Value}
      %visited(inside,row,k,f,a,s,S.bind(inc,+v => scan(m,xs,limit,k,f,r,a,s,j,v))) : {now == S.choose(less,_,S.bit(False{})) : S.Value}
      opened(m,xs,limit,k,f,r,a,s,j,i)

# The three tests before the search.
def entry(a: Bool, b: Bool, c: Bool, d: Bool, +stay: S.Value, +go: S.Value) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(a),S.binary(S.And{},S.Exact{},S.bit(b),S.bit(Bool.not(c)))),S.bit(d)),stay,go) ==
   S.choose(S.bit(Bool.or(Bool.or(a,Bool.and(b,Bool.not(c))),d)),stay,go) : S.Value}:
  match a b c:
    case True{} _ _: {==}
    case False{} False{} _: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}

# The written table for any value of the two stored flags.
def revise(+t: S.Value, +n: Nat, +c: Nat, +v: S.Value) -> S.Value:
  S.apply(~S.revise,t,S.apply(~S.pair,S.word(n),S.apply(~S.pair,S.word(c),v)))

def table(+xs: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +f: Nat, +a: Nat, +s: Nat, +x: S.Value, +y: S.Value) -> S.Value:
  S.choose(S.bit(A.spare(n,S.rows(xs))),
    revise(revise(revise(revise(revise(revise(revise(S.table(xs),n,0n,S.word(k)),n,1n,S.word(f)),n,2n,x),n,3n,S.word(a)),n,4n,S.word(s)),n,5n,y),n,6n,S.word(0n)),
    S.apply(~S.push_row,S.table(xs),Push.cons(S.word(k),Push.cons(S.word(f),Push.cons(x,Push.cons(S.word(a),Push.cons(S.word(s),Push.cons(y,Push.cons(S.word(0n),Push.empty())))))))))

def stored(+xs: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +f: Nat, +a: Nat, +s: Nat, +r: Bool, +i: Bool) ->
  {table(xs,n,k,f,a,s,S.choose(S.bit(r),S.word(1n),S.word(0n)),S.choose(S.bit(i),S.word(1n),S.word(0n))) ==
   Q.store(A.spare(n,S.rows(xs)),R.revised(Q.cells(Q.Guard{k,f,r,a,s,i}),S.table(xs),n,0n),S.table(R.appended(xs,Q.cells(Q.Guard{k,f,r,a,s,i})))) : S.Value}:
  match r i:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def chained(+r: S.Value) -> {S.chain(r,+v => Q.count(v,S.Exact{})) == Q.edited(r,S.Exact{}) : S.Value}:
  match r:
    case S.Fault{}: {==}
    case S.Good{v}: {==}

def before(+n: Nat, +k: Nat, +a: Nat) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(A.negative(k)),
    S.binary(S.And{},S.Exact{},S.bit(A.negative(a)),S.bit(Bool.not(S.negative_equal(1n,a))))),S.bit(A.full(n)))

def flag(b: Bool) -> S.Value:
  S.choose(S.bit(b),S.word(1n),S.word(0n))

def ran(+xs: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +f: Nat, +r: Bool, +a: Nat, +s: Nat, +i: Bool) ->
  {M.run(xs,n,k,f,r,a,s,i) == S.choose(before(n,S.bits64(k),S.bits64(a)),owner(xs,n),
    S.choose(scan(1n+S.rows(xs),xs,n,S.bits64(k),S.bits64(f),S.bit(r),S.bits64(a),S.bits64(s),S.bit(i),S.word(0n)),owner(xs,n),
      S.chain(S.update(table(xs,n,S.bits64(k),S.bits64(f),S.bits64(a),S.bits64(s),flag(r),flag(i)),owner(xs,n),0n),+v => Q.count(v,S.Exact{})))) : S.Value}:
  {==}

def guard(+k: Nat, +f: Nat, +r: Bool, +a: Nat, +s: Nat, +i: Bool) -> Q.Guard:
  Q.Guard{S.bits64(k),S.bits64(f),r,S.bits64(a),S.bits64(s),i}

def entered(+n: Nat, +k: Nat, +a: Nat, +stay: S.Value, +go: S.Value) ->
  {S.choose(before(n,k,a),stay,go) == S.choose(S.bit(Bool.or(Bool.or(A.negative(k),Q.foreign(a)),A.full(n))),stay,go) : S.Value}:
  entry(A.negative(k),A.negative(a),S.negative_equal(1n,a),A.full(n),stay,go)

def model(+xs: List<&2,List<&2,Nat>>, +n: Nat, +kk: Nat, +ff: Nat, +r: Bool, +aa: Nat, +ss: Nat, +i: Bool) ->
  {M.run(xs,n,kk,ff,r,aa,ss,i) == Q.result(xs,n,guard(kk,ff,r,aa,ss,i),S.Exact{}) : S.Value}:
  +k = S.bits64(kk)
  +f = S.bits64(ff)
  +a = S.bits64(aa)
  +s = S.bits64(ss)
  +g = guard(kk,ff,r,aa,ss,i)
  +old = owner(xs,n)
  +now = M.run(xs,n,kk,ff,r,aa,ss,i)
  +t = table(xs,n,k,f,a,s,flag(r),flag(i))
  +seen = scan(1n+S.rows(xs),xs,n,k,f,S.bit(r),a,s,S.bit(i),S.word(0n))
  +go = S.chain(S.update(t,old,0n),+v => Q.count(v,S.Exact{}))
  +cs = Q.cells(g)
  %stored(xs,n,k,f,a,s,r,i) :
    {now == Q.guarded(Q.absent(g,n),P.start(Q.rule(),xs,n,Q.key(g),S.Exact{}),old,Q.edited(S.update(_,old,0n),S.Exact{})) : S.Value}
  %models(1n+S.rows(xs),xs,n,k,f,S.bit(r),a,s,S.bit(i),0n) :
    {now == Q.guarded(Q.absent(g,n),_,old,Q.edited(S.update(t,old,0n),S.Exact{})) : S.Value}
  %chained(S.update(t,old,0n)) : {now == Q.guarded(Q.absent(g,n),seen,old,_) : S.Value}
  %entered(n,k,a,old,S.choose(seen,old,go)) : {now == _ : S.Value}
  ran(xs,n,kk,ff,r,aa,ss,i)

# The source keeps the index in slot 7 and borrows each row in slot 8.
def loop(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.If{_,_,G.If{G.Let{_,_,w},_,_}}}: w
    case _: G.Abort{}

def part(k: Nat) -> G.Expr:
  Walk.part(loop(C.tree()),k)

def eval(n: Nat, +e: G.Env, +v: S.Value, p: S.Policy) -> S.Value:
  G.execute(G.walk(n,7n,part(0n),part(1n),part(2n),part(3n),part(4n)),G.Bind{7n,v,e},p)

def turn(+o: S.Value, +k: S.Value, +f: S.Value, +a: S.Value, +s: S.Value, +v: S.Value, more: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},v,S.member(o,13n)),
    S.choose(S.bind(S.apply(~S.index,S.member(o,0n),v),+g => test(g,k,f,a,s)),S.bit(True{}),more),S.bit(False{}))

def stepped(+n: Nat, +e: G.Env, +i: Nat, +p: S.Policy) ->
  {eval(1n+n,e,S.word(i),p) == turn(G.lookup(e,0n),G.lookup(e,1n),G.lookup(e,2n),G.lookup(e,4n),G.lookup(e,5n),S.word(i),
    S.bind(D.increment(p,i),+v => eval(n,G.Bind{7n,S.word(i),e},v,p))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def turned(inside: Bool, +row: List<&2,Nat>, +k: Nat, +f: Nat, +a: Nat, +s: Nat, +more: S.Value) ->
  {S.choose(S.bind(read(inside,row),+g => test(g,S.word(k),S.word(f),S.word(a),S.word(s))),S.bit(True{}),more) ==
   P.decide(inside,P.hit(Q.rule(),[k,f,a,s],row),more) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      %tested(row,k,f,a,s) : {S.choose(test(S.Good{S.Row{row}},S.word(k),S.word(f),S.word(a),S.word(s)),S.bit(True{}),more) == S.choose(_,S.bit(True{}),more) : S.Value}
      {==}

def sources(n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +k: Nat, +f: Nat, +a: Nat, +s: Nat, +i: Nat, +e: G.Env, +p: S.Policy,
            +e0: {G.lookup(e,0n) == owner(xs,limit) : S.Value}, +e1: {G.lookup(e,1n) == S.word(k) : S.Value},
            +e2: {G.lookup(e,2n) == S.word(f) : S.Value}, +e4: {G.lookup(e,4n) == S.word(a) : S.Value}, +e5: {G.lookup(e,5n) == S.word(s) : S.Value}) ->
  {eval(n,e,S.word(i),p) == P.find(Q.rule(),n,p,xs,limit,[k,f,a,s],i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +m:
      +less = S.bit(Cmp.is_lt(Z.compare(i,limit)))
      +inside = Nat.is_lt(i,S.rows(xs))
      +row = S.row_at(xs,i)
      +got = P.hit(Q.rule(),[k,f,a,s],row)
      +inc = D.increment(p,i)
      +env : G.Env = G.Bind{7n,S.word(i),e}
      +now = eval(1n+m,e,S.word(i),p)
      +more = S.bind(inc,+v => eval(m,env,v,p))
      %sources(m,xs,limit,k,f,a,s,D.next(i),env,p,e0,e1,e2,e4,e5) :
        {now == S.choose(less,P.decide(inside,got,S.seq(inc,_)),S.bit(False{})) : S.Value}
      %advanced(p,i,+v => eval(m,env,v,p)) : {now == S.choose(less,P.decide(inside,got,_),S.bit(False{})) : S.Value}
      %turned(inside,row,k,f,a,s,more) : {now == S.choose(less,_,S.bit(False{})) : S.Value}
      %e5 : {now == turn(owner(xs,limit),S.word(k),S.word(f),S.word(a),_,S.word(i),more) : S.Value}
      %e4 : {now == turn(owner(xs,limit),S.word(k),S.word(f),_,G.lookup(e,5n),S.word(i),more) : S.Value}
      %e2 : {now == turn(owner(xs,limit),S.word(k),_,G.lookup(e,4n),G.lookup(e,5n),S.word(i),more) : S.Value}
      %e1 : {now == turn(owner(xs,limit),_,G.lookup(e,2n),G.lookup(e,4n),G.lookup(e,5n),S.word(i),more) : S.Value}
      %e0 : {now == turn(_,G.lookup(e,1n),G.lookup(e,2n),G.lookup(e,4n),G.lookup(e,5n),S.word(i),more) : S.Value}
      stepped(m,e,i,p)

def begun(+xs: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +f: Nat, +r: Bool, +a: Nat, +s: Nat, +i: Bool, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,n,k,f,r,a,s,i),p) == S.choose(before(n,S.bits64(k),S.bits64(a)),owner(xs,n),
    S.choose(eval(1n+S.rows(xs),C.inputs(xs,n,k,f,r,a,s,i),S.word(0n),p),owner(xs,n),
      Q.edited(S.update(table(xs,n,S.bits64(k),S.bits64(f),S.bits64(a),S.bits64(s),flag(r),flag(i)),owner(xs,n),0n),p))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +n: Nat, +kk: Nat, +ff: Nat, +r: Bool, +aa: Nat, +ss: Nat, +i: Bool, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,n,kk,ff,r,aa,ss,i),p) == Q.result(xs,n,guard(kk,ff,r,aa,ss,i),p) : S.Value}:
  +k = S.bits64(kk)
  +f = S.bits64(ff)
  +a = S.bits64(aa)
  +s = S.bits64(ss)
  +g = guard(kk,ff,r,aa,ss,i)
  +old = owner(xs,n)
  +e = C.inputs(xs,n,kk,ff,r,aa,ss,i)
  +now = G.eval(C.tree(),e,p)
  +t = table(xs,n,k,f,a,s,flag(r),flag(i))
  +seen = eval(1n+S.rows(xs),e,S.word(0n),p)
  +go = Q.edited(S.update(t,old,0n),p)
  %stored(xs,n,k,f,a,s,r,i) :
    {now == Q.guarded(Q.absent(g,n),P.start(Q.rule(),xs,n,Q.key(g),p),old,Q.edited(S.update(_,old,0n),p)) : S.Value}
  %sources(1n+S.rows(xs),xs,n,k,f,a,s,0n,e,p,{==},{==},{==},{==},{==}) : {now == Q.guarded(Q.absent(g,n),_,old,go) : S.Value}
  %entered(n,k,a,old,S.choose(seen,old,go)) : {now == _ : S.Value}
  begun(xs,n,kk,ff,r,aa,ss,i,p)

def translation(+xs: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +f: Nat, +r: Bool, +a: Nat, +s: Nat, +i: Bool) ->
  {M.run(xs,n,k,f,r,a,s,i) == G.eval(C.tree(),C.inputs(xs,n,k,f,r,a,s,i),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,M.run(xs,n,k,f,r,a,s,i),Q.result(xs,n,guard(k,f,r,a,s,i),S.Exact{}),
    G.eval(C.tree(),C.inputs(xs,n,k,f,r,a,s,i),S.Exact{}),model(xs,n,k,f,r,a,s,i),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,n,k,f,r,a,s,i),S.Exact{}),Q.result(xs,n,guard(k,f,r,a,s,i),S.Exact{}),source(xs,n,k,f,r,a,s,i,S.Exact{})))
