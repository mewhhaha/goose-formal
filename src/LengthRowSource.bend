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
import ./LengthRow.bend as Q

def owner(+xs: List<&2,List<&2,Nat>>, +n: Nat) -> S.Value:
  Q.record(S.table(xs),n)

def read(inside: Bool, row: List<&2,Nat>) -> S.Value:
  S.within(inside,S.Good{S.Row{row}})

# The tests of one visited row in the order of the source.
def equal(+x: S.Value, +y: S.Value) -> S.Value:
  S.binary(S.Eq{},S.Exact{},x,y)

def all(+x: S.Value, +y: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},x,y)

def differs(+x: S.Value, +o: S.Value) -> S.Value:
  S.binary(S.Ne{},S.Exact{},S.binary(S.Ne{},S.Exact{},x,S.word(0n)),o)

def test(+r: S.Value, +a: S.Value, +f: S.Value, +b: S.Value, +g: S.Value, +o: S.Value, +s: S.Value) -> S.Value:
  all(S.invert(S.binary(S.Or{},S.Exact{},differs(S.member(r,6n),o),differs(S.member(r,7n),s))),
    S.binary(S.Or{},S.Exact{},
      all(all(all(equal(S.member(r,0n),a),equal(S.member(r,1n),f)),equal(S.member(r,3n),b)),equal(S.member(r,4n),g)),
      all(all(all(all(S.invert(o),equal(S.member(r,0n),b)),equal(S.member(r,1n),g)),equal(S.member(r,3n),a)),equal(S.member(r,4n),f))))

def four(+a: Bool, +b: Bool, +c: Bool, +d: Bool) ->
  {all(all(all(S.bit(a),S.bit(b)),S.bit(c)),S.bit(d)) == S.bit(Bool.and(a,Bool.and(b,Bool.and(c,d)))) : S.Value}:
  match a b c:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def five(+o: Bool, +a: Bool, +b: Bool, +c: Bool, +d: Bool) ->
  {all(all(all(all(S.invert(S.bit(o)),S.bit(a)),S.bit(b)),S.bit(c)),S.bit(d)) == S.bit(Bool.and(Bool.not(o),Bool.and(a,Bool.and(b,Bool.and(c,d))))) : S.Value}:
  match o:
    case True{}: {==}
    case False{}: four(a,b,c,d)

def differ(x: Bool, y: Bool) -> {S.binary(S.Ne{},S.Exact{},S.bit(x),S.bit(y)) == S.bit(Bool.pick(Bool,x,Bool.not(y),y)) : S.Value}:
  match x y:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def joined(x: Bool, y: Bool, u: Bool, v: Bool) ->
  {all(S.invert(S.binary(S.Or{},S.Exact{},S.bit(x),S.bit(y))),S.binary(S.Or{},S.Exact{},S.bit(u),S.bit(v))) ==
   S.bit(Bool.and(Bool.not(Bool.or(x,y)),Bool.or(u,v))) : S.Value}:
  match x y u:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def key(+a: Nat, +f: Nat, +b: Nat, +g: Nat, +o: Bool, +s: Bool) -> P.Rule:
  P.Related{a,f,b,g,o,s}

def tested(+row: List<&2,Nat>, +a: Nat, +f: Nat, +b: Nat, +g: Nat, +o: Bool, +s: Bool) ->
  {test(S.Good{S.Row{row}},S.word(a),S.word(f),S.word(b),S.word(g),S.bit(o),S.bit(s)) == S.bit(P.hit(key(a,f,b,g,o,s),[],row)) : S.Value}:
  +c0 = S.cell(row,0n)
  +c1 = S.cell(row,1n)
  +c3 = S.cell(row,3n)
  +c4 = S.cell(row,4n)
  +now = test(S.Good{S.Row{row}},S.word(a),S.word(f),S.word(b),S.word(g),S.bit(o),S.bit(s))
  +x = P.differs(S.cell(row,6n),o)
  +y = P.differs(S.cell(row,7n),s)
  +u = P.joins(row,a,f,b,g)
  +v = Bool.and(Bool.not(o),P.joins(row,b,g,a,f))
  +dx = differs(S.word(S.cell(row,6n)),S.bit(o))
  +dy = differs(S.word(S.cell(row,7n)),S.bit(s))
  +first = all(all(all(S.bit(Nat.is_eq(c0,a)),S.bit(Nat.is_eq(c1,f))),S.bit(Nat.is_eq(c3,b))),S.bit(Nat.is_eq(c4,g)))
  %joined(x,y,u,v) : {now == _ : S.Value}
  %differ(Nat.is_ne(S.cell(row,6n),0n),o) : {now == all(S.invert(S.binary(S.Or{},S.Exact{},_,S.bit(y))),S.binary(S.Or{},S.Exact{},S.bit(u),S.bit(v))) : S.Value}
  %differ(Nat.is_ne(S.cell(row,7n),0n),s) : {now == all(S.invert(S.binary(S.Or{},S.Exact{},dx,_)),S.binary(S.Or{},S.Exact{},S.bit(u),S.bit(v))) : S.Value}
  %four(Nat.is_eq(c0,a),Nat.is_eq(c1,f),Nat.is_eq(c3,b),Nat.is_eq(c4,g)) :
    {now == all(S.invert(S.binary(S.Or{},S.Exact{},dx,dy)),S.binary(S.Or{},S.Exact{},_,S.bit(v))) : S.Value}
  %five(o,Nat.is_eq(c0,b),Nat.is_eq(c1,g),Nat.is_eq(c3,a),Nat.is_eq(c4,f)) :
    {now == all(S.invert(S.binary(S.Or{},S.Exact{},dx,dy)),S.binary(S.Or{},S.Exact{},first,_)) : S.Value}
  {==}

def advanced(p: S.Policy, +i: Nat, f: @+v:S.Value -> S.Value) ->
  {S.bind(D.increment(p,i),f) == S.seq(D.increment(p,i),f(S.word(D.next(i)))) : S.Value}:
  match p:
    case S.Exact{}: Walk.strict(S.safe(S.Plus{},63n,i,1n),D.next(i),f)
    case S.Modulo{m}: {==}

# The model searches with all parameters of the function in scope.
def scan(n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +a: Nat, +f: Nat, +i: S.Value, +b: Nat, +g: Nat, +j: S.Value, +o: Bool, +s: Bool, +v: S.Value) -> S.Value:
  M.search(n,owner(xs,limit),S.word(a),S.word(f),i,S.word(b),S.word(g),j,S.bit(o),S.bit(s),v)

def visit(inside: Bool, +row: List<&2,Nat>, +a: Nat, +f: Nat, +b: Nat, +g: Nat, +o: Bool, +s: Bool, +more: S.Value) -> S.Value:
  S.bind(read(inside,row),+r => S.choose(test(r,S.word(a),S.word(f),S.word(b),S.word(g),S.bit(o),S.bit(s)),S.bit(True{}),more))

def visited(inside: Bool, +row: List<&2,Nat>, +a: Nat, +f: Nat, +b: Nat, +g: Nat, +o: Bool, +s: Bool, +more: S.Value) ->
  {visit(inside,row,a,f,b,g,o,s,more) == P.decide(inside,P.hit(key(a,f,b,g,o,s),[],row),more) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      %tested(row,a,f,b,g,o,s) : {visit(True{},row,a,f,b,g,o,s,more) == S.choose(_,S.bit(True{}),more) : S.Value}
      {==}

def opened(+n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +a: Nat, +f: Nat, +i: S.Value, +b: Nat, +g: Nat, +j: S.Value, +o: Bool, +s: Bool, +at: Nat) ->
  {scan(1n+n,xs,limit,a,f,i,b,g,j,o,s,S.word(at)) == S.choose(S.bit(Cmp.is_lt(Z.compare(at,limit))),
    visit(Nat.is_lt(at,S.rows(xs)),S.row_at(xs,at),a,f,b,g,o,s,S.bind(D.increment(S.Exact{},at),+v => scan(n,xs,limit,a,f,i,b,g,j,o,s,v))),S.bit(False{})) : S.Value}:
  {==}

def models(n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +a: Nat, +f: Nat, +i: S.Value, +b: Nat, +g: Nat, +j: S.Value, +o: Bool, +s: Bool, +at: Nat) ->
  {scan(n,xs,limit,a,f,i,b,g,j,o,s,S.word(at)) == P.find(key(a,f,b,g,o,s),n,S.Exact{},xs,limit,[],at) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +m:
      +less = S.bit(Cmp.is_lt(Z.compare(at,limit)))
      +inside = Nat.is_lt(at,S.rows(xs))
      +row = S.row_at(xs,at)
      +got = P.hit(key(a,f,b,g,o,s),[],row)
      +inc = D.increment(S.Exact{},at)
      +now = scan(1n+m,xs,limit,a,f,i,b,g,j,o,s,S.word(at))
      %models(m,xs,limit,a,f,i,b,g,j,o,s,D.next(at)) : {now == S.choose(less,P.decide(inside,got,S.seq(inc,_)),S.bit(False{})) : S.Value}
      %advanced(S.Exact{},at,+v => scan(m,xs,limit,a,f,i,b,g,j,o,s,v)) : {now == S.choose(less,P.decide(inside,got,_),S.bit(False{})) : S.Value}
      %visited(inside,row,a,f,b,g,o,s,S.bind(inc,+v => scan(m,xs,limit,a,f,i,b,g,j,o,s,v))) : {now == S.choose(less,_,S.bit(False{})) : S.Value}
      opened(m,xs,limit,a,f,i,b,g,j,o,s,at)

# The tests before the search.
def before(+a: Nat, +f: Nat, +b: Nat, +g: Nat) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(A.negative(a)),S.bit(A.negative(b))),all(S.bit(Nat.is_eq(a,b)),S.bit(Nat.is_eq(f,g))))

def entry(a: Bool, b: Bool, c: Bool, d: Bool) ->
  {S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b)),all(S.bit(c),S.bit(d))) ==
   S.bit(Bool.or(Bool.or(a,b),Bool.and(c,d))) : S.Value}:
  match a b c:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

# The written table for any value of the four stored flags.
def revise(+t: S.Value, +n: Nat, +c: Nat, +v: S.Value) -> S.Value:
  S.apply(~S.revise,t,S.apply(~S.pair,S.word(n),S.apply(~S.pair,S.word(c),v)))

def table(+xs: List<&2,List<&2,Nat>>, +n: Nat, +a: Nat, +f: Nat, +i: S.Value, +b: Nat, +g: Nat, +j: S.Value, +o: S.Value, +s: S.Value) -> S.Value:
  S.choose(S.bit(A.spare(n,S.rows(xs))),
    revise(revise(revise(revise(revise(revise(revise(revise(S.table(xs),n,0n,S.word(a)),n,1n,S.word(f)),n,2n,i),n,3n,S.word(b)),n,4n,S.word(g)),n,5n,j),n,6n,o),n,7n,s),
    S.apply(~S.push_row,S.table(xs),Push.cons(S.word(a),Push.cons(S.word(f),Push.cons(i,Push.cons(S.word(b),Push.cons(S.word(g),Push.cons(j,Push.cons(o,Push.cons(s,Push.empty()))))))))))

def flag(b: Bool) -> S.Value:
  S.choose(S.bit(b),S.word(1n),S.word(0n))

def one(b: Bool) -> {flag(b) == S.word(Q.flag(b)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def words(+xs: List<&2,List<&2,Nat>>, +n: Nat, +a: Nat, +f: Nat, +i: Nat, +b: Nat, +g: Nat, +j: Nat, +o: Nat, +s: Nat) ->
  {table(xs,n,a,f,S.word(i),b,g,S.word(j),S.word(o),S.word(s)) ==
   Q.store(A.spare(n,S.rows(xs)),R.revised([a,f,i,b,g,j,o,s],S.table(xs),n,0n),S.table(R.appended(xs,[a,f,i,b,g,j,o,s]))) : S.Value}:
  {==}

def stored(+xs: List<&2,List<&2,Nat>>, +n: Nat, +a: Nat, +f: Nat, +i: Bool, +b: Nat, +g: Nat, +j: Bool, +o: Bool, +s: Bool) ->
  {table(xs,n,a,f,flag(i),b,g,flag(j),flag(o),flag(s)) ==
   Q.store(A.spare(n,S.rows(xs)),R.revised(Q.cells(Q.Relation{a,f,i,b,g,j,o,s}),S.table(xs),n,0n),S.table(R.appended(xs,Q.cells(Q.Relation{a,f,i,b,g,j,o,s})))) : S.Value}:
  +end = Q.store(A.spare(n,S.rows(xs)),R.revised(Q.cells(Q.Relation{a,f,i,b,g,j,o,s}),S.table(xs),n,0n),S.table(R.appended(xs,Q.cells(Q.Relation{a,f,i,b,g,j,o,s}))))
  %Equal.sym(S.Value,flag(i),S.word(Q.flag(i)),one(i)) : {table(xs,n,a,f,_,b,g,flag(j),flag(o),flag(s)) == end : S.Value}
  %Equal.sym(S.Value,flag(j),S.word(Q.flag(j)),one(j)) : {table(xs,n,a,f,S.word(Q.flag(i)),b,g,_,flag(o),flag(s)) == end : S.Value}
  %Equal.sym(S.Value,flag(o),S.word(Q.flag(o)),one(o)) : {table(xs,n,a,f,S.word(Q.flag(i)),b,g,S.word(Q.flag(j)),_,flag(s)) == end : S.Value}
  %Equal.sym(S.Value,flag(s),S.word(Q.flag(s)),one(s)) : {table(xs,n,a,f,S.word(Q.flag(i)),b,g,S.word(Q.flag(j)),S.word(Q.flag(o)),_) == end : S.Value}
  words(xs,n,a,f,Q.flag(i),b,g,Q.flag(j),Q.flag(o),Q.flag(s))

def chained(+r: S.Value) -> {S.chain(r,+v => Q.count(v,S.Exact{})) == Q.edited(r,S.Exact{}) : S.Value}:
  match r:
    case S.Fault{}: {==}
    case S.Good{v}: {==}

def relation(+a: Nat, +f: Nat, +i: Bool, +b: Nat, +g: Nat, +j: Bool, +o: Bool, +s: Bool) -> Q.Relation:
  Q.Relation{S.bits64(a),S.bits64(f),i,S.bits64(b),S.bits64(g),j,o,s}

def ran(+xs: List<&2,List<&2,Nat>>, +n: Nat, +a: Nat, +f: Nat, +i: Bool, +b: Nat, +g: Nat, +j: Bool, +o: Bool, +s: Bool) ->
  {M.run(xs,n,a,f,i,b,g,j,o,s) == S.choose(before(S.bits64(a),S.bits64(f),S.bits64(b),S.bits64(g)),owner(xs,n),
    S.choose(scan(1n+S.rows(xs),xs,n,S.bits64(a),S.bits64(f),S.bit(i),S.bits64(b),S.bits64(g),S.bit(j),o,s,S.word(0n)),owner(xs,n),
      S.choose(S.bit(Q.full(n)),owner(xs,n),
        S.chain(S.update(table(xs,n,S.bits64(a),S.bits64(f),flag(i),S.bits64(b),S.bits64(g),flag(j),flag(o),flag(s)),owner(xs,n),4n),+v => Q.count(v,S.Exact{}))))) : S.Value}:
  {==}

def model(+xs: List<&2,List<&2,Nat>>, +n: Nat, +aa: Nat, +ff: Nat, +i: Bool, +bb: Nat, +gg: Nat, +j: Bool, +o: Bool, +s: Bool) ->
  {M.run(xs,n,aa,ff,i,bb,gg,j,o,s) == Q.result(xs,n,relation(aa,ff,i,bb,gg,j,o,s),S.Exact{}) : S.Value}:
  +a = S.bits64(aa)
  +f = S.bits64(ff)
  +b = S.bits64(bb)
  +g = S.bits64(gg)
  +l = relation(aa,ff,i,bb,gg,j,o,s)
  +old = owner(xs,n)
  +now = M.run(xs,n,aa,ff,i,bb,gg,j,o,s)
  +t = table(xs,n,a,f,flag(i),b,g,flag(j),flag(o),flag(s))
  +seen = scan(1n+S.rows(xs),xs,n,a,f,S.bit(i),b,g,S.bit(j),o,s,S.word(0n))
  +go = S.chain(S.update(t,old,4n),+v => Q.count(v,S.Exact{}))
  %stored(xs,n,a,f,i,b,g,j,o,s) :
    {now == Q.guarded(Q.void(l),P.start(Q.rule(l),xs,n,[],S.Exact{}),Q.full(n),old,Q.edited(S.update(_,old,4n),S.Exact{})) : S.Value}
  %models(1n+S.rows(xs),xs,n,a,f,S.bit(i),b,g,S.bit(j),o,s,0n) :
    {now == Q.guarded(Q.void(l),_,Q.full(n),old,Q.edited(S.update(t,old,4n),S.Exact{})) : S.Value}
  %chained(S.update(t,old,4n)) : {now == Q.guarded(Q.void(l),seen,Q.full(n),old,_) : S.Value}
  %entry(A.negative(a),A.negative(b),Nat.is_eq(a,b),Nat.is_eq(f,g)) : {now == S.choose(_,old,S.choose(seen,old,S.choose(S.bit(Q.full(n)),old,go))) : S.Value}
  ran(xs,n,aa,ff,i,bb,gg,j,o,s)

# The source keeps the index in slot 9 and borrows each row in slot 10.
def loop(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.If{_,_,G.If{G.Let{_,_,w},_,_}}}: w
    case _: G.Abort{}

def part(k: Nat) -> G.Expr:
  Walk.part(loop(C.tree()),k)

def eval(n: Nat, +e: G.Env, +v: S.Value, p: S.Policy) -> S.Value:
  G.execute(G.walk(n,9n,part(0n),part(1n),part(2n),part(3n),part(4n)),G.Bind{9n,v,e},p)

def turn(+r: S.Value, +a: S.Value, +f: S.Value, +b: S.Value, +g: S.Value, +o: S.Value, +s: S.Value, +v: S.Value, more: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},v,S.member(r,17n)),
    S.choose(S.bind(S.apply(~S.index,S.member(r,4n),v),+w => test(w,a,f,b,g,o,s)),S.bit(True{}),more),S.bit(False{}))

def stepped(+n: Nat, +e: G.Env, +i: Nat, +p: S.Policy) ->
  {eval(1n+n,e,S.word(i),p) == turn(G.lookup(e,0n),G.lookup(e,1n),G.lookup(e,2n),G.lookup(e,4n),G.lookup(e,5n),G.lookup(e,7n),G.lookup(e,8n),S.word(i),
    S.bind(D.increment(p,i),+v => eval(n,G.Bind{9n,S.word(i),e},v,p))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def turned(inside: Bool, +row: List<&2,Nat>, +a: Nat, +f: Nat, +b: Nat, +g: Nat, +o: Bool, +s: Bool, +more: S.Value) ->
  {S.choose(S.bind(read(inside,row),+w => test(w,S.word(a),S.word(f),S.word(b),S.word(g),S.bit(o),S.bit(s))),S.bit(True{}),more) ==
   P.decide(inside,P.hit(key(a,f,b,g,o,s),[],row),more) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      %tested(row,a,f,b,g,o,s) : {S.choose(test(S.Good{S.Row{row}},S.word(a),S.word(f),S.word(b),S.word(g),S.bit(o),S.bit(s)),S.bit(True{}),more) == S.choose(_,S.bit(True{}),more) : S.Value}
      {==}

def sources(n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +a: Nat, +f: Nat, +b: Nat, +g: Nat, +o: Bool, +s: Bool, +i: Nat, +e: G.Env, +p: S.Policy,
            +e0: {G.lookup(e,0n) == owner(xs,limit) : S.Value}, +e1: {G.lookup(e,1n) == S.word(a) : S.Value},
            +e2: {G.lookup(e,2n) == S.word(f) : S.Value}, +e4: {G.lookup(e,4n) == S.word(b) : S.Value}, +e5: {G.lookup(e,5n) == S.word(g) : S.Value},
            +e7: {G.lookup(e,7n) == S.bit(o) : S.Value}, +e8: {G.lookup(e,8n) == S.bit(s) : S.Value}) ->
  {eval(n,e,S.word(i),p) == P.find(key(a,f,b,g,o,s),n,p,xs,limit,[],i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +m:
      +less = S.bit(Cmp.is_lt(Z.compare(i,limit)))
      +inside = Nat.is_lt(i,S.rows(xs))
      +row = S.row_at(xs,i)
      +got = P.hit(key(a,f,b,g,o,s),[],row)
      +inc = D.increment(p,i)
      +env : G.Env = G.Bind{9n,S.word(i),e}
      +now = eval(1n+m,e,S.word(i),p)
      +more = S.bind(inc,+v => eval(m,env,v,p))
      %sources(m,xs,limit,a,f,b,g,o,s,D.next(i),env,p,e0,e1,e2,e4,e5,e7,e8) :
        {now == S.choose(less,P.decide(inside,got,S.seq(inc,_)),S.bit(False{})) : S.Value}
      %advanced(p,i,+v => eval(m,env,v,p)) : {now == S.choose(less,P.decide(inside,got,_),S.bit(False{})) : S.Value}
      %turned(inside,row,a,f,b,g,o,s,more) : {now == S.choose(less,_,S.bit(False{})) : S.Value}
      %e8 : {now == turn(owner(xs,limit),S.word(a),S.word(f),S.word(b),S.word(g),S.bit(o),_,S.word(i),more) : S.Value}
      %e7 : {now == turn(owner(xs,limit),S.word(a),S.word(f),S.word(b),S.word(g),_,G.lookup(e,8n),S.word(i),more) : S.Value}
      %e5 : {now == turn(owner(xs,limit),S.word(a),S.word(f),S.word(b),_,G.lookup(e,7n),G.lookup(e,8n),S.word(i),more) : S.Value}
      %e4 : {now == turn(owner(xs,limit),S.word(a),S.word(f),_,G.lookup(e,5n),G.lookup(e,7n),G.lookup(e,8n),S.word(i),more) : S.Value}
      %e2 : {now == turn(owner(xs,limit),S.word(a),_,G.lookup(e,4n),G.lookup(e,5n),G.lookup(e,7n),G.lookup(e,8n),S.word(i),more) : S.Value}
      %e1 : {now == turn(owner(xs,limit),_,G.lookup(e,2n),G.lookup(e,4n),G.lookup(e,5n),G.lookup(e,7n),G.lookup(e,8n),S.word(i),more) : S.Value}
      %e0 : {now == turn(_,G.lookup(e,1n),G.lookup(e,2n),G.lookup(e,4n),G.lookup(e,5n),G.lookup(e,7n),G.lookup(e,8n),S.word(i),more) : S.Value}
      stepped(m,e,i,p)

def begun(+xs: List<&2,List<&2,Nat>>, +n: Nat, +a: Nat, +f: Nat, +i: Bool, +b: Nat, +g: Nat, +j: Bool, +o: Bool, +s: Bool, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,n,a,f,i,b,g,j,o,s),p) == S.choose(before(S.bits64(a),S.bits64(f),S.bits64(b),S.bits64(g)),owner(xs,n),
    S.choose(eval(1n+S.rows(xs),C.inputs(xs,n,a,f,i,b,g,j,o,s),S.word(0n),p),owner(xs,n),S.choose(S.bit(Q.full(n)),owner(xs,n),
      Q.edited(S.update(table(xs,n,S.bits64(a),S.bits64(f),flag(i),S.bits64(b),S.bits64(g),flag(j),flag(o),flag(s)),owner(xs,n),4n),p)))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +n: Nat, +aa: Nat, +ff: Nat, +i: Bool, +bb: Nat, +gg: Nat, +j: Bool, +o: Bool, +s: Bool, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,n,aa,ff,i,bb,gg,j,o,s),p) == Q.result(xs,n,relation(aa,ff,i,bb,gg,j,o,s),p) : S.Value}:
  +a = S.bits64(aa)
  +f = S.bits64(ff)
  +b = S.bits64(bb)
  +g = S.bits64(gg)
  +l = relation(aa,ff,i,bb,gg,j,o,s)
  +old = owner(xs,n)
  +e = C.inputs(xs,n,aa,ff,i,bb,gg,j,o,s)
  +now = G.eval(C.tree(),e,p)
  +t = table(xs,n,a,f,flag(i),b,g,flag(j),flag(o),flag(s))
  +seen = eval(1n+S.rows(xs),e,S.word(0n),p)
  +go = Q.edited(S.update(t,old,4n),p)
  %stored(xs,n,a,f,i,b,g,j,o,s) :
    {now == Q.guarded(Q.void(l),P.start(Q.rule(l),xs,n,[],p),Q.full(n),old,Q.edited(S.update(_,old,4n),p)) : S.Value}
  %sources(1n+S.rows(xs),xs,n,a,f,b,g,o,s,0n,e,p,{==},{==},{==},{==},{==},{==},{==}) : {now == Q.guarded(Q.void(l),_,Q.full(n),old,go) : S.Value}
  %entry(A.negative(a),A.negative(b),Nat.is_eq(a,b),Nat.is_eq(f,g)) : {now == S.choose(_,old,S.choose(seen,old,S.choose(S.bit(Q.full(n)),old,go))) : S.Value}
  begun(xs,n,aa,ff,i,bb,gg,j,o,s,p)

def translation(+xs: List<&2,List<&2,Nat>>, +n: Nat, +a: Nat, +f: Nat, +i: Bool, +b: Nat, +g: Nat, +j: Bool, +o: Bool, +s: Bool) ->
  {M.run(xs,n,a,f,i,b,g,j,o,s) == G.eval(C.tree(),C.inputs(xs,n,a,f,i,b,g,j,o,s),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,M.run(xs,n,a,f,i,b,g,j,o,s),Q.result(xs,n,relation(a,f,i,b,g,j,o,s),S.Exact{}),
    G.eval(C.tree(),C.inputs(xs,n,a,f,i,b,g,j,o,s),S.Exact{}),model(xs,n,a,f,i,b,g,j,o,s),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,n,a,f,i,b,g,j,o,s),S.Exact{}),Q.result(xs,n,relation(a,f,i,b,g,j,o,s),S.Exact{}),source(xs,n,a,f,i,b,g,j,o,s,S.Exact{})))
