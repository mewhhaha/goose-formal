import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./RowRange.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./ConstantBound.bend as A

# The model and the source agree on one fold for any table.
def owner(xs: List<&2,List<&2,Nat>>, limit: Nat) -> S.Value:
  S.put(0n,S.table(xs),S.put(13n,S.word(limit),S.blank()))

def shown(best: Maybe<&2,Nat>) -> S.Value:
  S.Good{A.answer(best)}

# Keep the width symbolic. The rank test must stay unevaluated.
def small(+k: Nat, +s: Nat, +one: Nat, a: {Z.high(k,s) == False{} : Bool}, b: {Z.high(k,one) == False{} : Bool}) ->
  {S.nonzero(S.Minus{},k,s,one) == True{} : Bool}:
  +t = S.test(S.Minus{},k,S.rank(k,s),S.rank(k,one))
  %Equal.sym(Bool,Z.high(k,s),False{},a) : {Bool.or(Bool.not(Bool.or(_,Z.high(k,one))),t) == True{} : Bool}
  %Equal.sym(Bool,Z.high(k,one),False{},b) : {Bool.or(Bool.not(Bool.or(False{},_)),t) == True{} : Bool}
  {==}

def signless(high: Bool, +n: Nat, ok: {Cmp.is_gt(Z.order(high,False{},n,0n)) == True{} : Bool}) -> {high == False{} : Bool}:
  match high:
    case False{}: {==}
    case True{}: Equal.sym(Bool,False{},True{},ok)

def passed(p: S.Policy, +safe: Bool, +out: Nat, ok: {safe == True{} : Bool}) -> {S.decide(False{},p,safe,out) == S.word(out) : S.Value}:
  match p:
    case S.Modulo{m}: {==}
    case S.Exact{}: %Equal.sym(Bool,safe,True{},ok) : {S.checked(_,out) == S.word(out) : S.Value} {==}

def zero(high: Bool, ok: {Cmp.is_gt(Z.order(high,False{},0n,0n)) == True{} : Bool}) -> Empty:
  match high:
    case False{}: %ok : Bool.pick(Type,_,Empty,Unit) Unit{}
    case True{}: %ok : Bool.pick(Type,_,Empty,Unit) Unit{}

def lowered(+k: Nat, s: Nat, +one: Nat, b: {Z.high(k,1n+one) == False{} : Bool}, ok: {Cmp.is_gt(Z.order(Z.high(k,s),False{},s,0n)) == True{} : Bool}) ->
  {S.safe(S.Minus{},k,s,1n+one) == True{} : Bool}:
  match s:
    case 0n: Empty.absurd({S.safe(S.Minus{},k,0n,1n+one) == True{} : Bool},zero(Z.high(k,0n),ok))
    case 1n+ +j: small(k,1n+j,1n+one,signless(Z.high(k,1n+j),1n+j,ok),b)

# A positive size has a predecessor under both policies.
def previous(+s: Nat, +p: S.Policy, ok: {Cmp.is_gt(Z.compare(s,0n)) == True{} : Bool}) ->
  {S.calculate(S.Minus{},False{},p,S.word(s),S.word(1n)) == S.word(S.difference(64n,s,1n)) : S.Value}:
  passed(p,S.safe(S.Minus{},63n,s,1n),S.difference(64n,s,1n),lowered(63n,s,0n,{==},ok))

def smaller(v: S.Value, +old: S.Value) -> S.Value:
  +v = v
  S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},old,S.word(0n)),S.binary(S.SignedLt{},S.Exact{},v,old)),v,old)

def picked(low: Cmp, less: Cmp, +u: Nat, +b: Nat) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(low)),S.bit(Cmp.is_lt(less))),S.word(u),S.word(b)) ==
   shown(Bool.pick(Maybe<&2,Nat>,Bool.or(Cmp.is_lt(low),Cmp.is_lt(less)),Some{u},Some{b})) : S.Value}:
  match low less:
    case LT{} _: {==}
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def least(best: Maybe<&2,Nat>, +u: Nat) -> {smaller(S.word(u),shown(best)) == shown(A.least(u,best)) : S.Value}:
  match best:
    case None{}: {==}
    case Some{+b}: picked(Z.compare(b,0n),Z.compare(u,b),u,b)

# The new accumulator for one row. The size is read again after its test.
def step(eq: Bool, field: Cmp, array: Bool, size: Cmp, lower: S.Value, +old: S.Value) -> S.Value:
  S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(eq),S.bit(Cmp.is_lt(field))),S.bit(array)),
    S.bit(Cmp.is_gt(size))),S.bind(lower,+v => smaller(v,old)),old)

def stepped(eq: Bool, field: Cmp, array: Bool, size: Cmp, +lower: S.Value, +u: Nat, +best: Maybe<&2,Nat>,
            ok: {Cmp.is_gt(size) == True{} : Bool} -> {lower == S.word(u) : S.Value}) ->
  {step(eq,field,array,size,lower,shown(best)) == shown(Bool.pick(Maybe<&2,Nat>,
     Bool.and(Bool.and(Bool.and(eq,Cmp.is_lt(field)),array),Cmp.is_gt(size)),A.least(u,best),best)) : S.Value}:
  match eq field array size:
    case False{} _ _ _: {==}
    case True{} EQ{} _ _: {==}
    case True{} GT{} _ _: {==}
    case True{} LT{} False{} _: {==}
    case True{} LT{} True{} LT{}: {==}
    case True{} LT{} True{} EQ{}: {==}
    case True{} LT{} True{} GT{}:
      %Equal.sym(S.Value,lower,S.word(u),ok({==})) :
        {step(True{},LT{},True{},GT{},_,shown(best)) == shown(A.least(u,best)) : S.Value}
      least(best,u)

def folded(+x: Nat, +row: List<&2,Nat>, +best: Maybe<&2,Nat>, +p: S.Policy) -> S.Value:
  step(Nat.is_eq(S.cell(row,0n),x),Z.compare(S.cell(row,1n),0n),S.negative_equal(1n,S.cell(row,3n)),Z.compare(S.cell(row,4n),0n),
    S.calculate(S.Minus{},False{},p,S.word(S.cell(row,4n)),S.word(1n)),shown(best))

def updated(+x: Nat, +row: List<&2,Nat>, +best: Maybe<&2,Nat>, +p: S.Policy) ->
  {folded(x,row,best,p) == shown(A.update(x,row,best)) : S.Value}:
  stepped(Nat.is_eq(S.cell(row,0n),x),Z.compare(S.cell(row,1n),0n),S.negative_equal(1n,S.cell(row,3n)),Z.compare(S.cell(row,4n),0n),
    S.calculate(S.Minus{},False{},p,S.word(S.cell(row,4n)),S.word(1n)),A.bound(row),best,+ok => previous(S.cell(row,4n),p,ok))

# The same step over a row that may be absent.
def raw(+g: S.Value, x: S.Value, +old: S.Value, p: S.Policy) -> S.Value:
  S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},
      S.binary(S.Eq{},S.Exact{},S.member(g,0n),x),S.binary(S.SignedLt{},S.Exact{},S.member(g,1n),S.word(0n))),
      S.binary(S.Eq{},S.Exact{},S.member(g,3n),S.boundary(True{},1n))),S.binary(S.SignedGt{},S.Exact{},S.member(g,4n),S.word(0n))),
    S.bind(S.calculate(S.Minus{},False{},p,S.member(g,4n),S.word(1n)),+v => smaller(v,old)),old)

def read(inside: Bool, row: List<&2,Nat>) -> S.Value:
  S.within(inside,S.Good{S.Row{row}})

# The model reads the row, then the new accumulator, then the next index.
def visit(inside: Bool, +x: Nat, +row: List<&2,Nat>, +best: Maybe<&2,Nat>, +i: Nat, +k: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat) -> S.Value:
  S.bind(read(inside,row),+g => S.bind(raw(g,S.word(x),shown(best),S.Exact{}),
    +v => S.bind(D.increment(S.Exact{},i),+j => M.scan(k,owner(xs,limit),S.word(x),v,j))))

def opened(+k: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat, best: Maybe<&2,Nat>) ->
  {M.scan(1n+k,owner(xs,limit),S.word(x),shown(best),S.word(i)) == S.choose(S.bit(Cmp.is_lt(Z.compare(i,limit))),
    visit(Nat.is_lt(i,S.rows(xs)),x,S.row_at(xs,i),best,i,k,xs,limit),shown(best)) : S.Value}: {==}

def strict(ok: Bool, +n: Nat, f: @+v:S.Value -> S.Value) -> {S.bind(S.checked(ok,n),f) == S.seq(S.checked(ok,n),f(S.word(n))) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def advanced(p: S.Policy, +i: Nat, f: @+v:S.Value -> S.Value) ->
  {S.bind(D.increment(p,i),f) == S.seq(D.increment(p,i),f(S.word(D.next(i)))) : S.Value}:
  match p:
    case S.Exact{}: strict(S.safe(S.Plus{},63n,i,1n),D.next(i),f)
    case S.Modulo{m}: {==}

def visited(inside: Bool, +x: Nat, +row: List<&2,Nat>, +best: Maybe<&2,Nat>, +i: Nat, +k: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +out: S.Value,
            ok: {M.scan(k,owner(xs,limit),S.word(x),shown(A.update(x,row,best)),S.word(D.next(i))) == out : S.Value}) ->
  {visit(inside,x,row,best,i,k,xs,limit) == S.within(inside,S.seq(D.increment(S.Exact{},i),out)) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +new = shown(A.update(x,row,best))
      %ok : {visit(True{},x,row,best,i,k,xs,limit) == S.seq(D.increment(S.Exact{},i),_) : S.Value}
      %advanced(S.Exact{},i,+j => M.scan(k,owner(xs,limit),S.word(x),new,j)) : {visit(True{},x,row,best,i,k,xs,limit) == _ : S.Value}
      %Equal.sym(S.Value,folded(x,row,best,S.Exact{}),new,updated(x,row,best,S.Exact{})) :
        {S.bind(_,+v => S.bind(D.increment(S.Exact{},i),+j => M.scan(k,owner(xs,limit),S.word(x),v,j))) ==
         S.bind(D.increment(S.Exact{},i),+j => M.scan(k,owner(xs,limit),S.word(x),new,j)) : S.Value}
      {==}

def models(n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat, +best: Maybe<&2,Nat>) ->
  {M.scan(n,owner(xs,limit),S.word(x),shown(best),S.word(i)) == A.fold(n,S.Exact{},xs,limit,x,i,best) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +row = S.row_at(xs,i)
      %visited(Nat.is_lt(i,S.rows(xs)),x,row,best,i,k,xs,limit,A.fold(k,S.Exact{},xs,limit,x,D.next(i),A.update(x,row,best)),
          models(k,xs,limit,x,D.next(i),A.update(x,row,best))) :
        {M.scan(1n+k,owner(xs,limit),S.word(x),shown(best),S.word(i)) == S.choose(S.bit(Cmp.is_lt(Z.compare(i,limit))),_,shown(best)) : S.Value}
      opened(k,xs,limit,x,i,best)

def entry(low: Cmp, zero: Bool, +none: S.Value, +go: S.Value) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(low)),S.bit(zero)),none,go) == S.choose(S.bit(Bool.or(Cmp.is_lt(low),zero)),none,go) : S.Value}:
  match low zero:
    case LT{} _: {==}
    case EQ{} True{}: {==}
    case EQ{} False{}: {==}
    case GT{} True{}: {==}
    case GT{} False{}: {==}

def model(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat) -> {M.run(xs,limit,key) == A.result(S.Exact{},xs,limit,S.bits64(key)) : S.Value}:
  +x = S.bits64(key)
  +go = M.scan(1n+S.rows(xs),owner(xs,limit),S.word(x),shown(None{}),S.word(0n))
  %models(1n+S.rows(xs),xs,limit,x,0n,None{}) : {M.run(xs,limit,key) == S.choose(S.bit(A.absent(x,limit)),S.boundary(True{},0n),_) : S.Value}
  %entry(Z.compare(x,0n),Nat.is_eq(limit,0n),S.boundary(True{},0n),go) : {M.run(xs,limit,key) == _ : S.Value}
  {==}

# The source keeps the index and the accumulator in one private pair.
def part(t: G.Expr, k: Nat) -> G.Expr:
  match t:
    case G.Block{G.If{low,none,G.Let{slot,seed,G.Walk{r,t,s,test,stop,found,step,finish}}}}:
      match k:
        case 0n: test
        case 1n: stop
        case 2n: found
        case 3n: step
        case _: finish
    case _: G.Abort{}

def walk(n: Nat) -> G.Expr:
  G.walk(n,3n,part(C.tree(),0n),part(C.tree(),1n),part(C.tree(),2n),part(C.tree(),3n),part(C.tree(),4n))

def pair(i: Nat, best: Maybe<&2,Nat>) -> S.Value:
  S.Good{S.Pair{S.Word{i},A.answer(best)}}

def body(+r: S.Value, +w: S.Value, +v: S.Value, p: S.Policy) -> S.Value:
  G.execute(part(C.tree(),3n),G.Bind{3n,v,G.Bind{1n,w,G.Bind{0n,r,G.EmptyEnv{}}}},p)

def hop(+e: G.Env, +i: Nat, +best: Maybe<&2,Nat>, +p: S.Policy, more: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(i),S.member(G.lookup(e,0n),13n)),more,shown(best))

def skip(+n: Nat, +e: G.Env, +i: Nat, +best: Maybe<&2,Nat>, +p: S.Policy) ->
  {G.execute(walk(1n+n),G.Bind{3n,pair(i,best),e},p) == hop(e,i,best,p,
    S.bind(body(G.lookup(e,0n),G.lookup(e,1n),pair(i,best),p),+v => G.execute(walk(n),G.Bind{3n,v,G.Bind{3n,pair(i,best),e}},p))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def turned(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat, +best: Maybe<&2,Nat>, +p: S.Policy) ->
  {body(owner(xs,limit),S.word(x),pair(i,best),p) == S.bind(read(Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i)),
    +g => S.apply(~S.pair,D.increment(p,i),raw(g,S.word(x),shown(best),p))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def checked(ok: Bool, +n: Nat, +a: S.Atom, f: @+v:S.Value -> S.Value) ->
  {S.bind(S.apply(~S.pair,S.checked(ok,n),S.Good{a}),f) == S.seq(S.checked(ok,n),f(S.Good{S.Pair{S.Word{n},a}})) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def joined(p: S.Policy, +i: Nat, +a: S.Atom, f: @+v:S.Value -> S.Value) ->
  {S.bind(S.apply(~S.pair,D.increment(p,i),S.Good{a}),f) == S.seq(D.increment(p,i),f(S.Good{S.Pair{S.Word{D.next(i)},a}})) : S.Value}:
  match p:
    case S.Exact{}: checked(S.safe(S.Plus{},63n,i,1n),D.next(i),a,f)
    case S.Modulo{m}: {==}

def paired(inside: Bool, +x: Nat, +row: List<&2,Nat>, +best: Maybe<&2,Nat>, +i: Nat, +p: S.Policy, f: @+v:S.Value -> S.Value) ->
  {S.bind(S.bind(read(inside,row),+g => S.apply(~S.pair,D.increment(p,i),raw(g,S.word(x),shown(best),p))),f) ==
   S.within(inside,S.seq(D.increment(p,i),f(pair(D.next(i),A.update(x,row,best))))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +new = A.answer(A.update(x,row,best))
      %Equal.sym(S.Value,folded(x,row,best,p),S.Good{new},updated(x,row,best,p)) :
        {S.bind(S.apply(~S.pair,D.increment(p,i),_),f) == S.seq(D.increment(p,i),f(S.Good{S.Pair{S.Word{D.next(i)},new}})) : S.Value}
      joined(p,i,new,f)

def sources(n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat, +best: Maybe<&2,Nat>, +e: G.Env, +p: S.Policy,
            +a: {G.lookup(e,0n) == owner(xs,limit) : S.Value}, +b: {G.lookup(e,1n) == S.word(x) : S.Value}) ->
  {G.execute(walk(n),G.Bind{3n,pair(i,best),e},p) == A.fold(n,p,xs,limit,x,i,best) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +row = S.row_at(xs,i)
      +inside = Nat.is_lt(i,S.rows(xs))
      +new = A.update(x,row,best)
      +env : G.Env = G.Bind{3n,pair(i,best),e}
      +code = G.execute(walk(1n+k),env,p)
      +less = S.bit(Cmp.is_lt(Z.compare(i,limit)))
      %sources(k,xs,limit,x,D.next(i),new,env,p,a,b) :
        {code == S.choose(less,S.within(inside,S.seq(D.increment(p,i),_)),shown(best)) : S.Value}
      %paired(inside,x,row,best,i,p,+v => G.execute(walk(k),G.Bind{3n,v,env},p)) : {code == S.choose(less,_,shown(best)) : S.Value}
      %turned(xs,limit,x,i,best,p) : {code == S.choose(less,S.bind(_,+v => G.execute(walk(k),G.Bind{3n,v,env},p)),shown(best)) : S.Value}
      %b : {code == S.choose(less,S.bind(body(owner(xs,limit),_,pair(i,best),p),+v => G.execute(walk(k),G.Bind{3n,v,env},p)),shown(best)) : S.Value}
      %a : {code == S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(i),S.member(_,13n)),
        S.bind(body(_,G.lookup(e,1n),pair(i,best),p),+v => G.execute(walk(k),G.Bind{3n,v,env},p)),shown(best)) : S.Value}
      skip(k,e,i,best,p)

def begun(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,limit,key),p) == S.choose(S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(Z.compare(S.bits64(key),0n))),
    S.bit(Nat.is_eq(limit,0n))),S.boundary(True{},0n),G.execute(walk(1n+S.rows(xs)),G.Bind{3n,pair(0n,None{}),C.inputs(xs,limit,key)},p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,limit,key),p) == A.result(p,xs,limit,S.bits64(key)) : S.Value}:
  +x = S.bits64(key)
  +code = G.eval(C.tree(),C.inputs(xs,limit,key),p)
  +go = G.execute(walk(1n+S.rows(xs)),G.Bind{3n,pair(0n,None{}),C.inputs(xs,limit,key)},p)
  %sources(1n+S.rows(xs),xs,limit,x,0n,None{},C.inputs(xs,limit,key),p,{==},{==}) :
    {code == S.choose(S.bit(A.absent(x,limit)),S.boundary(True{},0n),_) : S.Value}
  %entry(Z.compare(x,0n),Nat.is_eq(limit,0n),S.boundary(True{},0n),go) : {code == _ : S.Value}
  begun(xs,limit,key,p)
