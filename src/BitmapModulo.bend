import Base
import ./BitmapWrap.bend as R
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./VisitAgreement.bend as V

# Pick the two projected field ordinals from the captured input record.
# The one-step reduction below must still agree with both actual loads.
def field(summary: Bool,record: S.Value) -> Nat:
  match record:
    case S.Good{S.Field{a,_,S.Field{b,_,_}}}: Bool.pick(Nat,summary,b,a)
    case _: 0n

def owner(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  G.lookup(C.inputs(xs,ys,0n),0n)

def table(record: S.Value,summary: Bool) -> S.Value:
  S.member(record,field(summary,owner([],[])))

def load(t: S.Value,i: Nat) -> S.Value:
  S.apply(~S.column,t,S.apply(~S.pair,S.word(i),S.word(0n)))

def result(m: Nat,i: Nat,x: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},S.Modulo{m},S.word(B.low(64n,B.shift(6n,i))),S.ctz64(x))

# Only the group and its current summary word change at the back edge.
def frame(env: G.Env,g: Nat,v: S.Value) -> G.Env:
  G.Bind{7n,v,G.Bind{6n,S.word(g),env}}

def round(m: Nat,+record: S.Value,+g: Nat,+v: Nat,more: @+x:S.Value -> S.Value) -> S.Value:
  +i = R.found(g,v)
  +j = R.next(g)
  +t = table(record,True{})
  S.choose(S.bit(Nat.is_ne(v,0n)),result(m,i,load(table(record,False{}),i)),
    S.choose(S.binary(S.SignedGe{},S.Exact{},S.word(j),S.length(t)),R.miss(),S.bind(load(t,j),more)))

def one(+k: Nat,+bound: Nat,+env: G.Env,+g: Nat,+v: Nat,+m: Nat,+record: S.Value,
        same: {G.lookup(env,0n) == record : S.Value}) ->
  {G.execute(V.loop(1n+k,bound),frame(env,g,S.word(v)),S.Modulo{m}) ==
   round(m,record,g,v,+x => G.execute(V.loop(k,bound),frame(frame(env,g,S.word(v)),R.next(g),x),S.Modulo{m})) : S.Value}:
  +e = frame(env,g,S.word(v))
  %same :
    {G.execute(V.loop(1n+k,bound),e,S.Modulo{m}) ==
     round(m,_,g,v,+x => G.execute(V.loop(k,bound),frame(e,R.next(g),x),S.Modulo{m})) : S.Value}
  {==}

# Each load checks its own unsigned bound, including the indirect one.
def step(m: Nat,+inside: Bool,+available: Bool,+test: Bool,+done: Bool,+i: Nat,+x: Nat,+y: Nat,
         more: @+v:S.Value -> S.Value,+out: S.Value,ih: {more(S.word(y)) == out : S.Value}) ->
  {S.choose(S.bit(test),result(m,i,S.within(inside,S.word(x))),
      S.choose(S.bit(done),R.miss(),S.bind(S.within(available,S.word(y)),more))) ==
   S.choose(S.bit(test),S.within(inside,S.word(R.found(i,x))),
      S.choose(S.bit(done),R.miss(),S.within(available,out))) : S.Value}:
  match inside available test done:
    case True{} _ True{} _: {==}
    case False{} _ True{} _: {==}
    case _ _ False{} True{}: {==}
    case _ False{} False{} False{}: {==}
    case _ True{} False{} False{}: ih

# Induct on the supplied expansion depth. At depth zero both versions
# fault. Every visit either returns or runs the smaller expansion with
# the same receiver and a freshly loaded summary word.
def walk(n: Nat,+bound: Nat,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +g: Nat,+v: Nat,+m: Nat,+same: {G.lookup(env,0n) == owner(xs,ys) : S.Value}) ->
  {G.execute(V.loop(n,bound),frame(env,g,S.word(v)),S.Modulo{m}) == R.walk(n,xs,ys,g,v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n++k:
      +e = frame(env,g,S.word(v))
      +i = R.found(g,v)
      +j = R.next(g)
      +y = R.word(ys,j)
      +lhs = G.execute(V.loop(1n+k,bound),e,S.Modulo{m})
      +body = round(m,owner(xs,ys),g,v,+x => G.execute(V.loop(k,bound),frame(e,j,x),S.Modulo{m}))
      %Equal.sym(S.Value,lhs,body,one(k,bound,env,g,v,m,owner(xs,ys),same)) :
        {_ == R.walk(1n+k,xs,ys,g,v) : S.Value}
      step(m,Nat.is_lt(i,S.rows(xs)),Nat.is_lt(j,S.rows(ys)),Nat.is_ne(v,0n),Cmp.is_ge(Z.compare(j,S.rows(ys))),
        i,R.word(xs,i),y,+x => G.execute(V.loop(k,bound),frame(e,j,x),S.Modulo{m}),R.walk(k,xs,ys,j,y),
        walk(k,bound,e,xs,ys,j,y,m,same))

# Both first loads are masked. Preserve faulting loads before passing
# their values to the next binding, even if the next test would exit.
def masked(inside: Bool,x: Nat,i: Nat) -> S.Value:
  +shift = B.low(6n,B.masked(64n,i,63n))
  S.binary(S.BitAnd{64n},S.Exact{},S.within(inside,S.word(x)),S.word(B.boundary(True{},shift)))

def before(m: Nat,end: Bool,inside: Bool,done: Bool,available: Bool,cell: Nat,+w: Nat,x: Nat,y: Nat,
           more: @+bits:S.Value -> @+word:S.Value -> S.Value) -> S.Value:
  S.choose(S.bit(end),R.miss(),S.bind(masked(inside,x,cell),+bits =>
    S.choose(S.binary(S.Ne{},S.Exact{},bits,S.word(0n)),result(m,w,bits),
      S.choose(S.bit(done),R.miss(),S.bind(masked(available,y,R.next(w)),more(bits))))))

def initial(+env: G.Env,cell: Nat,+w: Nat,bits: S.Value) -> G.Env:
  G.Bind{3n,S.word(R.next(w)),G.Bind{5n,bits,G.Bind{4n,S.boundary(True{},0n),
    G.Bind{4n,S.word(0n),G.Bind{3n,S.word(w),G.Bind{2n,S.word(cell),env}}}}}}

def enter(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+after: Nat,+m: Nat) -> S.Value:
  +cell = R.next(S.bits64(after))
  +w = S.signed_shift(cell,6n)
  +g = S.signed_shift(R.next(w),6n)
  +size = S.rows(xs)
  +groups = S.rows(ys)
  +bound : Nat = 1n+groups
  +env = C.inputs(xs,ys,after)
  before(m,Cmp.is_ge(Z.compare(w,size)),Nat.is_lt(w,size),Cmp.is_ge(Z.compare(g,groups)),Nat.is_lt(g,groups),
    cell,w,R.word(xs,w),R.word(ys,g),
    +bits => +word => G.execute(V.loop(bound,bound),frame(initial(env,cell,w,bits),g,word),S.Modulo{m}))

def evaluated(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+after: Nat,+m: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,ys,after),S.Modulo{m}) == enter(xs,ys,after,m) : S.Value}:
  {==}

def prefix(m: Nat,+end: Bool,+inside: Bool,+done: Bool,+available: Bool,+cell: Nat,+w: Nat,+x: Nat,+y: Nat,
           more: @+bits:S.Value -> @+word:S.Value -> S.Value,+out: S.Value,
           ih: {more(S.word(R.mask(x,cell)),S.word(R.mask(y,R.next(w)))) == out : S.Value}) ->
  {before(m,end,inside,done,available,cell,w,x,y,more) ==
   S.choose(S.bit(end),R.miss(),S.within(inside,
     S.choose(S.bit(Nat.is_ne(R.mask(x,cell),0n)),S.word(R.found(w,R.mask(x,cell))),
       S.choose(S.bit(done),R.miss(),S.within(available,out))))) : S.Value}:
  match end inside done available:
    case True{} _ _ _: {==}
    case False{} False{} _ _: {==}
    case False{} True{} True{} _: {==}
    case False{} True{} False{} False{}: {==}
    case False{} True{} False{} True{}:
      +v = R.mask(x,cell)
      %ih : {before(m,False{},True{},False{},True{},cell,w,x,y,more) ==
        S.choose(S.bit(Nat.is_ne(v,0n)),S.word(R.found(w,v)),_) : S.Value}
      {==}

# This equality has no bitmap invariant. It includes stale summaries,
# out-of-bounds indices, and wrapping arithmetic on arbitrary inputs.
def source(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+after: Nat,+m: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,ys,after),S.Modulo{m}) == R.run(xs,ys,after) : S.Value}:
  +env = C.inputs(xs,ys,after)
  +cell = R.next(S.bits64(after))
  +w = S.signed_shift(cell,6n)
  +g = S.signed_shift(R.next(w),6n)
  +size = S.rows(xs)
  +groups = S.rows(ys)
  +bound : Nat = 1n+groups
  +x = R.word(xs,w)
  +y = R.word(ys,g)
  +v = R.mask(y,R.next(w))
  %Equal.sym(S.Value,G.eval(C.tree(),env,S.Modulo{m}),enter(xs,ys,after,m),evaluated(xs,ys,after,m)) :
    {_ == R.run(xs,ys,after) : S.Value}
  prefix(m,Cmp.is_ge(Z.compare(w,size)),Nat.is_lt(w,size),Cmp.is_ge(Z.compare(g,groups)),Nat.is_lt(g,groups),
    cell,w,x,y,+bits => +word => G.execute(V.loop(bound,bound),frame(initial(env,cell,w,bits),g,word),S.Modulo{m}),
    R.walk(bound,xs,ys,g,v),walk(bound,bound,initial(env,cell,w,S.word(R.mask(x,cell))),xs,ys,g,v,m,{==}))
