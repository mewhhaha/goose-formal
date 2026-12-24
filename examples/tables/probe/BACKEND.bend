import Base
import ./Backedge.bend as Edge
import ./Bits.bend as B
import ./Bucket.bend as K
import ./Capture.bend as C
import ./Goose.bend as G
import ./Iteration.bend as I
import ./ProbeSource.bend as U
import ./ProbeWalk.bend as Walk
import ./ProbeTable.bend as T
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def ops() -> W.Code:
  Edge.body(Target.code())

# Inlining swaps the two live locals. The first use of either in
# the quoted loop is the cursor. The proofs below check both uses.
def inlined(code: W.Code) -> Bool:
  match code:
    case W.Step{W.Get{3n},tail}:
      True{}
    case W.Step{W.Get{4n},tail}:
      False{}
    case W.Step{op,tail}:
      inlined(tail)
    case W.Call{index,arity,body,tail}:
      inlined(tail)
    case W.If64{yes,no,tail}:
      inlined(tail)
    case _:
      False{}

def cursor() -> Nat:
  Bool.pick(Nat,inlined(ops()),3n,4n)

def table(h: Nat, d: Nat, stride: Nat, xs: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Header{h,W.Rows{d,stride,W.Column{0n,0n,W.Dword{},W.Unknown{}},xs}}

def record(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, r: Nat, a: Nat, b: Nat, c: Nat, d: Nat) -> W.Slot:
  W.Record{r,0n,W.Cell{24n,table(b,a,4n,xs),W.Cell{32n,table(d,c,32n,ys),W.Unknown{}}}}

def ready(rec: W.Slot, key: Nat, +mask: Nat, +i: Nat, +ls: W.Locals) -> W.Locals:
  +inline = inlined(ops())
  W.SetAt{7n,W.Saved{},W.SetAt{6n,W.get(ls,6n),W.SetAt{5n,W.get(ls,5n),
    W.SetAt{4n,W.Long{Bool.pick(Nat,inline,mask,i)},W.SetAt{3n,W.Long{Bool.pick(Nat,inline,i,mask)},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{key},W.SetAt{0n,rec,ls}}}}}}}}

def finish(f: W.Flow, +limit: Nat, +m: Nat) -> S.Value:
  no : W.Code = W.Step{W.Unreachable{},W.End{}}
  done : W.Code = W.Step{W.Get{7n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  W.observe(W.limited(done,W.leave(W.limited(no,W.leave(f),m,limit)),m,limit))

def run(+limit: Nat, n: Nat, rec: W.Slot, key: Nat, mask: Nat, i: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  finish(I.run(n,ops(),ready(rec,key,mask,i,ls),m),limit,m)

def index(x: Nat) -> Nat:
  B.extend(31n,32n,S.difference(32n,x,1n))

def advance(mask: Nat, i: Nat) -> Nat:
  B.masked(64n,S.sum(64n,i,1n),mask)

def test(outer: Cmp, empty: Bool, inner: Cmp, same: Bool, +i: Nat, again: S.Value) -> S.Value:
  Q.load(1n,outer,S.choose(S.bit(empty),S.word(i),
    Q.load(1n,inner,S.choose(S.bit(Bool.not(same)),again,S.word(i)))))

def one(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, key: Nat, +i: Nat, again: S.Value) -> S.Value:
  +x = T.get(xs,i)
  +j = index(x)
  test(Nat.cmp(i,S.rows(xs)),Nat.is_eq(x,0n),Nat.cmp(j,S.rows(ys)),
    Nat.is_eq(B.extend(31n,32n,T.get(ys,j)),key),i,again)

def history(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
            +r: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, key: Nat, +mask: Nat, +i: Nat, ls: W.Locals) -> W.Locals:
  +x = T.get(xs,i)
  +cols : W.Slot = W.Column{0n,0n,W.Dword{},W.Unknown{}}
  frame = ready(record(xs,ys,r,a,b,c,d),key,mask,i,ls)
  W.SetAt{cursor(),W.Long{advance(mask,i)},W.SetAt{6n,W.Long{index(x)},
    W.SetAt{5n,W.Rows{c,32n,cols,ys},W.SetAt{9n,table(d,c,32n,ys),
    W.SetAt{8n,W.Full32{x},W.SetAt{5n,W.Rows{a,4n,cols,xs},W.SetAt{8n,table(b,a,4n,xs),frame}}}}}}}

def stop(limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
         r: Nat, a: Nat, b: Nat, c: Nat, d: Nat, +key: Nat, mask: Nat, +i: Nat, ls: W.Locals, m: Nat) ->
  {run(limit,0n,record(xs,ys,r,a,b,c,d),key,mask,i,ls,m) == one(xs,ys,key,i,S.Fault{}) : S.Value}:
  {==}

def step(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
         +r: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +key: Nat, +mask: Nat, +i: Nat, +ls: W.Locals, +m: Nat) ->
  {run(limit,1n+n,record(xs,ys,r,a,b,c,d),key,mask,i,ls,m) ==
   one(xs,ys,key,i,run(limit,n,record(xs,ys,r,a,b,c,d),key,mask,advance(mask,i),
     history(xs,ys,r,a,b,c,d,key,mask,i,ls),m)) : S.Value}:
  {==}

def invert(+b: Bool, +i: Nat, +again: S.Value) ->
  {S.choose(S.bit(Bool.not(b)),again,S.word(i)) == S.choose(S.bit(b),S.word(i),again) : S.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# The zero sentinel bypasses the second load, including its bounds test.
def inner(+empty: Bool, +order: Cmp, +node: Nat, +key: Nat, +i: Nat, +again: S.Value) ->
  {test(LT{},empty,order,Nat.is_eq(B.extend(31n,32n,node),key),i,again) ==
   S.choose(S.choose(S.bit(empty),S.bit(True{}),S.binary(S.Eq{},S.Exact{},
     S.widen32(S.within(Cmp.is_lt(order),S.word(node))),S.word(key))),S.word(i),again) : S.Value}:
  match empty order:
    case True{} _:
      {==}
    case False{} EQ{}:
      {==}
    case False{} GT{}:
      {==}
    case False{} LT{}:
      invert(Nat.is_eq(B.extend(31n,32n,node),key),i,again)

def outer(+order: Cmp, +x: Nat, +ys: List<&2,List<&2,Nat>>, +key: Nat, +i: Nat, +m: Nat, +again: S.Value) ->
  {test(order,Nat.is_eq(x,0n),Nat.cmp(index(x),S.rows(ys)),
    Nat.is_eq(B.extend(31n,32n,T.get(ys,index(x))),key),i,again) ==
   S.choose(S.bind(S.within(Cmp.is_lt(order),S.word(x)),
     +v => Walk.lookup(Walk.root([],ys),S.word(key),v,S.Modulo{m})),S.word(i),again) : S.Value}:
  match order:
    case EQ{}:
      {==}
    case GT{}:
      {==}
    case LT{}:
      inner(Nat.is_eq(x,0n),Nat.cmp(index(x),S.rows(ys)),T.get(ys,index(x)),key,i,again)

def spec(n: Nat, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, key: Nat, mask: Nat, i: Nat, m: Nat) -> S.Value:
  Walk.walk(n,Walk.root(xs,ys),S.word(key),S.word(mask),S.word(i),S.Modulo{m})

def next(+n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +key: Nat, +mask: Nat,
         +i: Nat, +m: Nat, +again: S.Value, ih: {again == spec(n,xs,ys,key,mask,advance(mask,i),m) : S.Value}) ->
  {one(xs,ys,key,i,again) == spec(1n+n,xs,ys,key,mask,i,m) : S.Value}:
  +j = advance(mask,i)
  %Equal.sym(S.Value,again,spec(n,xs,ys,key,mask,j,m),ih) :
    {one(xs,ys,key,i,_) == spec(1n+n,xs,ys,key,mask,i,m) : S.Value}
  outer(Nat.cmp(i,S.rows(xs)),T.get(xs,i),ys,key,i,m,spec(n,xs,ys,key,mask,j,m))

def simulate(+limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
             +r: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +key: Nat, +mask: Nat, +i: Nat, +ls: W.Locals, +m: Nat) ->
  {run(limit,n,record(xs,ys,r,a,b,c,d),key,mask,i,ls,m) == spec(1n+n,xs,ys,key,mask,i,m) : S.Value}:
  match n:
    case 0n:
      %next(0n,xs,ys,key,mask,i,m,S.Fault{},{==}) :
        {run(limit,0n,record(xs,ys,r,a,b,c,d),key,mask,i,ls,m) == _ : S.Value}
      stop(limit,xs,ys,r,a,b,c,d,key,mask,i,ls,m)
    case 1n+ +k:
      +j = advance(mask,i)
      +frame = history(xs,ys,r,a,b,c,d,key,mask,i,ls)
      +rec = record(xs,ys,r,a,b,c,d)
      %next(1n+k,xs,ys,key,mask,i,m,run(limit,k,rec,key,mask,j,frame,m),
        simulate(limit,k,xs,ys,r,a,b,c,d,key,mask,j,frame,m)) :
        {run(limit,1n+k,rec,key,mask,i,ls,m) == _ : S.Value}
      step(limit,k,xs,ys,r,a,b,c,d,key,mask,i,ls,m)

def product(key: Nat) -> Nat:
  S.by_literal(64n,key,K.first())

def first(key: Nat, mask: Nat) -> Nat:
  B.masked(64n,K.shift_xor(64n,32n,product(key)),mask)

def layout(rec: W.Slot, key: Nat) -> W.Locals:
  W.SetAt{1n,W.Long{key},W.SetAt{0n,rec,W.BaseLocals{}}}

def setup(inline: Bool, +key: Nat, +mask: Nat, ls: W.Locals) -> W.Locals:
  match inline:
    case True{}:
      W.SetAt{3n,W.Long{first(key,mask)},W.SetAt{5n,W.Long{product(key)},W.SetAt{6n,W.Long{mask},
        W.SetAt{5n,W.Long{key},W.SetAt{4n,W.Long{mask},ls}}}}}
    case False{}:
      W.SetAt{4n,W.Long{first(key,mask)},W.SetAt{3n,W.Long{mask},ls}}

def start(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, r: Nat, +a: Nat, +b: Nat,
          c: Nat, d: Nat, +key: Nat, mask: Nat) -> W.Locals:
  +rec = record(xs,ys,r,a,b,c,d)
  setup(inlined(ops()),key,mask,W.SetAt{8n,table(b,a,4n,xs),W.SetAt{7n,W.Saved{},layout(rec,key)}})

def enter(+k: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +r: Nat, +a: Nat, +b: Nat,
          +c: Nat, +d: Nat, +key: Nat, +m: Nat) ->
  {W.run_with(Target.code(),layout(record(xs,ys,r,a,b,c,d),key),m,1n+k) ==
   run(1n+k,k,record(xs,ys,r,a,b,c,d),key,S.difference(64n,S.rows(xs),1n),first(key,S.difference(64n,S.rows(xs),1n)),
     start(xs,ys,r,a,b,c,d,key,S.difference(64n,S.rows(xs),1n)),m) : S.Value}:
  +mask = S.difference(64n,S.rows(xs),1n)
  +rec = record(xs,ys,r,a,b,c,d)
  +ls = ready(rec,key,mask,first(key,mask),start(xs,ys,r,a,b,c,d,key,mask))
  %I.ended_with(I.run(k,ops(),ls,m),m,1n+k) :
    {W.run_with(Target.code(),layout(rec,key),m,1n+k) == finish(_,1n+k,m) : S.Value}
  {==}

# This equality also covers malformed tables, failed loads and zero
# budget. No entry contract is assumed for execution equivalence.
def budget(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +r: Nat, +a: Nat, +b: Nat,
           +c: Nat, +d: Nat, +key: Nat, +m: Nat) ->
  {W.run_with(Target.code(),layout(record(xs,ys,r,a,b,c,d),key),m,n) ==
   Walk.start(n,Walk.root(xs,ys),key,Walk.mask(S.rows(xs),S.Modulo{m}),S.Modulo{m}) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      +mask = S.difference(64n,S.rows(xs),1n)
      +rec = record(xs,ys,r,a,b,c,d)
      %simulate(1n+k,k,xs,ys,r,a,b,c,d,key,mask,first(key,mask),start(xs,ys,r,a,b,c,d,key,mask),m) :
        {W.run_with(Target.code(),layout(rec,key),m,1n+k) == _ : S.Value}
      enter(k,xs,ys,r,a,b,c,d,key,m)

def Target.execution(xs,ys,id,r,a,b,c,d,m):
  +xs = xs
  +ys = ys
  +id = id
  +m = m
  +n : Nat = 1n+S.rows(xs)
  +key = S.bits64(id)
  +p : S.Policy = S.Modulo{m}
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,id),p),
      Walk.start(n,Walk.root(xs,ys),key,Walk.mask(S.rows(xs),p),p),U.source(xs,ys,id,p)) :
    {W.walk(Target.code(),Target.inputs(xs,ys,id,r,a,b,c,d),m,xs) == _ : S.Value}
  budget(n,xs,ys,r,a,b,c,d,key,m)
