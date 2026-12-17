import Base
import ./Backedge.bend as Edge
import ./Capture.bend as T
import ./Goose.bend as G
import ./Iteration.bend as I
import ./Model.bend as Model
import ./PROOF.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

def ops() -> W.Code:
  Edge.body(Target.code())

# The loop exits either to the sentinel or directly to the shared epilogue.
def finish(f: W.Flow, +limit: Nat, +m: Nat) -> S.Value:
  no : W.Code = W.Step{W.Boundary64{True{},1n},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}
  done : W.Code = W.Step{W.Get{5n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  W.observe(W.limited(done,W.leave(W.limited(no,W.leave(f),m,limit)),m,limit))

def start(xs: List<&2,List<&2,Nat>>, +a: Nat, p: Nat, d: Nat, h: Nat) -> W.Locals:
  W.SetAt{3n,W.Long{a},W.SetAt{5n,W.Saved{},Target.inputs(xs,a,p,d,h)}}

def ready(xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat, i: Nat, +ls: W.Locals) -> W.Locals:
  record = W.get(Target.inputs(xs,0n,p,d,h),0n)
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.Saved{},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{i},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,record,ls}}}}}}}}}

def run(+limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat, +m: Nat,
        i: Nat, ls: W.Locals) -> S.Value:
  finish(I.run(n,ops(),ready(xs,p,d,h,i,ls),m),limit,m)

def enter(+k: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +p: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {W.run_with(Target.code(),Target.inputs(xs,a,p,d,h),m,1n+k) ==
   run(1n+k,k,xs,p,d,h,m,a,start(xs,a,p,d,h)) : S.Value}:
  +ls = ready(xs,p,d,h,a,start(xs,a,p,d,h))
  +limit : Nat = 1n+k
  %I.ended_with(I.run(k,ops(),ls,m),m,limit) :
    {W.run_with(Target.code(),Target.inputs(xs,a,p,d,h),m,1n+k) == finish(_,limit,m) : S.Value}
  {==}

def jump(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +again: S.Value) -> S.Value:
  S.choose(S.bit(a),again,S.choose(S.bit(b),again,S.choose(S.bit(c),again,
    S.choose(S.bit(Bool.not(d)),S.boundary(True{},1n),again))))

def route(sign: Cmp, order: Cmp, hit: Bool, a: Bool, b: Bool, c: Bool, d: Bool, sym: Nat, v: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),S.boundary(True{},1n),
    Q.load(1n,order,S.choose(S.bit(Bool.not(hit)),jump(a,b,c,d,v),S.word(sym))))

def one(+xs: List<&2,List<&2,Nat>>, +i: Nat, again: S.Value) -> S.Value:
  +r = S.row_at(xs,i)
  +k = P.tag(r)
  route(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.is_eq(k,17n),
    Nat.is_eq(k,21n),Nat.is_eq(k,22n),Nat.is_eq(k,23n),Nat.is_eq(k,18n),P.symbol(r),again)

def stop(+limit: Nat, +xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat, m: Nat, +i: Nat, ls: W.Locals) ->
  {run(limit,0n,xs,p,d,h,m,i,ls) == one(xs,i,S.Fault{}) : S.Value}:
  {==}

# Register 6 first caches the header and then the address of the
# selected immutable row. Register 4 holds the packed table.
def registers(+xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +i: Nat, ls: W.Locals) -> W.Locals:
  +cols : W.Slot = W.Column{16n,2n,W.Dword{},W.Column{36n,7n,W.Dword{},W.Column{52n,11n,W.Dword{},W.Unknown{}}}}
  +rows : W.Slot = W.Rows{d,64n,cols,xs}
  addr : W.Slot = W.Record{Nat.add(d,Nat.mul(i,64n)),0n,W.RowData{64n,W.project(cols,S.row_at(xs,i))}}
  W.SetAt{3n,W.Long{P.next(xs,i)},W.SetAt{6n,addr,W.SetAt{4n,rows,
    W.SetAt{6n,W.Header{h,rows},ready(xs,p,d,h,i,ls)}}}}

def step(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +m: Nat,
         +i: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,xs,p,d,h,m,i,ls) ==
    one(xs,i,run(limit,n,xs,p,d,h,m,P.next(xs,i),registers(xs,p,d,h,i,ls))) : S.Value}:
  {==}

def choose(a: Bool, b: Bool, c: Bool, d: Bool, +v: S.Value) ->
  {jump(a,b,c,d,v) == Bool.pick(S.Value,P.any(a,b,c,d),v,S.boundary(True{},1n)) : S.Value}:
  match a b c d:
    case True{} _ _ _: {==}
    case False{} True{} _ _: {==}
    case False{} False{} True{} _: {==}
    case False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{}: {==}

def correct(sign: Cmp, order: Cmp, hit: Bool, +a: Bool, +b: Bool, +c: Bool, +d: Bool, +sym: Nat, +v: S.Value) ->
  {route(sign,order,hit,a,b,c,d,sym,v) ==
   P.goal(sign,Cmp.is_lt(order),hit,P.any(a,b,c,d),sym,v) : S.Value}:
  match sign order hit:
    case LT{} _ _: {==}
    case EQ{} EQ{} _: {==}
    case GT{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} GT{} _: {==}
    case EQ{} LT{} True{}: {==}
    case GT{} LT{} True{}: {==}
    case EQ{} LT{} False{}: choose(a,b,c,d,v)
    case GT{} LT{} False{}: choose(a,b,c,d,v)

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value,
            ih: {v == P.spec(n,xs,P.next(xs,i)) : S.Value}) ->
  {one(xs,i,v) == P.spec(1n+n,xs,i) : S.Value}:
  +r = S.row_at(xs,i)
  +k = P.tag(r)
  %P.advance(n,xs,i,v,ih) : {one(xs,i,v) == _ : S.Value}
  correct(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.is_eq(k,17n),
    Nat.is_eq(k,21n),Nat.is_eq(k,22n),Nat.is_eq(k,23n),Nat.is_eq(k,18n),P.symbol(r),v)

def simulate(+limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +m: Nat,
             +i: Nat, +ls: W.Locals) ->
  {run(limit,n,xs,p,d,h,m,i,ls) == P.spec(1n+n,xs,i) : S.Value}:
  match n:
    case 0n:
      %advance(0n,xs,i,S.Fault{},{==}) : {run(limit,0n,xs,p,d,h,m,i,ls) == _ : S.Value}
      stop(limit,xs,p,d,h,m,i,ls)
    case 1n+ +k:
      +j = P.next(xs,i)
      +next = registers(xs,p,d,h,i,ls)
      %advance(1n+k,xs,i,run(limit,k,xs,p,d,h,m,j,next),
          simulate(limit,k,xs,p,d,h,m,j,next)) :
        {run(limit,1n+k,xs,p,d,h,m,i,ls) == _ : S.Value}
      step(limit,k,xs,p,d,h,m,i,ls)

# Run the encoded instructions with an arbitrary loop budget. Even
# zero visits must agree with the source model, including failures.
def budget(n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat,
           +p: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {W.run_with(Target.code(),Target.inputs(xs,a,p,d,h),m,n) == P.spec(n,xs,a) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      %simulate(1n+k,k,xs,p,d,h,m,a,start(xs,a,p,d,h)) :
        {W.run_with(Target.code(),Target.inputs(xs,a,p,d,h),m,1n+k) == _ : S.Value}
      enter(k,xs,a,p,d,h,m)


def Target.execution(xs,a,p,d,h,m):
  +xs = xs
  +a = a
  +p = p
  +d = d
  +h = h
  +m = m
  +n : Nat = 1n+S.rows(xs)
  +v = W.walk(Target.code(),Target.inputs(xs,a,p,d,h),m,xs)
  %Equal.sym(S.Value,G.eval(T.tree(),T.inputs(xs,a),S.Modulo{m}),Model.run(xs,a),
      P.source(xs,a,S.Modulo{m})) : {v == _ : S.Value}
  %Equal.sym(S.Value,Model.run(xs,a),P.spec(n,xs,a),P.connect(n,xs,a,a)) : {v == _ : S.Value}
  budget(n,xs,a,p,d,h,m)
