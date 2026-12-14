import Base
import ./Backedge.bend as Edge
import ./Capture.bend as C
import ./Goose.bend as G
import ./Iteration.bend as I
import ./Links.bend as L
import ./Model.bend as Model
import ./PROOF.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

def ops() -> W.Code:
  Edge.body(Target.code())

def finish(f: W.Flow, +limit: Nat, +m: Nat) -> S.Value:
  no : W.Code = W.Step{W.False32{},W.Step{W.Set{3n},W.Step{W.Br{0n},W.End{}}}}
  done : W.Code = W.Step{W.Get{4n},W.Step{W.WriteSP{},W.Step{W.Get{3n},W.End{}}}}
  W.observe(W.limited(done,W.leave(W.limited(no,W.leave(f),m,limit)),m,limit))

def start(xs: List<&2,List<&2,Nat>>, +a: Nat, b: Nat, p: Nat, d: Nat) -> W.Locals:
  W.SetAt{6n,W.Long{a},W.SetAt{4n,W.Saved{},Target.inputs(xs,a,b,p,d)}}

def record(xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, at: Nat) -> W.Slot:
  rows : W.Slot = W.Rows{d,120n,W.Column{0n,0n,W.Word{},W.Unknown{}},xs}
  W.Record{p,at,W.Cell{68n,W.Inline{rows},W.Unknown{}}}

# The loop carries a cursor, the target, the saved pointer and
# the borrowed Checker. Other locals may have arbitrary histories.
def ready(xs: List<&2,List<&2,Nat>>, b: Nat, p: Nat, d: Nat, i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.Long{i},
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Saved{},W.SetAt{3n,W.get(ls,3n),
    W.SetAt{2n,W.Long{b},W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,record(xs,p,d,0n),ls}}}}}}}}}

def run(n: Nat, +xs: List<&2,List<&2,Nat>>, b: Nat, p: Nat, d: Nat, +m: Nat, i: Nat,
        ls: W.Locals) -> S.Value:
  finish(I.run(n,ops(),ready(xs,b,p,d,i,ls),m),1n+S.rows(xs),m)

def enter(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +p: Nat, +d: Nat, +m: Nat) ->
  {W.walk(Target.code(),Target.inputs(xs,a,b,p,d),m,xs) ==
   run(S.rows(xs),xs,b,p,d,m,a,start(xs,a,b,p,d)) : S.Value}:
  +ls = ready(xs,b,p,d,a,start(xs,a,b,p,d))
  +limit : Nat = 1n+S.rows(xs)
  %I.ended_with(I.run(S.rows(xs),ops(),ls,m),m,limit) :
    {W.walk(Target.code(),Target.inputs(xs,a,b,p,d),m,xs) == finish(_,limit,m) : S.Value}
  {==}

def one(+xs: List<&2,List<&2,Nat>>, +b: Nat, +i: Nat, again: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(False{}),
    S.choose(S.bit(Nat.is_ne(i,b)),Q.load(1n,Nat.cmp(i,S.rows(xs)),again),S.bit(True{})))

def registers(+xs: List<&2,List<&2,Nat>>, b: Nat, +p: Nat, +d: Nat, +i: Nat, ls: W.Locals) -> W.Locals:
  rows : W.Slot = W.Rows{d,120n,W.Column{0n,0n,W.Word{},W.Unknown{}},xs}
  W.SetAt{6n,W.Long{L.next(xs,0n,False{},i)},W.SetAt{7n,rows,
    W.SetAt{5n,record(xs,p,d,68n),ready(xs,b,p,d,i,ls)}}}

def stop(+xs: List<&2,List<&2,Nat>>, +b: Nat, p: Nat, d: Nat, m: Nat, +i: Nat, ls: W.Locals) ->
  {run(0n,xs,b,p,d,m,i,ls) == one(xs,b,i,S.Fault{}) : S.Value}:
  {==}

def step(+n: Nat, +xs: List<&2,List<&2,Nat>>, +b: Nat, +p: Nat, +d: Nat, +m: Nat, +i: Nat,
         +ls: W.Locals) ->
  {run(1n+n,xs,b,p,d,m,i,ls) ==
    one(xs,b,i,run(n,xs,b,p,d,m,L.next(xs,0n,False{},i),registers(xs,b,p,d,i,ls))) : S.Value}:
  {==}

def load(+order: Cmp, +x: Nat, +v: S.Value, f: @+a:S.Value -> S.Value,
         ih: {v == f(S.word(x)) : S.Value}) ->
  {Q.load(1n,order,v) == S.bind(S.within(Cmp.is_lt(order),S.word(x)),f) : S.Value}:
  match order:
    case LT{}:
      ih
    case EQ{}:
      {==}
    case GT{}:
      {==}

def compare(+same: Bool, +v: S.Value, +w: S.Value, link: {v == w : S.Value}) ->
  {S.choose(S.bit(Bool.not(same)),v,S.bit(True{})) ==
   S.choose(S.bit(same),S.bit(True{}),w) : S.Value}:
  match same:
    case True{}:
      {==}
    case False{}:
      link

def guard(+sign: Cmp, +v: S.Value, +w: S.Value, eq: {v == w : S.Value}) ->
  {S.choose(S.bit(Cmp.is_lt(sign)),S.bit(False{}),v) ==
   S.choose(S.bit(Cmp.is_ge(sign)),w,S.bit(False{})) : S.Value}:
  match sign:
    case LT{}:
      {==}
    case EQ{}:
      eq
    case GT{}:
      eq

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +i: Nat, +again: S.Value,
            ih: {again == P.state(n,xs,a,b,L.next(xs,0n,False{},i)) : S.Value}) ->
  {one(xs,b,i,again) == P.state(1n+n,xs,a,b,i) : S.Value}:
  +x = S.cell(S.row_at(xs,i),0n)
  +root = S.put(7n,S.table(xs),S.blank())
  +order = Nat.cmp(i,S.rows(xs))
  +v = Q.load(1n,order,again)
  +w = S.bind(S.within(Cmp.is_lt(order),S.word(x)),
    +arg => Model.walk(n,root,S.word(a),S.word(b),arg))
  guard(Z.compare(i,0n),
    S.choose(S.bit(Nat.is_ne(i,b)),v,S.bit(True{})),
    S.choose(S.bit(Nat.is_eq(i,b)),S.bit(True{}),w),
    compare(Nat.is_eq(i,b),v,w,load(order,x,again,
      +arg => Model.walk(n,root,S.word(a),S.word(b),arg),ih)))

def simulate(n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +p: Nat, +d: Nat, +m: Nat, +i: Nat,
             +ls: W.Locals) ->
  {run(n,xs,b,p,d,m,i,ls) == P.state(1n+n,xs,a,b,i) : S.Value}:
  match n:
    case 0n:
      %advance(0n,xs,a,b,i,S.Fault{},{==}) : {run(0n,xs,b,p,d,m,i,ls) == _ : S.Value}
      stop(xs,b,p,d,m,i,ls)
    case 1n+ +k:
      +j = L.next(xs,0n,False{},i)
      +next = registers(xs,b,p,d,i,ls)
      %advance(1n+k,xs,a,b,i,run(k,xs,b,p,d,m,j,next),
        simulate(k,xs,a,b,p,d,m,j,next)) :
        {run(1n+k,xs,b,p,d,m,i,ls) == _ : S.Value}
      step(k,xs,b,p,d,m,i,ls)

def Target.execution(xs,a,b,p,d,m):
  +xs = xs
  +a = a
  +b = b
  +p = p
  +d = d
  +m = m
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,a,b),S.Modulo{m}),P.state(1n+S.rows(xs),xs,a,b,a),
      P.source(xs,a,b,S.Modulo{m})) :
    {W.walk(Target.code(),Target.inputs(xs,a,b,p,d),m,xs) == _ : S.Value}
  %simulate(S.rows(xs),xs,a,b,p,d,m,a,start(xs,a,b,p,d)) :
    {W.walk(Target.code(),Target.inputs(xs,a,b,p,d),m,xs) == _ : S.Value}
  enter(xs,a,b,p,d,m)
