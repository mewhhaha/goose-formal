import Base
import ./Backedge.bend as Edge
import ./Capture.bend as T
import ./Chains.bend as C
import ./Goose.bend as G
import ./Iteration.bend as I
import ./LAWS.bend as L
import ./Model.bend as Model
import ./PROOF.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

def ops() -> W.Code:
  Edge.body(Target.code())

# The code after the loop's block, then the shared epilogue. This only
# suggests a split: `enter` checks it against the whole encoded body.
def tail(code: W.Code) -> W.Code:
  match code:
    case W.Block{W.Loop{_,_},rest}: rest
    case W.Step{_,rest}: tail(rest)
    case W.Block{inner,_}: tail(inner)
    case _: W.End{}

def done() -> W.Code:
  W.Step{W.Get{5n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}

def finish(f: W.Flow, +limit: Nat, +m: Nat) -> S.Value:
  W.observe(W.limited(done(),W.leave(W.limited(tail(Target.code()),W.leave(f),m,limit)),m,limit))

def record(xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat) -> W.Slot:
  W.get(Target.inputs(xs,0n,p,d,h),0n)

def start(xs: List<&2,List<&2,Nat>>, +a: Nat, p: Nat, d: Nat, h: Nat) -> W.Locals:
  W.SetAt{3n,W.Long{a},W.SetAt{5n,W.Saved{},Target.inputs(xs,a,p,d,h)}}

# Locals 0, 3 and 5 carry the program, cursor and saved stack pointer.
def ready(xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat, i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.Saved{},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{i},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,record(xs,p,d,h),ls}}}}}}}}}

def header(record: W.Slot) -> W.Slot:
  match record:
    case W.Record{p,at,W.Cell{k,v,rest}}: v
    case _: W.Unknown{}

def rows(header: W.Slot) -> W.Slot:
  match header:
    case W.Header{p,v}: v
    case _: W.Unknown{}

def cached(+v: W.Slot, ls: W.Locals) -> W.Locals:
  W.SetAt{4n,rows(v),W.SetAt{6n,v,ls}}

def next(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.link(True{},S.cell(S.row_at(xs,i),7n))

def registers(+xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +i: Nat, ls: W.Locals) -> W.Locals:
  +v = header(record(xs,p,d,h))
  W.SetAt{3n,W.Long{next(xs,i)},cached(v,cached(v,cached(v,ready(xs,p,d,h,i,ls))))}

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

# The two reads after the loop. A negative cursor skips both. A name
# reads its symbol, any other node returns -1.
def after(sign: Cmp, +order: Cmp, name: Bool, +sym: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),
    Q.load(1n,order,S.choose(S.bit(Bool.not(name)),S.boundary(True{},0n),Q.load(1n,order,S.word(sym)))),
    S.boundary(True{},0n))

def last(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +row = S.row_at(xs,i)
  after(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.is_eq(S.link(True{},S.cell(row,2n)),17n),S.link(True{},S.cell(row,11n)))

# One visit. Both failed tests leave with the same cursor.
def visit(sign: Cmp, +order: Cmp, a: Bool, b: Bool, +out: S.Value, again: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),
    Q.load(1n,order,S.choose(S.bit(a),
      Q.load(1n,order,S.choose(S.bit(Bool.not(b)),out,Q.load(1n,order,again))),out)),out)

def one(+xs: List<&2,List<&2,Nat>>, +i: Nat, again: S.Value) -> S.Value:
  +row = S.row_at(xs,i)
  visit(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.is_eq(S.link(True{},S.cell(row,2n)),18n),
    Nat.is_eq(S.cell(row,0n),23n),last(xs,i),again)

def stop(+limit: Nat, +xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat, m: Nat, +i: Nat, ls: W.Locals) ->
  {run(limit,0n,xs,p,d,h,m,i,ls) == one(xs,i,S.Fault{}) : S.Value}:
  {==}

def step(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,xs,p,d,h,m,i,ls) ==
   one(xs,i,run(limit,n,xs,p,d,h,m,next(xs,i),registers(xs,p,d,h,i,ls))) : S.Value}:
  {==}

def resolved(order: Cmp, name: Bool, +sym: Nat) ->
  {Q.load(1n,order,S.choose(S.bit(Bool.not(name)),S.boundary(True{},0n),Q.load(1n,order,S.word(sym)))) ==
   S.within(Cmp.is_lt(order),Bool.pick(S.Value,name,S.word(sym),S.boundary(True{},0n))) : S.Value}:
  match order name:
    case LT{} True{}: {==}
    case LT{} False{}: {==}
    case EQ{} _: {==}
    case GT{} _: {==}

def exit(sign: Cmp, +order: Cmp, +name: Bool, +sym: Nat) ->
  {after(sign,order,name,sym) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),S.boundary(True{},0n),
     S.within(Cmp.is_lt(order),Bool.pick(S.Value,name,S.word(sym),S.boundary(True{},0n)))) : S.Value}:
  match sign:
    case LT{}: {==}
    case EQ{}: resolved(order,name,sym)
    case GT{}: resolved(order,name,sym)

def settled(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> {last(xs,i) == L.answer(xs,i) : S.Value}:
  +row = S.row_at(xs,i)
  exit(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.is_eq(S.link(True{},S.cell(row,2n)),17n),S.link(True{},S.cell(row,11n)))

def branch(order: Cmp, a: Bool, b: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +out: S.Value, +again: S.Value, +v: S.Value,
           stop: {out == L.answer(xs,i) : S.Value}, go: {again == L.finish(xs,v) : S.Value}) ->
  {Q.load(1n,order,S.choose(S.bit(a),
      Q.load(1n,order,S.choose(S.bit(Bool.not(b)),out,Q.load(1n,order,again))),out)) ==
   L.finish(xs,S.within(Cmp.is_lt(order),Bool.pick(S.Value,Bool.and(a,b),v,S.word(i)))) : S.Value}:
  match order a b:
    case LT{} True{} True{}: go
    case LT{} True{} False{}: stop
    case LT{} False{} _: stop
    case EQ{} _ _: {==}
    case GT{} _ _: {==}

def decide(sign: Cmp, +order: Cmp, +a: Bool, +b: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +out: S.Value, +again: S.Value, +v: S.Value,
           stop: {out == L.answer(xs,i) : S.Value}, go: {again == L.finish(xs,v) : S.Value}) ->
  {visit(sign,order,a,b,out,again) ==
   L.finish(xs,C.select(Cmp.is_lt(sign),Cmp.is_lt(order),Bool.and(a,b),i,v)) : S.Value}:
  match sign:
    case LT{}: stop
    case EQ{}: branch(order,a,b,xs,i,out,again,v,stop,go)
    case GT{}: branch(order,a,b,xs,i,out,again,v,stop,go)

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value,
            ih: {v == L.finish(xs,L.follow(n,xs,next(xs,i))) : S.Value}) ->
  {one(xs,i,v) == L.finish(xs,L.follow(1n+n,xs,i)) : S.Value}:
  +row = S.row_at(xs,i)
  decide(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.is_eq(S.link(True{},S.cell(row,2n)),18n),
    Nat.is_eq(S.cell(row,0n),23n),xs,i,last(xs,i),v,L.follow(n,xs,next(xs,i)),settled(xs,i),ih)

def simulate(+limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {run(limit,n,xs,p,d,h,m,i,ls) == L.finish(xs,L.follow(1n+n,xs,i)) : S.Value}:
  match n:
    case 0n:
      %advance(0n,xs,i,S.Fault{},{==}) : {run(limit,0n,xs,p,d,h,m,i,ls) == _ : S.Value}
      stop(limit,xs,p,d,h,m,i,ls)
    case 1n+ +k:
      +j = next(xs,i)
      +fresh = registers(xs,p,d,h,i,ls)
      %advance(1n+k,xs,i,run(limit,k,xs,p,d,h,m,j,fresh),simulate(limit,k,xs,p,d,h,m,j,fresh)) :
        {run(limit,1n+k,xs,p,d,h,m,i,ls) == _ : S.Value}
      step(limit,k,xs,p,d,h,m,i,ls)

def Target.execution(xs,a,p,d,h,m):
  +xs = xs
  +a = a
  +p = p
  +d = d
  +h = h
  +m = m
  +n = S.rows(xs)
  +code = W.walk(Target.code(),Target.inputs(xs,a,p,d,h),m,xs)
  +tree = G.eval(T.tree(),T.inputs(xs,a),S.Modulo{m})
  +begin = run(1n+n,n,xs,p,d,h,m,a,start(xs,a,p,d,h))
  Equal.trans(S.Value,code,L.result(xs,a),tree,
    Equal.trans(S.Value,code,begin,L.result(xs,a),enter(n,xs,a,p,d,h,m),
      simulate(1n+n,n,xs,p,d,h,m,a,start(xs,a,p,d,h))),
    Equal.sym(S.Value,tree,L.result(xs,a),Equal.trans(S.Value,tree,Model.run(xs,a),L.result(xs,a),
      P.source(xs,a,S.Modulo{m}),L.symbol(xs,a))))
