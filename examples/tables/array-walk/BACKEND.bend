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
    case W.Block{W.Block{_,rest},_}: tail(rest)
    case W.Step{_,rest}: tail(rest)
    case W.Call{_,_,_,rest}: tail(rest)
    case W.If64{_,_,rest}: tail(rest)
    case W.IfVoid{_,rest}: tail(rest)
    case _: W.End{}

def done() -> W.Code:
  W.Step{W.Get{6n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}

def finish(f: W.Flow, +limit: Nat, +m: Nat) -> S.Value:
  W.observe(W.limited(done(),W.leave(W.limited(tail(Target.code()),W.leave(f),m,limit)),m,limit))

def record(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat, e: Nat, g: Nat) -> W.Slot:
  W.get(Target.inputs(xs,ys,0n,p,d,h,e,g),0n)

def nodes(record: W.Slot) -> W.Slot:
  match record:
    case W.Record{p,at,W.Cell{k,v,rest}}: v
    case _: W.Unknown{}

def types(record: W.Slot) -> W.Slot:
  match record:
    case W.Record{p,at,W.Cell{k,v,W.Cell{l,w,rest}}}: w
    case _: W.Unknown{}

def rows(header: W.Slot) -> W.Slot:
  match header:
    case W.Header{p,v}: v
    case _: W.Unknown{}

# The node read leaves its table in locals 3 and 7. The signed type
# then replaces the table in local 3.
def start(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +a: Nat, p: Nat, d: Nat, h: Nat, e: Nat, g: Nat) -> W.Locals:
  +ls = Target.inputs(xs,ys,a,p,d,h,e,g)
  +v = nodes(W.get(ls,0n))
  W.SetAt{3n,W.Long{L.first(xs,a)},W.SetAt{3n,rows(v),W.SetAt{7n,v,W.SetAt{6n,W.Saved{},ls}}}}

# Locals 0, 3 and 6 carry the program, cursor and saved stack pointer.
def ready(+r: W.Slot, i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.Saved{},
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{i},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,r,ls}}}}}}}}}

def cached(+v: W.Slot, ls: W.Locals) -> W.Locals:
  W.SetAt{4n,rows(v),W.SetAt{7n,v,ls}}

def next(ys: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(ys,i),1n)

def registers(+ys: List<&2,List<&2,Nat>>, +r: W.Slot, +i: Nat, ls: W.Locals) -> W.Locals:
  +v = types(r)
  W.SetAt{3n,W.Long{next(ys,i)},cached(v,cached(v,ready(r,i,ls)))}

def run(+limit: Nat, n: Nat, r: W.Slot, +m: Nat, i: Nat, ls: W.Locals) -> S.Value:
  finish(I.run(n,ops(),ready(r,i,ls),m),limit,m)

# Reject a negative node, then check the node's bounds before its type.
def prologue(sign: Cmp, +order: Cmp, again: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,order,again),S.boundary(True{},0n))

def enter(+k: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +p: Nat, +d: Nat, +h: Nat, +e: Nat, +g: Nat, +m: Nat) ->
  {W.run_with(Target.code(),Target.inputs(xs,ys,a,p,d,h,e,g),m,1n+k) ==
   prologue(Z.compare(a,0n),Nat.cmp(a,S.rows(xs)),
     run(1n+k,k,record(xs,ys,p,d,h,e,g),m,L.first(xs,a),start(xs,ys,a,p,d,h,e,g))) : S.Value}:
  +ls = ready(record(xs,ys,p,d,h,e,g),L.first(xs,a),start(xs,ys,a,p,d,h,e,g))
  +limit : Nat = 1n+k
  %I.ended_with(I.run(k,ops(),ls,m),m,limit) :
    {W.run_with(Target.code(),Target.inputs(xs,ys,a,p,d,h,e,g),m,1n+k) ==
     prologue(Z.compare(a,0n),Nat.cmp(a,S.rows(xs)),finish(_,limit,m)) : S.Value}
  {==}

# After the loop, only the first of the two kind tests checks the bounds.
def after(sign: Cmp, +order: Cmp, array: Bool, slice: Bool, +i: Nat) -> S.Value:
  +miss = S.boundary(True{},0n)
  S.choose(S.bit(Cmp.is_ge(sign)),
    Q.load(1n,order,S.choose(S.bit(array),S.word(i),Q.load(0n,order,S.choose(S.bit(Bool.not(slice)),miss,S.word(i))))),miss)

def last(+ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +k = S.cell(S.row_at(ys,i),0n)
  after(Z.compare(i,0n),Nat.cmp(i,S.rows(ys)),Nat.is_eq(k,5n),Nat.is_eq(k,6n),i)

def visit(sign: Cmp, +order: Cmp, reference: Bool, +out: S.Value, again: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),
    Q.load(1n,order,S.choose(S.bit(Bool.not(reference)),out,Q.load(1n,order,again))),out)

def one(+ys: List<&2,List<&2,Nat>>, +i: Nat, again: S.Value) -> S.Value:
  visit(Z.compare(i,0n),Nat.cmp(i,S.rows(ys)),Nat.is_eq(S.cell(S.row_at(ys,i),0n),7n),last(ys,i),again)

def stop(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +e: Nat, +g: Nat, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {run(limit,0n,record(xs,ys,p,d,h,e,g),m,i,ls) == one(ys,i,S.Fault{}) : S.Value}:
  {==}

def step(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +e: Nat, +g: Nat, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,record(xs,ys,p,d,h,e,g),m,i,ls) ==
   one(ys,i,run(limit,n,record(xs,ys,p,d,h,e,g),m,next(ys,i),registers(ys,record(xs,ys,p,d,h,e,g),i,ls))) : S.Value}:
  {==}

def resolved(order: Cmp, a: Bool, b: Bool, +i: Nat) ->
  {Q.load(1n,order,S.choose(S.bit(a),S.word(i),
     Q.load(0n,order,S.choose(S.bit(Bool.not(b)),S.boundary(True{},0n),S.word(i))))) ==
   S.within(Cmp.is_lt(order),Bool.pick(S.Value,Bool.or(a,b),S.word(i),S.boundary(True{},0n))) : S.Value}:
  match order a b:
    case LT{} True{} _: {==}
    case LT{} False{} True{}: {==}
    case LT{} False{} False{}: {==}
    case EQ{} _ _: {==}
    case GT{} _ _: {==}

def exit(sign: Cmp, +order: Cmp, +a: Bool, +b: Bool, +i: Nat) ->
  {after(sign,order,a,b,i) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),S.boundary(True{},0n),
     S.within(Cmp.is_lt(order),Bool.pick(S.Value,Bool.or(a,b),S.word(i),S.boundary(True{},0n)))) : S.Value}:
  match sign:
    case LT{}: {==}
    case EQ{}: resolved(order,a,b,i)
    case GT{}: resolved(order,a,b,i)

def settled(+ys: List<&2,List<&2,Nat>>, +i: Nat) -> {last(ys,i) == L.answer(ys,i) : S.Value}:
  +k = S.cell(S.row_at(ys,i),0n)
  exit(Z.compare(i,0n),Nat.cmp(i,S.rows(ys)),Nat.is_eq(k,5n),Nat.is_eq(k,6n),i)

def branch(order: Cmp, b: Bool, +ys: List<&2,List<&2,Nat>>, +i: Nat, +out: S.Value, +again: S.Value, +v: S.Value,
           stop: {out == L.answer(ys,i) : S.Value}, go: {again == L.finish(ys,v) : S.Value}) ->
  {Q.load(1n,order,S.choose(S.bit(Bool.not(b)),out,Q.load(1n,order,again))) ==
   L.finish(ys,S.within(Cmp.is_lt(order),Bool.pick(S.Value,b,v,S.word(i)))) : S.Value}:
  match order b:
    case LT{} True{}: go
    case LT{} False{}: stop
    case EQ{} _: {==}
    case GT{} _: {==}

def decide(sign: Cmp, +order: Cmp, +b: Bool, +ys: List<&2,List<&2,Nat>>, +i: Nat, +out: S.Value, +again: S.Value, +v: S.Value,
           stop: {out == L.answer(ys,i) : S.Value}, go: {again == L.finish(ys,v) : S.Value}) ->
  {visit(sign,order,b,out,again) ==
   L.finish(ys,C.select(Cmp.is_lt(sign),Cmp.is_lt(order),b,i,v)) : S.Value}:
  match sign:
    case LT{}: stop
    case EQ{}: branch(order,b,ys,i,out,again,v,stop,go)
    case GT{}: branch(order,b,ys,i,out,again,v,stop,go)

def advance(+n: Nat, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value,
            ih: {v == L.finish(ys,L.follow(n,ys,next(ys,i))) : S.Value}) ->
  {one(ys,i,v) == L.finish(ys,L.follow(1n+n,ys,i)) : S.Value}:
  decide(Z.compare(i,0n),Nat.cmp(i,S.rows(ys)),Nat.is_eq(S.cell(S.row_at(ys,i),0n),7n),
    ys,i,last(ys,i),v,L.follow(n,ys,next(ys,i)),settled(ys,i),ih)

def simulate(+limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +e: Nat, +g: Nat, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {run(limit,n,record(xs,ys,p,d,h,e,g),m,i,ls) == L.finish(ys,L.follow(1n+n,ys,i)) : S.Value}:
  match n:
    case 0n:
      %advance(0n,ys,i,S.Fault{},{==}) : {run(limit,0n,record(xs,ys,p,d,h,e,g),m,i,ls) == _ : S.Value}
      stop(limit,xs,ys,p,d,h,e,g,m,i,ls)
    case 1n+ +k:
      +r = record(xs,ys,p,d,h,e,g)
      +j = next(ys,i)
      +fresh = registers(ys,r,i,ls)
      %advance(1n+k,ys,i,run(limit,k,r,m,j,fresh),simulate(limit,k,xs,ys,p,d,h,e,g,m,j,fresh)) :
        {run(limit,1n+k,record(xs,ys,p,d,h,e,g),m,i,ls) == _ : S.Value}
      step(limit,k,xs,ys,p,d,h,e,g,m,i,ls)

def admitted(sign: Cmp, order: Cmp, +v: S.Value) ->
  {prologue(sign,order,v) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),S.boundary(True{},0n),S.within(Cmp.is_lt(order),v)) : S.Value}:
  match sign order:
    case LT{} _: {==}
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def machine(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +p: Nat, +d: Nat, +h: Nat, +e: Nat, +g: Nat, +m: Nat) ->
  {W.walk(Target.code(),Target.inputs(xs,ys,a,p,d,h,e,g),m,ys) == L.result(xs,ys,a) : S.Value}:
  +n = S.rows(ys)
  +i = L.first(xs,a)
  +ls = start(xs,ys,a,p,d,h,e,g)
  +sign = Z.compare(a,0n)
  +order = Nat.cmp(a,S.rows(xs))
  +v = L.finish(ys,L.follow(1n+n,ys,i))
  +code = W.walk(Target.code(),Target.inputs(xs,ys,a,p,d,h,e,g),m,ys)
  Equal.trans(S.Value,code,prologue(sign,order,v),L.result(xs,ys,a),
    %simulate(1n+n,n,xs,ys,p,d,h,e,g,m,i,ls) : {code == prologue(sign,order,_) : S.Value}
    enter(n,xs,ys,a,p,d,h,e,g,m),
    admitted(sign,order,v))

def Target.execution(xs,ys,a,p,d,h,e,g,m):
  +xs = xs
  +ys = ys
  +a = a
  +p = p
  +d = d
  +h = h
  +e = e
  +g = g
  +m = m
  +code = W.walk(Target.code(),Target.inputs(xs,ys,a,p,d,h,e,g),m,ys)
  +tree = G.eval(T.tree(),T.inputs(xs,ys,a),S.Modulo{m})
  Equal.trans(S.Value,code,L.result(xs,ys,a),tree,machine(xs,ys,a,p,d,h,e,g,m),
    Equal.sym(S.Value,tree,L.result(xs,ys,a),Equal.trans(S.Value,tree,Model.run(xs,ys,a),L.result(xs,ys,a),
      P.source(xs,ys,a,S.Modulo{m}),L.array(xs,ys,a))))
