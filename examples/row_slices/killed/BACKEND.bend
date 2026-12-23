import Base
import ./Backedge.bend as Edge
import ./Capture.bend as C
import ./Goose.bend as G
import ./Iteration.bend as I
import ./Model.bend as Model
import ./PROOF.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SliceChain.bend as H
import ./Target.bend as Target
import ./Wasm.bend as W

def ops() -> W.Code:
  Edge.body(Target.code())

def finish(f: W.Flow, +limit: Nat, +m: Nat) -> S.Value:
  no : W.Code = W.Step{W.False32{},W.Step{W.Set{3n},W.Step{W.Br{0n},W.End{}}}}
  done : W.Code = W.Step{W.Get{4n},W.Step{W.WriteSP{},W.Step{W.Get{3n},W.End{}}}}
  W.observe(W.limited(done,W.leave(W.limited(no,W.leave(f),m,limit)),m,limit))

def columns() -> W.Slot:
  W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}}

def rows(xs: List<&2,List<&2,Nat>>, d: Nat) -> W.Slot:
  W.Rows{d,32n,columns(),xs}

def base(xs: List<&2,List<&2,Nat>>, d: Nat) -> W.Slot:
  W.RowBase{d,32n,columns(),xs}

# The loop keeps the data pointer in local 5, the row count in local 8
# and the cursor in local 7. Local 6 may hold any earlier row.
def ready(+xs: List<&2,List<&2,Nat>>, b: Nat, +d: Nat, i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Long{S.rows(xs)},W.SetAt{7n,W.Long{i},W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,base(xs,d),W.SetAt{4n,W.Saved{},W.SetAt{3n,W.get(ls,3n),
    W.SetAt{2n,W.Long{b},W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,rows(xs,d),ls}}}}}}}}}

def run(+limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, b: Nat, d: Nat, +m: Nat, i: Nat, ls: W.Locals) -> S.Value:
  finish(I.run(n,ops(),ready(xs,b,d,i,ls),m),limit,m)

def start(+xs: List<&2,List<&2,Nat>>, +a: Nat, b: Nat, +d: Nat) -> W.Locals:
  W.SetAt{8n,W.Long{S.rows(xs)},W.SetAt{5n,base(xs,d),W.SetAt{8n,rows(xs,d),W.SetAt{7n,W.Long{a},
    W.SetAt{4n,W.Saved{},Target.inputs(xs,a,b,d)}}}}}

def enter(+k: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +d: Nat, +m: Nat) ->
  {W.run_with(Target.code(),Target.inputs(xs,a,b,d),m,1n+k) ==
   run(1n+k,k,xs,b,d,m,a,start(xs,a,b,d)) : S.Value}:
  +ls = ready(xs,b,d,a,start(xs,a,b,d))
  +limit : Nat = 1n+k
  %I.ended_with(I.run(k,ops(),ls,m),m,limit) :
    {W.run_with(Target.code(),Target.inputs(xs,a,b,d),m,1n+k) == finish(_,limit,m) : S.Value}
  {==}

def registers(+xs: List<&2,List<&2,Nat>>, b: Nat, +d: Nat, +i: Nat, +ls: W.Locals) -> W.Locals:
  +row = S.row_at(xs,i)
  fields : W.Slot = W.Cell{0n,W.Long{S.cell(row,0n)},W.Cell{8n,W.Long{S.cell(row,1n)},W.Unknown{}}}
  W.SetAt{7n,W.Long{S.cell(row,1n)},
    W.SetAt{6n,W.Record{Nat.add(d,Nat.mul(i,32n)),0n,W.RowData{32n,fields}},ready(xs,b,d,i,ls)}}

# The abort for a missing row and the load that follows are separate
# tests of the same cursor.
def one(+xs: List<&2,List<&2,Nat>>, +b: Nat, +i: Nat, again: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(False{}),
    S.choose(S.bit(Nat.is_ge(i,S.rows(xs))),S.Fault{},
      S.choose(S.bit(Nat.is_lt(i,S.rows(xs))),
        S.choose(S.bit(Nat.is_ne(S.cell(S.row_at(xs,i),0n),b)),again,S.bit(True{})),S.Fault{})))

def stop(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +b: Nat, +d: Nat, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {run(limit,0n,xs,b,d,m,i,ls) == one(xs,b,i,S.Fault{}) : S.Value}:
  {==}

def step(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +b: Nat, +d: Nat, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,xs,b,d,m,i,ls) ==
   one(xs,b,i,run(limit,n,xs,b,d,m,S.cell(S.row_at(xs,i),1n),registers(xs,b,d,i,ls))) : S.Value}:
  {==}

def orders(+sign: Cmp, +place: Cmp, +hit: Bool, +v: S.Value) ->
  {S.choose(S.bit(Cmp.is_lt(sign)),S.bit(False{}),
     S.choose(S.bit(Cmp.is_ge(place)),S.Fault{},S.choose(S.bit(Cmp.is_lt(place)),
       S.choose(S.bit(Bool.not(hit)),v,S.bit(True{})),S.Fault{}))) ==
   H.step(Cmp.is_ge(sign),Cmp.is_lt(place),hit,v) : S.Value}:
  match sign place hit:
    case LT{} _ _: {==}
    case _ LT{} True{}: {==}
    case _ LT{} False{}: {==}
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}

def advance(+xs: List<&2,List<&2,Nat>>, +b: Nat, +i: Nat, +v: S.Value) ->
  {one(xs,b,i,v) == H.step(Cmp.is_ge(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),
    Nat.is_eq(S.cell(S.row_at(xs,i),0n),b),v) : S.Value}:
  orders(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.is_eq(S.cell(S.row_at(xs,i),0n),b),v)

def simulate(+limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, +b: Nat, +d: Nat, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {run(limit,n,xs,b,d,m,i,ls) == H.search(1n+n,xs,1n,False{},0n,b,i) : S.Value}:
  match n:
    case 0n:
      %advance(xs,b,i,S.Fault{}) : {run(limit,0n,xs,b,d,m,i,ls) == _ : S.Value}
      stop(limit,xs,b,d,m,i,ls)
    case 1n+ +k:
      +j = S.cell(S.row_at(xs,i),1n)
      +next = registers(xs,b,d,i,ls)
      %simulate(limit,k,xs,b,d,m,j,next) :
        {run(limit,1n+k,xs,b,d,m,i,ls) == H.step(Cmp.is_ge(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),
          Nat.is_eq(S.cell(S.row_at(xs,i),0n),b),_) : S.Value}
      %advance(xs,b,i,run(limit,k,xs,b,d,m,j,next)) : {run(limit,1n+k,xs,b,d,m,i,ls) == _ : S.Value}
      step(limit,k,xs,b,d,m,i,ls)

def Target.execution(xs,a,b,d,m):
  +xs = xs
  +a = a
  +b = b
  +d = d
  +m = m
  +n = S.rows(xs)
  +w = Model.walk(1n+n,S.table(xs),S.word(a),S.word(b),S.word(a))
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,a,b),S.Modulo{m}),w,P.source(xs,a,b,S.Modulo{m})) :
    {W.run_with(Target.code(),Target.inputs(xs,a,b,d),m,1n+n) == _ : S.Value}
  %Equal.sym(S.Value,w,H.search(1n+n,xs,1n,False{},0n,b,a),P.model(1n+n,xs,a,b,a)) :
    {W.run_with(Target.code(),Target.inputs(xs,a,b,d),m,1n+n) == _ : S.Value}
  %simulate(1n+n,n,xs,b,d,m,a,start(xs,a,b,d)) :
    {W.run_with(Target.code(),Target.inputs(xs,a,b,d),m,1n+n) == _ : S.Value}
  enter(n,xs,a,b,d,m)
