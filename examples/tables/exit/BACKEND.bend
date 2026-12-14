import Base
import ./PathBound.bend as D
import ./Capture.bend as T
import ./Goose.bend as G
import ./Iteration.bend as I
import ./LAWS.bend as A
import ./Model.bend as Model
import ./PathBranch.bend as B
import ./PROOF.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

# Preserve all rows and both base pointers throughout the search.
type Memory is Data:
  Tables{frames: List<&2,List<&2,Nat>>, slots: List<&2,List<&2,Nat>>, frame: Nat,
         address: Nat, frames_at: Nat, slots_at: Nat}

def record(mem: Memory, at: Nat) -> W.Slot:
  match mem:
    case Tables{fs,xs,f,p,d,e}:
      head : W.Slot = W.Rows{d,704n,W.Column{318n,36n,W.Word{},W.Unknown{}},fs}
      cols : W.Slot = W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Dword{},W.Unknown{}}}
      exits : W.Slot = W.Rows{e,53n,cols,xs}
      W.Record{p,at,W.Cell{256n,W.Inline{head},W.Cell{336n,W.Inline{exits},
        W.Cell{2592n,W.Long{f},W.Unknown{}}}}}

def start(+fs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +f: Nat, node: Nat,
          +p: Nat, +d: Nat, +e: Nat) -> W.Locals:
  head : W.Slot = W.Rows{d,704n,W.Column{318n,36n,W.Word{},W.Unknown{}},fs}
  +mem : Memory = Tables{fs,xs,f,p,d,e}
  W.SetAt{3n,W.Long{A.first(fs,f)},W.SetAt{4n,W.Long{f},W.SetAt{3n,head,
    W.SetAt{6n,record(mem,256n),W.SetAt{5n,W.Saved{},Target.inputs(fs,xs,f,node,p,d,e)}}}}}

def ready(mem: Memory, node: Nat, i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.Saved{},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{i},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{node},W.SetAt{0n,record(mem,0n),ls}}}}}}}}}

def run(+limit: Nat, n: Nat, mem: Memory, +node: Nat, +m: Nat, i: Nat, ls: W.Locals) -> S.Value:
  match mem:
    case Tables{fs,+xs,f,p,d,e}:
      +state : Memory = Tables{fs,xs,f,p,d,e}
      B.finish(I.run(n,B.ops(),ready(state,node,i,ls),m),limit,m)

def enter(+k: Nat, +fs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +f: Nat, +node: Nat,
          +p: Nat, +d: Nat, +e: Nat, +m: Nat) ->
  {W.run_with(Target.code(),Target.inputs(fs,xs,f,node,p,d,e),m,1n+k) ==
    Q.load(1n,Nat.cmp(f,S.rows(fs)),run(1n+k,k,Tables{fs,xs,f,p,d,e},node,m,A.first(fs,f),
      start(fs,xs,f,node,p,d,e))) : S.Value}:
  +mem : Memory = Tables{fs,xs,f,p,d,e}
  +ls = ready(mem,node,A.first(fs,f),start(fs,xs,f,node,p,d,e))
  +limit : Nat = 1n+k
  %I.ended_with(I.run(k,B.ops(),ls,m),m,limit) :
    {W.run_with(Target.code(),Target.inputs(fs,xs,f,node,p,d,e),m,1n+k) ==
     Q.load(1n,Nat.cmp(f,S.rows(fs)),B.finish(_,limit,m)) : S.Value}
  {==}

def one(+xs: List<&2,List<&2,Nat>>, +i: Nat, node: Nat, again: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),
    B.guard(A.gate(node),S.row_at(xs,i),Nat.cmp(i,S.rows(xs)),i,again),S.word(i))

def cached(rows: W.Slot, header: W.Slot, ls: W.Locals) -> W.Locals:
  W.SetAt{4n,rows,W.SetAt{6n,header,ls}}

def registers(mem: Memory, node: Nat, +i: Nat, ls: W.Locals) -> W.Locals:
  match mem:
    case Tables{fs,+xs,f,p,d,+e}:
      +state : Memory = Tables{fs,xs,f,p,d,e}
      +header = record(state,336n)
      cols : W.Slot = W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Dword{},W.Unknown{}}}
      +rows : W.Slot = W.Rows{e,53n,cols,xs}
      W.SetAt{3n,W.Long{P.next(xs,i)},cached(rows,header,cached(rows,header,ready(state,node,i,ls)))}

def stop(+limit: Nat, fs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, f: Nat, +node: Nat,
         p: Nat, d: Nat, e: Nat, m: Nat, +i: Nat, ls: W.Locals) ->
  {run(limit,0n,Tables{fs,xs,f,p,d,e},node,m,i,ls) == one(xs,i,node,S.Fault{}) : S.Value}:
  {==}

def step(+limit: Nat, +n: Nat, +fs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +f: Nat, +node: Nat,
         +p: Nat, +d: Nat, +e: Nat, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,Tables{fs,xs,f,p,d,e},node,m,i,ls) ==
   one(xs,i,node,run(limit,n,Tables{fs,xs,f,p,d,e},node,m,P.next(xs,i),
     registers(Tables{fs,xs,f,p,d,e},node,i,ls))) : S.Value}:
  {==}

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +node: Nat, +i: Nat, +v: S.Value,
            ih: {v == P.spec(n,xs,node,P.next(xs,i)) : S.Value}) ->
  {one(xs,i,node,v) == P.spec(1n+n,xs,node,i) : S.Value}:
  %Equal.sym(S.Value,v,P.spec(n,xs,node,P.next(xs,i)),ih) :
    {one(xs,i,node,_) == P.spec(1n+n,xs,node,i) : S.Value}
  B.decide(False{},Z.compare(i,0n),A.gate(node),S.row_at(xs,i),Nat.cmp(i,S.rows(xs)),i,
    P.spec(n,xs,node,P.next(xs,i)))

def simulate(+limit: Nat, n: Nat, +fs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +f: Nat, +node: Nat,
             +p: Nat, +d: Nat, +e: Nat, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {run(limit,n,Tables{fs,xs,f,p,d,e},node,m,i,ls) == P.spec(1n+n,xs,node,i) : S.Value}:
  match n:
    case 0n:
      %advance(0n,xs,node,i,S.Fault{},{==}) :
        {run(limit,0n,Tables{fs,xs,f,p,d,e},node,m,i,ls) == _ : S.Value}
      stop(limit,fs,xs,f,node,p,d,e,m,i,ls)
    case 1n+ +k:
      +mem : Memory = Tables{fs,xs,f,p,d,e}
      +j = P.next(xs,i)
      +next = registers(mem,node,i,ls)
      %advance(1n+k,xs,node,i,run(limit,k,mem,node,m,j,next),
          simulate(limit,k,fs,xs,f,node,p,d,e,m,j,next)) :
        {run(limit,1n+k,mem,node,m,i,ls) == _ : S.Value}
      step(limit,k,fs,xs,f,node,p,d,e,m,i,ls)

def load(order: Cmp, +v: S.Value, +w: S.Value, eq: {v == w : S.Value}) ->
  {Q.load(1n,order,v) == S.within(Cmp.is_lt(order),w) : S.Value}:
  match order:
    case LT{}:
      eq
    case EQ{}:
      {==}
    case GT{}:
      {==}

def budget(n: Nat, +fs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +f: Nat, +node: Nat,
           +p: Nat, +d: Nat, +e: Nat, +m: Nat) ->
  {W.run_with(Target.code(),Target.inputs(fs,xs,f,node,p,d,e),m,n) == P.bounded(n,fs,xs,f,node) : S.Value}:
  match n:
    case 0n:
      %load(Nat.cmp(f,S.rows(fs)),S.Fault{},S.Fault{},{==}) :
        {W.run_with(Target.code(),Target.inputs(fs,xs,f,node,p,d,e),m,0n) == _ : S.Value}
      {==}
    case 1n+ +k:
      +mem : Memory = Tables{fs,xs,f,p,d,e}
      +value = W.run_with(Target.code(),Target.inputs(fs,xs,f,node,p,d,e),m,1n+k)
      +i = A.first(fs,f)
      +ls = start(fs,xs,f,node,p,d,e)
      %load(Nat.cmp(f,S.rows(fs)),run(1n+k,k,mem,node,m,i,ls),P.spec(1n+k,xs,node,i),
        simulate(1n+k,k,fs,xs,f,node,p,d,e,m,i,ls)) : {value == _ : S.Value}
      enter(k,fs,xs,f,node,p,d,e,m)

def cutoff(+n: Nat, +fs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +f: Nat, +node: Nat,
           +p: Nat, +d: Nat, +e: Nat, +m: Nat) ->
  D.Cutoff(S.rows(xs),n,W.run_with(Target.code(),Target.inputs(fs,xs,f,node,p,d,e),m,n),
    Model.run(fs,xs,f,node)):
  P.cutoff(n,fs,xs,f,node,W.run_with(Target.code(),Target.inputs(fs,xs,f,node,p,d,e),m,n),
    budget(n,fs,xs,f,node,p,d,e,m))

def Target.execution(fs,xs,f,node,p,d,e,m):
  +fs = fs
  +xs = xs
  +f = f
  +node = node
  +p = p
  +d = d
  +e = e
  +m = m
  +value = W.walk(Target.code(),Target.inputs(fs,xs,f,node,p,d,e),m,xs)
  %Equal.sym(S.Value,G.eval(T.tree(),T.inputs(fs,xs,f,node),S.Modulo{m}),Model.run(fs,xs,f,node),
    P.source(fs,xs,f,node,S.Modulo{m})) : {value == _ : S.Value}
  D.answer(value,Model.run(fs,xs,f,node),S.rows(xs),cutoff(1n+S.rows(xs),fs,xs,f,node,p,d,e,m))
