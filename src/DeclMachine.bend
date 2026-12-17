import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Query.bend as Q
import ./Cursor32.bend as D
import ./DeclCheck.bend as C
import ./DeclFrame.bend as F
import ./DeclLoop.bend as A
import ./LAWS.bend as L
import ./Iteration.bend as I
import ./Diverges.bend as V
import ./Target.bend as T

def entry(path: F.Case, +p: W.Slot, +i: Nat, +row: List<&2,Nat>) -> W.Locals:
  init : W.Locals = W.SetAt{5n,W.Saved{},W.SetAt{1n,W.Long{i},W.SetAt{0n,p,W.BaseLocals{}}}}
  read : W.Locals = W.SetAt{6n,F.node(p,i),W.SetAt{9n,F.rows(p),W.SetAt{6n,F.header(p),init}}}
  test = F.returned(path,p,i,row,7n,3n,8n,read)
  W.SetAt{3n,W.Full32{S.cell(row,8n)},test}

def scan(path: F.Case, +p: W.Slot, +i: Nat, +row: List<&2,Nat>, +n: Nat, m: Nat) -> S.Value:
  F.start(1n+n,n,p,S.cell(row,8n),entry(path,p,i,row),m)

def run(+sign: Cmp, +order: Cmp, +row: List<&2,Nat>, off: S.Value, skip: S.Value,
        last: S.Value, neg: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,order,S.choose(S.bit(Cmp.is_ge(sign)),
    Q.load(1n,order,C.selected(C.mask(row),C.tag(row),off,skip,last)),neg)),S.bit(False{}))

def initial(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: W.Slot, +m: Nat) -> S.Value:
  +row = S.row_at(xs,i)
  +n = S.rows(xs)
  run(Z.compare(i,0n),Nat.cmp(i,n),row,scan(F.Clear{},p,i,row,n,m),scan(F.Skipped{},p,i,row,n,m),
    scan(F.Last{},p,i,row,n,m),scan(F.Negative{},p,i,row,n,m))

def load(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,i,p,a,b),m,xs) == initial(xs,i,F.record(xs,p,a,b),m) : S.Value}:
  {==}

def choose(+sign: Cmp, +order: Cmp, +row: List<&2,Nat>, +off: S.Value, +skip: S.Value,
           +last: S.Value, +neg: S.Value, +out: S.Value,
           p: {off == out : S.Value}, q: {skip == out : S.Value}, r: {last == out : S.Value}) ->
  {run(sign,order,row,off,skip,last,neg) ==
   L.decide(Cmp.is_lt(sign),Cmp.is_lt(order),V.selected(row),out) : S.Value}:
  match sign order:
    case LT{} _: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}
    case EQ{} LT{}: C.same(row,off,skip,last,out,p,q,r)
    case GT{} LT{}: C.same(row,off,skip,last,out,p,q,r)

def loop(+path: F.Case, +xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {scan(path,F.record(xs,p,a,b),i,S.row_at(xs,i),S.rows(xs),m) ==
   L.scan(1n+S.rows(xs),xs,D.value(xs,i,8n)) : S.Value}:
  +ptr = F.record(xs,p,a,b)
  +n = S.rows(xs)
  +row = S.row_at(xs,i)
  +j = S.cell(row,8n)
  +ls = entry(path,ptr,i,row)
  Equal.trans(S.Value,scan(path,ptr,i,row,n,m),F.run(1n+n,n,ptr,j,ls,m),L.scan(1n+n,xs,j),
    F.resume(1n+n,I.run(n,F.ops(),F.ready(ptr,j,ls),m),m),A.simulate(n,xs,j,p,a,b,m,1n+n,ls))

def compiled(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,i,p,a,b),m,xs) == L.result(xs,i) : S.Value}:
  +ptr = F.record(xs,p,a,b)
  +row = S.row_at(xs,i)
  +n = S.rows(xs)
  +out = L.scan(1n+n,xs,S.cell(row,8n))
  Equal.trans(S.Value,W.walk(T.code(),T.inputs(xs,i,p,a,b),m,xs),initial(xs,i,ptr,m),L.result(xs,i),
    load(xs,i,p,a,b,m),
    choose(Z.compare(i,0n),Nat.cmp(i,n),row,
      scan(F.Clear{},ptr,i,row,n,m),scan(F.Skipped{},ptr,i,row,n,m),
      scan(F.Last{},ptr,i,row,n,m),scan(F.Negative{},ptr,i,row,n,m),out,
      loop(F.Clear{},xs,i,p,a,b,m),loop(F.Skipped{},xs,i,p,a,b,m),loop(F.Last{},xs,i,p,a,b,m)))
