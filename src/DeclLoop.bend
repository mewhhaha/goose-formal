import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Query.bend as Q
import ./Cursor32.bend as D
import ./DeclCheck.bend as C
import ./DeclFrame.bend as F
import ./LAWS.bend as L
import ./LinkedGuard.bend as J
import ./Sentinel.bend as N
import ./Diverges.bend as V

def back(path: F.Case, +p: W.Slot, +row: List<&2,Nat>, +j: Nat, ls: W.Locals) -> W.Locals:
  +i = D.wide(j)
  test = F.returned(path,p,i,row,6n,4n,7n,F.ready(p,j,ls))
  W.SetAt{3n,W.Full32{S.cell(row,6n)},W.SetAt{10n,W.Long{i},
    W.SetAt{9n,F.rows(p),W.SetAt{6n,F.header(p),test}}}}

def step(stop: Cmp, sign: Cmp, +order: Cmp, +row: List<&2,Nat>,
         off: S.Value, skip: S.Value, last: S.Value, neg: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(stop)),S.bit(False{}),
    S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,order,
      C.selected(C.mask(row),C.tag(row),Q.load(1n,order,off),
        Q.load(1n,order,skip),Q.load(1n,order,last))),Q.load(1n,order,neg)))

def again(+limit: Nat, n: Nat, +p: W.Slot, +j: Nat, ls: W.Locals, m: Nat,
          +row: List<&2,Nat>, path: F.Case) -> S.Value:
  F.run(limit,n,p,S.cell(row,6n),back(path,p,row,j,ls),m)

def one(+xs: List<&2,List<&2,Nat>>, +j: Nat, off: S.Value, skip: S.Value,
        last: S.Value, neg: S.Value) -> S.Value:
  +i = D.wide(j)
  step(Z.compare32(j,0n),Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),S.row_at(xs,i),off,skip,last,neg)

def turn(+limit: Nat, +n: Nat, +p: W.Slot, +j: Nat, +ls: W.Locals, +m: Nat, +xs: List<&2,List<&2,Nat>>) -> S.Value:
  +row = S.row_at(xs,D.wide(j))
  one(xs,j,again(limit,n,p,j,ls,m,row,F.Clear{}),again(limit,n,p,j,ls,m,row,F.Skipped{}),
    again(limit,n,p,j,ls,m,row,F.Last{}),again(limit,n,p,j,ls,m,row,F.Negative{}))

def next(+xs: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +b: Nat,
         +m: Nat, +limit: Nat, +ls: W.Locals, +n: Nat) ->
  {F.run(limit,1n+n,F.record(xs,p,a,b),j,ls,m) ==
   turn(limit,n,F.record(xs,p,a,b),j,ls,m,xs) : S.Value}:
  {==}

def stop(+xs: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +b: Nat,
         +m: Nat, +limit: Nat, +ls: W.Locals) ->
  {F.run(limit,0n,F.record(xs,p,a,b),j,ls,m) ==
   one(xs,j,S.Fault{},S.Fault{},S.Fault{},S.Fault{}) : S.Value}:
  {==}

def choose(+sign: Cmp, +order: Cmp, +row: List<&2,Nat>, +off: S.Value, +skip: S.Value,
           +last: S.Value, +neg: S.Value, +out: S.Value,
           p: {off == out : S.Value}, q: {skip == out : S.Value}, r: {last == out : S.Value}) ->
  {step(sign,sign,order,row,off,skip,last,neg) ==
   N.step(Cmp.is_lt(sign),Cmp.is_lt(order),V.selected(row),S.bit(True{}),S.bit(False{}),out) : S.Value}:
  match sign order:
    case LT{} _: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}
    case EQ{} LT{}: C.same(row,off,skip,last,out,p,q,r)
    case GT{} LT{}: C.same(row,off,skip,last,out,p,q,r)

def branch(+n: Nat, +xs: List<&2,List<&2,Nat>>, +j: Nat, +off: S.Value, +skip: S.Value,
           +last: S.Value, +neg: S.Value,
           p: {off == L.scan(n,xs,D.value(xs,D.wide(j),6n)) : S.Value},
           q: {skip == L.scan(n,xs,D.value(xs,D.wide(j),6n)) : S.Value},
           r: {last == L.scan(n,xs,D.value(xs,D.wide(j),6n)) : S.Value}) ->
  {one(xs,j,off,skip,last,neg) == L.scan(1n+n,xs,j) : S.Value}:
  +i = D.wide(j)
  +order = Nat.cmp(i,S.rows(xs))
  +row = S.row_at(xs,i)
  +out = L.scan(n,xs,S.cell(row,6n))
  +sign = Z.compare(i,0n)
  %Equal.sym(Cmp,Z.compare32(j,0n),sign,J.zero(j)) :
    {step(_,sign,order,row,off,skip,last,neg) == L.scan(1n+n,xs,j) : S.Value}
  choose(sign,order,row,off,skip,last,neg,out,p,q,r)

def simulate(n: Nat, +xs: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +b: Nat,
             +m: Nat, +limit: Nat, +ls: W.Locals) ->
  {F.run(limit,n,F.record(xs,p,a,b),j,ls,m) == L.scan(1n+n,xs,j) : S.Value}:
  match n:
    case 0n:
      %Equal.sym(S.Value,F.run(limit,0n,F.record(xs,p,a,b),j,ls,m),
        one(xs,j,S.Fault{},S.Fault{},S.Fault{},S.Fault{}),stop(xs,j,p,a,b,m,limit,ls)) :
        {_ == L.scan(1n,xs,j) : S.Value}
      branch(0n,xs,j,S.Fault{},S.Fault{},S.Fault{},S.Fault{},{==},{==},{==})
    case 1n+ +k:
      +ptr = F.record(xs,p,a,b)
      +row = S.row_at(xs,D.wide(j))
      +succ = S.cell(row,6n)
      %Equal.sym(S.Value,F.run(limit,1n+k,ptr,j,ls,m),turn(limit,k,ptr,j,ls,m,xs),
         next(xs,j,p,a,b,m,limit,ls,k)) :
        {_ == L.scan(1n+(1n+k),xs,j) : S.Value}
      branch(1n+k,xs,j,
        again(limit,k,ptr,j,ls,m,row,F.Clear{}),again(limit,k,ptr,j,ls,m,row,F.Skipped{}),
        again(limit,k,ptr,j,ls,m,row,F.Last{}),again(limit,k,ptr,j,ls,m,row,F.Negative{}),
        simulate(k,xs,succ,p,a,b,m,limit,back(F.Clear{},ptr,row,j,ls)),
        simulate(k,xs,succ,p,a,b,m,limit,back(F.Skipped{},ptr,row,j,ls)),
        simulate(k,xs,succ,p,a,b,m,limit,back(F.Last{},ptr,row,j,ls)))
