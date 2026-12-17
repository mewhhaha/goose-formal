import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeCode.bend as C
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./SizeConnect.bend as N
import ./SizeCursor.bend as U
import ./Signed.bend as Z
import ./SizeProbe.bend as K
import ./CallPath.bend as P

import ./SizeGate.bend as E

def hop() -> W.Code:
  E.advance(W.End{})

def resume(child: W.Code,ls: W.Locals,f: W.Flow,+m: Nat) -> W.Flow:
  W.exec(hop(),W.leave(W.exec(A.after(28n,E.call(child)),W.resume(f,ls),m)),m)

def run(child: W.Code,p: W.Slot,j: Nat,ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  E.tested(child,W.End{},p,j,ls,ys,m)

def pending(child: W.Code,+p: W.Slot,j: Nat,ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat,receiver: W.Slot) -> W.Flow:
  +base = E.ready(p,ls,j)
  W.exec(hop(),W.leave(E.start(A.after(16n,E.call(child)),base,ys,receiver,W.EmptyStack{},m)),m)

def next(+ls: W.Locals,row: List<&2,Nat>,c: W.Slot,ys: List<&2,List<&2,Nat>>) -> U.Head:
  U.EnterSize{W.get(ls,0n),W.get(ls,1n),W.Long{D.wide(row,6n)},c,R.state(ys)}

def guard(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
          +m: Nat,+child: W.Code,+j: Nat) ->
  {U.look(run(child,R.owner(a,xs),j,ls,ys,m)) ==
    Bool.pick(U.Head,Bool.not(D.active(S.row_at(xs,j))),
      next(ls,S.row_at(xs,j),W.get(ls,3n),ys),
      U.look(pending(child,R.owner(a,xs),j,ls,ys,m,W.get(ls,0n)))) : U.Head}:
  {==}

def child(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          ls: W.Locals,m: Nat,code: W.Code,j: Nat) -> W.Flow:
  +k = D.wide(S.row_at(xs,j),10n)
  +base = K.params(False{},R.owner(a,xs),k,W.shared(ls))
  W.exec(code,R.start(base,ys),m)

def invoke(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
           +m: Nat,+code: W.Code,+j: Nat) ->
  {U.look(pending(code,R.owner(a,xs),j,ls,ys,m,R.owner(a,xs))) ==
   U.look(resume(code,E.ready(R.owner(a,xs),ls,j),child(a,xs,ys,ls,m,code,j),m)) : U.Head}:
  {==}

def after(code: W.Code,ls: W.Locals,r: D.Reply,+m: Nat) -> W.Flow:
  W.exec(hop(),W.leave(W.exec(A.after(28n,E.call(code)),R.bind(R.end(r),ls),m)),m)


def compare(code: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>, +c: D.Class,+m: Nat,v: W.Slot) -> U.Head:
  +base : W.Locals = W.SetAt{5n,W.Long{D.size(c)},ls}
  +test = A.after(2n,A.block(29n,E.call(code)))
  +g = E.start(test,base,ys,v,R.value(D.size(c)),m)
  U.look(W.exec(hop(),W.leave(W.exec(W.End{},W.leave(g),m)),m))

def choose(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+acc: D.Class,+c: D.Class,x: W.Slot) -> U.Head:
  Bool.pick(U.Head,Cmp.is_le(Z.compare(D.size(c),D.size(acc))),next(ls,row,x,ys),
    next(ls,row,W.Long{D.size(c)},ys))

def execute(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +ls: W.Locals,m: Nat,code: W.Code,+j: Nat,+acc: D.Class,+c: D.Class) ->
  {compare(code,E.ready(R.owner(a,xs),ls,j),ys,c,m,W.Long{D.size(acc)}) ==
   choose(ls,ys,S.row_at(xs,j),acc,c,W.get(ls,3n)) : U.Head}:
  {==}

def max(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+acc: D.Class,+c: D.Class) ->
  {choose(ls,ys,row,acc,c,W.Long{D.size(acc)}) ==
   next(ls,row,W.Long{D.size(D.maximum(acc,c))},ys) : U.Head}:
  match acc c:
    case D.Class0{} D.Class0{}: {==}
    case D.Class0{} D.Class1{}: {==}
    case D.Class0{} D.Class2{}: {==}
    case D.Class1{} D.Class0{}: {==}
    case D.Class1{} D.Class1{}: {==}
    case D.Class1{} D.Class2{}: {==}
    case D.Class2{} D.Class0{}: {==}
    case D.Class2{} D.Class1{}: {==}
    case D.Class2{} D.Class2{}: {==}

def finish(+ls: W.Locals,row: List<&2,Nat>,r: D.Reply) -> U.Head:
  match r:
    case D.Failed{}: U.NoHead{}
    case D.Sized{c,ys}: next(ls,row,W.Long{D.size(c)},ys)

def maximum(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+r: D.Reply,+ls: W.Locals,+m: Nat,+code: W.Code,+j: Nat,
            +acc: D.Class,+v: {W.get(ls,3n) == W.Long{D.size(acc)} : W.Slot}) ->
  {U.look(after(code,E.ready(R.owner(a,xs),ls,j),r,m)) ==
   finish(ls,S.row_at(xs,j),D.join(acc,r)) : U.Head}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{+c,+ys}:
      +row = S.row_at(xs,j)
      +base = E.ready(R.owner(a,xs),ls,j)
      +rhs = next(ls,row,W.Long{D.size(D.maximum(acc,c))},ys)
      %Equal.sym(W.Slot,W.get(ls,3n),W.Long{D.size(acc)},v) :
        {compare(code,base,ys,c,m,_) == rhs : U.Head}
      %Equal.sym(U.Head,compare(code,base,ys,c,m,W.Long{D.size(acc)}),choose(ls,ys,row,acc,c,W.get(ls,3n)),
        execute(a,xs,ys,ls,m,code,j,acc,c)) :
        {_ == rhs : U.Head}
      %Equal.sym(W.Slot,W.get(ls,3n),W.Long{D.size(acc)},v) :
        {choose(ls,ys,row,acc,c,_) == rhs : U.Head}
      max(ls,ys,row,acc,c)

def path(+f: W.Flow) -> {U.look(f) == U.look(F.path(f)) : U.Head}:
  match f:
    case W.Fork{True{},l,r}: path(l)
    case W.Fork{False{},l,r}: path(r)
    case W.Run{ls,W.EmptyStack{},st}: {==}
    case W.Run{ls,W.Push{_,_},st}: {==}
    case W.Trap{}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{v,st}: {==}

def use(+f: W.Flow,+g: W.Flow,+v: U.Head,ok: {F.path(f) == F.path(g) : W.Flow},end: {U.look(g) == v : U.Head}) ->
  {U.look(f) == v : U.Head}:
  %Equal.sym(U.Head,U.look(f),U.look(F.path(f)),path(f)) : {_ == v : U.Head}
  %Equal.sym(W.Flow,F.path(f),F.path(g),ok) : {U.look(_) == v : U.Head}
  %path(g) : {_ == v : U.Head}
  end

def joined(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+r: D.Reply,+ls: W.Locals,+m: Nat,+code: W.Code,+j: Nat,
           +acc: D.Class,+f: W.Flow,ok: {R.finish(f) == R.end(r) : W.Flow},
           +v: {W.get(ls,3n) == W.Long{D.size(acc)} : W.Slot}) ->
  {U.look(resume(code,E.ready(R.owner(a,xs),ls,j),f,m)) ==
   finish(ls,S.row_at(xs,j),D.join(acc,r)) : U.Head}:
  +base = E.ready(R.owner(a,xs),ls,j)
  +t = A.after(28n,E.call(code))
  +entry = W.resume(f,base)
  +exit = R.bind(R.end(r),base)
  +result = finish(ls,S.row_at(xs,j),D.join(acc,r))
  use(resume(code,base,f,m),after(code,base,r,m),result,
    P.block(hop(),W.exec(t,entry,m),W.exec(t,exit,m),m,F.exec(t,entry,m,exit,R.call(f,base,r,ok))),
    maximum(a,xs,r,ls,m,code,j,acc,v))

def lookup(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,j: Nat,m: Nat) -> D.Reply:
  +k = D.wide(S.row_at(xs,j),10n)
  D.run(s,S.Modulo{m},xs,ys,D.At{k},D.Class0{})

def change(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+acc: D.Class,m: Nat) -> D.Reply:
  Bool.pick(D.Reply,D.active(S.row_at(xs,j)),D.join(acc,lookup(s,xs,ys,j,m)),D.Sized{acc,ys})

def select(+b: Bool,+ls: W.Locals,+row: List<&2,Nat>,+ys: List<&2,List<&2,Nat>>,+acc: D.Class,+r: D.Reply,
           +pending: U.Head,ok: {pending == finish(ls,row,r) : U.Head},
           v: {W.get(ls,3n) == W.Long{D.size(acc)} : W.Slot}) ->
  {Bool.pick(U.Head,Bool.not(b),next(ls,row,W.get(ls,3n),ys),pending) ==
   finish(ls,row,Bool.pick(D.Reply,b,r,D.Sized{acc,ys})) : U.Head}:
  match b:
    case True{}: ok
    case False{}:
      %v : {next(ls,row,W.get(ls,3n),ys) == next(ls,row,_,ys) : U.Head}
      {==}

def simulate(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
             +m: Nat,+j: Nat,+acc: D.Class,ih: N.Query(s,a,xs,m),
             rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+v: {W.get(ls,3n) == W.Long{D.size(acc)} : W.Slot},
             length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {U.look(run(C.code(s),R.owner(a,xs),j,ls,ys,m)) ==
   finish(ls,S.row_at(xs,j),change(s,xs,ys,j,acc,m)) : U.Head}:
  +p = R.owner(a,xs)
  +base = E.ready(p,ls,j)
  +row = S.row_at(xs,j)
  +k = D.wide(row,10n)
  +code = C.code(s)
  +r = lookup(s,xs,ys,j,m)
  +f = child(a,xs,ys,ls,m,code,j)
  +rhs = finish(ls,row,change(s,xs,ys,j,acc,m))
  +skip = next(ls,row,W.get(ls,3n),ys)
  +b = D.active(row)
  +waiting = U.look(pending(code,p,j,ls,ys,m,W.get(ls,0n)))
  +g = U.look(resume(code,base,f,m))
  %Equal.sym(U.Head,U.look(run(code,p,j,ls,ys,m)),Bool.pick(U.Head,Bool.not(b),skip,waiting),
    guard(a,xs,ys,ls,m,code,j)) : {_ == rhs : U.Head}
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    {Bool.pick(U.Head,Bool.not(b),skip,U.look(pending(code,p,j,ls,ys,m,_))) == rhs : U.Head}
  %Equal.sym(U.Head,U.look(pending(code,p,j,ls,ys,m,p)),g,invoke(a,xs,ys,ls,m,code,j)) :
    {Bool.pick(U.Head,Bool.not(b),skip,_) == rhs : U.Head}
  select(b,ls,row,ys,acc,D.join(acc,r),g,joined(a,xs,r,ls,m,code,j,acc,f,
    ih(ys,k,False{},W.shared(ls),length),v),v)
