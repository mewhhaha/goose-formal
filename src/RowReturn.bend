import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./PROOF.bend as User
import ./Residue.bend as R
import ./Complement.bend as Cc
import ./SignedOrder.bend as O
import ./Wasm.bend as W
import ./Target.bend as T
import ./LAWS.bend as L
import ./RowReverse.bend as Rev
import ./RowBranch.bend as J
import ./RowStack.bend as Stack
import ./BucketIndex.bend as Bi
import ./RowMemory.bend as Mem
import ./RowFlow.bend as Flow
import ./RowRetreat.bend as Back

def decide(+k: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat,
            +ptrs: Mem.Pointers, +ls: W.Locals, +copied: W.Slot, +m: Nat, +sign: Bool,
            +eq: {Z.high(63n,1n+k) == sign : Bool}, inside: Z.Below(k,S.rows(xs)),
            ih: {Back.after(k,1n+k,k,xs,x,y,ptrs,ls,copied,m) == S.Good{Rev.answer(k,xs,L.find(x,y))} : S.Value}) ->
  {Back.turn(k,1n+k,sign,k,xs,x,y,ptrs,ls,copied,m) == S.Good{Rev.answer(1n+k,xs,L.find(x,y))} : S.Value}:
  match sign:
    case True{}: Rev.stop(k,xs,L.find(x,y),eq)
    case False{}:
      +q = L.find(x,y)
      +row = S.row_at(xs,k)
      +out : S.Value = S.Good{Rev.answer(1n+k,xs,q)}
      +tail = Back.after(k,1n+k,k,xs,x,y,ptrs,ls,copied,m)
      %Equal.sym(Cmp,Nat.cmp(k,S.rows(xs)),LT{},O.less(k,S.rows(xs),inside)) :
        {J.bounds(J.Embedded{},_,q,row,tail) == out : S.Value}
      %Rev.step(k,xs,q,tail,eq,ih) : {J.bounds(J.Embedded{},LT{},q,row,tail) == _ : S.Value}
      J.pick(q,row,tail)

def walk(+n: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat,
            +ptrs: Mem.Pointers, +ls: W.Locals, +copied: W.Slot, +m: Nat,
         room: Z.Below(n,1n+S.rows(xs)) & Z.Below(n,1n+S.rows(xs))) ->
  {Back.attempt(n,n,xs,x,y,ptrs,ls,copied,m) == S.Good{Rev.answer(n,xs,L.find(x,y))} : S.Value}:
  match n:
    case 0n: Back.stop(xs,x,y,ptrs,ls,copied,m)
    case 1n+ +k:
      (inside,h) = room
      +out : S.Value = S.Good{Rev.answer(1n+k,xs,L.find(x,y))}
      +r = Stack.program(xs,ptrs)
      ready = Stack.ready(User.pair(),r,x,y,1n+k,ls)
      ih = walk(k,xs,x,y,ptrs,Stack.advance(User.pair(),r,k,ready),Mem.data(Mem.payload(r),k),m,
        Cc.twice(k,1n+S.rows(xs),A.weaken(k,S.rows(xs),h)))
      +sign = Z.high(63n,1n+k)
      +sub = S.difference(64n,1n+k,1n)
      %Equal.sym(S.Value,Back.attempt(1n+k,1n+k,xs,x,y,ptrs,ls,copied,m),
        Back.turn(k,1n+k,sign,sub,xs,x,y,ptrs,ls,copied,m),Back.step(k,1n+k,xs,x,y,ptrs,ls,copied,m)) : {_ == out : S.Value}
      %Equal.sym(Nat,sub,k,Bi.same(64n,k)) :
        {Back.turn(k,1n+k,sign,_,xs,x,y,ptrs,ls,copied,m) == out : S.Value}
      decide(k,xs,x,y,ptrs,ls,copied,m,sign,{==},inside,ih)

def run(+xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat,
        +ptrs: Mem.Pointers, +args: W.Locals, +m: Nat) -> W.Flow:
  +n = S.rows(xs)
  ls = Stack.initial(User.pair(),Stack.program(xs,ptrs),n,args)
  Back.flow(n,n,xs,x,y,ptrs,ls,W.Unknown{},m)

def load(+xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat,
         +ptrs: Mem.Pointers, +args: W.Locals, +m: Nat,
         init: {W.walk(T.code(),args,m,xs) == Back.finish(1n+S.rows(xs),
          Flow.execute(True{},W.End{},run(xs,x,y,ptrs,args,m),m,1n+S.rows(xs)),m) : S.Value}) ->
  {W.walk(T.code(),args,m,xs) == S.Good{Rev.answer(S.rows(xs),xs,L.find(x,y))} : S.Value}:
  +n = S.rows(xs)
  +ls = Stack.initial(User.pair(),Stack.program(xs,ptrs),n,args)
  %walk(n,xs,x,y,ptrs,ls,W.Unknown{},m,(R.self(n),R.self(n))) :
    {W.walk(T.code(),args,m,xs) == _ : S.Value}
  %Flow.ended(True{},run(xs,x,y,ptrs,args,m),m,1n+n) :
    {W.walk(T.code(),args,m,xs) == Back.finish(1n+n,_,m) : S.Value}
  init
