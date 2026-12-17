import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as P
import ./CallPath.bend as C
import ./ArrayFrame.bend as F
import ./Target.bend as T
import ./UnsignedQuery.bend as U
import ./Signed.bend as Z
import ./ScalarCall.bend as A
import ./SizeMachine.bend as M
import ./TypeSize.bend as Y
import ./TypeRow.bend as R
import ./Tables.bend as Q

def base(w: Bool) -> W.Locals:
  W.FlagAt{78n,52n,1n,w,W.BaseLocals{}}

def body(code: W.Code, xs: List<&2,List<&2,Nat>>, i: Nat, w: Bool, r: Nat, d: Nat, h: Nat, m: Nat) -> W.Flow:
  ls : W.Locals = W.SetAt{0n,F.tree(xs,r,d,h),W.SetAt{1n,W.Long{i},base(w)}}
  W.exec(code,W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}},m)

def width(+xs: List<&2,List<&2,Nat>>, +i: Nat, +w: Bool, +r: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {A.project(body(T.callee1883(),xs,i,w,r,d,h,m)) == S.word(Y.answer(xs,i,w)) : S.Value}:
  +n = S.rows(xs)
  +f = A.project(body(T.callee1883(),xs,i,w,r,d,h,m))
  +v = S.word(Y.answer(xs,i,w))
  +a = Y.source(Y.small(i),R.negative(i),R.past(i,n),Nat.is_lt(i,n),S.row_at(xs,i),w,S.Exact{})
  Equal.trans(S.Value,f,a,v,
    M.compiled(Z.compare(i,13n),R.negative(i),R.past(i,n),Nat.sub(Q.checks(T.callee1883()),1n),
      Nat.cmp(i,n),S.row_at(xs,i),w,S.Exact{}),
    Y.measured(xs,i,w))

def unsigned(+xs: List<&2,List<&2,Nat>>, +i: Nat, +w: Bool, +r: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {A.project(body(T.callee1881(),xs,i,w,r,d,h,m)) == S.bit(U.answer(xs,i)) : S.Value}:
  +f = A.project(body(T.callee1881(),xs,i,w,r,d,h,m))
  +v = S.bit(U.answer(xs,i))
  +a = U.source(xs,i,S.Exact{})
  Equal.trans(S.Value,f,a,v,U.compiled(xs,i,Q.checks(T.callee1881()),Q.helper_checks(T.callee1881()),S.Exact{}),
    U.exact(xs,i,S.Exact{}))

def request(k: Nat, index: W.Immediate, b: W.Code, t: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Get{k},W.Call{index,2n,b,t}}}

def both(+index: W.Immediate, +b: W.Code, t: W.Code) -> W.Code:
  request(6n,index,b,request(7n,index,b,t))

# The first result stays on the operand stack through the second
# call. Use a symbolic callee here to avoid duplicating its branches.
def pair(+index: W.Immediate, +b: W.Code, +tail: W.Code, +first: W.Flow, +second: W.Flow,
         +ls: W.Locals, +m: Nat, +a: S.Atom, +slot: W.Slot, +c: S.Atom,
         one: {A.project(first) == S.Good{a} : S.Value},
         two: {A.project(second) == S.Good{c} : S.Value},
         again: {W.exec(request(7n,index,b,tail),A.push(a,ls,W.EmptyStack{}),m) ==
                  W.exec(tail,W.restore(W.Push{slot,W.EmptyStack{}},W.resume(second,ls)),m) : W.Flow}) ->
  {P.path(W.exec(request(7n,index,b,tail),W.resume(first,ls),m)) ==
   P.path(W.exec(tail,A.push(c,ls,W.Push{slot,W.EmptyStack{}}),m)) : W.Flow}:
  +next = request(7n,index,b,tail)
  +s : W.Stack = W.Push{slot,W.EmptyStack{}}
  +lhs = P.path(W.exec(next,W.resume(first,ls),m))
  +middle = P.path(W.exec(next,A.push(a,ls,W.EmptyStack{}),m))
  +rhs = P.path(W.exec(tail,A.push(c,ls,s),m))
  +ok : {middle == rhs : W.Flow} =
    %Equal.sym(W.Flow,W.exec(next,A.push(a,ls,W.EmptyStack{}),m),W.exec(tail,W.restore(s,W.resume(second,ls)),m),again) :
      {P.path(_) == rhs : W.Flow}
    C.call(tail,second,ls,s,m,c,two)
  Equal.trans(W.Flow,lhs,middle,rhs,C.call(next,first,ls,W.EmptyStack{},m,a,one),ok)

def elem(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),1n)

def size_pair(+b: W.Code, +t: W.Code, +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool,
              +r: Nat, +d: Nat, +h: Nat, +m: Nat,
              one: {A.project(body(b,xs,elem(xs,i),w,r,d,h,m)) == S.word(Y.answer(xs,elem(xs,i),w)) : S.Value},
              two: {A.project(body(b,xs,elem(xs,j),w,r,d,h,m)) == S.word(Y.answer(xs,elem(xs,j),w)) : S.Value}) ->
  {P.path(W.exec(both(W.Groups{91n,14n},b,t),F.ready(F.frame(xs,i,j,w,r,d,h)),m)) ==
   P.path(W.exec(t,A.push(S.Word{Y.answer(xs,elem(xs,j),w)},F.frame(xs,i,j,w,r,d,h),
     W.Push{W.Long{Y.answer(xs,elem(xs,i),w)},W.EmptyStack{}}),m)) : W.Flow}:
  +a = elem(xs,i)
  +c = elem(xs,j)
  +ls = F.frame(xs,i,j,w,r,d,h)
  +x = Y.answer(xs,a,w)
  +y = Y.answer(xs,c,w)
  pair(W.Groups{91n,14n},b,t,body(b,xs,a,w,r,d,h,m),body(b,xs,c,w,r,d,h,m),ls,m,
    S.Word{x},W.Long{x},S.Word{y},one,two,{==})

def reading(+h: W.Slot, ls: W.Locals) -> W.Locals:
  W.SetAt{8n,F.area(h),W.SetAt{5n,h,ls}}

def counts(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool, +r: Nat, +d: Nat, +h: Nat) -> W.Locals:
  +tab = F.table(F.tree(xs,r,d,h))
  reading(tab,reading(tab,F.frame(xs,i,j,w,r,d,h)))

def sign_pair(+b: W.Code, +t: W.Code, +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool,
              +r: Nat, +d: Nat, +h: Nat, +m: Nat,
              one: {A.project(body(b,xs,elem(xs,i),w,r,d,h,m)) == S.bit(U.answer(xs,elem(xs,i))) : S.Value},
              two: {A.project(body(b,xs,elem(xs,j),w,r,d,h,m)) == S.bit(U.answer(xs,elem(xs,j))) : S.Value}) ->
  {P.path(W.exec(both(W.Groups{89n,14n},b,t),F.ready(counts(xs,i,j,w,r,d,h)),m)) ==
   P.path(W.exec(t,A.push(S.Bit{U.answer(xs,elem(xs,j))},counts(xs,i,j,w,r,d,h),
     W.Push{W.Flag{U.answer(xs,elem(xs,i))},W.EmptyStack{}}),m)) : W.Flow}:
  +a = elem(xs,i)
  +c = elem(xs,j)
  +ls = counts(xs,i,j,w,r,d,h)
  +x = U.answer(xs,a)
  +y = U.answer(xs,c)
  pair(W.Groups{89n,14n},b,t,body(b,xs,a,w,r,d,h,m),body(b,xs,c,w,r,d,h,m),ls,m,
    S.Bit{x},W.Flag{x},S.Bit{y},one,two,{==})
