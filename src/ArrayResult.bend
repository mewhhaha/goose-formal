import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as T
import ./TypeSize.bend as Y
import ./UnsignedQuery.bend as U
import ./ArrayDecision.bend as D
import ./ArrayGuard.bend as G
import ./ArrayCompare.bend as M
import ./ArrayFrame.bend as F
import ./ArrayCalls.bend as K
import ./ScalarCall.bend as A
import ./CallPath.bend as C
import ./SelectedFlow.bend as P

def compare() -> W.Code:
  F.after(6n,F.block(F.sizes()))

def kind() -> W.Code:
  F.block(F.after(1n,F.sizes()))

def branch(+b: W.Code, +rest: W.Code, +ls: W.Locals, +m: Nat, +after: W.Flow,
           step: {P.path(W.exec(b,F.ready(ls),m)) == P.path(after) : W.Flow}) ->
  {F.suffix(b,rest,ls,m) == F.finish(W.exec(rest,W.leave(after),m),m) : S.Value}:
  +first = W.exec(b,F.ready(ls),m)
  C.result(F.epi(),W.exec(rest,W.leave(first),m),W.exec(rest,W.leave(after),m),m,
    C.block(rest,first,after,m,step))

def sizes(ls: W.Locals, a: Nat, b: Nat, m: Nat) -> W.Flow:
  W.exec(compare(),A.push(S.Word{b},ls,W.Push{W.Long{a},W.EmptyStack{}}),m)

def load(+b: W.Code, +rest: W.Code, +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool,
         +r: Nat, +d: Nat, +h: Nat, +m: Nat,
         one: {A.project(K.body(b,xs,K.elem(xs,i),w,r,d,h,m)) == S.word(Y.answer(xs,K.elem(xs,i),w)) : S.Value},
         two: {A.project(K.body(b,xs,K.elem(xs,j),w,r,d,h,m)) == S.word(Y.answer(xs,K.elem(xs,j),w)) : S.Value}) ->
  {F.suffix(K.both(W.Groups{91n,14n},b,compare()),W.Block{kind(),rest},F.frame(xs,i,j,w,r,d,h),m) ==
   G.branch(Nat.is_eq(Y.answer(xs,K.elem(xs,i),w),Y.answer(xs,K.elem(xs,j),w)),
     F.suffix(kind(),rest,F.frame(xs,i,j,w,r,d,h),m),G.yes()) : S.Value}:
  +ls = F.frame(xs,i,j,w,r,d,h)
  +a = Y.answer(xs,K.elem(xs,i),w)
  +c = Y.answer(xs,K.elem(xs,j),w)
  branch(K.both(W.Groups{91n,14n},b,compare()),W.Block{kind(),rest},ls,m,sizes(ls,a,c,m),
    K.size_pair(b,compare(),xs,i,j,w,r,d,h,m,one,two))

def count_test() -> W.Code:
  F.after(83n,F.block(F.integers()))

def finish_count() -> W.Code:
  F.after(1n,count_test())

def test(b: W.Code) -> W.Code:
  W.If32{W.Step{W.True32{},W.End{}},b,finish_count()}

def numbers(b: W.Code) -> W.Code:
  W.Block{F.graft(83n,F.block(F.integers()),test(b)),F.after(1n,F.integers())}

def resume(f: W.Flow, +m: Nat) -> S.Value:
  after = W.exec(finish_count(),W.leave(f),m)
  F.finish(W.exec(F.after(1n,F.integers()),W.leave(after),m),m)

def run(b: W.Code, ls: W.Locals, +m: Nat) -> S.Value:
  resume(W.exec(b,F.ready(ls),m),m)

def field(+b: W.Code, +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool,
          +r: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {F.suffix(kind(),numbers(b),F.frame(xs,i,j,w,r,d,h),m) ==
   M.classify(xs,K.elem(xs,i),K.elem(xs,j),run(b,K.counts(xs,i,j,w,r,d,h),m)) : S.Value}:
  {==}

def continue(+b: W.Code, +ls: W.Locals, +m: Nat, +g: W.Flow,
             step: {P.path(W.exec(b,F.ready(ls),m)) == P.path(g) : W.Flow}) ->
  {run(b,ls,m) == resume(g,m) : S.Value}:
  +f = W.exec(b,F.ready(ls),m)
  +a = W.exec(finish_count(),W.leave(f),m)
  +c = W.exec(finish_count(),W.leave(g),m)
  +rest = F.after(1n,F.integers())
  C.result(F.epi(),W.exec(rest,W.leave(a),m),W.exec(rest,W.leave(c),m),m,
    C.block(rest,a,c,m,C.block(finish_count(),f,g,m,step)))

def different() -> W.Code:
  F.after(6n,F.no(count_test()))

def signs(+b: W.Code, +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool,
          +r: Nat, +d: Nat, +h: Nat, +m: Nat,
          one: {A.project(K.body(b,xs,K.elem(xs,i),w,r,d,h,m)) == S.bit(U.answer(xs,K.elem(xs,i))) : S.Value},
          two: {A.project(K.body(b,xs,K.elem(xs,j),w,r,d,h,m)) == S.bit(U.answer(xs,K.elem(xs,j))) : S.Value}) ->
  {run(K.both(W.Groups{89n,14n},b,different()),K.counts(xs,i,j,w,r,d,h),m) ==
   S.bit(D.different(U.answer(xs,K.elem(xs,i)),U.answer(xs,K.elem(xs,j)))) : S.Value}:
  +ls = K.counts(xs,i,j,w,r,d,h)
  +a = U.answer(xs,K.elem(xs,i))
  +c = U.answer(xs,K.elem(xs,j))
  start = A.push(S.Bit{c},ls,W.Push{W.Flag{a},W.EmptyStack{}})
  continue(K.both(W.Groups{89n,14n},b,different()),ls,m,W.exec(different(),start,m),
    K.sign_pair(b,different(),xs,i,j,w,r,d,h,m,one,two))

def linked(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +w: Bool,
           +next: S.Value, +rest: S.Value, +last: S.Value,
           size: {next == G.branch(Nat.is_eq(Y.answer(xs,a,w),Y.answer(xs,b,w)),rest,G.yes()) : S.Value},
           uses: {rest == M.classify(xs,a,b,last) : S.Value},
           done: {last == S.bit(D.different(U.answer(xs,a),U.answer(xs,b))) : S.Value}) ->
  {G.kinds(xs,a,b,next) == S.bit(D.elements(xs,a,b,w)) : S.Value}:
  +eq = Nat.is_eq(Y.answer(xs,a,w),Y.answer(xs,b,w))
  +out = S.bit(D.elements(xs,a,b,w))
  %Equal.sym(S.Value,next,G.branch(eq,rest,G.yes()),size) :
    {G.kinds(xs,a,b,_) == out : S.Value}
  %Equal.sym(S.Value,rest,M.classify(xs,a,b,last),uses) :
    {G.kinds(xs,a,b,G.branch(eq,_,G.yes())) == out : S.Value}
  M.prove(xs,a,b,w,last,done)

def proof(+sz: W.Code, +sg: W.Code, +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool, +r: Nat, +d: Nat, +h: Nat, +m: Nat,
          sza: {A.project(K.body(sz,xs,K.elem(xs,i),w,r,d,h,m)) == S.word(Y.answer(xs,K.elem(xs,i),w)) : S.Value},
          szb: {A.project(K.body(sz,xs,K.elem(xs,j),w,r,d,h,m)) == S.word(Y.answer(xs,K.elem(xs,j),w)) : S.Value},
          sga: {A.project(K.body(sg,xs,K.elem(xs,i),w,r,d,h,m)) == S.bit(U.answer(xs,K.elem(xs,i))) : S.Value},
          sgb: {A.project(K.body(sg,xs,K.elem(xs,j),w,r,d,h,m)) == S.bit(U.answer(xs,K.elem(xs,j))) : S.Value}) ->
  {F.expression(K.both(W.Groups{91n,14n},sz,compare()),
      W.Block{kind(),numbers(K.both(W.Groups{89n,14n},sg,different()))},xs,i,j,w,r,d,h,m) ==
   S.bit(D.answer(xs,i,j,w)) : S.Value}:
  +ls = F.frame(xs,i,j,w,r,d,h)
  +a = K.elem(xs,i)
  +b = K.elem(xs,j)
  +first = K.both(W.Groups{91n,14n},sz,compare())
  +second = K.both(W.Groups{89n,14n},sg,different())
  +t = numbers(second)
  +next = F.suffix(first,W.Block{kind(),t},ls,m)
  +rest = F.suffix(kind(),t,ls,m)
  +last = run(second,K.counts(xs,i,j,w,r,d,h),m)
  G.select(xs,i,j,w,G.kinds(xs,a,b,next),
    linked(xs,a,b,w,next,rest,last,
      load(sz,t,xs,i,j,w,r,d,h,m,sza,szb),
      field(second,xs,i,j,w,r,d,h,m),
      signs(sg,xs,i,j,w,r,d,h,m,sga,sgb)))

# The two splits must reconstruct the original instruction tree,
# including every private body and the continuations after each call.
def assemble(+b: W.Code, +t: W.Code, +x: W.Code, +y: W.Code,
             +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool, +r: Nat, +d: Nat, +h: Nat, +m: Nat,
             +v: S.Value, +out: S.Value,
             entry: {v == F.expression(b,t,xs,i,j,w,r,d,h,m) : S.Value},
             head: {x == b : W.Code}, tail: {y == t : W.Code},
             end: {F.expression(x,y,xs,i,j,w,r,d,h,m) == out : S.Value}) ->
  {v == out : S.Value}:
  %Equal.sym(S.Value,v,F.expression(b,t,xs,i,j,w,r,d,h,m),entry) : {_ == out : S.Value}
  %head : {F.expression(_,t,xs,i,j,w,r,d,h,m) == out : S.Value}
  %tail : {F.expression(x,_,xs,i,j,w,r,d,h,m) == out : S.Value}
  end

def compiled(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool, +r: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {W.run(T.code(),T.inputs(xs,i,j,w,r,d,h),m) == S.bit(D.answer(xs,i,j,w)) : S.Value}:
  +first = K.both(W.Groups{91n,14n},T.callee1883(),compare())
  +second = K.both(W.Groups{89n,14n},T.callee1881(),different())
  assemble(F.block(F.sizes()),F.after(1n,F.sizes()),first,W.Block{kind(),numbers(second)},
    xs,i,j,w,r,d,h,m,W.run(T.code(),T.inputs(xs,i,j,w,r,d,h),m),S.bit(D.answer(xs,i,j,w)),
    F.prefix(xs,i,j,w,r,d,h,m),{==},{==},proof(T.callee1883(),T.callee1881(),xs,i,j,w,r,d,h,m,
      K.width(xs,K.elem(xs,i),w,r,d,h,m),K.width(xs,K.elem(xs,j),w,r,d,h,m),
      K.unsigned(xs,K.elem(xs,i),w,r,d,h,m),K.unsigned(xs,K.elem(xs,j),w,r,d,h,m)))
