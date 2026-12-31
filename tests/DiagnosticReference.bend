import Base
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./SelectedFlow.bend as F
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticAccept.bend as E
import ./DiagnosticThread.bend as H
import ./DiagnosticExpectStop.bend as M
import ./DiagnosticReferenceCache.bend as Q
import ./DiagnosticReferenceAddress.bend as P
import ./DiagnosticReferenceType.bend as U
import ./Target.bend as T
import ./CallerTarget.bend as C

def inputs(c: N.Context,t: Q.Tables,i: Nat,a: Nat,b: Bool,q: Nat) -> W.Locals:
  checker : W.Slot = W.Record{a,0n,W.Cell{50n,W.Flag{b},W.Unknown{}}}
  W.SetAt{2n,W.Long{i},W.SetAt{1n,checker,W.SetAt{0n,Q.program(c,t),Q.base(q)}}}

def operands(c: N.Context,t: Q.Tables,i: Nat,ls: W.Locals) -> W.Flow:
  W.Run{ls,W.Push{W.Long{i},W.Push{Q.program(c,t),W.EmptyStack{}}},W.Plain{W.Saved{}}}

def finish(+c: N.Context,+t: Q.Tables,i: Nat,a: Nat,q: Nat) -> W.Locals:
  +ns = Q.nodes(t)
  W.SetAt{4n,Q.tree(ns),W.SetAt{3n,H.header(ns,Q.tree(ns)),inputs(c,t,i,a,False{},q)}}

def stack(c: N.Context,+t: Q.Tables,i: Nat,q: Nat) -> W.Stack:
  W.Push{W.Packed{q,124n,T.reference_text()},W.Push{W.Long{P.position(t,i)},W.Push{Q.program(c,t),W.EmptyStack{}}}}

def sends(+t: Q.Tables,+i: Nat) -> Data:
  +Sigma<P.index(t,i), _ => U.classed(t,i)>

def first(tail: W.Code) -> W.Code:
  W.Call{W.Groups{35n,4n},2n,T.callee547(),tail}

def guard() -> W.Code:
  J.emit(J.prefix(T.reference_before()),first(T.reference_leave()))

def second(tail: W.Code) -> W.Code:
  W.Call{W.Groups{37n,4n},2n,T.callee549(),tail}

def check(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.reference_after()),second(J.emit(J.prefix(T.reference_quiet()),tail)))

def send(tail: W.Code) -> W.Code:
  check(J.emit(J.prefix(T.reference_args()),tail))

def tested(tail: W.Code) -> W.Code:
  W.Block{T.reference_render(),W.Block{send(tail),T.reference_done()}}

def invoke() -> W.Code:
  W.Call{T.diagnose(),3n,C.code(),W.End{}}

def whole() -> W.Code:
  W.Block{W.Block{guard(),tested(invoke())},W.End{}}

def split() ->
  {whole() == T.reference_code() : W.Code}:
  {==}

def pushed(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+b: Bool,+q: Nat,+m: Nat) ->
  {A.run(T.reference_before(),A.begin(inputs(c,t,i,a,b,q)),m) ==
   operands(c,t,i,inputs(c,t,i,a,b,q)) : W.Flow}:
  {==}

def called(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+b: Bool,+q: Nat,+m: Nat,+f: W.Flow,
           answer: {A.run(T.callee547(),A.begin(P.inputs(c,t,i,Q.base(q))),m) == f : W.Flow}) ->
  {A.run(first(W.End{}),operands(c,t,i,inputs(c,t,i,a,b,q)),m) ==
   F.path(W.resume(f,inputs(c,t,i,a,b,q))) : W.Flow}:
  +ls = inputs(c,t,i,a,b,q)
  %answer : {A.run(first(W.End{}),operands(c,t,i,ls),m) == F.path(W.resume(_,ls)) : W.Flow}
  M.resumed(W.exec(T.callee547(),A.begin(P.inputs(c,t,i,Q.base(q))),m),ls)

def advanced(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+b: Bool,+q: Nat,+m: Nat,ok: P.index(t,i)) ->
  {A.run(guard(),A.begin(inputs(c,t,i,a,b,q)),m) == H.jump(inputs(c,t,i,a,b,q),0n) : W.Flow}:
  +ls = inputs(c,t,i,a,b,q)
  +out = H.jump(ls,0n)
  +f = Q.returned(P.seen(t,i,P.saved(P.inputs(c,t,i,Q.base(q)))),W.Flag{True{}})
  E.sequence(J.prefix(T.reference_before()),first(T.reference_leave()),A.begin(ls),operands(c,t,i,ls),out,m,
    pushed(c,t,i,a,b,q,m),E.sequence(J.prefix(first(W.End{})),T.reference_leave(),operands(c,t,i,ls),
      Q.returned(ls,W.Flag{True{}}),out,m,called(c,t,i,a,b,q,m,f,P.answered(c,t,i,Q.base(q),m,ok)),{==}))

def rendered(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+b: Bool,+q: Nat,+m: Nat) ->
  {A.run(T.reference_render(),A.begin(inputs(c,t,i,a,b,q)),m) ==
   Bool.pick(W.Flow,Bool.not(b),H.jump(inputs(c,t,i,a,b,q),0n),H.jump(inputs(c,t,i,a,b,q),1n)) : W.Flow}:
  {==}

def queried(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+q: Nat,+m: Nat,go: sends(t,i)) ->
  {A.run(second(W.End{}),operands(c,t,i,inputs(c,t,i,a,False{},q)),m) ==
   Q.returned(inputs(c,t,i,a,False{},q),W.Flag{False{}}) : W.Flow}:
  (ok,ready) = go
  +ls = inputs(c,t,i,a,False{},q)
  %U.answered(c,t,i,q,m,ok,ready) :
    {A.run(second(W.End{}),operands(c,t,i,ls),m) == F.path(W.resume(_,ls)) : W.Flow}
  M.resumed(W.exec(T.callee549(),A.begin(P.inputs(c,t,i,Q.base(q))),m),ls)

def entered(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+q: Nat,+m: Nat,go: sends(t,i)) ->
  {A.run(check(W.End{}),A.begin(inputs(c,t,i,a,False{},q)),m) == A.begin(inputs(c,t,i,a,False{},q)) : W.Flow}:
  +ls = inputs(c,t,i,a,False{},q)
  +args = operands(c,t,i,ls)
  E.sequence(J.prefix(T.reference_after()),second(T.reference_quiet()),A.begin(ls),args,A.begin(ls),m,{==},
    E.sequence(J.prefix(second(W.End{})),T.reference_quiet(),args,Q.returned(ls,W.Flag{False{}}),A.begin(ls),m,
      queried(c,t,i,a,q,m,go),{==}))

def supplied(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.reference_args(),A.begin(inputs(c,t,i,a,False{},q)),m) ==
   H.bounded(P.xs(t),i,W.Run{finish(c,t,i,a,q),stack(c,t,i,q),W.Plain{W.Saved{}}}) : W.Flow}:
  match t:
    case Q.At{H.Table{h,d,xs},cache}: {==}

# The prefix stops with the concrete arguments of the diagnose call.
# The separate split theorem pins its enclosing blocks and continuation.
def cut() -> W.Code:
  W.Block{guard(),W.Block{T.reference_render(),send(W.End{})}}

def passed(c: N.Context,t: Q.Tables,i: Nat,a: Nat,q: Nat,m: Nat) -> W.Flow:
  A.run(cut(),A.begin(inputs(c,t,i,a,False{},q)),m)

def chosen(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+q: Nat,+m: Nat,+go: sends(t,i)) ->
  {passed(c,t,i,a,q,m) == W.Run{finish(c,t,i,a,q),stack(c,t,i,q),W.Plain{W.Saved{}}} : W.Flow}:
  (+ok,_) = go
  (_,inside,_) = ok
  +ls = inputs(c,t,i,a,False{},q)
  +s : W.State = W.Plain{W.Saved{}}
  +out : W.Flow = W.Run{finish(c,t,i,a,q),stack(c,t,i,q),s}
  E.block(guard(),W.Block{T.reference_render(),send(W.End{})},ls,s,H.jump(ls,0n),out,m,
    advanced(c,t,i,a,False{},q,m,ok),{==},
    E.block(T.reference_render(),send(W.End{}),ls,s,H.jump(ls,0n),out,m,rendered(c,t,i,a,False{},q,m),{==},
      E.sequence(J.prefix(check(W.End{})),T.reference_args(),A.begin(ls),A.begin(ls),out,m,
        entered(c,t,i,a,q,m,go),Equal.trans(W.Flow,A.run(T.reference_args(),A.begin(ls),m),
          H.bounded(P.xs(t),i,out),out,supplied(c,t,i,a,q,m),H.safe(P.xs(t),i,out,inside)))))

def bypass(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+q: Nat,+m: Nat,ok: P.index(t,i)) ->
  {A.run(T.reference_code(),A.begin(inputs(c,t,i,a,True{},q)),m) == A.begin(inputs(c,t,i,a,True{},q)) : W.Flow}:
  +ls = inputs(c,t,i,a,True{},q)
  +s : W.State = W.Plain{W.Saved{}}
  +g = H.jump(ls,0n)
  %split() : {A.run(_,A.begin(ls),m) == A.begin(ls) : W.Flow}
  E.block(W.Block{guard(),tested(invoke())},W.End{},ls,s,g,A.begin(ls),m,
    E.block(guard(),tested(invoke()),ls,s,g,g,m,advanced(c,t,i,a,True{},q,m,ok),{==},
      E.block(T.reference_render(),W.Block{send(invoke()),T.reference_done()},ls,s,H.jump(ls,1n),g,m,
        rendered(c,t,i,a,True{},q,m),{==},{==})),{==},{==})

def negative(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+b: Bool,+q: Nat,+m: Nat,bad: {H.present(i) == False{} : Bool}) ->
  {A.run(T.reference_code(),A.begin(inputs(c,t,i,a,b,q)),m) == A.begin(inputs(c,t,i,a,b,q)) : W.Flow}:
  +ls = inputs(c,t,i,a,b,q)
  +child : W.Locals = W.SetAt{2n,W.Flag{False{}},P.saved(P.inputs(c,t,i,Q.base(q)))}
  +s : W.State = W.Plain{W.Saved{}}
  +g = H.jump(ls,0n)
  +no = H.jump(ls,1n)
  failed : {A.run(guard(),A.begin(ls),m) == no : W.Flow} =
    E.sequence(J.prefix(T.reference_before()),first(T.reference_leave()),A.begin(ls),operands(c,t,i,ls),no,m,
      pushed(c,t,i,a,b,q,m),E.sequence(J.prefix(first(W.End{})),T.reference_leave(),operands(c,t,i,ls),
        Q.returned(ls,W.Flag{False{}}),no,m,
        called(c,t,i,a,b,q,m,Q.returned(child,W.Flag{False{}}),P.negative(c,t,i,Q.base(q),m,bad)),{==}))
  %split() : {A.run(_,A.begin(ls),m) == A.begin(ls) : W.Flow}
  E.block(W.Block{guard(),tested(invoke())},W.End{},ls,s,g,A.begin(ls),m,
    E.block(guard(),tested(invoke()),ls,s,no,g,m,failed,{==},{==}),{==},{==})

def trapped(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+b: Bool,+q: Nat,+m: Nat,
            low: {H.present(i) == True{} : Bool},bad: {H.inside(P.xs(t),i) == False{} : Bool}) ->
  {A.run(T.reference_code(),A.begin(inputs(c,t,i,a,b,q)),m) == W.Trap{} : W.Flow}:
  +ls = inputs(c,t,i,a,b,q)
  +s : W.State = W.Plain{W.Saved{}}
  failed : {A.run(guard(),A.begin(ls),m) == W.Trap{} : W.Flow} =
    E.sequence(J.prefix(T.reference_before()),first(T.reference_leave()),A.begin(ls),operands(c,t,i,ls),W.Trap{},m,
      pushed(c,t,i,a,b,q,m),E.sequence(J.prefix(first(W.End{})),T.reference_leave(),operands(c,t,i,ls),W.Trap{},W.Trap{},m,
        called(c,t,i,a,b,q,m,W.Trap{},P.absent(c,t,i,Q.base(q),m,low,bad)),{==}))
  %split() : {A.run(_,A.begin(ls),m) == W.Trap{} : W.Flow}
  E.block(W.Block{guard(),tested(invoke())},W.End{},ls,s,W.Trap{},W.Trap{},m,
    E.block(guard(),tested(invoke()),ls,s,W.Trap{},W.Trap{},m,failed,{==},{==}),{==},{==})
