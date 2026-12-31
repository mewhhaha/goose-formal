import Base
import ./Bits.bend as Bits
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticAccept.bend as E
import ./DiagnosticThread.bend as H
import ./DiagnosticThreadExit.bend as X
import ./DiagnosticReferenceCache.bend as Q
import ./Target.bend as T

def xs(t: Q.Tables) -> List<&2,List<&2,Nat>>:
  H.rows(Q.nodes(t))

def ty(t: Q.Tables,i: Nat) -> Nat:
  H.field(xs(t),i,10n)

def kind(t: Q.Tables,i: Nat) -> Nat:
  H.field(xs(t),i,2n)

def token(t: Q.Tables,i: Nat) -> Nat:
  H.field(xs(t),i,3n)

def position(t: Q.Tables,i: Nat) -> Nat:
  Bits.extend(31n,32n,token(t,i))

def base(t: Q.Tables) -> Nat:
  match t:
    case Q.At{H.Table{_,d,_},_}: d

def index(+t: Q.Tables,+i: Nat) -> Data:
  +Sigma<{H.present(i) == True{} : Bool}, _ =>
    +Sigma<{H.inside(xs(t),i) == True{} : Bool}, _ =>
      {kind(t,i) == 22n : Nat}>>

def node(+t: Q.Tables,+i: Nat,k: Nat) -> W.Slot:
  data : W.Slot = W.Cell{16n,W.Full32{k},W.Cell{20n,W.Full32{token(t,i)},W.Cell{48n,W.Full32{ty(t,i)},W.Unknown{}}}}
  W.Record{Nat.add(base(t),Nat.mul(i,64n)),0n,W.RowData{64n,data}}

# The cache and address queries preserve each caller's own globals.
# Only their argument words and scratch locals are supplied here.
def inputs(c: N.Context,t: Q.Tables,i: Nat,shared: W.Locals) -> W.Locals:
  W.SetAt{0n,Q.program(c,t),W.SetAt{1n,W.Long{i},shared}}

def saved(ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Saved{},ls}

def loaded(+t: Q.Tables,ls: W.Locals) -> W.Locals:
  +ns = Q.nodes(t)
  W.SetAt{5n,Q.tree(ns),W.SetAt{4n,H.header(ns,Q.tree(ns)),ls}}

def seen(+t: Q.Tables,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{2n,W.Flag{True{}},W.SetAt{4n,node(t,i,22n),loaded(t,ls)}}

def query() -> W.Code:
  J.emit(J.prefix(T.reference_address()),T.reference_kind())

def inner() -> W.Code:
  W.Block{T.reference_sign(),query()}

def outer() -> W.Code:
  W.Block{inner(),T.reference_exit()}

def split() ->
  {J.emit(J.prefix(T.reference_save()),outer()) == T.callee547() : W.Code}:
  {==}

def sign(+c: N.Context,+t: Q.Tables,+i: Nat,+shared: W.Locals,+m: Nat) ->
  {A.run(T.reference_sign(),A.begin(saved(inputs(c,t,i,shared))),m) ==
   Bool.pick(W.Flow,H.present(i),H.jump(saved(inputs(c,t,i,shared)),0n),
     H.jump(W.SetAt{2n,W.Flag{False{}},saved(inputs(c,t,i,shared))},1n)) : W.Flow}:
  {==}

def enters(+c: N.Context,+t: Q.Tables,+i: Nat,+shared: W.Locals,+m: Nat,ok: {H.present(i) == True{} : Bool}) ->
  {A.run(T.reference_sign(),A.begin(saved(inputs(c,t,i,shared))),m) == H.jump(saved(inputs(c,t,i,shared)),0n) : W.Flow}:
  +ls = saved(inputs(c,t,i,shared))
  %ok :
    {A.run(T.reference_sign(),A.begin(ls),m) ==
     Bool.pick(W.Flow,_,H.jump(ls,0n),H.jump(W.SetAt{2n,W.Flag{False{}},ls},1n)) : W.Flow}
  sign(c,t,i,shared,m)

def read(+c: N.Context,+t: Q.Tables,+i: Nat,+shared: W.Locals,+m: Nat) ->
  {A.run(T.reference_address(),A.begin(saved(inputs(c,t,i,shared))),m) ==
   H.bounded(xs(t),i,Q.returned(loaded(t,saved(inputs(c,t,i,shared))),node(t,i,kind(t,i)))) : W.Flow}:
  match t:
    case Q.At{H.Table{h,d,rows},cache}: {==}

def tested(+t: Q.Tables,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {A.run(T.reference_kind(),Q.returned(loaded(t,ls),node(t,i,22n)),m) == H.jump(seen(t,i,ls),0n) : W.Flow}:
  {==}

def answered(+c: N.Context,+t: Q.Tables,+i: Nat,+shared: W.Locals,+m: Nat,go: index(t,i)) ->
  {A.run(T.callee547(),A.begin(inputs(c,t,i,shared)),m) ==
   Q.returned(seen(t,i,saved(inputs(c,t,i,shared))),W.Flag{True{}}) : W.Flow}:
  (low,inside,k) = go
  +start = inputs(c,t,i,shared)
  +ls = saved(start)
  +s : W.State = W.Plain{W.Saved{}}
  +raw = Q.returned(loaded(t,ls),node(t,i,kind(t,i)))
  +g = H.jump(seen(t,i,ls),0n)
  +out = Q.returned(seen(t,i,ls),W.Flag{True{}})
  row : {A.run(T.reference_address(),A.begin(ls),m) == Q.returned(loaded(t,ls),node(t,i,22n)) : W.Flow} =
    %k : {A.run(T.reference_address(),A.begin(ls),m) == Q.returned(loaded(t,ls),node(t,i,_)) : W.Flow}
    Equal.trans(W.Flow,A.run(T.reference_address(),A.begin(ls),m),H.bounded(xs(t),i,raw),raw,
      read(c,t,i,shared,m),H.safe(xs(t),i,raw,inside))
  %split() : {A.run(_,A.begin(start),m) == out : W.Flow}
  E.sequence(J.prefix(T.reference_save()),outer(),A.begin(start),A.begin(ls),out,m,{==},
    E.block(inner(),T.reference_exit(),ls,s,g,out,m,
      E.block(T.reference_sign(),query(),ls,s,H.jump(ls,0n),g,m,enters(c,t,i,shared,m,low),{==},
        E.sequence(J.prefix(T.reference_address()),T.reference_kind(),A.begin(ls),Q.returned(loaded(t,ls),node(t,i,22n)),g,m,
          row,tested(t,i,ls,m))),{==},{==}))

def absent(+c: N.Context,+t: Q.Tables,+i: Nat,+shared: W.Locals,+m: Nat,low: {H.present(i) == True{} : Bool},
           bad: {H.inside(xs(t),i) == False{} : Bool}) ->
  {A.run(T.callee547(),A.begin(inputs(c,t,i,shared)),m) == W.Trap{} : W.Flow}:
  +start = inputs(c,t,i,shared)
  +ls = saved(start)
  +s : W.State = W.Plain{W.Saved{}}
  +raw = Q.returned(loaded(t,ls),node(t,i,kind(t,i)))
  %split() : {A.run(_,A.begin(start),m) == W.Trap{} : W.Flow}
  E.sequence(J.prefix(T.reference_save()),outer(),A.begin(start),A.begin(ls),W.Trap{},m,{==},
    E.block(inner(),T.reference_exit(),ls,s,W.Trap{},W.Trap{},m,
      E.block(T.reference_sign(),query(),ls,s,H.jump(ls,0n),W.Trap{},m,enters(c,t,i,shared,m,low),{==},
        E.sequence(J.prefix(T.reference_address()),T.reference_kind(),A.begin(ls),W.Trap{},W.Trap{},m,
          Equal.trans(W.Flow,A.run(T.reference_address(),A.begin(ls),m),H.bounded(xs(t),i,raw),W.Trap{},
            read(c,t,i,shared,m),X.short(xs(t),i,raw,bad)),{==})),{==},{==}))

def negative(+c: N.Context,+t: Q.Tables,+i: Nat,+shared: W.Locals,+m: Nat,bad: {H.present(i) == False{} : Bool}) ->
  {A.run(T.callee547(),A.begin(inputs(c,t,i,shared)),m) ==
   Q.returned(W.SetAt{2n,W.Flag{False{}},saved(inputs(c,t,i,shared))},W.Flag{False{}}) : W.Flow}:
  +start = inputs(c,t,i,shared)
  +ls = saved(start)
  +s : W.State = W.Plain{W.Saved{}}
  +end : W.Locals = W.SetAt{2n,W.Flag{False{}},ls}
  +out = Q.returned(end,W.Flag{False{}})
  skip : {A.run(T.reference_sign(),A.begin(ls),m) == H.jump(end,1n) : W.Flow} =
    %bad : {A.run(T.reference_sign(),A.begin(ls),m) == Bool.pick(W.Flow,_,H.jump(ls,0n),H.jump(end,1n)) : W.Flow}
    sign(c,t,i,shared,m)
  %split() : {A.run(_,A.begin(start),m) == out : W.Flow}
  E.sequence(J.prefix(T.reference_save()),outer(),A.begin(start),A.begin(ls),out,m,{==},
    E.block(inner(),T.reference_exit(),ls,s,H.jump(end,0n),out,m,
      E.block(T.reference_sign(),query(),ls,s,H.jump(end,1n),H.jump(end,0n),m,skip,{==},{==}),{==},{==}))
