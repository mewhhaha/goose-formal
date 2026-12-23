import Base
import ./CodeSplit.bend as C
import ./OrderedLink.bend as O
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./TypeIndex.bend as I
import ./TypeIndexAfter.bend as F
import ./TypeIndexLink.bend as K
import ./TypeIndexMachine.bend as X
import ./TypeIndexStep.bend as E
import ./TypeLink.bend as T
import ./Wasm.bend as W
import ./PA.bend as A
import ./PB.bend as D
import ./PN.bend as N
import ./PL.bend as L
import ./PK.bend as J
import ./PZ.bend as Q
import ./PF.bend as V
import ./TypeIndexResize.bend as R
import ./Bits.bend as B

# The code between the doubling loop and the relink loop.
def middle(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +rest: W.Code) ->
  {X.resized(x,X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m),X.all(rest,W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,W.table_rows(X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m)),b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,limit)) ==
   X.all(X.stage(42n,104n,X.rebuild(Target.code()),rest),X.left(W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}},r,old),m,limit) : W.Flow}:
  +goal = X.resized(x,X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m),X.all(rest,W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,W.table_rows(X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m)),b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,limit))
  %Q.wipe(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,limit,x,X.stage(114n,32n,X.rebuild(Target.code()),rest)) : {goal == _ : W.Flow}
  %Q.size(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,limit,x,X.stage(125n,21n,X.rebuild(Target.code()),rest)) :
    {goal == X.checked(12n,W.Fork{Cmp.is_lt(Z.compare(x,0n)),W.Trap{},X.checked(5n,_)}) : W.Flow}
  %Q.refill(t,a,b,n,r,d0,h0,d1,h1,d2,h2,old,m,limit,x,rest,Nat.is_gt(B.low(32n,x),0n)) :
    {goal == X.checked(12n,W.Fork{Cmp.is_lt(Z.compare(x,0n)),W.Trap{},X.checked(5n,X.checked(1n,W.Fork{Z.high(32n,x),W.Trap{},_}))}) : W.Flow}
  {==}

def passing(+x: Nat, +fill: S.Value, +f: W.Flow, +m: Nat, +limit: Nat) ->
  {X.appending(Target.code(),X.resized(x,fill,f),m,limit) == R.checks(x,fill,X.appending(Target.code(),f,m,limit)) : S.Value}:
  {==}

def comparing(rest: W.Code) -> W.Code:
  W.Step{W.Get{3n},W.Step{W.Get{4n},W.Step{W.GeS64{},rest}}}

def relink_loop() -> {W.Block{W.Loop{comparing(C.after(3n,X.relink(Target.code()))),W.End{}},W.End{}} == C.after(146n,X.rebuild(Target.code())) : W.Code}:
  {==}

def relink_code() -> {X.relink(Target.code()) == comparing(C.after(3n,X.relink(Target.code()))) : W.Code}:
  {==}

def relooped(+rest: W.Code, +first: W.IndexTurn, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +c: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +k: Nat,
    same: {W.index_visit(comparing(rest),W.Mutable{r,0n,old},W.Long{0n},W.Long{n},X.fields(t,c,b,n,d0,h0,d1,h1,d2,h2),32n,m) == first : W.IndexTurn}) ->
  {X.left(L.turns(k,comparing(rest),r,old,m,first),r,old) ==
   X.all(W.Block{W.Loop{comparing(rest),W.End{}},W.End{}},W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,c,b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,1n+k) : W.Flow}:
  +turn = L.turns(k,comparing(rest),r,old,m,W.index_visit(comparing(rest),W.Mutable{r,0n,old},W.Long{0n},W.Long{n},X.fields(t,c,b,n,d0,h0,d1,h1,d2,h2),32n,m))
  %same : {X.left(L.turns(k,comparing(rest),r,old,m,_),r,old) ==
   X.all(W.Block{W.Loop{comparing(rest),W.End{}},W.End{}},W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,c,b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,1n+k) : W.Flow}
  %J.idle(W.restore(W.EmptyStack{},W.leave(X.all(W.End{},W.index_left(turn,W.Mutable{r,0n,old},32n),m,1n+k))),m,1n+k) : {X.left(turn,r,old) == _ : W.Flow}
  %J.idle(W.index_left(turn,W.Mutable{r,0n,old},32n),m,1n+k) : {X.left(turn,r,old) == W.restore(W.EmptyStack{},W.leave(_)) : W.Flow}
  {==}

# Relink every old row into the new buckets c, then append the others.
def relinked(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +c: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.appending(Target.code(),X.all(C.after(146n,X.rebuild(Target.code())),W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,c,b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,1n+S.rows(t)),m,1n+S.rows(t)) ==
   S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{c},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}:
  +visit = W.index_visit(X.relink(Target.code()),W.Mutable{r,0n,old},W.Long{0n},W.Long{n},X.fields(t,c,b,n,d0,h0,d1,h1,d2,h2),32n,m)
  +limit : Nat = 1n+S.rows(t)
  %relink_loop() : {X.appending(Target.code(),X.all(_,W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,c,b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,limit),m,limit) == S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{c},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %relooped(C.after(3n,X.relink(Target.code())),visit,t,a,b,c,n,x,r,d0,h0,d1,h1,d2,h2,old,m,S.rows(t),%relink_code() : {W.index_visit(_,W.Mutable{r,0n,old},W.Long{0n},W.Long{n},X.fields(t,c,b,n,d0,h0,d1,h1,d2,h2),32n,m) == visit : W.IndexTurn} {==}) :
    {X.appending(Target.code(),_,m,limit) == S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{c},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %relink_code() : {X.appending(Target.code(),X.left(L.turns(S.rows(t),_,r,old,m,visit),r,old),m,limit) == S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{c},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  J.relinks(S.rows(t),t,c,b,n,0n,n,r,d0,h0,d1,h1,d2,h2,old,m)

def filled_in(ok: Bool, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +c: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +m: Nat, -g: @+v:S.Value -> S.Value) ->
  {S.within(ok,S.chain(I.relinks(False{},k,S.Modulo{m},K.full(t,n,S.Table{c},S.Table{b}),S.word(0n),S.word(n)),g)) ==
   S.chain(S.chain(S.update(S.within(ok,S.table(c)),K.full(t,n,S.Table{Nil{}},S.Table{b}),16n), +r => S.bind(S.member(r,18n), +limit => I.relinks(False{},k,S.Modulo{m},r,S.word(0n),limit))),g) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def source(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +k: Nat, +m: Nat, -g: @+v:S.Value -> S.Value) ->
  {S.within(S.enlarges(0n,x),S.chain(I.relinks(False{},k,S.Modulo{m},K.full(t,n,S.Table{S.repeated_cells(S.shortfall(0n,x),[S.Ones{64n},S.Ones{64n}])},S.Table{b}),S.word(0n),S.word(n)),g)) ==
   S.chain(I.filling(False{},k,S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),g) : S.Value}:
  filled_in(S.enlarges(0n,x),t,a,b,S.repeated_cells(S.shortfall(0n,x),[S.Ones{64n},S.Ones{64n}]),n,k,m,g)

def middle_code() -> {X.stage(42n,104n,X.rebuild(Target.code()),C.after(146n,X.rebuild(Target.code()))) == C.after(42n,X.rebuild(Target.code())) : W.Code}:
  {==}

# Everything behind the doubling loop.
def rebuilds(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.sizing(Target.code(),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}},r,old,m,1n+S.rows(t)) == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}:
  %middle_code() : {X.appending(Target.code(),X.all(_,X.left(W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Unknown{}},r,old),m,1n+S.rows(t)),m,1n+S.rows(t)) == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %middle(t,a,b,n,x,r,d0,h0,d1,h1,d2,h2,old,m,1n+S.rows(t),C.after(146n,X.rebuild(Target.code()))) : {X.appending(Target.code(),_,m,1n+S.rows(t)) == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %Equal.sym(S.Value,X.appending(Target.code(),X.resized(x,X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m),X.all(C.after(146n,X.rebuild(Target.code())),W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,W.table_rows(X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m)),b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,1n+S.rows(t))),m,1n+S.rows(t)),
     R.checks(x,X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m),X.appending(Target.code(),X.all(C.after(146n,X.rebuild(Target.code())),W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,W.table_rows(X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m)),b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,1n+S.rows(t)),m,1n+S.rows(t))),passing(x,X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m),X.all(C.after(146n,X.rebuild(Target.code())),W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,W.table_rows(X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m)),b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,1n+S.rows(t)),m,1n+S.rows(t))) : {_ == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %Equal.sym(S.Value,X.filled(X.missing(x),Target.code(),X.missing(x),X.base(a,x,d1,h1,r,old),m),S.table(S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}])),V.fill(X.missing(x),X.missing(x),a,x,d1,h1,X.start(r,old,W.Long{x},W.Unknown{}),m,[S.Ones{64n},S.Ones{64n}],{==})) :
    {R.checks(x,_,X.appending(Target.code(),X.all(C.after(146n,X.rebuild(Target.code())),W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,W.table_rows(_),b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,1n+S.rows(t)),m,1n+S.rows(t))) == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %Equal.sym(S.Value,X.appending(Target.code(),X.all(C.after(146n,X.rebuild(Target.code())),W.Run{X.relinking(n,X.missing(x),X.base(a,x,d1,h1,r,old)),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}]),b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,1n+S.rows(t)),m,1n+S.rows(t)),S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}])},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)),relinked(t,a,b,S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}]),n,x,r,d0,h0,d1,h1,d2,h2,old,m)) :
    {R.checks(x,S.table(S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}])),_) == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %Equal.sym(S.Value,R.checks(x,S.table(S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}])),S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}])},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))),S.within(S.enlarges(0n,x),S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}])},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))),R.allowed(x,[S.Ones{64n},S.Ones{64n}],S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}])},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)))) :
    {_ == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  %Equal.sym(S.Value,S.within(S.enlarges(0n,x),S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{S.repeated_cells(X.missing(x),[S.Ones{64n},S.Ones{64n}])},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))),S.within(S.enlarges(0n,x),S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{S.repeated_cells(S.shortfall(0n,x),[S.Ones{64n},S.Ones{64n}])},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))),
     R.exact(x,size => S.chain(I.relinks(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{S.repeated_cells(S.shortfall(0n,size),[S.Ones{64n},S.Ones{64n}])},S.Table{b}),S.word(0n),S.word(n)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)))) : {_ == S.chain(I.filling(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(x)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
  source(t,a,b,n,x,1n+S.rows(t),m,+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r))
