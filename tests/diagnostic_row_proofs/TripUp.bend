import Base
import ./DiagnosticLoad.bend as Rows
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticWord.bend as U
import ./TripLoad.bend as L
import ./TripGrid.bend as A
import ./TripCopy.bend as C

# Read prev[j] before considering any other candidate. The explicit
# unsigned guard precedes both the indexed address and the resolver.
def at(+index:Nat,f:W.Flow,m:Nat) -> W.Flow:
  L.run(Q.select(Q.up(),index,20n),f,m)

def saved(ls:W.Locals) -> W.Locals:
  W.SetAt{31n,W.Frame{520n},ls}

def run(ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  F.path(A.run(Q.up(),ls,g,m))

def tail() -> W.Code:
  Q.select(Q.up(),17n,3n)

def fetch(j:Nat,ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  L.checked(65n,j,saved(ls),C.rows(g),m,tail())

def after(+ls:W.Locals,g:D.Grid,m:Nat,v:W.Slot) -> W.Flow:
  at(1n,W.push(v,ls,W.EmptyStack{},D.state(g)),m)

def bound(+ls:W.Locals,g:D.Grid,m:Nat,v:W.Slot) -> W.Flow:
  at(5n,W.push(v,saved(ls),W.EmptyStack{},D.state(g)),m)

def first(+ls:W.Locals,+g:D.Grid,+m:Nat,base:{W.get(ls,24n) == W.Frame{520n} : W.Slot}) ->
  {run(ls,g,m) == bound(ls,g,m,W.get(ls,13n)) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,24n),W.Frame{520n},base) :
    {after(ls,g,m,_) == bound(ls,g,m,W.get(ls,13n)) : W.Flow}
  {==}

# The unsigned guard and the scaled address read local 13 separately.
def tested(j:Nat,+ls:W.Locals,g:D.Grid,+m:Nat,key:W.Slot) -> W.Flow:
  Bool.pick(W.Flow,Nat.is_ge(j,65n),W.Trap{},
    at(10n,W.push(key,saved(ls),W.Push{W.Frame{520n},W.EmptyStack{}},D.state(g)),m))

def second(+j:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {bound(ls,g,m,W.Long{j}) == tested(j,ls,g,m,W.get(ls,13n)) : W.Flow}:
  {==}

def keyed(+j:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {tested(j,ls,g,m,W.Long{j}) == fetch(j,ls,g,m) : W.Flow}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def shape(+j:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,base:{W.get(ls,24n) == W.Frame{520n} : W.Slot},
          +key:{W.get(ls,13n) == W.Long{j} : W.Slot}) ->
  {run(ls,g,m) == fetch(j,ls,g,m) : W.Flow}:
  %Equal.sym(W.Flow,run(ls,g,m),bound(ls,g,m,W.get(ls,13n)),first(ls,g,m,base)) :
    {_ == fetch(j,ls,g,m) : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,13n),W.Long{j},key) :
    {bound(ls,g,m,_) == fetch(j,ls,g,m) : W.Flow}
  %Equal.sym(W.Flow,bound(ls,g,m,W.Long{j}),tested(j,ls,g,m,W.get(ls,13n)),second(j,ls,g,m)) :
    {_ == fetch(j,ls,g,m) : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,13n),W.Long{j},key) :
    {tested(j,ls,g,m,_) == fetch(j,ls,g,m) : W.Flow}
  keyed(j,ls,g,m)

def cost(j:Nat,g:D.Grid) -> Nat:
  S.sum(64n,Rows.value(Rows.Prev{},j,g),1n)

def applied(v:Nat,ls:W.Locals) -> W.Locals:
  W.SetAt{15n,W.Long{v},saved(ls)}

def done(j:Nat,ls:W.Locals,+g:D.Grid) -> W.Flow:
  W.Run{applied(cost(j,g),ls),W.EmptyStack{},D.state(g)}

def complete_sum(+j:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {at(19n,W.Run{saved(ls),W.Push{W.Long{cost(j,g)},W.EmptyStack{}},U.live(C.rows(g))},m) == done(j,ls,g) : W.Flow}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def sum(+j:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,+p:Nat,+xs:List<&2,Nat>,
        input:{W.get(ls,0n) == W.DirectSlice{p,S.count(xs),xs} : W.Slot}) ->
  {L.run(tail(),U.loaded(Rows.value(Rows.Prev{},j,g),saved(ls),C.rows(g)),m) == done(j,ls,g) : W.Flow}:
  +v = Rows.value(Rows.Prev{},j,g)
  %Equal.sym(W.Slot,W.get(ls,0n),W.DirectSlice{p,S.count(xs),xs},input) :
    {at(19n,W.add64(v,1n,_,saved(ls),W.EmptyStack{},U.live(C.rows(g))),m) == done(j,ls,g) : W.Flow}
  complete_sum(j,ls,g,m)

def valid(+j:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,+p:Nat,+xs:List<&2,Nat>,
          input:{W.get(ls,0n) == W.DirectSlice{p,S.count(xs),xs} : W.Slot},
          fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {fetch(j,ls,g,m) == done(j,ls,g) : W.Flow}:
  +loaded = L.run(tail(),U.loaded(Rows.value(Rows.Prev{},j,g),saved(ls),C.rows(g)),m)
  Equal.trans(W.Flow,fetch(j,ls,g,m),loaded,done(j,ls,g),
    L.loaded(Rows.Prev{},j,g,saved(ls),m,tail(),fit),sum(j,ls,g,m,p,xs,input))

def invalid(+j:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,ge:{Nat.is_ge(j,65n) == True{} : Bool}) ->
  {fetch(j,ls,g,m) == W.Trap{} : W.Flow}:
  %Equal.sym(Bool,Nat.is_ge(j,65n),True{},ge) :
    {Bool.pick(W.Flow,_,W.Trap{},L.lookup(65n,j,saved(ls),C.rows(g),m,tail())) == W.Trap{} : W.Flow}
  {==}
