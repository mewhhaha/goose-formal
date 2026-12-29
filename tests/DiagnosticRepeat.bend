import Base
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Target.bend as T
import ./DiagnosticSites.bend as N
import ./DiagnosticMessage.bend as D
import ./DiagnosticLocation.bend as L

# State on the backedge after an emitted note. Its text, revision
# and previous token survive any number of duplicate call sites.
type Published is Data:
  Note{token: Nat,text: List<&2,Nat>,revision: Nat}

def last(a: Published) -> Nat:
  match a:
    case Note{t,_,_}: t

def stored(a: Published,fields: W.Slot) -> W.State:
  match a:
    case Note{_,xs,v}: L.store(xs,v,fields)

def live(c: N.Context,i: Nat,a: Published,ls: W.Locals) -> W.Locals:
  N.live_at(c,i,W.Long{last(a)},1n,ls)

def active(c: N.Context,i: Nat,+a: Published,ls: W.Locals) -> W.Flow:
  W.Run{live(c,i,a,ls),W.EmptyStack{},stored(a,W.Unknown{})}

def counted(+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals,+m: Nat) ->
  {D.ran(T.countdown(),active(c,i,a,ls),m) ==
   Bool.pick(W.Flow,Cmp.is_le(Z.compare(i,0n)),W.Jump{1n,live(c,i,a,ls),stored(a,W.Unknown{})},active(c,i,a,ls)) : W.Flow}:
  match a:
    case Note{t,xs,v}: {==}

def row(+c: N.Context,+i: Nat,a: Published) -> W.State:
  stored(a,W.frame_cells(24n,W.project(N.frame_fields(),S.row_at(N.frames(c),i))))

def here(+c: N.Context,+i: Nat,a: Published,ls: W.Locals) -> W.Locals:
  N.read_at(c,i,live(c,1n+i,a,ls))

def loaded(+c: N.Context,+i: Nat,+a: Published,ls: W.Locals) -> W.Flow:
  W.Run{here(c,i,a,ls),W.EmptyStack{},row(c,i,a)}

def read(+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals,+m: Nat) ->
  {N.ran(T.read_site(),active(c,1n+i,a,ls),m) ==
   Bool.pick(W.Flow,Nat.is_ge(i,S.rows(N.frames(c))),W.Trap{},
     Bool.pick(W.Flow,Nat.is_lt(i,S.rows(N.frames(c))),loaded(c,i,a,ls),W.Trap{})) : W.Flow}:
  match i a:
    case 0n Note{t,xs,v}: {==}
    case 1n+j Note{t,xs,v}: {==}

def visited(+c: N.Context,i: Nat,a: Published,ls: W.Locals) -> W.Locals:
  W.SetAt{21n,N.rows(c),here(c,i,a,ls)}

def choice(lo: Bool,hi: Bool,prev: Bool,+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals) -> W.Flow:
  +again : W.Flow = W.Jump{1n,visited(c,i,a,ls),row(c,i,a)}
  Bool.pick(W.Flow,lo,W.Jump{1n,here(c,i,a,ls),row(c,i,a)},
    Bool.pick(W.Flow,hi,again,
      Bool.pick(W.Flow,Bool.not(prev),W.Jump{0n,visited(c,i,a,ls),row(c,i,a)},again)))

def same(c: N.Context,i: Nat,a: Published) -> Bool:
  Nat.is_eq(N.id(c,i),last(a))

def filtered(+c: N.Context,+i: Nat,+a: Published,ls: W.Locals) -> W.Flow:
  choice(N.low(c,i),N.high(c,i),same(c,i,a),c,i,a,ls)

def previous(+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals,+m: Nat) ->
  {N.ran(T.unused(),loaded(c,i,a,ls),m) == filtered(c,i,a,ls) : W.Flow}:
  match a:
    case Note{t,xs,v}: {==}

def once(+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals,+m: Nat,
         positive: {Cmp.is_le(Z.compare(1n+i,0n)) == False{} : Bool},
         below: {Nat.is_ge(i,S.rows(N.frames(c))) == False{} : Bool},
         inside: {Nat.is_lt(i,S.rows(N.frames(c))) == True{} : Bool}) ->
  {N.turn(active(c,1n+i,a,ls),m) == N.inspect(filtered(c,i,a,ls),m) : W.Flow}:
  +begin = active(c,1n+i,a,ls)
  +end = N.inspect(filtered(c,i,a,ls),m)
  +early : W.Flow = W.Jump{1n,live(c,1n+i,a,ls),stored(a,W.Unknown{})}
  +exit = Cmp.is_le(Z.compare(1n+i,0n))
  +ge = Nat.is_ge(i,S.rows(N.frames(c)))
  +lt = Nat.is_lt(i,S.rows(N.frames(c)))
  +next = loaded(c,i,a,ls)
  %Equal.sym(W.Flow,D.ran(T.countdown(),begin,m),Bool.pick(W.Flow,exit,early,begin),counted(c,1n+i,a,ls,m)) :
    {N.visit(_,m) == end : W.Flow}
  %Equal.sym(Bool,exit,False{},positive) : {N.visit(Bool.pick(W.Flow,_,early,begin),m) == end : W.Flow}
  %Equal.sym(W.Flow,N.ran(T.read_site(),begin,m),Bool.pick(W.Flow,ge,W.Trap{},Bool.pick(W.Flow,lt,next,W.Trap{})),
    read(c,i,a,ls,m)) : {N.inspect(N.ran(T.unused(),_,m),m) == end : W.Flow}
  %Equal.sym(Bool,ge,False{},below) :
    {N.inspect(N.ran(T.unused(),Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,lt,next,W.Trap{})),m),m) == end : W.Flow}
  %Equal.sym(Bool,lt,True{},inside) :
    {N.inspect(N.ran(T.unused(),Bool.pick(W.Flow,_,next,W.Trap{}),m),m) == end : W.Flow}
  %Equal.sym(W.Flow,N.ran(T.unused(),next,m),filtered(c,i,a,ls),previous(c,i,a,ls,m)) :
    {N.inspect(_,m) == end : W.Flow}
  {==}

def back(+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals) ->
  {N.back(W.Jump{1n,visited(c,i,a,ls),row(c,i,a)}) == active(c,i,a,visited(c,i,a,ls)) : W.Flow}:
  match a:
    case Note{t,xs,v}: {==}

def repeats(+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals,+m: Nat,
            low: {N.low(c,i) == False{} : Bool},high: {N.high(c,i) == False{} : Bool},
            prior: {same(c,i,a) == True{} : Bool}) ->
  {N.inspect(filtered(c,i,a,ls),m) == active(c,i,a,visited(c,i,a,ls)) : W.Flow}:
  +next = active(c,i,a,visited(c,i,a,ls))
  %Equal.sym(Bool,N.low(c,i),False{},low) :
    {N.inspect(choice(_,N.high(c,i),same(c,i,a),c,i,a,ls),m) == next : W.Flow}
  %Equal.sym(Bool,N.high(c,i),False{},high) :
    {N.inspect(choice(False{},_,same(c,i,a),c,i,a,ls),m) == next : W.Flow}
  %Equal.sym(Bool,same(c,i,a),True{},prior) :
    {N.inspect(choice(False{},False{},_,c,i,a,ls),m) == next : W.Flow}
  back(c,i,a,ls)

# Assumptions only on the source frame list. Index i is the number
# of lower sites still to visit, not the original stack depth.
def Duplicates(+c: N.Context,+t: Nat,i: Nat) -> Type:
  match i:
    case 0n: Unit
    case 1n+ +j:
      {Cmp.is_le(Z.compare(1n+j,0n)) == False{} : Bool} &
      {Nat.is_ge(j,S.rows(N.frames(c))) == False{} : Bool} &
      {Nat.is_lt(j,S.rows(N.frames(c))) == True{} : Bool} &
      {N.low(c,j) == False{} : Bool} & {N.high(c,j) == False{} : Bool} &
      {Nat.is_eq(N.id(c,j),t) == True{} : Bool} & Duplicates(c,t,j)

def Finished(+c: N.Context,+a: Published,+f: W.Flow,+m: Nat) -> Type:
  &ls: W.Locals -> {f == D.ran(T.args(),active(c,0n,a,ls),m) : W.Flow}

def Goal(+c: N.Context,+a: Published,+i: Nat,+m: Nat) -> Type:
  @+ls: W.Locals -> @dup: Duplicates(c,last(a),i) -> Finished(c,a,N.walk(1n+i,active(c,i,a,ls),m),m)

def empty(+c: N.Context,+a: Published,+ls: W.Locals,+m: Nat) ->
  Finished(c,a,N.walk(1n,active(c,0n,a,ls),m),m):
  match a:
    case Note{t,xs,v}: (ls,{==})

def step(+c: N.Context,+a: Published,+i: Nat,+m: Nat,ih: Goal(c,a,i,m),+ls: W.Locals,dup: Duplicates(c,last(a),1n+i)) ->
  Finished(c,a,N.walk(2n+i,active(c,1n+i,a,ls),m),m):
  (positive,below,inside,low,high,prior,rest) = dup
  +begin = active(c,1n+i,a,ls)
  +middle = N.inspect(filtered(c,i,a,ls),m)
  +next = visited(c,i,a,ls)
  %Equal.sym(W.Flow,N.turn(begin,m),middle,once(c,i,a,ls,m,positive,below,inside)) :
    Finished(c,a,N.walk(1n+i,_,m),m)
  %Equal.sym(W.Flow,middle,active(c,i,a,next),repeats(c,i,a,ls,m,low,high,prior)) :
    Finished(c,a,N.walk(1n+i,_,m),m)
  ih(next,rest)

def walked(+c: N.Context,+a: Published,+i: Nat,+m: Nat) -> Goal(c,a,i,m):
  match i:
    case 0n: +ls => dup => empty(c,a,ls,m)
    case 1n+ +j: +ls => dup => step(c,a,j,m,walked(c,a,j,m),ls,dup)
