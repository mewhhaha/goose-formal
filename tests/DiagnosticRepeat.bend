import Base
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Target.bend as T
import ./DiagnosticSites.bend as N
import ./DiagnosticMessage.bend as D
import ./DiagnosticLocation.bend as L

# State on the backedge after an emitted note. Its text, revision
# and previous token survive both kinds of continue.
type Published is Data:
  Note{token: Nat,text: List<&2,Nat>,revision: Nat,shown: Nat}

def last(a: Published) -> Nat:
  match a:
    case Note{t,_,_,_}: t

def shown(a: Published) -> Nat:
  match a:
    case Note{_,_,_,n}: n

def text(a: Published) -> List<&2,Nat>:
  match a:
    case Note{_,xs,_,_}: xs

def version(a: Published) -> Nat:
  match a:
    case Note{_,_,v,_}: v

def full(a: Published) -> Bool:
  Cmp.is_ge(Z.compare(shown(a),8n))

def stored(a: Published,fields: W.Slot) -> W.State:
  match a:
    case Note{_,xs,v,_}: L.store(xs,v,fields)

def live(c: N.Context,i: Nat,+a: Published,ls: W.Locals) -> W.Locals:
  N.live_at(c,i,W.Long{last(a)},shown(a),ls)

def active(c: N.Context,i: Nat,+a: Published,ls: W.Locals) -> W.Flow:
  W.Run{live(c,i,a,ls),W.EmptyStack{},stored(a,W.Unknown{})}

def counted(+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals,+m: Nat) ->
  {D.ran(T.countdown(),active(c,i,a,ls),m) ==
   Bool.pick(W.Flow,Cmp.is_le(Z.compare(i,0n)),W.Jump{1n,live(c,i,a,ls),stored(a,W.Unknown{})},
     Bool.pick(W.Flow,full(a),W.Jump{1n,live(c,i,a,ls),stored(a,W.Unknown{})},active(c,i,a,ls))) : W.Flow}:
  match a:
    case Note{t,xs,v,n}: {==}

def projection(+c: N.Context,+i: Nat) -> W.Slot:
  W.frame_cells(24n,W.project(N.frame_fields(),S.row_at(N.frames(c),i)))

def row(+c: N.Context,+i: Nat,a: Published) -> W.State:
  stored(a,projection(c,i))

def here(+c: N.Context,+i: Nat,a: Published,ls: W.Locals) -> W.Locals:
  N.read_at(c,i,live(c,1n+i,a,ls))

def loaded(+c: N.Context,+i: Nat,+a: Published,ls: W.Locals) -> W.Flow:
  W.Run{here(c,i,a,ls),W.EmptyStack{},row(c,i,a)}

def read(+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals,+m: Nat) ->
  {N.ran(T.read_site(),active(c,1n+i,a,ls),m) ==
   Bool.pick(W.Flow,Nat.is_ge(i,S.rows(N.frames(c))),W.Trap{},
     Bool.pick(W.Flow,Nat.is_lt(i,S.rows(N.frames(c))),loaded(c,i,a,ls),W.Trap{})) : W.Flow}:
  match i a:
    case 0n Note{t,xs,v,n}: {==}
    case 1n+j Note{t,xs,v,n}: {==}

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
    case Note{t,xs,v,n}: {==}

def visits(+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals,+m: Nat,
           positive: {Cmp.is_le(Z.compare(1n+i,0n)) == False{} : Bool},room: {full(a) == False{} : Bool}) ->
  {D.ran(T.countdown(),active(c,1n+i,a,ls),m) == active(c,1n+i,a,ls) : W.Flow}:
  +begin = active(c,1n+i,a,ls)
  +end : W.Flow = W.Jump{1n,live(c,1n+i,a,ls),stored(a,W.Unknown{})}
  +exit = Cmp.is_le(Z.compare(1n+i,0n))
  +after = Bool.pick(W.Flow,full(a),end,begin)
  %Equal.sym(W.Flow,D.ran(T.countdown(),begin,m),Bool.pick(W.Flow,exit,end,after),counted(c,1n+i,a,ls,m)) :
    {_ == begin : W.Flow}
  %Equal.sym(Bool,exit,False{},positive) : {Bool.pick(W.Flow,_,end,after) == begin : W.Flow}
  %Equal.sym(Bool,full(a),False{},room) : {Bool.pick(W.Flow,_,end,begin) == begin : W.Flow}
  {==}

def selected(+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals,+m: Nat,
             below: {Nat.is_ge(i,S.rows(N.frames(c))) == False{} : Bool},
             inside: {Nat.is_lt(i,S.rows(N.frames(c))) == True{} : Bool}) ->
  {N.select(active(c,1n+i,a,ls),m) == filtered(c,i,a,ls) : W.Flow}:
  +begin = active(c,1n+i,a,ls)
  +end = filtered(c,i,a,ls)
  +ge = Nat.is_ge(i,S.rows(N.frames(c)))
  +lt = Nat.is_lt(i,S.rows(N.frames(c)))
  +next = loaded(c,i,a,ls)
  %Equal.sym(W.Flow,N.ran(T.read_site(),begin,m),Bool.pick(W.Flow,ge,W.Trap{},Bool.pick(W.Flow,lt,next,W.Trap{})),
    read(c,i,a,ls,m)) : {N.ran(T.unused(),_,m) == end : W.Flow}
  %Equal.sym(Bool,ge,False{},below) :
    {N.ran(T.unused(),Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,lt,next,W.Trap{})),m) == end : W.Flow}
  %Equal.sym(Bool,lt,True{},inside) :
    {N.ran(T.unused(),Bool.pick(W.Flow,_,next,W.Trap{}),m) == end : W.Flow}
  previous(c,i,a,ls,m)

def once(+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals,+m: Nat,room: {full(a) == False{} : Bool},
         positive: {Cmp.is_le(Z.compare(1n+i,0n)) == False{} : Bool},
         below: {Nat.is_ge(i,S.rows(N.frames(c))) == False{} : Bool},
         inside: {Nat.is_lt(i,S.rows(N.frames(c))) == True{} : Bool}) ->
  {N.turn(active(c,1n+i,a,ls),m) == N.inspect(filtered(c,i,a,ls),m) : W.Flow}:
  +begin = active(c,1n+i,a,ls)
  +end = N.inspect(filtered(c,i,a,ls),m)
  %Equal.sym(W.Flow,D.ran(T.countdown(),begin,m),begin,visits(c,i,a,ls,m,positive,room)) :
    {N.visit(_,m) == end : W.Flow}
  %Equal.sym(W.Flow,N.select(begin,m),filtered(c,i,a,ls),selected(c,i,a,ls,m,below,inside)) :
    {N.inspect(_,m) == end : W.Flow}
  {==}

# A continue keeps the current text and forgets the frame projection.
# In particular the saved previous token and shown count are read from
# the actual locals at the end of the chosen branch.
def More(+c: N.Context,+i: Nat,+a: Published,+f: W.Flow) -> Type:
  &ls: W.Locals -> {f == active(c,i,a,ls) : W.Flow}

def cleared(+ls: W.Locals,+a: Published,+fields: W.Slot) ->
  {N.back(W.Jump{1n,ls,stored(a,fields)}) == W.Run{N.refresh(ls),W.EmptyStack{},stored(a,W.Unknown{})} : W.Flow}:
  match a:
    case Note{t,xs,v,n}: {==}

# When the token differs from the last emitted token, the optimized
# code must read the row and compare the main source and start again.
def token(+c: N.Context,+i: Nat,a: Published,ls: W.Locals) -> W.Locals:
  N.token_locals(c,i,visited(c,i,a,ls))

def saved(+c: N.Context,+i: Nat,a: Published) -> W.State:
  stored(a,N.kept(N.decl(c,i),N.id(c,i),N.cells(c,i)))

def found(+c: N.Context,+i: Nat,+a: Published,ls: W.Locals) -> W.Flow:
  W.Run{token(c,i,a,ls),W.EmptyStack{},saved(c,i,a)}

def copied(+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals,+m: Nat) ->
  {N.ran(T.read_token(),W.Run{visited(c,i,a,ls),W.EmptyStack{},row(c,i,a)},m) ==
   Bool.pick(W.Flow,Nat.is_lt(N.id(c,i),S.rows(N.tokens(c))),found(c,i,a,ls),W.Trap{}) : W.Flow}:
  match a:
    case Note{t,xs,v,n}: {==}

def compared(+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals,+m: Nat) ->
  {N.ran(T.same_place(),found(c,i,a,ls),m) ==
   N.position(c,i,token(c,i,a,ls),saved(c,i,a)) : W.Flow}:
  match a:
    case Note{t,xs,v,n}: {==}

# Expose the actual continue branch before taking its backedge. This
# also lets a caller that can emit another note inspect the jump depth.
def Continued(+c: N.Context,+i: Nat,+a: Published,+f: W.Flow) -> Type:
  &ls: W.Locals -> &fields: W.Slot ->
  {f == W.Jump{1n,ls,stored(a,fields)} : W.Flow} &
  {N.back(W.Jump{1n,ls,stored(a,fields)}) == active(c,i,a,ls) : W.Flow}

def same_place(+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals,+m: Nat,ok: N.Same(c,i)) ->
  Continued(c,i,a,N.place(W.Jump{0n,visited(c,i,a,ls),row(c,i,a)},m)):
  (hit,source,start) = ok
  +in_range = Nat.is_lt(N.id(c,i),S.rows(N.tokens(c)))
  +here = token(c,i,a,ls)
  +st = saved(c,i,a)
  +before : W.Flow = W.Run{visited(c,i,a,ls),W.EmptyStack{},row(c,i,a)}
  +next = found(c,i,a,ls)
  +emit : W.Flow = W.Jump{0n,here,st}
  +skip : W.Flow = W.Jump{1n,here,st}
  %Equal.sym(W.Flow,N.ran(T.read_token(),before,m),Bool.pick(W.Flow,in_range,next,W.Trap{}),copied(c,i,a,ls,m)) :
    Continued(c,i,a,N.ran(T.same_place(),_,m))
  %Equal.sym(Bool,in_range,True{},hit) :
    Continued(c,i,a,N.ran(T.same_place(),Bool.pick(W.Flow,_,next,W.Trap{}),m))
  %Equal.sym(W.Flow,N.ran(T.same_place(),next,m),N.position(c,i,here,st),compared(c,i,a,ls,m)) :
    Continued(c,i,a,_)
  %Equal.sym(Bool,N.different_source(c,i),False{},source) :
    Continued(c,i,a,Bool.pick(W.Flow,_,emit,Bool.pick(W.Flow,N.different_start(c,i),emit,skip)))
  %Equal.sym(Bool,N.different_start(c,i),False{},start) :
    Continued(c,i,a,Bool.pick(W.Flow,_,emit,skip))
  (here,N.kept(N.decl(c,i),N.id(c,i),N.cells(c,i)),{==},cleared(here,a,N.kept(N.decl(c,i),N.id(c,i),N.cells(c,i))))

def branch(+lo: Bool,+hi: Bool,+prev: Bool,+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals,+m: Nat,
           ok: N.Skip(lo,hi,prev,c,i)) ->
  Continued(c,i,a,N.place(choice(lo,hi,prev,c,i,a,ls),m)):
  match lo hi prev:
    case True{} _ _: (here(c,i,a,ls),projection(c,i),{==},cleared(here(c,i,a,ls),a,projection(c,i)))
    case False{} True{} _: (visited(c,i,a,ls),projection(c,i),{==},cleared(visited(c,i,a,ls),a,projection(c,i)))
    case False{} False{} True{}: (visited(c,i,a,ls),projection(c,i),{==},cleared(visited(c,i,a,ls),a,projection(c,i)))
    case False{} False{} False{}: same_place(c,i,a,ls,m,ok)

def resume(+c: N.Context,+i: Nat,+a: Published,+f: W.Flow,ok: Continued(c,i,a,f)) ->
  More(c,i,a,N.back(f)):
  (+ls,+fields,hit,back) = ok
  %Equal.sym(W.Flow,f,W.Jump{1n,ls,stored(a,fields)},hit) :
    More(c,i,a,N.back(_))
  (ls,back)

def skip(+lo: Bool,+hi: Bool,+prev: Bool,+c: N.Context,+i: Nat,+a: Published,+ls: W.Locals,+m: Nat,
         ok: N.Skip(lo,hi,prev,c,i)) ->
  More(c,i,a,N.inspect(choice(lo,hi,prev,c,i,a,ls),m)):
  resume(c,i,a,N.place(choice(lo,hi,prev,c,i,a,ls),m),branch(lo,hi,prev,c,i,a,ls,m,ok))

# Each older site must be skipped on the actual source values. The
# previous token stays t even after a different token at the main site.
def Older(+c: N.Context,+t: Nat,i: Nat) -> Type:
  match i:
    case 0n: Unit
    case 1n+ +j:
      {Cmp.is_le(Z.compare(1n+j,0n)) == False{} : Bool} &
      {Nat.is_ge(j,S.rows(N.frames(c))) == False{} : Bool} &
      {Nat.is_lt(j,S.rows(N.frames(c))) == True{} : Bool} &
      N.Skip(N.low(c,j),N.high(c,j),Nat.is_eq(N.id(c,j),t),c,j) & Older(c,t,j)

def Finished(+c: N.Context,+a: Published,+f: W.Flow,+m: Nat) -> Type:
  &ls: W.Locals -> {f == D.ran(T.args(),active(c,0n,a,ls),m) : W.Flow}

def Goal(+c: N.Context,+a: Published,+i: Nat,+m: Nat) -> Type:
  @+ls: W.Locals -> @+room: {full(a) == False{} : Bool} -> @sites: Older(c,last(a),i) -> Finished(c,a,N.walk(1n+i,active(c,i,a,ls),m),m)

def empty(+c: N.Context,+a: Published,+ls: W.Locals,+m: Nat) ->
  Finished(c,a,N.walk(1n,active(c,0n,a,ls),m),m):
  match a:
    case Note{t,xs,v,n}: (ls,{==})

def next_site(+c: N.Context,+a: Published,+i: Nat,+m: Nat,ih: Goal(c,a,i,m),+ls: W.Locals,+room: {full(a) == False{} : Bool},
              inspected: {N.turn(active(c,1n+i,a,ls),m) == N.inspect(filtered(c,i,a,ls),m) : W.Flow},
              skipped: More(c,i,a,N.inspect(filtered(c,i,a,ls),m)),rest: Older(c,last(a),i)) ->
  Finished(c,a,N.walk(2n+i,active(c,1n+i,a,ls),m),m):
  (+next,back) = skipped
  +begin = active(c,1n+i,a,ls)
  +middle = N.inspect(filtered(c,i,a,ls),m)
  %Equal.sym(W.Flow,N.turn(begin,m),middle,inspected) :
    Finished(c,a,N.walk(1n+i,_,m),m)
  %Equal.sym(W.Flow,middle,active(c,i,a,next),back) :
    Finished(c,a,N.walk(1n+i,_,m),m)
  ih(next,room,rest)

def step(+c: N.Context,+a: Published,+i: Nat,+m: Nat,ih: Goal(c,a,i,m),+ls: W.Locals,+room: {full(a) == False{} : Bool},sites: Older(c,last(a),1n+i)) ->
  Finished(c,a,N.walk(2n+i,active(c,1n+i,a,ls),m),m):
  (positive,below,inside,ok,rest) = sites
  next_site(c,a,i,m,ih,ls,room,once(c,i,a,ls,m,room,positive,below,inside),
    skip(N.low(c,i),N.high(c,i),same(c,i,a),c,i,a,ls,m,ok),rest)

def walked(+c: N.Context,+a: Published,+i: Nat,+m: Nat) -> Goal(c,a,i,m):
  match i:
    case 0n: +ls => +room => sites => empty(c,a,ls,m)
    case 1n+ +j: +ls => +room => sites => step(c,a,j,m,walked(c,a,j,m),ls,room,sites)
