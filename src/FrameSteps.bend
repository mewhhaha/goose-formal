import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./FrameMeets.bend as M
import ./FrameText.bend as X
import ./RegionCache.bend as C
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./StorageSlot.bend as L
import ./TailFlow.bend as N
import ./TailRule.bend as U
import ./Wasm.bend as W

# One lemma for each recurring piece of the search. The code behind the
# piece stays open, and so do the locals up to those that the piece reads.
# The machine looks at its operands, so the operands that wait below a
# piece have one of five known forms.
type Under is Data:
  Bare{}
  Held{word: Nat}
  Kept{}
  Pair{word: Nat}
  Sums{word: Nat,below: Nat}

def under(+p: W.Slot,u: Under) -> W.Stack:
  match u:
    case Bare{}: W.EmptyStack{}
    case Held{w}: W.Push{W.Long{w},W.EmptyStack{}}
    case Kept{}: W.Push{p,W.EmptyStack{}}
    case Pair{w}: W.Push{p,W.Push{W.Long{w},W.EmptyStack{}}}
    case Sums{v,w}: W.Push{W.Long{v},W.Push{W.Long{w},W.EmptyStack{}}}

# A read of a local, and the push of the slot that it is known to hold.
type Read is Data:
  Read{code: W.Flow,slot: W.Flow}

def code(r: Read) -> W.Flow:
  match r:
    case Read{x,_}: x

def slot(r: Read) -> W.Flow:
  match r:
    case Read{_,x}: x

def Pushes(+x: Nat,+t: W.Code,+ls: W.Locals,+ys: U.Rows(),+s: W.Stack,+v: W.Slot,+m: Nat,+n: Nat) -> Data:
  {Read{W.limited(X.get(x,t),M.run(ls,ys,s),m,n),W.push(v,ls,s,R.state(ys))} ==
   Read{W.limited(t,W.push(W.get(ls,x),ls,s,R.state(ys)),m,n),M.run(ls,ys,W.Push{v,s})} : Read}

def got(+o: M.Outer,+x: Nat,+t: W.Code,+ls: W.Locals,+ys: U.Rows(),+s: W.Stack,+v: W.Slot,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: C.Reply,
        known: {W.get(ls,x) == v : W.Slot},+pushes: Pushes(x,t,ls,ys,s,v,m,n),
        next: M.Meets(o,t,M.run(ls,ys,W.Push{v,s}),m,n,p,i,r)) ->
  M.Meets(o,X.get(x,t),M.run(ls,ys,s),m,n,p,i,r):
  +f = W.limited(X.get(x,t),M.run(ls,ys,s),m,n)
  +g = W.limited(t,W.push(W.get(ls,x),ls,s,R.state(ys)),m,n)
  +h = W.push(v,ls,s,R.state(ys))
  +k = M.run(ls,ys,W.Push{v,s})
  +first : {f == g : W.Flow} = (%pushes : {code(Read{f,h}) == code(_) : W.Flow} {==})
  +second : {h == k : W.Flow} = (%pushes : {slot(Read{f,h}) == slot(_) : W.Flow} {==})
  %Equal.sym(W.Flow,f,g,first) : {M.finish(o,_,m,n) == M.goal(o,p,i,r) : M.View}
  %Equal.sym(W.Slot,W.get(ls,x),v,known) : {M.finish(o,W.limited(t,W.push(_,ls,s,R.state(ys)),m,n),m,n) == M.goal(o,p,i,r) : M.View}
  %Equal.sym(W.Flow,h,k,second) : {M.finish(o,W.limited(t,_,m,n),m,n) == M.goal(o,p,i,r) : M.View}
  next

# The header of a table and its rows, as the receiver holds them.
def header(b: X.Table,p: W.Slot) -> W.Slot:
  match b:
    case X.Nodes{}: L.nodes(p)
    case X.Types{}: L.types(p)

def grid(b: X.Table,p: W.Slot) -> W.Slot:
  L.table(header(b,p))

def tabled(+b: X.Table,+s: X.Spot,p: W.Slot,ls: W.Locals) -> W.Locals:
  W.SetAt{X.at(s),header(b,p),ls}

def table_code(b: X.Table,s: X.Spot,line: W.Immediate) -> W.Code:
  A.after(1n,X.table(b,s,line,W.End{}))

def table_site(+b: X.Table,+s: X.Spot,+u: Under,+line: W.Immediate,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat) ->
  {F.path(W.limited(table_code(b,s,line),M.run(ls,ys,W.Push{R.owner(a,xs),under(R.owner(a,xs),u)}),m,n)) ==
   M.run(tabled(b,s,R.owner(a,xs),ls),ys,W.Push{grid(b,R.owner(a,xs)),under(R.owner(a,xs),u)}) : W.Flow}:
  match b s u:
    case X.Nodes{} X.Four{} Bare{}: {==}
    case X.Nodes{} X.Four{} Held{w}: {==}
    case X.Nodes{} X.Four{} Kept{}: {==}
    case X.Nodes{} X.Four{} Pair{w}: {==}
    case X.Nodes{} X.Four{} Sums{v,w}: {==}
    case X.Nodes{} X.Seven{} Bare{}: {==}
    case X.Nodes{} X.Seven{} Held{w}: {==}
    case X.Nodes{} X.Seven{} Kept{}: {==}
    case X.Nodes{} X.Seven{} Pair{w}: {==}
    case X.Nodes{} X.Seven{} Sums{v,w}: {==}
    case X.Nodes{} X.Eight{} Bare{}: {==}
    case X.Nodes{} X.Eight{} Held{w}: {==}
    case X.Nodes{} X.Eight{} Kept{}: {==}
    case X.Nodes{} X.Eight{} Pair{w}: {==}
    case X.Nodes{} X.Eight{} Sums{v,w}: {==}
    case X.Nodes{} X.Nine{} Bare{}: {==}
    case X.Nodes{} X.Nine{} Held{w}: {==}
    case X.Nodes{} X.Nine{} Kept{}: {==}
    case X.Nodes{} X.Nine{} Pair{w}: {==}
    case X.Nodes{} X.Nine{} Sums{v,w}: {==}
    case X.Nodes{} X.Ten{} Bare{}: {==}
    case X.Nodes{} X.Ten{} Held{w}: {==}
    case X.Nodes{} X.Ten{} Kept{}: {==}
    case X.Nodes{} X.Ten{} Pair{w}: {==}
    case X.Nodes{} X.Ten{} Sums{v,w}: {==}
    case X.Types{} X.Four{} Bare{}: {==}
    case X.Types{} X.Four{} Held{w}: {==}
    case X.Types{} X.Four{} Kept{}: {==}
    case X.Types{} X.Four{} Pair{w}: {==}
    case X.Types{} X.Four{} Sums{v,w}: {==}
    case X.Types{} X.Seven{} Bare{}: {==}
    case X.Types{} X.Seven{} Held{w}: {==}
    case X.Types{} X.Seven{} Kept{}: {==}
    case X.Types{} X.Seven{} Pair{w}: {==}
    case X.Types{} X.Seven{} Sums{v,w}: {==}
    case X.Types{} X.Eight{} Bare{}: {==}
    case X.Types{} X.Eight{} Held{w}: {==}
    case X.Types{} X.Eight{} Kept{}: {==}
    case X.Types{} X.Eight{} Pair{w}: {==}
    case X.Types{} X.Eight{} Sums{v,w}: {==}
    case X.Types{} X.Nine{} Bare{}: {==}
    case X.Types{} X.Nine{} Held{w}: {==}
    case X.Types{} X.Nine{} Kept{}: {==}
    case X.Types{} X.Nine{} Pair{w}: {==}
    case X.Types{} X.Nine{} Sums{v,w}: {==}
    case X.Types{} X.Ten{} Bare{}: {==}
    case X.Types{} X.Ten{} Held{w}: {==}
    case X.Types{} X.Ten{} Kept{}: {==}
    case X.Types{} X.Ten{} Pair{w}: {==}
    case X.Types{} X.Ten{} Sums{v,w}: {==}

def table_split(+b: X.Table,+s: X.Spot,+line: W.Immediate,+t: W.Code) ->
  {X.table(b,s,line,t) == X.get(0n,J.emit(J.prefix(table_code(b,s,line)),t)) : W.Code}:
  {==}

def table_end(+b: X.Table,+s: X.Spot,+line: W.Immediate) ->
  {J.emit(J.prefix(table_code(b,s,line)),W.End{}) == table_code(b,s,line) : W.Code}:
  {==}

def own_site(+x: Nat,+t: W.Code,+u: Under,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat) ->
  Pushes(x,t,ls,ys,under(R.owner(a,xs),u),R.owner(a,xs),m,n):
  match u:
    case Bare{}: {==}
    case Held{w}: {==}
    case Kept{}: {==}
    case Pair{w}: {==}
    case Sums{v,w}: {==}

def table(+o: M.Outer,+b: X.Table,+s: X.Spot,+line: W.Immediate,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+ls: W.Locals,+u: Under,
          +m: Nat,+n: Nat,+i: Nat,-r: C.Reply,own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
          next: M.Meets(o,t,M.run(tabled(b,s,R.owner(a,xs),ls),ys,W.Push{grid(b,R.owner(a,xs)),under(R.owner(a,xs),u)}),m,n,R.owner(a,xs),i,r)) ->
  M.Meets(o,X.table(b,s,line,t),M.run(ls,ys,under(R.owner(a,xs),u)),m,n,R.owner(a,xs),i,r):
  +p = R.owner(a,xs)
  +c = table_code(b,s,line)
  got(o,0n,J.emit(J.prefix(c),t),ls,ys,under(R.owner(a,xs),u),p,m,n,p,i,r,own,own_site(0n,J.emit(J.prefix(c),t),u,a,xs,ys,ls,m,n),
    M.then(o,J.prefix(c),t,M.run(ls,ys,W.Push{p,under(R.owner(a,xs),u)}),M.run(tabled(b,s,p,ls),ys,W.Push{grid(b,p),under(R.owner(a,xs),u)}),m,n,p,i,r,
      table_site(b,s,u,line,a,xs,ys,ls,m,n),next))

# A key is tested against the count of its table. The rows of the type
# table keep the count of its header.
def count(b: X.Table,a: R.ABI,xs: U.Rows()) -> Nat:
  match b:
    case X.Nodes{}: S.rows(xs)
    case X.Types{}: S.rows(R.initial(a))

def size(b: X.Table,xs: U.Rows(),ys: U.Rows()) -> Nat:
  match b:
    case X.Nodes{}: S.rows(xs)
    case X.Types{}: S.rows(ys)

def counted(+b: X.Table,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {count(b,a,xs) == size(b,xs,ys) : Nat}:
  match b:
    case X.Nodes{}: {==}
    case X.Types{}: Equal.sym(Nat,S.rows(ys),S.rows(R.initial(a)),length)

def place(b: X.Table,p: W.Slot,j: Nat) -> W.Slot:
  match b:
    case X.Nodes{}: L.field(L.table(L.nodes(p)),j)
    case X.Types{}: L.addr(L.table(L.types(p)),j)

def bound_code(x: Nat,line: W.Immediate) -> W.Code:
  A.after(1n,X.bound(x,line,W.End{}))

def bound_site(+b: X.Table,+x: Nat,+line: W.Immediate,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+u: Under,+m: Nat,+n: Nat) ->
  {F.path(W.limited(bound_code(x,line),M.run(ls,ys,W.Push{grid(b,R.owner(a,xs)),W.Push{W.Long{j},under(R.owner(a,xs),u)}}),m,n)) ==
   Bool.pick(W.Flow,Cmp.is_ge(Nat.cmp(j,count(b,a,xs))),W.Trap{},M.run(ls,ys,under(R.owner(a,xs),u))) : W.Flow}:
  match b u:
    case X.Nodes{} Bare{}: {==}
    case X.Nodes{} Held{w}: {==}
    case X.Nodes{} Kept{}: {==}
    case X.Nodes{} Pair{w}: {==}
    case X.Nodes{} Sums{v,w}: {==}
    case X.Types{} Bare{}: {==}
    case X.Types{} Held{w}: {==}
    case X.Types{} Kept{}: {==}
    case X.Types{} Pair{w}: {==}
    case X.Types{} Sums{v,w}: {==}

def ground(t: W.Slot) -> W.Slot:
  match t:
    case W.Rows{ptr,n,c,xs}: W.RowBase{ptr,n,c,xs}
    case _: W.Unknown{}

def base_site(+b: X.Table,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+ls: W.Locals,+u: Under,+m: Nat,+n: Nat) ->
  {F.path(W.limited(W.Step{W.Wrap64{},W.End{}},M.run(ls,ys,W.Push{grid(b,R.owner(a,xs)),under(R.owner(a,xs),u)}),m,n)) ==
   M.run(ls,ys,W.Push{ground(grid(b,R.owner(a,xs))),under(R.owner(a,xs),u)}) : W.Flow}:
  match b u:
    case X.Nodes{} Bare{}: {==}
    case X.Nodes{} Held{w}: {==}
    case X.Nodes{} Kept{}: {==}
    case X.Nodes{} Pair{w}: {==}
    case X.Nodes{} Sums{v,w}: {==}
    case X.Types{} Bare{}: {==}
    case X.Types{} Held{w}: {==}
    case X.Types{} Kept{}: {==}
    case X.Types{} Pair{w}: {==}
    case X.Types{} Sums{v,w}: {==}

def place_code(b: X.Table) -> W.Code:
  W.Step{W.Wrap64{},X.scale(b,W.Step{W.Add32{},W.End{}})}

def place_site(+b: X.Table,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+u: Under,+m: Nat,+n: Nat) ->
  {F.path(W.limited(place_code(b),M.run(ls,ys,W.Push{W.Long{j},W.Push{ground(grid(b,R.owner(a,xs))),under(R.owner(a,xs),u)}}),m,n)) ==
   Bool.pick(W.Flow,Cmp.is_lt(Nat.cmp(j,count(b,a,xs))),M.run(ls,ys,W.Push{place(b,R.owner(a,xs),j),under(R.owner(a,xs),u)}),W.Trap{}) : W.Flow}:
  match b u:
    case X.Nodes{} Bare{}: {==}
    case X.Nodes{} Held{w}: {==}
    case X.Nodes{} Kept{}: {==}
    case X.Nodes{} Pair{w}: {==}
    case X.Nodes{} Sums{v,w}: {==}
    case X.Types{} Bare{}: {==}
    case X.Types{} Held{w}: {==}
    case X.Types{} Kept{}: {==}
    case X.Types{} Pair{w}: {==}
    case X.Types{} Sums{v,w}: {==}

def solid(+b: X.Table,+x: Nat,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+ls: W.Locals,+u: Under,+m: Nat,+n: Nat) ->
  Pushes(x,t,ls,ys,under(R.owner(a,xs),u),grid(b,R.owner(a,xs)),m,n):
  match b u:
    case X.Nodes{} Bare{}: {==}
    case X.Nodes{} Held{w}: {==}
    case X.Nodes{} Kept{}: {==}
    case X.Nodes{} Pair{w}: {==}
    case X.Nodes{} Sums{v,w}: {==}
    case X.Types{} Bare{}: {==}
    case X.Types{} Held{w}: {==}
    case X.Types{} Kept{}: {==}
    case X.Types{} Pair{w}: {==}
    case X.Types{} Sums{v,w}: {==}

def tested_site(+b: X.Table,+x: Nat,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+u: Under,+m: Nat,+n: Nat) ->
  Pushes(x,t,ls,ys,W.Push{W.Long{j},under(R.owner(a,xs),u)},grid(b,R.owner(a,xs)),m,n):
  match b u:
    case X.Nodes{} Bare{}: {==}
    case X.Nodes{} Held{w}: {==}
    case X.Nodes{} Kept{}: {==}
    case X.Nodes{} Pair{w}: {==}
    case X.Nodes{} Sums{v,w}: {==}
    case X.Types{} Bare{}: {==}
    case X.Types{} Held{w}: {==}
    case X.Types{} Kept{}: {==}
    case X.Types{} Pair{w}: {==}
    case X.Types{} Sums{v,w}: {==}

def key_site(+b: X.Table,+y: Nat,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+u: Under,+m: Nat,+n: Nat) ->
  Pushes(y,t,ls,ys,W.Push{ground(grid(b,R.owner(a,xs))),under(R.owner(a,xs),u)},W.Long{j},m,n):
  match b u:
    case X.Nodes{} Bare{}: {==}
    case X.Nodes{} Held{w}: {==}
    case X.Nodes{} Kept{}: {==}
    case X.Nodes{} Pair{w}: {==}
    case X.Nodes{} Sums{v,w}: {==}
    case X.Types{} Bare{}: {==}
    case X.Types{} Held{w}: {==}
    case X.Types{} Kept{}: {==}
    case X.Types{} Pair{w}: {==}
    case X.Types{} Sums{v,w}: {==}

def link_site(+c: Nat,+t: W.Code,+l: Nat,+u: Under,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat) ->
  Pushes(c,t,ls,ys,under(R.owner(a,xs),u),W.Full32{l},m,n):
  match u:
    case Bare{}: {==}
    case Held{w}: {==}
    case Kept{}: {==}
    case Pair{w}: {==}
    case Sums{v,w}: {==}

def scaled(+b: X.Table,+t: W.Code) -> {W.Step{W.Wrap64{},X.scale(b,W.Step{W.Add32{},t})} == J.emit(J.prefix(place_code(b)),t) : W.Code}:
  match b:
    case X.Nodes{}: {==}
    case X.Types{}: {==}

def spelled(+b: X.Table) -> {J.emit(J.prefix(place_code(b)),W.End{}) == place_code(b) : W.Code}:
  match b:
    case X.Nodes{}: {==}
    case X.Types{}: {==}

def placed(+o: M.Outer,+b: X.Table,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+u: Under,+m: Nat,+n: Nat,+i: Nat,-r: C.Reply,
           next: @+ok: {Nat.is_lt(j,count(b,a,xs)) == True{} : Bool} -> M.Meets(o,t,M.run(ls,ys,W.Push{place(b,R.owner(a,xs),j),under(R.owner(a,xs),u)}),m,n,R.owner(a,xs),i,r)) ->
  M.Meets(o,W.Step{W.Wrap64{},X.scale(b,W.Step{W.Add32{},t})},M.run(ls,ys,W.Push{W.Long{j},W.Push{ground(grid(b,R.owner(a,xs))),under(R.owner(a,xs),u)}}),m,n,R.owner(a,xs),i,
    Bool.pick(C.Reply,Nat.is_lt(j,count(b,a,xs)),r,C.Failed{})):
  +p = R.owner(a,xs)
  +f = M.run(ls,ys,W.Push{W.Long{j},W.Push{ground(grid(b,p)),under(R.owner(a,xs),u)}})
  +g = M.run(ls,ys,W.Push{place(b,p,j),under(R.owner(a,xs),u)})
  +c = Nat.is_lt(j,count(b,a,xs))
  %Equal.sym(W.Code,W.Step{W.Wrap64{},X.scale(b,W.Step{W.Add32{},t})},J.emit(J.prefix(place_code(b)),t),scaled(b,t)) :
    M.Meets(o,_,f,m,n,p,i,Bool.pick(C.Reply,c,r,C.Failed{}))
  M.then(o,J.prefix(place_code(b)),t,f,Bool.pick(W.Flow,c,g,W.Trap{}),m,n,p,i,Bool.pick(C.Reply,c,r,C.Failed{}),
    (%Equal.sym(W.Code,J.emit(J.prefix(place_code(b)),W.End{}),place_code(b),spelled(b)) : {F.path(W.limited(_,f,m,n)) == Bool.pick(W.Flow,c,g,W.Trap{}) : W.Flow}
      place_site(b,a,xs,ys,j,ls,u,m,n)),
    M.within(o,t,c,g,m,n,p,i,r,next))

def indexed(+o: M.Outer,+b: X.Table,+x: Nat,+y: Nat,+line: W.Immediate,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+u: Under,
            +m: Nat,+n: Nat,+i: Nat,-r: C.Reply,+has: {W.get(ls,x) == grid(b,R.owner(a,xs)) : W.Slot},key: {W.get(ls,y) == W.Long{j} : W.Slot},
            next: @+ok: {Nat.is_lt(j,count(b,a,xs)) == True{} : Bool} -> M.Meets(o,t,M.run(ls,ys,W.Push{place(b,R.owner(a,xs),j),under(R.owner(a,xs),u)}),m,n,R.owner(a,xs),i,r)) ->
  M.Meets(o,X.index(b,x,y,line,t),M.run(ls,ys,W.Push{W.Long{j},under(R.owner(a,xs),u)}),m,n,R.owner(a,xs),i,Bool.pick(C.Reply,Nat.is_lt(j,count(b,a,xs)),r,C.Failed{})):
  +p = R.owner(a,xs)
  +g = grid(b,p)
  +c = Nat.cmp(j,count(b,a,xs))
  +last : W.Code = W.Step{W.Wrap64{},X.scale(b,W.Step{W.Add32{},t})}
  +rest : W.Code = X.get(x,W.Step{W.Wrap64{},X.get(y,last)})
  +one : W.Stack = W.Push{W.Long{j},under(R.owner(a,xs),u)}
  got(o,x,J.emit(J.prefix(bound_code(x,line)),rest),ls,ys,one,g,m,n,p,i,Bool.pick(C.Reply,Cmp.is_lt(c),r,C.Failed{}),has,tested_site(b,x,J.emit(J.prefix(bound_code(x,line)),rest),a,xs,ys,j,ls,u,m,n),
    M.then(o,J.prefix(bound_code(x,line)),rest,M.run(ls,ys,W.Push{g,one}),Bool.pick(W.Flow,Cmp.is_ge(c),W.Trap{},M.run(ls,ys,under(R.owner(a,xs),u))),m,n,p,i,Bool.pick(C.Reply,Cmp.is_lt(c),r,C.Failed{}),
      bound_site(b,x,line,a,xs,ys,j,ls,u,m,n),
      M.guarded(o,rest,c,M.run(ls,ys,under(R.owner(a,xs),u)),m,n,p,i,r,
        got(o,x,W.Step{W.Wrap64{},X.get(y,last)},ls,ys,under(R.owner(a,xs),u),g,m,n,p,i,Bool.pick(C.Reply,Cmp.is_lt(c),r,C.Failed{}),has,solid(b,x,W.Step{W.Wrap64{},X.get(y,last)},a,xs,ys,ls,u,m,n),
          M.then(o,J.prefix(W.Step{W.Wrap64{},W.End{}}),X.get(y,last),M.run(ls,ys,W.Push{g,under(R.owner(a,xs),u)}),M.run(ls,ys,W.Push{ground(g),under(R.owner(a,xs),u)}),m,n,p,i,Bool.pick(C.Reply,Cmp.is_lt(c),r,C.Failed{}),
            base_site(b,a,xs,ys,ls,u,m,n),
            got(o,y,last,ls,ys,W.Push{ground(g),under(R.owner(a,xs),u)},W.Long{j},m,n,p,i,Bool.pick(C.Reply,Cmp.is_lt(c),r,C.Failed{}),key,key_site(b,y,last,a,xs,ys,j,ls,u,m,n),
              placed(o,b,t,a,xs,ys,j,ls,u,m,n,i,r,next)))))))

# The same test in the words of the rule, which counts the current rows.
def index(+o: M.Outer,+b: X.Table,+x: Nat,+y: Nat,+line: W.Immediate,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+u: Under,
          +m: Nat,+n: Nat,+i: Nat,-r: C.Reply,length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
          +has: {W.get(ls,x) == grid(b,R.owner(a,xs)) : W.Slot},key: {W.get(ls,y) == W.Long{j} : W.Slot},
          next: @+ok: {Nat.is_lt(j,size(b,xs,ys)) == True{} : Bool} -> M.Meets(o,t,M.run(ls,ys,W.Push{place(b,R.owner(a,xs),j),under(R.owner(a,xs),u)}),m,n,R.owner(a,xs),i,r)) ->
  M.Meets(o,X.index(b,x,y,line,t),M.run(ls,ys,W.Push{W.Long{j},under(R.owner(a,xs),u)}),m,n,R.owner(a,xs),i,Bool.pick(C.Reply,Nat.is_lt(j,size(b,xs,ys)),r,C.Failed{})):
  +same : {count(b,a,xs) == size(b,xs,ys) : Nat} = counted(b,a,xs,ys,length)
  %same : M.Meets(o,X.index(b,x,y,line,t),M.run(ls,ys,W.Push{W.Long{j},under(R.owner(a,xs),u)}),m,n,R.owner(a,xs),i,Bool.pick(C.Reply,Nat.is_lt(j,_),r,C.Failed{}))
  indexed(o,b,x,y,line,t,a,xs,ys,j,ls,u,m,n,i,r,has,key,+ok => next((%same : {Nat.is_lt(j,_) == True{} : Bool} ok)))

# The cells that the search reads, each through the address of its row.
type Column is Data:
  Flags{}
  Sort{}
  Decl{}
  Head{}
  Size{}
  Storage{}
  Length{}
  Tail{}

def origin(c: Column) -> X.Table:
  match c:
    case Flags{}: X.Nodes{}
    case _: X.Types{}

def off(c: Column) -> Nat:
  match c:
    case Flags{}: 8n
    case Sort{}: 0n
    case Decl{}: 24n
    case Head{}: 32n
    case Size{}: 56n
    case Storage{}: 80n
    case Length{}: 88n
    case Tail{}: 128n

def value(c: Column,xs: U.Rows(),ys: U.Rows(),j: Nat) -> Nat:
  match c:
    case Flags{}: S.cell(S.row_at(xs,j),1n)
    case Sort{}: S.cell(S.row_at(ys,j),0n)
    case Decl{}: S.cell(S.row_at(ys,j),3n)
    case Head{}: S.cell(S.row_at(ys,j),4n)
    case Size{}: S.cell(S.row_at(ys,j),7n)
    case Storage{}: S.cell(S.row_at(ys,j),10n)
    case Length{}: S.cell(S.row_at(ys,j),11n)
    case Tail{}: S.cell(S.row_at(ys,j),16n)

def word_site(+c: Column,+u: Under,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,+n: Nat) ->
  {F.path(W.limited(X.word(origin(c),off(c),W.End{}),M.run(ls,ys,W.Push{place(origin(c),R.owner(a,xs),j),under(R.owner(a,xs),u)}),m,n)) ==
   M.run(ls,ys,W.Push{W.Long{value(c,xs,ys,j)},under(R.owner(a,xs),u)}) : W.Flow}:
  match c u:
    case Flags{} Bare{}: {==}
    case Flags{} Held{w}: {==}
    case Flags{} Kept{}: {==}
    case Flags{} Pair{w}: {==}
    case Flags{} Sums{v,w}: {==}
    case Sort{} Bare{}: {==}
    case Sort{} Held{w}: {==}
    case Sort{} Kept{}: {==}
    case Sort{} Pair{w}: {==}
    case Sort{} Sums{v,w}: {==}
    case Decl{} Bare{}: {==}
    case Decl{} Held{w}: {==}
    case Decl{} Kept{}: {==}
    case Decl{} Pair{w}: {==}
    case Decl{} Sums{v,w}: {==}
    case Head{} Bare{}: {==}
    case Head{} Held{w}: {==}
    case Head{} Kept{}: {==}
    case Head{} Pair{w}: {==}
    case Head{} Sums{v,w}: {==}
    case Size{} Bare{}: {==}
    case Size{} Held{w}: {==}
    case Size{} Kept{}: {==}
    case Size{} Pair{w}: {==}
    case Size{} Sums{v,w}: {==}
    case Storage{} Bare{}: {==}
    case Storage{} Held{w}: {==}
    case Storage{} Kept{}: {==}
    case Storage{} Pair{w}: {==}
    case Storage{} Sums{v,w}: {==}
    case Length{} Bare{}: {==}
    case Length{} Held{w}: {==}
    case Length{} Kept{}: {==}
    case Length{} Pair{w}: {==}
    case Length{} Sums{v,w}: {==}
    case Tail{} Bare{}: {==}
    case Tail{} Held{w}: {==}
    case Tail{} Kept{}: {==}
    case Tail{} Pair{w}: {==}
    case Tail{} Sums{v,w}: {==}

def word_split(+c: Column,+t: W.Code) -> {X.word(origin(c),off(c),t) == J.emit(J.prefix(X.word(origin(c),off(c),W.End{})),t) : W.Code}:
  match c:
    case Flags{}: {==}
    case Sort{}: {==}
    case Decl{}: {==}
    case Head{}: {==}
    case Size{}: {==}
    case Storage{}: {==}
    case Length{}: {==}
    case Tail{}: {==}

def restored(+c: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,ok: {F.path(W.limited(c,f,m,n)) == g : W.Flow}) ->
  {F.path(W.limited(J.emit(J.prefix(c),W.End{}),f,m,n)) == g : W.Flow}:
  %Equal.sym(W.Code,J.emit(J.prefix(c),W.End{}),c,N.restored(c)) : {F.path(W.limited(_,f,m,n)) == g : W.Flow}
  ok

def word(+o: M.Outer,+c: Column,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+u: Under,+m: Nat,+n: Nat,+i: Nat,-r: C.Reply,
         next: M.Meets(o,t,M.run(ls,ys,W.Push{W.Long{value(c,xs,ys,j)},under(R.owner(a,xs),u)}),m,n,R.owner(a,xs),i,r)) ->
  M.Meets(o,X.word(origin(c),off(c),t),M.run(ls,ys,W.Push{place(origin(c),R.owner(a,xs),j),under(R.owner(a,xs),u)}),m,n,R.owner(a,xs),i,r):
  +p = R.owner(a,xs)
  +code = X.word(origin(c),off(c),W.End{})
  +f = M.run(ls,ys,W.Push{place(origin(c),p,j),under(R.owner(a,xs),u)})
  +g = M.run(ls,ys,W.Push{W.Long{value(c,xs,ys,j)},under(R.owner(a,xs),u)})
  %Equal.sym(W.Code,X.word(origin(c),off(c),t),J.emit(J.prefix(code),t),word_split(c,t)) : M.Meets(o,_,f,m,n,p,i,r)
  M.then(o,J.prefix(code),t,f,g,m,n,p,i,r,restored(code,f,g,m,n,word_site(c,u,a,xs,ys,j,ls,m,n)),next)

# The three links of a node.
type Half is Data:
  First{}
  Next{}
  Typed{}

def shift(c: Half) -> Nat:
  match c:
    case First{}: 24n
    case Next{}: 32n
    case Typed{}: 48n

def link(c: Half,xs: U.Rows(),j: Nat) -> Nat:
  match c:
    case First{}: S.cell(S.row_at(xs,j),4n)
    case Next{}: S.cell(S.row_at(xs,j),6n)
    case Typed{}: S.cell(S.row_at(xs,j),10n)

def half_site(+c: Half,+u: Under,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,+n: Nat) ->
  {F.path(W.limited(X.half(X.Nodes{},shift(c),W.End{}),M.run(ls,ys,W.Push{place(X.Nodes{},R.owner(a,xs),j),under(R.owner(a,xs),u)}),m,n)) ==
   M.run(ls,ys,W.Push{W.Full32{link(c,xs,j)},under(R.owner(a,xs),u)}) : W.Flow}:
  match c u:
    case First{} Bare{}: {==}
    case First{} Held{w}: {==}
    case First{} Kept{}: {==}
    case First{} Pair{w}: {==}
    case First{} Sums{v,w}: {==}
    case Next{} Bare{}: {==}
    case Next{} Held{w}: {==}
    case Next{} Kept{}: {==}
    case Next{} Pair{w}: {==}
    case Next{} Sums{v,w}: {==}
    case Typed{} Bare{}: {==}
    case Typed{} Held{w}: {==}
    case Typed{} Kept{}: {==}
    case Typed{} Pair{w}: {==}
    case Typed{} Sums{v,w}: {==}

def half_split(+c: Half,+t: W.Code) -> {X.half(X.Nodes{},shift(c),t) == J.emit(J.prefix(X.half(X.Nodes{},shift(c),W.End{})),t) : W.Code}:
  match c:
    case First{}: {==}
    case Next{}: {==}
    case Typed{}: {==}

def half(+o: M.Outer,+c: Half,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+u: Under,+m: Nat,+n: Nat,+i: Nat,-r: C.Reply,
         next: M.Meets(o,t,M.run(ls,ys,W.Push{W.Full32{link(c,xs,j)},under(R.owner(a,xs),u)}),m,n,R.owner(a,xs),i,r)) ->
  M.Meets(o,X.half(X.Nodes{},shift(c),t),M.run(ls,ys,W.Push{place(X.Nodes{},R.owner(a,xs),j),under(R.owner(a,xs),u)}),m,n,R.owner(a,xs),i,r):
  +p = R.owner(a,xs)
  +code = X.half(X.Nodes{},shift(c),W.End{})
  +f = M.run(ls,ys,W.Push{place(X.Nodes{},p,j),under(R.owner(a,xs),u)})
  +g = M.run(ls,ys,W.Push{W.Full32{link(c,xs,j)},under(R.owner(a,xs),u)})
  %Equal.sym(W.Code,X.half(X.Nodes{},shift(c),t),J.emit(J.prefix(code),t),half_split(c,t)) : M.Meets(o,_,f,m,n,p,i,r)
  M.then(o,J.prefix(code),t,f,g,m,n,p,i,r,restored(code,f,g,m,n,half_site(c,u,a,xs,ys,j,ls,m,n)),next)

def wide(x: Nat) -> Nat:
  S.link(True{},x)

def widened(+o: M.Outer,+t: W.Code,+ys: U.Rows(),+x: Nat,+ls: W.Locals,+u: Under,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: C.Reply,
            next: M.Meets(o,t,M.run(ls,ys,W.Push{W.Long{wide(x)},under(p,u)}),m,n,p,i,r)) ->
  M.Meets(o,X.widen(t),M.run(ls,ys,W.Push{W.Full32{x},under(p,u)}),m,n,p,i,r):
  match u:
    case Bare{}: next
    case Held{w}: next
    case Kept{}: next
    case Pair{w}: next
    case Sums{v,w}: next

# The signed link is also kept in a local.
def named(+o: M.Outer,+y: Nat,+t: W.Code,+ys: U.Rows(),+x: Nat,+ls: W.Locals,+u: Under,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: C.Reply,
          next: M.Meets(o,t,M.run(W.SetAt{y,W.Long{wide(x)},ls},ys,W.Push{W.Long{wide(x)},under(p,u)}),m,n,p,i,r)) ->
  M.Meets(o,X.widen(X.tee(y,t)),M.run(ls,ys,W.Push{W.Full32{x},under(p,u)}),m,n,p,i,r):
  match u:
    case Bare{}: next
    case Held{w}: next
    case Kept{}: next
    case Pair{w}: next
    case Sums{v,w}: next

# The row of a table that a signed link names.
def linked(+o: M.Outer,+b: X.Table,+x: Nat,+y: Nat,+c: Nat,+line: W.Immediate,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+l: Nat,+ls: W.Locals,+u: Under,
           +m: Nat,+n: Nat,+i: Nat,-r: C.Reply,length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
           cur: {W.get(ls,c) == W.Full32{l} : W.Slot},
           has: {W.get(W.SetAt{y,W.Long{wide(l)},ls},x) == grid(b,R.owner(a,xs)) : W.Slot},
           key: {W.get(W.SetAt{y,W.Long{wide(l)},ls},y) == W.Long{wide(l)} : W.Slot},
           next: @+ok: {Nat.is_lt(wide(l),size(b,xs,ys)) == True{} : Bool} ->
             M.Meets(o,t,M.run(W.SetAt{y,W.Long{wide(l)},ls},ys,W.Push{place(b,R.owner(a,xs),wide(l)),under(R.owner(a,xs),u)}),m,n,R.owner(a,xs),i,r)) ->
  M.Meets(o,X.linked(b,x,y,c,line,t),M.run(ls,ys,under(R.owner(a,xs),u)),m,n,R.owner(a,xs),i,Bool.pick(C.Reply,Nat.is_lt(wide(l),size(b,xs,ys)),r,C.Failed{})):
  got(o,c,X.widen(X.tee(y,X.index(b,x,y,line,t))),ls,ys,under(R.owner(a,xs),u),W.Full32{l},m,n,R.owner(a,xs),i,Bool.pick(C.Reply,Nat.is_lt(wide(l),size(b,xs,ys)),r,C.Failed{}),cur,link_site(c,X.widen(X.tee(y,X.index(b,x,y,line,t))),l,u,a,xs,ys,ls,m,n),
    named(o,y,X.index(b,x,y,line,t),ys,l,ls,u,m,n,R.owner(a,xs),i,Bool.pick(C.Reply,Nat.is_lt(wide(l),size(b,xs,ys)),r,C.Failed{}),
      index(o,b,x,y,line,t,a,xs,ys,wide(l),W.SetAt{y,W.Long{wide(l)},ls},u,m,n,i,r,length,has,key,next)))

# A test that has passed before passes again.
def passed(-o: M.Outer,-c: W.Code,-f: W.Flow,-m: Nat,-n: Nat,-p: W.Slot,-i: Nat,-r: C.Reply,+b: Bool,ok: {b == True{} : Bool},
           go: M.Meets(o,c,f,m,n,p,i,Bool.pick(C.Reply,b,r,C.Failed{}))) -> M.Meets(o,c,f,m,n,p,i,r):
  %ok : M.Meets(o,c,f,m,n,p,i,Bool.pick(C.Reply,_,r,C.Failed{}))
  go
