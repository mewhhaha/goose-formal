import Base
import ./Bounds.bend as B
import ./Update.bend as U
import ./Access.bend as A
import ./Loan.bend as L
import ./Memory.bend as M
import ./Semantics.bend as S
import ./Store.bend as T

# An owner has a stable logical identity and an allocation generation.
# A saved row or slice records both and its half-open byte interval.
type View is Data:
  Range{owner: Nat, epoch: Nat, offset: Nat, width: Nat}

def live(view: View, owner: Nat, epoch: Nat, length: Nat) -> Bool:
  match view:
    case Range{id,v,off,n}:
      Bool.and(Nat.is_eq(id,owner),Bool.and(Nat.is_eq(v,epoch),Nat.is_le(Nat.add(off,n),length)))

def acquire(request: Bool, readers: Nat, writer: Bool) -> Bool:
  match request writer:
    case _ True{}: False{}
    case False{} False{}: True{}
    case True{} False{}: Nat.is_eq(readers,0n)

# Opening an exclusive borrow suspends that owner in the caller.
# A shared borrow permits additional readers but prevents a writer.
law exclusive:
  for readers: Nat
  for request: Bool
  {acquire(request,readers,True{}) == False{} : Bool}

def exclusive(readers,request):
  match request:
    case False{}: {==}
    case True{}: {==}

law shared:
  for +readers: Nat
  {acquire(False{},1n+readers,False{}) == True{} : Bool} &
  {acquire(True{},1n+readers,False{}) == False{} : Bool}

def shared(readers):
  ({==},{==})

def older(+i: Nat, +gap: Nat) ->
  {Nat.is_eq(i,1n+Nat.add(i,gap)) == False{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+n: older(n,gap)

def rejected(+ok: Bool, +within: Bool) ->
  {Bool.and(ok,Bool.and(False{},within)) == False{} : Bool}:
  match ok:
    case False{}: {==}
    case True{}: {==}

# No old view can revive when the same storage address is reused.
law invalidated:
  for +id: Nat
  for +v: Nat
  for +off: Nat
  for +n: Nat
  for +owner: Nat
  for +gap: Nat
  for +length: Nat
  {live(Range{id,v,off,n},owner,1n+Nat.add(v,gap),length) == False{} : Bool}

def invalidated(id,v,off,n,owner,gap,length):
  +v = v
  +gap = gap
  %Equal.sym(Bool,Nat.is_eq(v,1n+Nat.add(v,gap)),False{},older(v,gap)) :
    {Bool.and(Nat.is_eq(id,owner),Bool.and(_,Nat.is_le(Nat.add(off,n),length))) == False{} : Bool}
  rejected(Nat.is_eq(id,owner),Nat.is_le(Nat.add(off,n),length))

def fits(+x: Nat, +y: Nat) -> {Nat.is_le(x,Nat.add(x,y)) == True{} : Bool}:
  match x:
    case 0n:
      match y:
        case 0n: {==}
        case 1n+n: {==}
    case 1n+i: fits(i,y)

# Appending at the end of a pinned allocation leaves every old range
# addressable, including a zero-length slice at the previous end.
law pinned:
  for +id: Nat
  for +v: Nat
  for +off: Nat
  for +n: Nat
  for +suffix: Nat
  {live(Range{id,v,off,n},id,v,Nat.add(Nat.add(off,n),suffix)) == True{} : Bool}

def pinned(id,v,off,n,suffix):
  +v = v
  +off = off
  +n = n
  +suffix = suffix
  +size = Nat.add(off,n)
  +end = Nat.add(size,suffix)
  +id = id
  %Equal.sym(Bool,Nat.is_eq(id,id),True{},T.same(id)) :
    {Bool.and(_,Bool.and(Nat.is_eq(v,v),Nat.is_le(size,end))) == True{} : Bool}
  %Equal.sym(Bool,Nat.is_eq(v,v),True{},T.same(v)) :
    {Bool.and(_,Nat.is_le(size,end)) == True{} : Bool}
  fits(size,suffix)

# The payload in a copy is the input snapshot. Source and destination
# need not be disjoint at the machine level. The source-level permission
# to acquire the destination for writing is a separate premise.
def snapshot(+p: List<&2,Nat>, +xs: List<&2,Nat>, +q: List<&2,Nat>) ->
  {A.take(S.count(xs),A.skip(S.count(p),L.image(p,xs,q))) == xs : List<&2,Nat>}:
  %Equal.sym(List<&2,Nat>,L.image(p,xs,q),S.concat(p,M.append(xs,q)),U.join(p,M.append(xs,q))) :
    {A.take(S.count(xs),A.skip(S.count(p),_)) == xs : List<&2,Nat>}
  %A.offset(p,M.append(xs,q)) : {A.take(S.count(xs),_) == xs : List<&2,Nat>}
  %Equal.sym(List<&2,Nat>,M.append(xs,q),S.concat(xs,q),U.join(xs,q)) :
    {A.take(S.count(xs),_) == xs : List<&2,Nat>}
  Equal.sym(List<&2,Nat>,xs,A.take(S.count(xs),S.concat(xs,q)),A.prefix(xs,q))

def tail(+xs: List<&2,Nat>) -> {M.append(xs,[]) == xs : List<&2,Nat>}:
  match xs:
    case Nil{}: {==}
    case +h <> +t:
      %Equal.sym(List<&2,Nat>,M.append(t,[]),t,tail(t)) : {h <> _ == h <> t : List<&2,Nat>}
      {==}

def copy(+used: List<&2,Nat>, incoming: List<&2,Nat>) -> L.Effect:
  L.Call{S.count(used),L.Write{incoming}}

# Extend inside the current allocation by exactly the slice width.
law append:
  for +used: List<&2,Nat>
  for +spare: List<&2,Nat>
  for +extra: List<&2,Nat>
  for width: {S.count(spare) == S.count(extra) : Nat}
  L.Frame(copy(used,extra),M.append(used,spare),M.append(used,extra))

def append(used,spare,extra,width):
  +used = used
  +spare = spare
  +extra = extra
  %tail(spare) : L.Frame(copy(used,extra),M.append(used,_),M.append(used,extra))
  %tail(extra) : L.Frame(copy(used,extra),L.image(used,spare,[]),M.append(used,_))
  L.reborrow(L.Write{extra},used,spare,extra,[],L.store(spare,extra,width))

# A moving allocator reserves a new, disjoint block. Copy the old bytes
# first, then append. The old block is outside this frame, including on
# return. The allocator retires it only after publishing the new owner.
def relocate(+used: List<&2,Nat>, +extra: List<&2,Nat>) -> L.Effect:
  L.Then{L.Call{0n,L.Write{used}},copy(used,extra)}

law moved:
  for +used: List<&2,Nat>
  for +first: List<&2,Nat>
  for +spare: List<&2,Nat>
  for +extra: List<&2,Nat>
  for a: {S.count(first) == S.count(used) : Nat}
  for b: {S.count(spare) == S.count(extra) : Nat}
  L.Frame(relocate(used,extra),M.append(first,spare),M.append(used,extra))

def moved(used,first,spare,extra,a,b):
  +used = used
  +first = first
  +spare = spare
  +extra = extra
  L.sequence(L.Call{0n,L.Write{used}},copy(used,extra),M.append(first,spare),
    M.append(used,spare),M.append(used,extra),
    L.reborrow(L.Write{used},[],first,used,spare,L.store(first,used,a)),append(used,spare,extra,b))

type Decision is Data:
  Blocked{}
  Aborted{}
  Published{epoch: Nat, length: Nat, cursor: Nat, action: L.Effect}

def allocate(granted: Bool, enough: Bool, next: Decision) -> Decision:
  match granted enough:
    case False{} _: Blocked{}
    case True{} False{}: Aborted{}
    case True{} True{}: next

def cost(moving: Bool, n: Nat, +added: Nat) -> Nat:
  match moving:
    case False{}: added
    case True{}: Nat.add(n,added)

def perform(moving: Bool, v: Nat, +cursor: Nat, +used: List<&2,Nat>, +extra: List<&2,Nat>) -> Decision:
  match moving:
    case False{}:
      +n = Nat.add(S.count(used),S.count(extra))
      Published{v,n,Nat.add(cursor,S.count(extra)),copy(used,extra)}
    case True{}:
      +n = Nat.add(S.count(used),S.count(extra))
      Published{1n+v,n,Nat.add(cursor,n),relocate(used,extra)}

def request(+moving: Bool, v: Nat, readers: Nat, writer: Bool, cursor: Nat,
            +used: List<&2,Nat>, +extra: List<&2,Nat>, room: Nat) -> Decision:
  +needed = cost(moving,S.count(used),S.count(extra))
  allocate(acquire(True{},readers,writer),Bool.not(Nat.is_lt(room,needed)),perform(moving,v,cursor,used,extra))

def enough(+n: Nat, +rest: Nat) -> {Bool.not(Nat.is_lt(Nat.add(n,rest),n)) == True{} : Bool}:
  match n:
    case 0n:
      match rest:
        case 0n: {==}
        case 1n+m: {==}
    case 1n+i: enough(i,rest)

law publish:
  for +moving: Bool
  for +v: Nat
  for +cursor: Nat
  for +used: List<&2,Nat>
  for +extra: List<&2,Nat>
  for +rest: Nat
  {request(moving,v,0n,False{},cursor,used,extra,Nat.add(cost(moving,S.count(used),S.count(extra)),rest)) ==
   perform(moving,v,cursor,used,extra) : Decision}

def publish(moving,v,cursor,used,extra,rest):
  +moving = moving
  +v = v
  +cursor = cursor
  +used = used
  +extra = extra
  +rest = rest
  +needed = cost(moving,S.count(used),S.count(extra))
  +next = perform(moving,v,cursor,used,extra)
  %Equal.sym(Bool,Bool.not(Nat.is_lt(Nat.add(needed,rest),needed)),True{},enough(needed,rest)) :
    {allocate(True{},_,next) == next : Decision}
  {==}

law abort:
  for +moving: Bool
  for +v: Nat
  for +cursor: Nat
  for +used: List<&2,Nat>
  for +extra: List<&2,Nat>
  for +room: Nat
  for short: {Nat.is_lt(room,cost(moving,S.count(used),S.count(extra))) == True{} : Bool}
  {request(moving,v,0n,False{},cursor,used,extra,room) == Aborted{} : Decision}

def abort(moving,v,cursor,used,extra,room,short):
  +moving = moving
  +used = used
  +extra = extra
  +needed = cost(moving,S.count(used),S.count(extra))
  %Equal.sym(Bool,Nat.is_lt(room,needed),True{},short) :
    {allocate(True{},Bool.not(_),perform(moving,v,cursor,used,extra)) == Aborted{} : Decision}
  {==}

def length(+n: Nat) -> {Nat.mul(n,1n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %length(k) : {1n+Nat.mul(k,1n) == 1n+_ : Nat}
      {==}

# The reserve check uses the slice's high half times the machine
# stride. The copy reads the low-half pointer before any writes.
def machine(+stride: Nat, v: Nat, cursor: Nat, +used: List<&2,Nat>, src: Nat,
            +n: Nat, mem: List<&2,Nat>, room: Nat) -> Decision:
  allocate(True{},Bool.not(Nat.is_lt(room,Nat.mul(n,stride))),
    perform(False{},v,cursor,used,A.take(n,A.skip(src,mem))))

def Agreement(+stride: Nat) -> Type:
  @+v:Nat -> @+cursor:Nat -> @+used:List<&2,Nat> -> @+p:List<&2,Nat> ->
  @+extra:List<&2,Nat> -> @+q:List<&2,Nat> -> @+room:Nat ->
  {machine(stride,v,cursor,used,S.count(p),S.count(extra),L.image(p,extra,q),room) ==
   request(False{},v,0n,False{},cursor,used,extra,room) : Decision}

law direct:
  Agreement(1n)

def direct():
  +v => +cursor => +used => +p => +extra => +q => +room =>
    +n = S.count(extra)
    +seen = A.take(n,A.skip(S.count(p),L.image(p,extra,q)))
    %snapshot(p,extra,q) :
      {machine(1n,v,cursor,used,S.count(p),n,L.image(p,extra,q),room) ==
       allocate(True{},Bool.not(Nat.is_lt(room,n)),perform(False{},v,cursor,used,_)) : Decision}
    %length(n) :
      {machine(1n,v,cursor,used,S.count(p),n,L.image(p,extra,q),room) ==
       allocate(True{},Bool.not(Nat.is_lt(room,_)),perform(False{},v,cursor,used,seen)) : Decision}
    {==}

def inspect(+view: View, id: Nat, v: Nat, +bytes: List<&2,Nat>, writer: Bool) -> Maybe<&2,List<&2,Nat>>:
  match view:
    case Range{+key,+epoch,+start,+n}:
      +ticket : View = Range{key,epoch,start,n}
      Bool.pick(Maybe<&2,List<&2,Nat>>,Bool.and(live(ticket,id,v,S.count(bytes)),acquire(False{},0n,writer)),
        Some{A.take(n,A.skip(start,bytes))},None{})

# A surviving view of an unchanged subrange still reads its original
# bytes. The suffix may include an arbitrary number of appended rows.
law preserved:
  for +id: Nat
  for +v: Nat
  for +p: List<&2,Nat>
  for +xs: List<&2,Nat>
  for +q: List<&2,Nat>
  {inspect(Range{id,v,S.count(p),S.count(xs)},id,v,L.image(p,xs,q),False{}) ==
    Some{xs} : Maybe<&2,List<&2,Nat>>}

def preserved(id,v,p,xs,q):
  +id = id
  +v = v
  +p = p
  +xs = xs
  +q = q
  +ticket : View = Range{id,v,S.count(p),S.count(xs)}
  +mem = L.image(p,xs,q)
  +safe : {live(ticket,id,v,S.count(mem)) == True{} : Bool} =
    %L.join(p,xs,q) : {live(ticket,id,v,S.count(_)) == True{} : Bool}
    %L.size(M.append(p,xs),q) : {live(ticket,id,v,_) == True{} : Bool}
    %L.size(p,xs) : {live(ticket,id,v,Nat.add(_,S.count(q))) == True{} : Bool}
    pinned(id,v,S.count(p),S.count(xs),S.count(q))
  %Equal.sym(Bool,live(ticket,id,v,S.count(mem)),True{},safe) :
    {Bool.pick(Maybe<&2,List<&2,Nat>>,Bool.and(_,True{}),
       Some{A.take(S.count(xs),A.skip(S.count(p),mem))},None{}) == Some{xs} : Maybe<&2,List<&2,Nat>>}
  %snapshot(p,xs,q) : {Some{A.take(S.count(xs),A.skip(S.count(p),mem))} == Some{_} : Maybe<&2,List<&2,Nat>>}
  {==}

def visible(result: Decision, ticket: View, id: Nat, bytes: List<&2,Nat>) -> Maybe<&2,List<&2,Nat>>:
  match result:
    case Blocked{}: None{}
    case Aborted{}: None{}
    case Published{v,n,c,e}: inspect(ticket,id,v,bytes,False{})

# A successful moving request rejects every stale read, independently
# of where the new block lives or whether its bytes happen to match.
law retired:
  for +id: Nat
  for +v: Nat
  for +off: Nat
  for +n: Nat
  for +cursor: Nat
  for +used: List<&2,Nat>
  for +extra: List<&2,Nat>
  for +rest: Nat
  {visible(request(True{},v,0n,False{},cursor,used,extra,
    Nat.add(Nat.add(S.count(used),S.count(extra)),rest)),Range{id,v,off,n},id,M.append(used,extra)) ==
    None{} : Maybe<&2,List<&2,Nat>>}

def retired(id,v,off,n,cursor,used,extra,rest):
  +id = id
  +v = v
  +off = off
  +n = n
  +cursor = cursor
  +used = used
  +extra = extra
  +rest = rest
  +mem = M.append(used,extra)
  +ticket : View = Range{id,v,off,n}
  +room = Nat.add(Nat.add(S.count(used),S.count(extra)),rest)
  +next = perform(True{},v,cursor,used,extra)
  %Equal.sym(Decision,request(True{},v,0n,False{},cursor,used,extra,room),next,
    publish(True{},v,cursor,used,extra,rest)) :
    {visible(_,ticket,id,mem) == None{} : Maybe<&2,List<&2,Nat>>}
  %B.right_zero(v) : {inspect(ticket,id,1n+_,mem,False{}) == None{} : Maybe<&2,List<&2,Nat>>}
  %Equal.sym(Bool,live(ticket,id,1n+Nat.add(v,0n),S.count(mem)),False{},
    invalidated(id,v,off,n,id,0n,S.count(mem))) :
    {Bool.pick(Maybe<&2,List<&2,Nat>>,Bool.and(_,True{}),Some{A.take(n,A.skip(off,mem))},None{}) ==
     None{} : Maybe<&2,List<&2,Nat>>}
  {==}

# Neither pinned nor moving allocation may race an outstanding loan.
law suspended:
  for +moving: Bool
  for +v: Nat
  for +cursor: Nat
  for +used: List<&2,Nat>
  for +extra: List<&2,Nat>
  for +room: Nat
  for +readers: Nat
  {request(moving,v,1n+readers,False{},cursor,used,extra,room) == Blocked{} : Decision} &
  {request(moving,v,readers,True{},cursor,used,extra,room) == Blocked{} : Decision}

def suspended(moving,v,cursor,used,extra,room,readers):
  ({==},{==})
