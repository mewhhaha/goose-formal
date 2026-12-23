import Base

# Memory is a finite list of cells. A read past the end gives zero and
# a store past the end has no effect. Neither changes the separation
# argument, which concerns the cells of an owner or slice descriptor.
def read(i: Nat, mem: List<&2,Nat>) -> Nat:
  match i mem:
    case _ Nil{}: 0n
    case 0n x <> _: x
    case 1n+j _ <> xs: read(j,xs)

def write(i: Nat, v: Nat, mem: List<&2,Nat>) -> List<&2,Nat>:
  match i mem:
    case _ Nil{}: Nil{}
    case 0n _ <> xs: v <> xs
    case 1n+j x <> xs: x <> write(j,v,xs)

# A descriptor is any number of adjacent cells. This covers the pointer
# alone, a pointer and length, and the wider Wasm64 representation.
def load(width: Nat, +at: Nat, +mem: List<&2,Nat>) -> List<&2,Nat>:
  match width:
    case 0n: Nil{}
    case 1n+n: read(at,mem) <> load(n,1n+at,mem)

type Store is Data:
  Store{at: Nat, value: Nat}

def commit(stores: List<&2,Store>, mem: List<&2,Nat>) -> List<&2,Nat>:
  match stores:
    case Nil{}: mem
    case Store{at,v} <> rest: commit(rest,write(at,v,mem))

def Apart(i: Nat, j: Nat) -> Type:
  match i j:
    case 0n 0n: Empty
    case 0n 1n+_: Unit
    case 1n+_ 0n: Unit
    case 1n+a 1n+b: Apart(a,b)

# No store reaches a cell of the descriptor.
def Miss(width: Nat, +i: Nat, +at: Nat) -> Type:
  match width:
    case 0n: Unit
    case 1n+n: Apart(i,at) & Miss(n,i,1n+at)

def Frame(stores: List<&2,Store>, +width: Nat, +at: Nat) -> Type:
  match stores:
    case Nil{}: Unit
    case Store{i,_} <> rest: Miss(width,i,at) & Frame(rest,width,at)

def other(i: Nat, j: Nat, +v: Nat, mem: List<&2,Nat>, no: Apart(i,j)) ->
  {read(j,mem) == read(j,write(i,v,mem)) : Nat}:
  match i j mem:
    case 0n _ Nil{}: {==}
    case 1n+_ _ Nil{}: {==}
    case 0n 0n x <> xs: match no:
    case 0n 1n+_ _ <> _: {==}
    case 1n+_ 0n _ <> _: {==}
    case 1n+a 1n+b _ <> xs: other(a,b,v,xs,no)

def kept(width: Nat, +i: Nat, +at: Nat, +v: Nat, +mem: List<&2,Nat>, no: Miss(width,i,at)) ->
  {load(width,at,mem) == load(width,at,write(i,v,mem)) : List<&2,Nat>}:
  match width:
    case 0n: {==}
    case 1n+ +n:
      (first,rest) = no
      %other(i,at,v,mem,first) :
        {read(at,mem) <> load(n,1n+at,mem) == _ <> load(n,1n+at,write(i,v,mem)) : List<&2,Nat>}
      %kept(n,i,1n+at,v,mem,rest) :
        {read(at,mem) <> load(n,1n+at,mem) == read(at,mem) <> _ : List<&2,Nat>}
      {==}

def framed(stores: List<&2,Store>, +width: Nat, +at: Nat, +mem: List<&2,Nat>, no: Frame(stores,width,at)) ->
  {load(width,at,mem) == load(width,at,commit(stores,mem)) : List<&2,Nat>}:
  match stores:
    case Nil{}: {==}
    case Store{+i,+v} <> +rest:
      (first,more) = no
      %framed(rest,width,at,write(i,v,mem),more) : {load(width,at,mem) == _ : List<&2,Nat>}
      kept(width,i,at,v,mem,first)

# One turn is one primitive effect of the loop, not a whole iteration.
# It sees the descriptor, all of memory and the private machine state,
# which includes the loop control. A break, return or trap stops.
type Turn is Data:
  Turn{stores: List<&2,Store>, state: Nat, stop: Bool}

type Run is Data:
  Going{mem: List<&2,Nat>, state: Nat}
  Stopped{mem: List<&2,Nat>, state: Nat}

def next(t: Turn, mem: List<&2,Nat>, more: List<&2,Nat> -> Nat -> Run) -> Run:
  match t:
    case Turn{ws,s,True{}}: Stopped{commit(ws,mem),s}
    case Turn{ws,s,False{}}: more(commit(ws,mem),s)

# The source loads the descriptor again before every turn.
def reload(~step: List<&2,Nat> -> List<&2,Nat> -> Nat -> Turn, turns: Nat, +width: Nat, +at: Nat,
           +mem: List<&2,Nat>, +s: Nat) -> Run:
  match turns:
    case 0n: Going{mem,s}
    case 1n+n: next(step(load(width,at,mem),mem,s),mem,m => t => reload(~step,n,width,at,m,t))

# The emitted loop keeps the value loaded before it was entered.
def cached(~step: List<&2,Nat> -> List<&2,Nat> -> Nat -> Turn, turns: Nat, +view: List<&2,Nat>,
           +mem: List<&2,Nat>, +s: Nat) -> Run:
  match turns:
    case 0n: Going{mem,s}
    case 1n+n: next(step(view,mem,s),mem,m => t => cached(~step,n,view,m,t))

# Only turns that the original loop reaches must leave the cells alone.
def After(t: Turn, +mem: List<&2,Nat>, +width: Nat, +at: Nat, more: List<&2,Nat> -> Nat -> Type) -> Type:
  match t:
    case Turn{ws,_,True{}}: Unit
    case Turn{+ws,s,False{}}: Frame(ws,width,at) & more(commit(ws,mem),s)

def Clear(~step: List<&2,Nat> -> List<&2,Nat> -> Nat -> Turn, turns: Nat, +width: Nat, +at: Nat,
          +mem: List<&2,Nat>, +s: Nat) -> Type:
  match turns:
    case 0n: Unit
    case 1n+n: After(step(load(width,at,mem),mem,s),mem,width,at,m => t => Clear(~step,n,width,at,m,t))

def Hoist(~step: List<&2,Nat> -> List<&2,Nat> -> Nat -> Turn, +turns: Nat, +width: Nat, +at: Nat,
          +mem: List<&2,Nat>, +s: Nat) -> Type:
  {cached(~step,turns,load(width,at,mem),mem,s) == reload(~step,turns,width,at,mem,s) : Run}

def advance(~step: List<&2,Nat> -> List<&2,Nat> -> Nat -> Turn, +n: Nat, +width: Nat, +at: Nat,
            +mem: List<&2,Nat>, t: Turn,
            clear: After(t,mem,width,at,m => u => Clear(~step,n,width,at,m,u)),
            again: @+m:List<&2,Nat> -> @+u:Nat -> Clear(~step,n,width,at,m,u) -> Hoist(~step,n,width,at,m,u)) ->
  {next(t,mem,m => u => cached(~step,n,load(width,at,mem),m,u)) ==
   next(t,mem,m => u => reload(~step,n,width,at,m,u)) : Run}:
  match t:
    case Turn{ws,s,True{}}: {==}
    case Turn{+ws,+s,False{}}:
      (frame,rest) = clear
      %Equal.sym(List<&2,Nat>,load(width,at,mem),load(width,at,commit(ws,mem)),framed(ws,width,at,mem,frame)) :
        {cached(~step,n,_,commit(ws,mem),s) == reload(~step,n,width,at,commit(ws,mem),s) : Run}
      again(commit(ws,mem),s,rest)

def hoist(~step: List<&2,Nat> -> List<&2,Nat> -> Nat -> Turn, turns: Nat, +width: Nat, +at: Nat,
          +mem: List<&2,Nat>, +s: Nat, clear: Clear(~step,turns,width,at,mem,s)) ->
  Hoist(~step,turns,width,at,mem,s):
  match turns:
    case 0n: {==}
    case 1n+ +n:
      advance(~step,n,width,at,mem,step(load(width,at,mem),mem,s),clear,
        +m => +u => c => hoist(~step,n,width,at,m,u,c))

# The premise matters. If a turn stores a new length, the cached loop
# still adds the old one.
def growing(view: List<&2,Nat>, mem: List<&2,Nat>, s: Nat) -> Turn:
  match view:
    case Nil{}: Turn{Nil{},s,True{}}
    case +n <> _: Turn{Store{0n,1n+n} <> Nil{},Nat.add(n,s),False{}}

def Needed() -> Type:
  {cached(~growing,2n,load(1n,0n,5n <> Nil{}),5n <> Nil{},0n) == Going{6n <> Nil{},10n} : Run} &
  {reload(~growing,2n,1n,0n,5n <> Nil{},0n) == Going{7n <> Nil{},11n} : Run}

def stale() -> Needed():
  ({==},{==})

# The premise can hold for a loop that stores. This one fills cells
# after the descriptor and adds the cached length on every turn.
def filling(view: List<&2,Nat>, mem: List<&2,Nat>, s: Nat) -> Turn:
  match view:
    case Nil{}: Turn{Nil{},s,True{}}
    case +n <> _: Turn{Store{2n,6n} <> Nil{},Nat.add(n,s),False{}}

def Possible() -> Type:
  Clear(~filling,2n,1n,0n,5n <> 0n <> 0n <> Nil{},0n) &
  {reload(~filling,2n,1n,0n,5n <> 0n <> 0n <> Nil{},0n) == Going{5n <> 0n <> 6n <> Nil{},10n} : Run}

def possible() -> Possible():
  ((((Unit{},Unit{}),Unit{}),(((Unit{},Unit{}),Unit{}),Unit{})),{==})
