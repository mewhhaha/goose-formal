import Base
import ./Bits.bend as B
import ./Event.bend as Event
import ./ListLinks.bend as L
import ./RowPush.bend as R
import ./ScanPatch.bend as P
import ./Semantics.bend as S
import ./Token.bend as T

# An edge writer owns one growing array next to the patch slice. A worker
# records a patch and leaves the array alone. The main thread appends one
# edge and leaves the patches, both counters and the overflow flag alone.
def place(capture: Bool) -> Nat:
  match capture:
    case True{}: 1n
    case False{}: 3n

def state(+capture: Bool,edges: List<&2,List<&2,Nat>>,rest: S.Atom) -> S.Atom:
  S.Field{place(capture),S.Table{edges},rest}

def write(+capture: Bool,+edges: List<&2,List<&2,Nat>>,full: Bool,+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,
          b: Bool,+tail: S.Atom,rows: S.Value,+next: S.Value) -> S.Value:
  S.choose(S.bit(full),S.Good{state(capture,edges,P.state(xs,cap,at,True{},tail))},
    S.chain(S.update(rows,S.Good{state(capture,edges,P.state(xs,cap,at,b,tail))},9n),+r => S.update(next,r,11n)))

def patched(+capture: Bool,+edges: List<&2,List<&2,Nat>>,+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,b: Bool,
            tail: S.Atom,tag: Nat,index: Nat,policy: S.Policy) -> S.Value:
  write(capture,edges,Nat.is_eq(at,cap),xs,cap,at,b,tail,S.set_row(xs,at,0n,P.packed(tag,index)),
    S.calculate(S.Plus{},False{},policy,S.word(at),S.word(1n)))

# One edge at the end of the array. The remaining record is a parameter,
# so the law also states that every other observed field is unchanged.
def pushed(+capture: Bool,+edges: List<&2,List<&2,Nat>>,row: S.Value,rest: S.Atom) -> S.Value:
  S.update(S.apply(~S.push_row,S.table(edges),row),S.Good{state(capture,edges,rest)},place(capture))

def symbol(policy: S.Policy,x: Nat) -> S.Value:
  R.cons(S.cast32(policy,S.word(x)),R.empty())

def source(worker: Bool,+capture: Bool,+edges: List<&2,List<&2,Nat>>,row: S.Value,+xs: List<&2,List<&2,Nat>>,
           +cap: Nat,+at: Nat,+b: Bool,+tail: S.Atom,tag: Nat,index: Nat,policy: S.Policy) -> S.Value:
  S.choose(S.bit(worker),patched(capture,edges,xs,cap,at,b,tail,tag,index,policy),
    pushed(capture,edges,row,P.state(xs,cap,at,b,tail)))

def result(worker: Bool,+capture: Bool,+edges: List<&2,List<&2,Nat>>,row: List<&2,S.Cell>,+xs: List<&2,List<&2,Nat>>,
           +cap: Nat,+at: Nat,+b: Bool,+tail: S.Atom,tag: Nat,index: Nat) -> S.Atom:
  match worker:
    case True{}: state(capture,edges,P.result(xs,cap,at,b,tail,tag,index))
    case False{}: state(capture,S.extend_cells(edges,row),P.state(xs,cap,at,b,tail))

def checked(+capture: Bool,+edges: List<&2,List<&2,Nat>>,+full: Bool,+present: Bool,+room: Bool,
            +xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+tail: S.Atom,+v: Nat,
            ok: T.Active(P.gate(full,present,room))) ->
  {write(capture,edges,full,xs,cap,at,b,tail,S.within(present,S.table(S.replaced(xs,at,0n,v))),
    S.checked(room,S.sum(64n,at,1n))) == S.Good{state(capture,edges,P.decide(full,xs,cap,at,b,tail,v))} : S.Value}:
  match capture full present room:
    case True{} True{} _ _: {==}
    case False{} True{} _ _: {==}
    case True{} False{} True{} True{}: {==}
    case False{} False{} True{} True{}: {==}
    case _ False{} True{} False{}: match ok:
    case _ False{} False{} _: match ok:

def correct(+capture: Bool,+edges: List<&2,List<&2,Nat>>,+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,
            +tail: S.Atom,+tag: Nat,+index: Nat,ok: {P.requires(xs,cap,at) == S.bit(True{}) : S.Value}) ->
  {patched(capture,edges,xs,cap,at,b,tail,tag,index,S.Exact{}) ==
    S.Good{state(capture,edges,P.result(xs,cap,at,b,tail,tag,index))} : S.Value}:
  +full = Nat.is_eq(at,cap)
  +room = S.safe(S.Plus{},63n,at,1n)
  +v = P.packed(tag,index)
  %Equal.sym(S.Value,S.set_row(xs,at,0n,v),S.within(Nat.is_lt(at,S.rows(xs)),S.table(S.replaced(xs,at,0n,v))),
    L.edit(xs,at,0n,v)) : {write(capture,edges,full,xs,cap,at,b,tail,_,S.checked(room,S.sum(64n,at,1n))) ==
      S.Good{state(capture,edges,P.decide(full,xs,cap,at,b,tail,v))} : S.Value}
  checked(capture,edges,full,Nat.is_lt(at,S.rows(xs)),room,xs,cap,at,b,tail,v,T.yes(P.requires(xs,cap,at),ok))

# A symbol keeps its value only if the narrowed bits extend back to it.
def narrowed(+edges: List<&2,List<&2,Nat>>,+x: Nat,+rest: S.Atom,
             ok: {S.bit(Event.fits(x)) == S.bit(True{}) : S.Value}) ->
  {pushed(False{},edges,symbol(S.Exact{},x),rest) ==
    S.Good{state(False{},S.extend_cells(edges,[S.Scalar{B.low(32n,x)}]),rest)} : S.Value}:
  %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(x)),S.word(B.low(32n,x)),Event.cast(x,ok)) :
    {pushed(False{},edges,R.cons(_,R.empty()),rest) ==
      S.Good{state(False{},S.extend_cells(edges,[S.Scalar{B.low(32n,x)}]),rest)} : S.Value}
  {==}

# The emitted branch tests inequality and checks the packed length and
# the abstract address separately, as in ScanMachine.
def run(+capture: Bool,+edges: List<&2,List<&2,Nat>>,full: Bool,+order: Cmp,+xs: List<&2,List<&2,Nat>>,+cap: Nat,
        +at: Nat,b: Bool,+tail: S.Atom,v: Nat) -> S.Value:
  S.choose(S.bit(Bool.not(full)),
    S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
      S.choose(S.bit(Cmp.is_lt(order)),
        S.Good{state(capture,edges,P.state(S.replaced(xs,at,0n,v),cap,S.sum(64n,at,1n),b,tail))},S.Fault{})),
    S.Good{state(capture,edges,P.state(xs,cap,at,True{},tail))})

def machine(+capture: Bool,+edges: List<&2,List<&2,Nat>>,+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,b: Bool,
            tail: S.Atom,tag: Nat,index: Nat) -> S.Value:
  run(capture,edges,Nat.is_eq(at,cap),Nat.cmp(at,S.rows(xs)),xs,cap,at,b,tail,P.packed(tag,index))

def branches(+capture: Bool,+edges: List<&2,List<&2,Nat>>,+full: Bool,+order: Cmp,+xs: List<&2,List<&2,Nat>>,
             +cap: Nat,+at: Nat,+b: Bool,+tail: S.Atom,+v: Nat) ->
  {run(capture,edges,full,order,xs,cap,at,b,tail,v) ==
    write(capture,edges,full,xs,cap,at,b,tail,S.within(Cmp.is_lt(order),S.table(S.replaced(xs,at,0n,v))),
      S.word(S.sum(64n,at,1n))) : S.Value}:
  match capture full order:
    case True{} True{} _: {==}
    case False{} True{} _: {==}
    case True{} False{} LT{}: {==}
    case False{} False{} LT{}: {==}
    case _ False{} EQ{}: {==}
    case _ False{} GT{}: {==}

def same(+capture: Bool,+edges: List<&2,List<&2,Nat>>,+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,
         +tail: S.Atom,+tag: Nat,+index: Nat,m: Nat) ->
  {machine(capture,edges,xs,cap,at,b,tail,tag,index) ==
    patched(capture,edges,xs,cap,at,b,tail,tag,index,S.Modulo{m}) : S.Value}:
  +full = Nat.is_eq(at,cap)
  +v = P.packed(tag,index)
  %Equal.sym(S.Value,S.set_row(xs,at,0n,v),S.within(Nat.is_lt(at,S.rows(xs)),S.table(S.replaced(xs,at,0n,v))),
    L.edit(xs,at,0n,v)) : {machine(capture,edges,xs,cap,at,b,tail,tag,index) ==
      write(capture,edges,full,xs,cap,at,b,tail,_,S.word(S.sum(64n,at,1n))) : S.Value}
  branches(capture,edges,full,Nat.cmp(at,S.rows(xs)),xs,cap,at,b,tail,v)
