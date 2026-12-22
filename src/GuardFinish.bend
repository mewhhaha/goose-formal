import Base
import ./CodeSplit.bend as A
import ./GuardRule.bend as G
import ./GuardPath.bend as P
import ./GuardScanCode.bend as C
import ./GuardCommit.bend as N
import ./Semantics.bend as S
import ./SizeLive.bend as L
import ./SizeReturn.bend as R
import ./Wasm.bend as W

# Drop the loop's enclosing label, then execute both short circuits,
# the final mask and the assignment to local 3.
def finish(limit: Nat,m: Nat,f: W.Flow) -> L.View:
  L.look(W.leave(W.limited(A.after(136n,C.decision()),W.leave(f),m,limit)))

def rest(n: Nat,limit: Nat,+m: Nat,f: W.Flow) -> L.View:
  finish(limit,m,W.rounds(n,C.ops(),f,m))

def result(p: W.Slot,i: Nat,ys: List<&2,List<&2,Nat>>,b: Maybe<&2,Bool>) -> L.View:
  N.goal(p,i,G.answer(ys,b))

def stage(+k: Nat,limit: Nat,m: Nat,ls: W.Locals,st: W.State,x: W.Slot) -> L.View:
  L.look(W.leave(W.limited(A.after(k,C.decision()),W.push(x,ls,W.EmptyStack{},st),m,limit)))

def arm(+k: Nat,+limit: Nat,+m: Nat,ls: W.Locals,st: W.State,x: W.Slot) -> L.View:
  L.look(W.leave(W.limited(A.after(k,C.decision()),W.leave(W.limited(W.End{},W.push(x,ls,W.EmptyStack{},st),m,limit)),m,limit)))

def flags(+ok: Bool,+a: Bool,+b: Bool,+p: W.Slot,+i: W.Slot,+st: W.State) ->
  {Bool.pick(L.View,ok,
    Bool.pick(L.View,a,L.LiveSize{p,i,W.Flag{b},st},L.LiveSize{p,i,W.Flag{False{}},st}),
    L.LiveSize{p,i,W.Flag{False{}},st}) == L.LiveSize{p,i,W.Flag{Bool.and(ok,Bool.and(a,b))},st} : L.View}:
  match ok a:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: {==}

def complete(+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+a: Bool,+b: Bool,+ok: Bool,
             +limit: Nat,+m: Nat,
             owner: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             self: {W.get(ls,5n) == W.Flag{a} : W.Slot},text: {W.get(ls,6n) == W.Flag{b} : W.Slot},
             done: {W.get(ls,7n) == W.Flag{ok} : W.Slot}) ->
  {finish(limit,m,W.Jump{0n,ls,R.state(ys)}) == result(p,i,ys,Some{Bool.and(ok,Bool.and(a,b))}) : L.View}:
  +st = R.state(ys)
  +rhs = result(p,i,ys,Some{Bool.and(ok,Bool.and(a,b))})
  +off = stage(139n,limit,m,ls,st,W.Flag{False{}})
  %Equal.sym(W.Slot,W.get(ls,7n),W.Flag{ok},done) : {stage(137n,limit,m,ls,st,_) == rhs : L.View}
  %Equal.sym(W.Slot,W.get(ls,5n),W.Flag{a},self) :
    {Bool.pick(L.View,ok,arm(138n,limit,m,ls,st,_),off) == rhs : L.View}
  %Equal.sym(W.Slot,W.get(ls,6n),W.Flag{b},text) :
    {Bool.pick(L.View,ok,Bool.pick(L.View,a,arm(139n,limit,m,ls,st,_),off),off) == rhs : L.View}
  +rhsb = Bool.and(ok,Bool.and(a,b))
  +lhs = Bool.pick(L.View,ok,Bool.pick(L.View,a,stage(139n,limit,m,ls,st,W.Flag{b}),off),off)
  %owner : {lhs == L.LiveSize{_,W.Long{i},W.Flag{rhsb},st} : L.View}
  %key : {lhs == L.LiveSize{W.get(ls,0n),_,W.Flag{rhsb},st} : L.View}
  flags(ok,a,b,W.get(ls,0n),W.get(ls,1n),st)

# A view of a selected jump records exactly the live locals. Recover
# the concrete locals for the next turn without equating dead temporaries.
def Evidence(v: P.View,+n: Nat,+limit: Nat,+m: Nat,out: L.View) -> Type:
  match v:
    case P.ScanBad{}: Unit
    case P.ScanFault{}: {out == L.SizeStop{} : L.View}
    case P.ScanExit{p,i,a,b,ok,st}:
      &ls:W.Locals ->
        {out == finish(limit,m,W.Jump{0n,ls,st}) : L.View} &
        {W.get(ls,0n) == p : W.Slot} & {W.get(ls,1n) == i : W.Slot} &
        {W.get(ls,5n) == a : W.Slot} & {W.get(ls,6n) == b : W.Slot} & {W.get(ls,7n) == ok : W.Slot}
    case P.ScanBack{p,i,j,a,b,ok,saved,st}:
      &ls:W.Locals ->
        {out == rest(n,limit,m,W.Jump{0n,ls,st}) : L.View} &
        {W.get(ls,0n) == p : W.Slot} & {W.get(ls,1n) == i : W.Slot} & {W.get(ls,4n) == j : W.Slot} &
        {W.get(ls,5n) == a : W.Slot} & {W.get(ls,6n) == b : W.Slot} & {W.get(ls,7n) == ok : W.Slot} &
        {W.get(ls,8n) == saved : W.Slot}

def inspect(+f: W.Flow,+n: Nat,+limit: Nat,+m: Nat) ->
  Evidence(P.observe(f),n,limit,m,rest(n,limit,m,f)):
  match f n:
    case W.Fork{True{},x,y} 0n: inspect(x,0n,limit,m)
    case W.Fork{True{},x,y} 1n+ +k: inspect(x,1n+k,limit,m)
    case W.Fork{False{},x,y} 0n: inspect(y,0n,limit,m)
    case W.Fork{False{},x,y} 1n+ +k: inspect(y,1n+k,limit,m)
    case W.Trap{} 0n: {==}
    case W.Trap{} 1n+ +k: {==}
    case W.Jump{0n,+ls,st} _: (ls,{==},{==},{==},{==},{==},{==},{==},{==})
    case W.Jump{1n,+ls,st} 0n: (ls,{==},{==},{==},{==},{==},{==})
    case W.Jump{1n,+ls,st} 1n+ +k: (ls,{==},{==},{==},{==},{==},{==})
    case W.Jump{2n+d,ls,st} _: Unit{}
    case W.Run{ls,s,st} _: Unit{}
    case W.Exited{x,st} _: Unit{}

def evidence(+n: Nat,+limit: Nat,+m: Nat,+f: W.Flow,+v: P.View,same: {P.observe(f) == v : P.View}) ->
  Evidence(v,n,limit,m,rest(n,limit,m,f)):
  %same : Evidence(_,n,limit,m,rest(n,limit,m,f))
  inspect(f,n,limit,m)
