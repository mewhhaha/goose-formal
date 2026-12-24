import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./MemoFlag.bend as M
import ./SelectedFlow.bend as F
import ./SizeExit.bend as E
import ./SizeLive.bend as L
import ./SizeReturn.bend as R
import ./Semantics.bend as S
import ./Wasm.bend as W

# The code that still runs after the current block, innermost first.
# Every block of the search is entered with an empty stack.
type Outer is Data:
  Top{}
  Inside{tail: W.Code,up: Outer}

def finish(o: Outer,f: W.Flow,+m: Nat,+n: Nat) -> L.View:
  match o:
    case Top{}: L.look(f)
    case Inside{t,up}: finish(up,W.limited(t,W.leave(f),m,n),m,n)

def path(+o: Outer,+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {finish(o,f,m,n) == finish(o,g,m,n) : L.View}:
  match o:
    case Top{}: L.use(f,g,L.look(g),ok,{==})
    case Inside{+t,+up}:
      +x = W.leave(f)
      +y = W.leave(g)
      +a = F.path(W.limited(t,x,m,n))
      +b = F.path(W.limited(t,y,m,n))
      +c = F.path(W.limited(t,F.path(y),m,n))
      path(up,W.limited(t,x,m,n),W.limited(t,y,m,n),m,n,
        Equal.trans(W.Flow,a,c,b,F.exec_at(t,x,m,n,F.path(y),E.step(f,g,ok)),
          Equal.sym(W.Flow,b,c,F.through_limit(t,y,m,W.scratch(),n))))

# What the rest of the search does from one point: it either traps or
# leaves the receiver, the key and the answer in their three locals.
def Meets(o: Outer,c: W.Code,f: W.Flow,+m: Nat,+n: Nat,p: W.Slot,i: Nat,r: X.Reply) -> Type:
  {finish(o,W.limited(c,f,m,n),m,n) == M.goal(p,i,r) : L.View}

# A list of instructions is the code it was taken from.
def restored(+c: W.Code) -> {J.emit(J.prefix(c),W.End{}) == c : W.Code}:
  match c:
    case W.End{}: {==}
    case W.Step{+i,+t}:
      %Equal.sym(W.Code,J.emit(J.prefix(t),W.End{}),t,restored(t)) : {W.Step{i,_} == W.Step{i,t} : W.Code}
      {==}
    case W.Block{+a,+t}:
      %Equal.sym(W.Code,J.emit(J.prefix(t),W.End{}),t,restored(t)) : {W.Block{a,_} == W.Block{a,t} : W.Code}
      {==}
    case W.Loop{+a,+t}:
      %Equal.sym(W.Code,J.emit(J.prefix(t),W.End{}),t,restored(t)) : {W.Loop{a,_} == W.Loop{a,t} : W.Code}
      {==}
    case W.Call{+i,+n,+b,+t}:
      %Equal.sym(W.Code,J.emit(J.prefix(t),W.End{}),t,restored(t)) : {W.Call{i,n,b,_} == W.Call{i,n,b,t} : W.Code}
      {==}
    case W.If32{+a,+b,+t}:
      %Equal.sym(W.Code,J.emit(J.prefix(t),W.End{}),t,restored(t)) : {W.If32{a,b,_} == W.If32{a,b,t} : W.Code}
      {==}
    case W.If64{+a,+b,+t}:
      %Equal.sym(W.Code,J.emit(J.prefix(t),W.End{}),t,restored(t)) : {W.If64{a,b,_} == W.If64{a,b,t} : W.Code}
      {==}
    case W.IfElse{+a,+b,+t}:
      %Equal.sym(W.Code,J.emit(J.prefix(t),W.End{}),t,restored(t)) : {W.IfElse{a,b,_} == W.IfElse{a,b,t} : W.Code}
      {==}
    case W.IfVoid{+a,+t}:
      %Equal.sym(W.Code,J.emit(J.prefix(t),W.End{}),t,restored(t)) : {W.IfVoid{a,_} == W.IfVoid{a,t} : W.Code}
      {==}

# Run a straight piece of code, then continue from its selected path.
def then(+o: Outer,+a: J.Prefix,+t: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: X.Reply,
         site: {F.path(W.limited(J.emit(a,W.End{}),f,m,n)) == g : W.Flow},next: Meets(o,t,g,m,n,p,i,r)) ->
  Meets(o,J.emit(a,t),f,m,n,p,i,r):
  +x = W.limited(J.emit(a,W.End{}),f,m,n)
  %Equal.sym(W.Flow,W.limited(J.emit(a,t),f,m,n),W.limited(t,x,m,n),J.compose_at(a,t,f,m,n)) :
    {finish(o,_,m,n) == M.goal(p,i,r) : L.View}
  +u = W.limited(t,x,m,n)
  +v = W.limited(t,g,m,n)
  +z = F.path(W.limited(t,F.path(g),m,n))
  %Equal.sym(L.View,finish(o,u,m,n),finish(o,v,m,n),path(o,u,v,m,n,F.exec_at(t,x,m,n,g,site))) :
    {_ == M.goal(p,i,r) : L.View}
  next

def fallen(+o: Outer,+m: Nat,+n: Nat) -> {finish(o,W.Trap{},m,n) == L.SizeStop{} : L.View}:
  match o:
    case Top{}: {==}
    case Inside{+t,+up}:
      %J.stop_at(t,m,n) : {finish(up,_,m,n) == L.SizeStop{} : L.View}
      fallen(up,m,n)

def trapped(+o: Outer,+c: W.Code,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat) -> Meets(o,c,W.Trap{},m,n,p,i,X.Failed{}):
  %J.stop_at(c,m,n) : {finish(o,_,m,n) == L.SizeStop{} : L.View}
  fallen(o,m,n)

# A pending branch ignores the code it passes.
def jumped(+o: Outer,+c: W.Code,+d: Nat,+ls: W.Locals,+st: W.State,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: X.Reply,
           ok: Meets(o,W.End{},W.Jump{d,ls,st},m,n,p,i,r)) -> Meets(o,c,W.Jump{d,ls,st},m,n,p,i,r):
  %J.jump_at(c,m,d,ls,st,n) : {finish(o,_,m,n) == M.goal(p,i,r) : L.View}
  ok

# A walk without a turn left only traps.
def stuck(+o: Outer,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat) ->
  Meets(o,W.exhausted(),W.Run{ls,W.EmptyStack{},R.state(ys)},m,n,p,i,X.Failed{}):
  fallen(o,m,n)

def pick(+o: Outer,+c: W.Code,+b: Bool,+x: W.Flow,+y: W.Flow,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-u: X.Reply,-v: X.Reply,
         yes: Meets(o,c,x,m,n,p,i,u),no: Meets(o,c,y,m,n,p,i,v)) ->
  Meets(o,c,Bool.pick(W.Flow,b,x,y),m,n,p,i,Bool.pick(X.Reply,b,u,v)):
  match b:
    case True{}: yes
    case False{}: no

# The compiled bound test traps before the address is formed, and the
# address traps once more when it is out of range.
def bounded(+o: Outer,+c: W.Code,+k: Cmp,+x: W.Flow,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-u: X.Reply,
            yes: Meets(o,c,x,m,n,p,i,u)) ->
  Meets(o,c,Bool.pick(W.Flow,Cmp.is_ge(k),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(k),x,W.Trap{})),m,n,p,i,
    Bool.pick(X.Reply,Cmp.is_lt(k),u,X.Failed{})):
  match k:
    case LT{}: yes
    case EQ{}: trapped(o,c,m,n,p,i)
    case GT{}: trapped(o,c,m,n,p,i)

# The code after a passed test may use that it passed.
def within(+o: Outer,+c: W.Code,+k: Cmp,+x: W.Flow,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-u: X.Reply,
           yes: @+ok: {Cmp.is_lt(k) == True{} : Bool} -> Meets(o,c,x,m,n,p,i,u)) ->
  Meets(o,c,Bool.pick(W.Flow,Cmp.is_ge(k),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(k),x,W.Trap{})),m,n,p,i,
    Bool.pick(X.Reply,Cmp.is_lt(k),u,X.Failed{})):
  match k:
    case LT{}: yes({==})
    case EQ{}: trapped(o,c,m,n,p,i)
    case GT{}: trapped(o,c,m,n,p,i)

def live(+ls: W.Locals,+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+b: Bool,own: {W.get(ls,0n) == p : W.Slot},
         key: {W.get(ls,1n) == W.Long{i} : W.Slot},flag: {W.get(ls,3n) == W.Flag{b} : W.Slot}) ->
  {L.live(ls,R.state(ys)) == M.goal(p,i,X.Flagged{b,ys}) : L.View}:
  +st = R.state(ys)
  %own : {L.live(ls,st) == L.LiveSize{_,W.Long{i},W.Flag{b},st} : L.View}
  %key : {L.live(ls,st) == L.LiveSize{W.get(ls,0n),_,W.Flag{b},st} : L.View}
  %flag : {L.live(ls,st) == L.LiveSize{W.get(ls,0n),W.get(ls,1n),_,st} : L.View}
  {==}
