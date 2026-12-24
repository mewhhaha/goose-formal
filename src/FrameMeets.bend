import Base
import ./CodeJoin.bend as J
import ./GuardPublish.bend as Pub
import ./ImageTypeRule.bend as X
import ./RegionCache.bend as C
import ./RegionLoop.bend as RL
import ./RegionUpdate.bend as RU
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeExit.bend as E
import ./SizeLive.bend as L
import ./SizeProbe.bend as P
import ./SizeReturn.bend as R
import ./TailRule.bend as U
import ./Wasm.bend as W

# The code that still runs after the current block, innermost first. A
# search ends in three live locals, a whole function in its answer.
type Outer is Data:
  Top{}
  Answer{}
  Inside{tail: W.Code,up: Outer}

type View is Data:
  Seen{view: L.View}
  Final{flow: W.Flow}

def finish(o: Outer,f: W.Flow,+m: Nat,+n: Nat) -> View:
  match o:
    case Top{}: Seen{L.look(f)}
    case Answer{}: Final{R.finish(f)}
    case Inside{t,up}: finish(up,W.limited(t,W.leave(f),m,n),m,n)

def goal(o: Outer,p: W.Slot,i: Nat,r: C.Reply) -> View:
  match o:
    case Top{}: Seen{RL.goal(p,i,r)}
    case Answer{}: Final{RL.end(r)}
    case Inside{t,up}: goal(up,p,i,r)

def ended(+f: W.Flow,+g: W.Flow,ok: {F.path(f) == F.path(g) : W.Flow}) -> {R.finish(f) == R.finish(g) : W.Flow}:
  R.use(f,g,R.finish(g),ok,{==})

def looked(+f: W.Flow,+g: W.Flow,ok: {F.path(f) == F.path(g) : W.Flow}) -> {L.look(f) == L.look(g) : L.View}:
  L.use(f,g,L.look(g),ok,{==})

def path(+o: Outer,+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {finish(o,f,m,n) == finish(o,g,m,n) : View}:
  match o:
    case Top{}:
      %looked(f,g,ok) : {Seen{L.look(f)} == Seen{_} : View}
      {==}
    case Answer{}:
      %ended(f,g,ok) : {Final{R.finish(f)} == Final{_} : View}
      {==}
    case Inside{+t,+up}:
      +x = W.leave(f)
      +y = W.leave(g)
      +a = F.path(W.limited(t,x,m,n))
      +b = F.path(W.limited(t,y,m,n))
      +c = F.path(W.limited(t,F.path(y),m,n))
      path(up,W.limited(t,x,m,n),W.limited(t,y,m,n),m,n,
        Equal.trans(W.Flow,a,c,b,F.exec_at(t,x,m,n,F.path(y),E.step(f,g,ok)),
          Equal.sym(W.Flow,b,c,F.through_limit(t,y,m,W.scratch(),n))))

# The rest of the search from one point on gives the answer of the rule.
def Meets(o: Outer,c: W.Code,f: W.Flow,+m: Nat,+n: Nat,p: W.Slot,i: Nat,r: C.Reply) -> Data:
  {finish(o,W.limited(c,f,m,n),m,n) == goal(o,p,i,r) : View}

def fallen(+o: Outer,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat) -> {finish(o,W.Trap{},m,n) == goal(o,p,i,C.Failed{}) : View}:
  match o:
    case Top{}: {==}
    case Answer{}: {==}
    case Inside{+t,+up}:
      %J.stop_at(t,m,n) : {finish(up,_,m,n) == goal(up,p,i,C.Failed{}) : View}
      fallen(up,m,n,p,i)

def run(ls: W.Locals,ys: U.Rows(),s: W.Stack) -> W.Flow:
  W.Run{ls,s,R.state(ys)}

# Run a straight piece of code, then continue from its selected path.
def then(+o: Outer,+a: J.Prefix,+t: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: C.Reply,
         site: {F.path(W.limited(J.emit(a,W.End{}),f,m,n)) == g : W.Flow},next: Meets(o,t,g,m,n,p,i,r)) ->
  Meets(o,J.emit(a,t),f,m,n,p,i,r):
  +x = W.limited(J.emit(a,W.End{}),f,m,n)
  %Equal.sym(W.Flow,W.limited(J.emit(a,t),f,m,n),W.limited(t,x,m,n),J.compose_at(a,t,f,m,n)) :
    {finish(o,_,m,n) == goal(o,p,i,r) : View}
  +u = W.limited(t,x,m,n)
  +v = W.limited(t,g,m,n)
  %Equal.sym(View,finish(o,u,m,n),finish(o,v,m,n),path(o,u,v,m,n,F.exec_at(t,x,m,n,g,site))) :
    {_ == goal(o,p,i,r) : View}
  next

def trapped(+o: Outer,+c: W.Code,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat) -> Meets(o,c,W.Trap{},m,n,p,i,C.Failed{}):
  %J.stop_at(c,m,n) : {finish(o,_,m,n) == goal(o,p,i,C.Failed{}) : View}
  fallen(o,m,n,p,i)

# A walk without a turn left only traps.
def stuck(+o: Outer,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,+p: W.Slot,+i: Nat) ->
  Meets(o,W.exhausted(),run(ls,ys,W.EmptyStack{}),m,n,p,i,C.Failed{}):
  fallen(o,m,n,p,i)

def pick(+o: Outer,+c: W.Code,+b: Bool,+x: W.Flow,+y: W.Flow,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-u: C.Reply,-v: C.Reply,
         yes: Meets(o,c,x,m,n,p,i,u),no: Meets(o,c,y,m,n,p,i,v)) ->
  Meets(o,c,Bool.pick(W.Flow,b,x,y),m,n,p,i,Bool.pick(C.Reply,b,u,v)):
  match b:
    case True{}: yes
    case False{}: no

# A test that branches out of its block when it holds.
def leave(b: Bool,+ls: W.Locals,+ys: U.Rows()) -> W.Flow:
  Bool.pick(W.Flow,b,W.Jump{0n,ls,R.state(ys)},run(ls,ys,W.EmptyStack{}))

# The index is tested once before the address is formed and once more in it.
def guarded(+o: Outer,+c: W.Code,+k: Cmp,+x: W.Flow,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: C.Reply,
            next: Meets(o,c,x,m,n,p,i,Bool.pick(C.Reply,Cmp.is_lt(k),r,C.Failed{}))) ->
  Meets(o,c,Bool.pick(W.Flow,Cmp.is_ge(k),W.Trap{},x),m,n,p,i,Bool.pick(C.Reply,Cmp.is_lt(k),r,C.Failed{})):
  match k:
    case LT{}: next
    case EQ{}: trapped(o,c,m,n,p,i)
    case GT{}: trapped(o,c,m,n,p,i)

def within(+o: Outer,+c: W.Code,+b: Bool,+x: W.Flow,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: C.Reply,
           next: @+ok: {b == True{} : Bool} -> Meets(o,c,x,m,n,p,i,r)) ->
  Meets(o,c,Bool.pick(W.Flow,b,x,W.Trap{}),m,n,p,i,Bool.pick(C.Reply,b,r,C.Failed{})):
  match b:
    case True{}: next({==})
    case False{}: trapped(o,c,m,n,p,i)

# The ways in which the search moves between its blocks.
def enter(+o: Outer,+b: W.Code,+t: W.Code,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: C.Reply,
          ok: Meets(Inside{t,o},b,run(ls,ys,W.EmptyStack{}),m,n,p,i,r)) ->
  Meets(o,W.Block{b,t},run(ls,ys,W.EmptyStack{}),m,n,p,i,r):
  ok

def ends(+o: Outer,+t: W.Code,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: C.Reply,
         ok: Meets(o,t,run(ls,ys,W.EmptyStack{}),m,n,p,i,r)) ->
  Meets(Inside{t,o},W.End{},run(ls,ys,W.EmptyStack{}),m,n,p,i,r):
  ok

def out(+o: Outer,+t: W.Code,+c: W.Code,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: C.Reply,
        ok: Meets(o,t,run(ls,ys,W.EmptyStack{}),m,n,p,i,r)) ->
  Meets(Inside{t,o},c,W.Jump{0n,ls,R.state(ys)},m,n,p,i,r):
  %J.jump_at(c,m,0n,ls,R.state(ys),n) : {finish(Inside{t,o},_,m,n) == goal(o,p,i,r) : View}
  ok

def up(+o: Outer,+t: W.Code,+c: W.Code,+d: Nat,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: C.Reply,
       ok: Meets(o,t,W.Jump{d,ls,R.state(ys)},m,n,p,i,r)) ->
  Meets(Inside{t,o},c,W.Jump{1n+d,ls,R.state(ys)},m,n,p,i,r):
  %J.jump_at(c,m,1n+d,ls,R.state(ys),n) : {finish(Inside{t,o},_,m,n) == goal(o,p,i,r) : View}
  ok

def flag(b: Bool,s: W.Stack) -> W.Stack:
  W.Push{W.Flag{b},s}

# A test whose answer is known enters one of its two arms.
def left(+o: Outer,+x: W.Code,+y: W.Code,+t: W.Code,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: C.Reply,
         ok: Meets(Inside{t,o},x,run(ls,ys,W.EmptyStack{}),m,n,p,i,r)) ->
  Meets(o,W.If32{x,y,t},run(ls,ys,flag(True{},W.EmptyStack{})),m,n,p,i,r):
  +f = W.limited(x,run(ls,ys,W.EmptyStack{}),m,n)
  +g = W.limited(y,run(ls,ys,W.EmptyStack{}),m,n)
  %Equal.sym(View,finish(Inside{t,o},W.Fork{True{},f,g},m,n),finish(Inside{t,o},f,m,n),
    path(Inside{t,o},W.Fork{True{},f,g},f,m,n,{==})) : {_ == goal(o,p,i,r) : View}
  ok

def right(+o: Outer,+x: W.Code,+y: W.Code,+t: W.Code,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: C.Reply,
          ok: Meets(Inside{t,o},y,run(ls,ys,W.EmptyStack{}),m,n,p,i,r)) ->
  Meets(o,W.If32{x,y,t},run(ls,ys,flag(False{},W.EmptyStack{})),m,n,p,i,r):
  +f = W.limited(x,run(ls,ys,W.EmptyStack{}),m,n)
  +g = W.limited(y,run(ls,ys,W.EmptyStack{}),m,n)
  %Equal.sym(View,finish(Inside{t,o},W.Fork{False{},f,g},m,n),finish(Inside{t,o},g,m,n),
    path(Inside{t,o},W.Fork{False{},f,g},g,m,n,{==})) : {_ == goal(o,p,i,r) : View}
  ok

def live(+ls: W.Locals,+p: W.Slot,+i: Nat,+ys: U.Rows(),+w: Nat,own: {W.get(ls,0n) == p : W.Slot},
         key: {W.get(ls,1n) == W.Long{i} : W.Slot},acc: {W.get(ls,3n) == W.Long{w} : W.Slot}) ->
  {L.live(ls,R.state(ys)) == RL.goal(p,i,C.Width{w,ys}) : L.View}:
  +st = R.state(ys)
  %own : {L.live(ls,st) == L.LiveSize{_,W.Long{i},W.Long{w},st} : L.View}
  %key : {L.live(ls,st) == L.LiveSize{W.get(ls,0n),_,W.Long{w},st} : L.View}
  %acc : {L.live(ls,st) == L.LiveSize{W.get(ls,0n),W.get(ls,1n),_,st} : L.View}
  {==}

def shown(+ls: W.Locals,+p: W.Slot,+i: Nat,+ys: U.Rows(),+w: Nat,+m: Nat,+n: Nat,own: {W.get(ls,0n) == p : W.Slot},
          key: {W.get(ls,1n) == W.Long{i} : W.Slot},acc: {W.get(ls,3n) == W.Long{w} : W.Slot}) ->
  Meets(Top{},W.End{},run(ls,ys,W.EmptyStack{}),m,n,p,i,C.Width{w,ys}):
  %live(ls,p,i,ys,w,own,key,acc) : {Seen{L.live(ls,R.state(ys))} == Seen{_} : View}
  {==}

# A call takes the receiver and a key. The operands below them wait, and
# the caller gets its own locals back.
def pair(j: Nat,p: W.Slot,s: W.Stack) -> W.Stack:
  W.Push{W.Long{j},W.Push{p,s}}

def finished(+s: W.Stack,+f: W.Flow,+ls: W.Locals,+q: W.Flow,ok: {R.finish(f) == q : W.Flow}) ->
  {F.path(W.restore(s,W.resume(f,ls))) == W.restore(s,R.bind(q,ls)) : W.Flow}:
  %ok : {F.path(W.restore(s,W.resume(f,ls))) == W.restore(s,R.bind(_,ls)) : W.Flow}
  %R.resume(f,ls) : {F.path(W.restore(s,W.resume(f,ls))) == W.restore(s,_) : W.Flow}
  RU.restore(s,W.resume(f,ls))

def invoke(+a: R.ABI,+xs: U.Rows(),+v: W.Immediate,+b: W.Code,+zs: U.Rows(),+j: Nat,+ls: W.Locals,+s: W.Stack,+m: Nat,+n: Nat) ->
  {W.limited(W.Call{v,2n,b,W.End{}},run(ls,zs,pair(j,R.owner(a,xs),s)),m,n) ==
   W.limited(W.End{},W.restore(s,W.resume(W.limited(b,R.start(P.params(False{},R.owner(a,xs),j,W.shared(ls)),zs),m,n),ls)),m,n) : W.Flow}:
  match s:
    case W.EmptyStack{}: {==}
    case W.Push{x,below}: {==}

def call(+a: R.ABI,+xs: U.Rows(),+v: W.Immediate,+b: W.Code,+zs: U.Rows(),+j: Nat,+ls: W.Locals,+s: W.Stack,+m: Nat,+n: Nat,+q: W.Flow,
         ok: {R.finish(W.limited(b,R.start(P.params(False{},R.owner(a,xs),j,W.shared(ls)),zs),m,n)) == q : W.Flow}) ->
  {F.path(W.limited(W.Call{v,2n,b,W.End{}},run(ls,zs,pair(j,R.owner(a,xs),s)),m,n)) == W.restore(s,R.bind(q,ls)) : W.Flow}:
  +f = W.limited(b,R.start(P.params(False{},R.owner(a,xs),j,W.shared(ls)),zs),m,n)
  +g = W.restore(s,W.resume(f,ls))
  %Equal.sym(W.Flow,W.limited(W.Call{v,2n,b,W.End{}},run(ls,zs,pair(j,R.owner(a,xs),s)),m,n),W.limited(W.End{},g,m,n),invoke(a,xs,v,b,zs,j,ls,s,m,n)) :
    {F.path(_) == W.restore(s,R.bind(q,ls)) : W.Flow}
  %Equal.sym(W.Flow,W.limited(W.End{},g,m,n),g,F.end_limit(g,m,W.scratch(),n)) : {F.path(_) == W.restore(s,R.bind(q,ls)) : W.Flow}
  finished(s,f,ls,q,ok)

# What follows a nested search, for each of its answers.
def bind(r: C.Reply,next: @+w: Nat -> @+zs: U.Rows() -> C.Reply) -> C.Reply:
  match r:
    case C.Failed{}: C.Failed{}
    case C.Width{w,zs}: next(w,zs)

def choose(r: X.Reply,yes: @+zs: U.Rows() -> C.Reply,no: @+zs: U.Rows() -> C.Reply) -> C.Reply:
  match r:
    case X.Failed{}: C.Failed{}
    case X.Flagged{True{},zs}: yes(zs)
    case X.Flagged{False{},zs}: no(zs)

def Held(n: Nat,r: C.Reply) -> Type:
  match r:
    case C.Failed{}: Unit
    case C.Width{_,ys}: {S.rows(ys) == n : Nat}

def Flagged(n: Nat,r: X.Reply) -> Type:
  match r:
    case X.Failed{}: Unit
    case X.Flagged{_,ys}: {S.rows(ys) == n : Nat}

def numbered(+o: Outer,+t: W.Code,+ls: W.Locals,+s: W.Stack,+r: C.Reply,-k: @+w: Nat -> @+zs: U.Rows() -> C.Reply,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,+size: Nat,
             count: Held(size,r),
             next: @+w: Nat -> @+zs: U.Rows() -> @+length: {S.rows(zs) == size : Nat} -> Meets(o,t,run(ls,zs,W.Push{W.Long{w},s}),m,n,p,i,k(w,zs))) ->
  Meets(o,t,W.restore(s,R.bind(RL.end(r),ls)),m,n,p,i,bind(r,k)):
  match s r:
    case W.EmptyStack{} C.Failed{}: trapped(o,t,m,n,p,i)
    case W.Push{x,below} C.Failed{}: trapped(o,t,m,n,p,i)
    case W.EmptyStack{} C.Width{+w,+zs}: next(w,zs,count)
    case W.Push{x,below} C.Width{+w,+zs}: next(w,zs,count)

def answered(+o: Outer,+t: W.Code,+ls: W.Locals,+r: X.Reply,-yes: @+zs: U.Rows() -> C.Reply,-no: @+zs: U.Rows() -> C.Reply,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,+size: Nat,
             count: Flagged(size,r),
             one: @+zs: U.Rows() -> @+length: {S.rows(zs) == size : Nat} -> Meets(o,t,run(ls,zs,flag(True{},W.EmptyStack{})),m,n,p,i,yes(zs)),
             two: @+zs: U.Rows() -> @+length: {S.rows(zs) == size : Nat} -> Meets(o,t,run(ls,zs,flag(False{},W.EmptyStack{})),m,n,p,i,no(zs))) ->
  Meets(o,t,R.bind(Pub.end(r),ls),m,n,p,i,choose(r,yes,no)):
  match r:
    case X.Failed{}: trapped(o,t,m,n,p,i)
    case X.Flagged{True{},+zs}: one(zs,count)
    case X.Flagged{False{},+zs}: two(zs,count)

# A nested search that answers with a number.
def asked(+o: Outer,+v: W.Immediate,+b: W.Code,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+j: Nat,+ls: W.Locals,+s: W.Stack,+r: C.Reply,
          -k: @+w: Nat -> @+zs: U.Rows() -> C.Reply,+m: Nat,+n: Nat,+i: Nat,
          count: Held(S.rows(R.initial(a)),r),
          ok: {R.finish(W.limited(b,R.start(P.params(False{},R.owner(a,xs),j,W.shared(ls)),zs),m,n)) == RL.end(r) : W.Flow},
          next: @+w: Nat -> @+zs: U.Rows() -> @+length: {S.rows(zs) == S.rows(R.initial(a)) : Nat} ->
            Meets(o,t,run(ls,zs,W.Push{W.Long{w},s}),m,n,R.owner(a,xs),i,k(w,zs))) ->
  Meets(o,W.Call{v,2n,b,t},run(ls,zs,pair(j,R.owner(a,xs),s)),m,n,R.owner(a,xs),i,bind(r,k)):
  then(o,J.prefix(W.Call{v,2n,b,W.End{}}),t,run(ls,zs,pair(j,R.owner(a,xs),s)),W.restore(s,R.bind(RL.end(r),ls)),m,n,R.owner(a,xs),i,bind(r,k),
    call(a,xs,v,b,zs,j,ls,s,m,n,RL.end(r),ok),numbered(o,t,ls,s,r,k,m,n,R.owner(a,xs),i,S.rows(R.initial(a)),count,next))

# A nested search that answers with a flag.
def tested(+o: Outer,+v: W.Immediate,+b: W.Code,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+j: Nat,+ls: W.Locals,+r: X.Reply,
           -yes: @+zs: U.Rows() -> C.Reply,-no: @+zs: U.Rows() -> C.Reply,+m: Nat,+n: Nat,+i: Nat,
           count: Flagged(S.rows(R.initial(a)),r),
           ok: {R.finish(W.limited(b,R.start(P.params(False{},R.owner(a,xs),j,W.shared(ls)),zs),m,n)) == Pub.end(r) : W.Flow},
           one: @+zs: U.Rows() -> @+length: {S.rows(zs) == S.rows(R.initial(a)) : Nat} -> Meets(o,t,run(ls,zs,flag(True{},W.EmptyStack{})),m,n,R.owner(a,xs),i,yes(zs)),
           two: @+zs: U.Rows() -> @+length: {S.rows(zs) == S.rows(R.initial(a)) : Nat} -> Meets(o,t,run(ls,zs,flag(False{},W.EmptyStack{})),m,n,R.owner(a,xs),i,no(zs))) ->
  Meets(o,W.Call{v,2n,b,t},run(ls,zs,pair(j,R.owner(a,xs),W.EmptyStack{})),m,n,R.owner(a,xs),i,choose(r,yes,no)):
  then(o,J.prefix(W.Call{v,2n,b,W.End{}}),t,run(ls,zs,pair(j,R.owner(a,xs),W.EmptyStack{})),R.bind(Pub.end(r),ls),m,n,R.owner(a,xs),i,choose(r,yes,no),
    call(a,xs,v,b,zs,j,ls,W.EmptyStack{},m,n,Pub.end(r),ok),answered(o,t,ls,r,yes,no,m,n,R.owner(a,xs),i,S.rows(R.initial(a)),count,one,two))
