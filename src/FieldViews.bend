import Base
import ./Bits.bend as B
import ./Bounds.bend as Bounds
import ./CacheFrame.bend as A
import ./CacheInline.bend as I
import ./CallPath.bend as Path
import ./HashFrame.bend as F
import ./HashWords.bend as H
import ./LAWS.bend as L
import ./FieldReads.bend as N
import ./FieldWords.bend as M
import ./SelectedFlow.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeCode.bend as O
import ./SpongeEntire.bend as Entire
import ./SpongeReply.bend as Reply
import ./SpongeRun.bend as R
import ./SpongeStage.bend as Stage
import ./SpongeStart.bend as Q
import ./SpongeText.bend as T
import ./SpongeWhole.bend as Whole
import ./Target.bend as Target
import ./Token.bend as K
import ./Wasm.bend as W

# What the caller of the function sees when a block of the found field
# ends in the flow f. The code after both blocks only leaves the function.
def seen(f: W.Flow,+m: Nat,+l: Nat,+u: Nat) -> S.Value:
  W.observe(W.leave(W.limited_in(Reply.leaving(),W.leave(f),m,l,u)))

def same(+f: W.Flow,+g: W.Flow,+m: Nat,+l: Nat,+u: Nat,ok: {P.path(f) == P.path(g) : W.Flow}) ->
  {seen(f,m,l,u) == seen(g,m,l,u) : S.Value}:
  +x = W.limited_in(Reply.leaving(),W.leave(f),m,l,u)
  +y = W.limited_in(Reply.leaving(),W.leave(g),m,l,u)
  Path.observe(W.leave(x),W.leave(y),Stage.leaving(x,y,Stage.within(Reply.leaving(),f,g,m,l,u,ok)))

# Only the selected path counts, so a flow can be replaced by its path.
def path_twice(f: W.Flow) -> {P.path(P.path(f)) == P.path(f) : W.Flow}:
  match f:
    case W.Fork{True{},yes,no}: path_twice(yes)
    case W.Fork{False{},yes,no}: path_twice(no)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

# The call of the byte hash.
def shell() -> {W.Block{O.back(0n,O.root()),W.End{}} == Target.callee1661() : W.Code}: {==}

def hashed(h: H.State,+m: Nat,+l: Nat,+xs: List<&2,Nat>) -> S.Value:
  R.whole(l,S.Modulo{m},xs,L.sponge(h))

def start(+e: M.Entry,+s: Nat,+xs: List<&2,Nat>,h: H.State) -> W.Flow:
  match e h:
    case M.Inputs{M.Tables{ns,ys,zs,cs},h0,i,r,p,d0,d1,d2,d3} H.Hash{a,b,c,d,k}: Q.at0(a,b,c,d,k,xs,Nat.add(d2,s),p)

# A flow can end one of three blocks. A branch out of a block that holds
# another one reaches the caller through the code after both.
type Depth is Data:
  Root{}
  Found{}
  Inner{}

def view(q: Depth,f: W.Flow,+m: Nat,+l: Nat,+u: Nat) -> S.Value:
  match q:
    case Root{}: W.observe(W.leave(f))
    case Found{}: seen(f,m,l,u)
    case Inner{}: seen(W.leave(f),m,l,u)

def alike(q: Depth,+f: W.Flow,+g: W.Flow,+m: Nat,+l: Nat,+u: Nat,ok: {P.path(f) == P.path(g) : W.Flow}) ->
  {view(q,f,m,l,u) == view(q,g,m,l,u) : S.Value}:
  match q:
    case Root{}: Path.observe(W.leave(f),W.leave(g),Stage.leaving(f,g,ok))
    case Found{}: same(f,g,m,l,u,ok)
    case Inner{}: same(W.leave(f),W.leave(g),m,l,u,Stage.leaving(f,g,ok))

def gone(q: Depth,+m: Nat,+l: Nat,+u: Nat) -> {view(q,W.Trap{},m,l,u) == S.Fault{} : S.Value}:
  match q:
    case Root{}: {==}
    case Found{}: {==}
    case Inner{}: {==}

def jumped(q: Depth,+ls: W.Locals,h: H.State,+m: Nat,+l: Nat,+u: Nat) ->
  {view(q,W.Jump{0n,ls,N.state(h)},m,l,u) == S.Good{H.atom(h)} : S.Value}:
  match q h:
    case Root{} H.Hash{a,b,c,d,k}: {==}
    case Found{} H.Hash{a,b,c,d,k}: {==}
    case Inner{} H.Hash{a,b,c,d,k}: {==}

def settled(+q: Depth,+f: W.Flow,+m: Nat,+l: Nat,+u: Nat) -> {view(q,P.path(f),m,l,u) == view(q,f,m,l,u) : S.Value}:
  alike(q,P.path(f),f,m,l,u,path_twice(f))

def reach(+q: Depth,+f: W.Flow,+g: W.Flow,+out: S.Value,+m: Nat,+l: Nat,+u: Nat,
    ok: {P.path(f) == g : W.Flow},go: {view(q,g,m,l,u) == out : S.Value}) -> {view(q,f,m,l,u) == out : S.Value}:
  Equal.trans(S.Value,view(q,f,m,l,u),view(q,g,m,l,u),out,
    %ok : {view(q,f,m,l,u) == view(q,_,m,l,u) : S.Value}
    Equal.sym(S.Value,view(q,P.path(f),m,l,u),view(q,f,m,l,u),settled(q,f,m,l,u)),go)

# One check of the machine, with a trap on the other side.
def check(+q: Depth,+f: W.Flow,b: Bool,+g: W.Flow,+out: S.Value,+m: Nat,+l: Nat,+u: Nat,
    ok: {P.path(f) == Bool.pick(W.Flow,b,P.path(g),W.Trap{}) : W.Flow},
    go: Bounds.Truth(b) -> {view(q,g,m,l,u) == out : S.Value}) ->
  {view(q,f,m,l,u) == S.within(b,out) : S.Value}:
  match b:
    case True{}: Equal.trans(S.Value,view(q,f,m,l,u),view(q,g,m,l,u),out,alike(q,f,g,m,l,u,ok),go(Unit{}))
    case False{}: reach(q,f,W.Trap{},S.Fault{},m,l,u,ok,gone(q,m,l,u))

# One branch out of the inner block.
def turn(+q: Depth,+f: W.Flow,+code: W.Code,b: Bool,+ls: W.Locals,+h: H.State,+on: W.Flow,+out: S.Value,+m: Nat,+l: Nat,+u: Nat,
    ok: {P.path(f) == P.path(W.limited_in(code,W.Fork{b,W.Jump{0n,ls,N.state(h)},on},m,l,u)) : W.Flow},
    go: {b == False{} : Bool} -> {view(q,W.limited_in(code,on,m,l,u),m,l,u) == out : S.Value}) ->
  {view(q,f,m,l,u) == Bool.pick(S.Value,b,S.Good{H.atom(h)},out) : S.Value}:
  match b:
    case True{}:
      reach(q,f,W.Jump{0n,ls,N.state(h)},S.Good{H.atom(h)},m,l,u,
        Equal.trans(W.Flow,P.path(f),P.path(W.limited_in(code,W.Fork{True{},W.Jump{0n,ls,N.state(h)},on},m,l,u)),W.Jump{0n,ls,N.state(h)},ok,
          N.split(code,True{},ls,N.state(h),on,m,l,u)),jumped(q,ls,h,m,l,u))
    case False{}:
      +next = W.limited_in(code,on,m,l,u)
      Equal.trans(S.Value,view(q,f,m,l,u),view(q,next,m,l,u),out,
        alike(q,f,next,m,l,u,Equal.trans(W.Flow,P.path(f),P.path(W.limited_in(code,W.Fork{False{},W.Jump{0n,ls,N.state(h)},on},m,l,u)),P.path(next),ok,
          N.split(code,False{},ls,N.state(h),on,m,l,u))),go({==}))

def trapped(+code: W.Code,b: Bool,+on: W.Flow,+m: Nat,+l: Nat,+u: Nat) ->
  {P.path(W.limited_in(code,W.Fork{b,W.Trap{},on},m,l,u)) == Bool.pick(W.Flow,b,W.Trap{},P.path(W.limited_in(code,on,m,l,u))) : W.Flow}:
  match b:
    case True{}:
      %Equal.sym(W.Flow,W.limited_in(code,W.Fork{True{},W.Trap{},on},m,l,u),W.Fork{True{},W.limited_in(code,W.Trap{},m,l,u),W.limited_in(code,on,m,l,u)},
          P.split_limit(code,True{},W.Trap{},on,m,u,l)) : {P.path(_) == W.Trap{} : W.Flow}
      %Equal.sym(W.Flow,W.limited_in(code,W.Trap{},m,l,u),W.Trap{},Whole.stopped(code,m,l,u)) : {P.path(_) == W.Trap{} : W.Flow}
      {==}
    case False{}:
      %Equal.sym(W.Flow,W.limited_in(code,W.Fork{False{},W.Trap{},on},m,l,u),W.Fork{False{},W.limited_in(code,W.Trap{},m,l,u),W.limited_in(code,on,m,l,u)},
          P.split_limit(code,False{},W.Trap{},on,m,u,l)) : {P.path(_) == P.path(W.limited_in(code,on,m,l,u)) : W.Flow}
      {==}

# A check that traps when it holds.
def refuse(+q: Depth,+f: W.Flow,+code: W.Code,b: Bool,+on: W.Flow,+out: S.Value,+m: Nat,+l: Nat,+u: Nat,
    ok: {P.path(f) == P.path(W.limited_in(code,W.Fork{b,W.Trap{},on},m,l,u)) : W.Flow},
    go: {b == False{} : Bool} -> {view(q,W.limited_in(code,on,m,l,u),m,l,u) == out : S.Value}) ->
  {view(q,f,m,l,u) == Bool.pick(S.Value,b,S.Fault{},out) : S.Value}:
  match b:
    case True{}:
      reach(q,f,W.Trap{},S.Fault{},m,l,u,Equal.trans(W.Flow,P.path(f),P.path(W.limited_in(code,W.Fork{True{},W.Trap{},on},m,l,u)),W.Trap{},ok,
        trapped(code,True{},on,m,l,u)),gone(q,m,l,u))
    case False{}:
      +next = W.limited_in(code,on,m,l,u)
      Equal.trans(S.Value,view(q,f,m,l,u),view(q,next,m,l,u),out,
        alike(q,f,next,m,l,u,Equal.trans(W.Flow,P.path(f),P.path(W.limited_in(code,W.Fork{False{},W.Trap{},on},m,l,u)),P.path(next),ok,
          trapped(code,False{},on,m,l,u))),go({==}))

# An ordered difference is exact, and leads back to the end.
def exact(a: Nat,s: Nat,p: Bounds.Truth(Nat.is_le(a,s))) -> {S.difference(64n,s,a) == Nat.sub(s,a) : Nat}:
  match a s:
    case 0n 0n: {==}
    case 0n 1n+n: {==}
    case 1n+i 0n: match p:
    case 1n+i 1n+j: exact(i,j,p)

def back(a: Nat,s: Nat,p: Bounds.Truth(Nat.is_le(a,s))) -> {Nat.add(a,S.difference(64n,s,a)) == s : Nat}:
  match a s:
    case 0n 0n: {==}
    case 0n 1n+n: {==}
    case 1n+i 0n: match p:
    case 1n+ +i 1n+ +j: %back(i,j,p) : {1n+Nat.add(i,S.difference(64n,j,i)) == 1n+_ : Nat}
      {==}

# The callee's own block, whatever its body is.
def entered(+body: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,+l: Nat,+u: Nat) ->
  {W.limited_in(W.Block{body,W.End{}},W.Run{ls,W.EmptyStack{},st},m,l,u) == W.leave(W.limited_in(body,W.Run{ls,W.EmptyStack{},st},m,l,u)) : W.Flow}:
  +inside = W.leave(W.limited_in(body,W.Run{ls,W.EmptyStack{},st},m,l,u))
  %P.end_limit(inside,m,u,l) : {W.limited_in(W.Block{body,W.End{}},W.Run{ls,W.EmptyStack{},st},m,l,u) == _ : W.Flow}
  {==}

def returning(+f: W.Flow,+ls: W.Locals,+m: Nat,+l: Nat,+u: Nat) -> W.Flow: W.limited_in(W.End{},W.resume(f,ls),m,l,u)

# The call hashes exactly the bytes that it is given.
def answered(+e: M.Entry,+s: Nat,+xs: List<&2,Nat>,h: H.State,+ls: W.Locals,+m: Nat,+l: Nat,+u: Nat) ->
  {seen(W.leave(returning(W.limited_in(Target.callee1661(),start(e,s,xs,h),m,l,u),ls,m,l,u)),m,l,u) == hashed(h,m,l,xs) : S.Value}:
  match e h:
    case M.Inputs{M.Tables{ns,ys,zs,cs},h0,i,r,+p,d0,d1,+d2,d3} H.Hash{+a,+b,+c,+d,+k}:
      +at = Q.at0(a,b,c,d,k,xs,Nat.add(d2,s),p)
      +body = O.back(0n,O.root())
      +out = R.whole(l,S.Modulo{m},xs,T.Lanes{a,b,c,d,k})
      %shell() : {seen(W.leave(returning(W.limited_in(_,at,m,l,u),ls,m,l,u)),m,l,u) == out : S.Value}
      %Equal.sym(W.Flow,W.limited_in(W.Block{body,W.End{}},at,m,l,u),W.leave(W.limited_in(body,at,m,l,u)),
          entered(body,Q.locals0(a,b,c,d,k,xs,Nat.add(d2,s),p),O.editing(a,b,c,d,k),m,l,u)) :
        {seen(W.leave(returning(_,ls,m,l,u)),m,l,u) == out : S.Value}
      +f = W.resume(W.leave(W.limited_in(body,at,m,l,u)),ls)
      %Equal.sym(W.Flow,W.limited_in(W.End{},f,m,l,u),f,P.end_limit(f,m,u,l)) : {seen(W.leave(_),m,l,u) == out : S.Value}
      Entire.whole(Reply.Caller{ls},a,b,c,d,k,xs,Nat.add(d2,s),p,m,l,u)

def opened(e: M.Entry,+s: Nat,+n: Nat,+xs: List<&2,Nat>,h: H.State,size: {S.count(xs) == n : Nat},
    part: {S.take_bytes(n,S.drop_bytes(s,N.text(e))) == xs : List<&2,Nat>}) -> {start(e,s,xs,h) == N.joined(e,s,n,h) : W.Flow}:
  match e h:
    case M.Inputs{M.Tables{ns,ys,+zs,cs},h0,i,r,+p,d0,d1,+d2,d3} H.Hash{+a,+b,+c,+d,+k}:
      %Equal.sym(List<&2,Nat>,S.take_bytes(n,S.drop_bytes(s,zs)),xs,part) :
        {Q.at0(a,b,c,d,k,xs,Nat.add(d2,s),p) == W.Run{W.SetAt{1n,W.Packed{Nat.add(d2,s),n,_},
          W.SetAt{0n,W.Mutable{p,0n,F.cells(H.Hash{a,b,c,d,k})},W.BaseLocals{}}},W.EmptyStack{},N.state(H.Hash{a,b,c,d,k})} : W.Flow}
      %size : {Q.at0(a,b,c,d,k,xs,Nat.add(d2,s),p) == W.Run{W.SetAt{1n,W.Packed{Nat.add(d2,s),_,xs},
          W.SetAt{0n,W.Mutable{p,0n,F.cells(H.Hash{a,b,c,d,k})},W.BaseLocals{}}},W.EmptyStack{},N.state(H.Hash{a,b,c,d,k})} : W.Flow}
      {==}
