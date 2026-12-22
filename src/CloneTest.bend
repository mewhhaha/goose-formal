import Base
import ./CallPath.bend as B
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./SelectedFlow.bend as F
import ./CloneLoop.bend as U
import ./CloneFetch.bend as G
import ./CloneAttempt.bend as A
import ./CloneCode.bend as C
import ./CloneRule.bend as Z
import ./SizeClass.bend as H
import ./SizeReturn.bend as R
import ./ImageTypeRule.bend as X

# The label surrounding this test consumes Br 0. Br 2 leaves the
# enclosing loop as well, bypassing the successor load.
def tail(k: U.Scan) -> W.Code:
  W.Step{W.Eqz32{},W.Step{W.BrIf{0n},W.Step{W.True32{},W.Step{W.Mask32{},W.Step{W.And32{},
    W.Step{W.Set{6n},W.Step{W.Get{U.alias(k)},W.Step{W.RestoreAliases{},W.Step{W.Br{2n},W.End{}}}}}}}}}}

def pad(child: W.Code) -> W.Code:
  W.Step{W.Power64{19n},W.Step{W.And64{},W.Step{W.Const64{0n},W.Step{W.Eq64{},
    W.If32{A.ask(U.Fields{},child),W.Step{W.False32{},W.End{}},tail(U.Fields{})}}}}}

def test(+k: U.Scan,child: W.Code) -> W.Code:
  match k:
    case U.Fields{}: A.join(G.source(U.Fields{},G.Padding{}),pad(child))
    case +x: A.join(A.ask(x,child),tail(x))

def advance(k: U.Scan,rest: W.Code) -> W.Code:
  +k = k
  A.join(G.source(k,G.Successor{}),W.Step{W.Set{U.index(k)},W.Loop{W.End{},rest}})

def work(+k: U.Scan,child: W.Code,rest: W.Code) -> W.Code:
  W.Block{test(k,child),advance(k,rest)}

def response(ls: W.Locals,r: X.Reply) -> W.Flow:
  match r:
    case X.Failed{}: W.Trap{}
    case X.Flagged{True{},zs}: W.Jump{2n,W.SetAt{6n,W.Flag{True{}},ls},R.state(zs)}
    case X.Flagged{False{},zs}: W.Jump{0n,ls,R.state(zs)}

def preserved(+k: U.Scan,+ls: W.Locals,saved: {W.get(ls,U.alias(k)) == W.Flag{False{}} : W.Slot}) ->
  {W.get(W.SetAt{6n,W.Flag{True{}},ls},U.alias(k)) == W.Flag{False{}} : W.Slot}:
  match k:
    case U.Fields{}: saved
    case U.Variants{}: saved
    case U.Items{}: saved

def returned(+k: U.Scan,+ls: W.Locals,+r: X.Reply,+m: Nat,saved: {W.get(ls,U.alias(k)) == W.Flag{False{}} : W.Slot}) ->
  {F.path(W.exec(tail(k),R.bind(U.end(r),ls),m)) == response(ls,r) : W.Flow}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{False{},zs}: {==}
    case X.Flagged{True{},+zs}:
      +new : W.Locals = W.SetAt{6n,W.Flag{True{}},ls}
      +t : W.Code = W.Step{W.RestoreAliases{},W.Step{W.Br{2n},W.End{}}}
      +g : W.Flow = W.Jump{2n,new,R.state(zs)}
      %Equal.sym(W.Slot,W.get(new,U.alias(k)),W.Flag{False{}},preserved(k,ls,saved)) :
        {F.path(W.exec(t,W.push(_,new,W.EmptyStack{},R.state(zs)),m)) == g : W.Flow}
      {==}

def full(+k: U.Scan,+child: W.Code) ->
  {A.join(A.ask(k,child),W.End{}) == A.ask(k,child) : W.Code}:
  match k:
    case U.Fields{}: {==}
    case U.Variants{}: {==}
    case U.Items{}: {==}

def live(+k: U.Scan,+ls: W.Locals,+p: W.Slot,+j: Nat,saved: {W.get(ls,U.alias(k)) == W.Flag{False{}} : W.Slot}) ->
  {W.get(G.ready(k,p,ls,j),U.alias(k)) == W.Flag{False{}} : W.Slot}:
  match k:
    case U.Fields{}: saved
    case U.Variants{}: saved
    case U.Items{}: saved

def accepted(+k: U.Scan,+child: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,+v: W.Locals,+r: X.Reply,
             ok: {F.path(W.exec(A.ask(k,child),R.start(ls,ys),m)) == R.bind(U.end(r),v) : W.Flow},
             saved: {W.get(v,U.alias(k)) == W.Flag{False{}} : W.Slot}) ->
  {F.path(W.exec(A.join(A.ask(k,child),tail(k)),R.start(ls,ys),m)) == response(v,r) : W.Flow}:
  +c = A.ask(k,child)
  +f = R.start(ls,ys)
  +g = R.bind(U.end(r),v)
  Equal.trans(W.Flow,F.path(W.exec(A.join(c,tail(k)),f,m)),F.path(W.exec(tail(k),g,m)),response(v,r),
    A.bind(c,tail(k),f,g,m,full(k,child),ok),returned(k,v,r,m,saved))

def left(+ls: W.Locals,+r: X.Reply,+m: Nat,saved: {W.get(ls,7n) == W.Flag{False{}} : W.Slot}) ->
  {F.path(W.exec(tail(U.Fields{}),W.leave(R.bind(U.end(r),ls)),m)) == response(ls,r) : W.Flow}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{+b,+zs}: returned(U.Fields{},ls,X.Flagged{b,zs},m,saved)

def choose(+b: Bool,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+f: W.Flow,+m: Nat,+v: W.Locals,+r: X.Reply,
           ok: {F.path(f) == R.bind(U.end(r),v) : W.Flow},saved: {W.get(ls,7n) == W.Flag{False{}} : W.Slot},
           held: {W.get(v,7n) == W.Flag{False{}} : W.Slot}) ->
  {F.path(W.exec(tail(U.Fields{}),W.leave(W.Fork{b,f,W.push(W.Flag{False{}},ls,W.EmptyStack{},R.state(ys))}),m)) ==
    response(Bool.pick(W.Locals,b,v,ls),Bool.pick(X.Reply,b,r,X.Flagged{False{},ys})) : W.Flow}:
  match b:
    case False{}: {==}
    case True{}:
      +t = tail(U.Fields{})
      +x = R.bind(U.end(r),v)
      +fork : W.Flow = W.Fork{True{},f,W.push(W.Flag{False{}},ls,W.EmptyStack{},R.state(ys))}
      Equal.trans(W.Flow,F.path(W.exec(t,W.leave(fork),m)),F.path(W.exec(t,W.leave(x),m)),response(v,r),
        B.continue(t,W.leave(fork),W.leave(x),m,F.leave(fork,x,ok)),left(v,r,m,held))

def prepare(+k: U.Scan,p: W.Slot,ls: W.Locals,j: Nat) -> W.Locals:
  match k:
    case U.Fields{}: G.ready(U.Fields{},p,ls,j)
    case _: ls

def caller(+k: U.Scan,+p: W.Slot,+ls: W.Locals,+j: Nat,active: Bool) -> W.Locals:
  +v = prepare(k,p,ls,j)
  Bool.pick(W.Locals,active,G.ready(k,p,v,j),v)

def prepared(+k: U.Scan,+p: W.Slot,+i: Nat,+j: Nat,+d: Nat,+ls: W.Locals,
             rec: A.Keep(k,p,i,d,j,ls)) -> A.Keep(k,p,i,d,j,prepare(k,p,ls,j)):
  match k:
    case U.Fields{}: A.kept(U.Fields{},p,i,d,j,ls,rec)
    case U.Variants{}: rec
    case U.Items{}: rec

def kept(+k: U.Scan,+p: W.Slot,+i: Nat,+j: Nat,+d: Nat,+ls: W.Locals,+active: Bool,
         rec: A.Keep(k,p,i,d,j,ls)) -> A.Keep(k,p,i,d,j,caller(k,p,ls,j,active)):
  match active:
    case False{}: prepared(k,p,i,j,d,ls,rec)
    case True{}: A.kept(k,p,i,d,j,prepare(k,p,ls,j),prepared(k,p,i,j,d,ls,rec))

def hit(+k: U.Scan,xs: List<&2,List<&2,Nat>>,j: Nat) -> Bool:
  Z.active(U.mode(k),A.row(k,xs,j))

def change(+k: U.Scan,s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,d: Nat,m: Nat) -> X.Reply:
  Bool.pick(X.Reply,hit(k,xs,j),A.reply(k,s,xs,ys,j,d,m),X.Flagged{False{},ys})

def execute(+k: U.Scan,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +j: Nat,+d: Nat,+ls: W.Locals,+m: Nat,ih: U.Query(s,a,xs,m),
            +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},depth: {W.get(ls,2n) == W.Long{d} : W.Slot},
            +saved: {W.get(ls,U.alias(k)) == W.Flag{False{}} : W.Slot},
            +cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},
            +inside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == True{} : Bool},
            length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {F.path(W.exec(test(k,U.code(s,1n,a,xs)),R.start(ls,ys),m)) ==
   response(caller(k,R.owner(a,xs),ls,j,hit(k,xs,j)),change(k,s,xs,ys,j,d,m)) : W.Flow}:
  match k:
    case U.Fields{}:
      +k : U.Scan = U.Fields{}
      +src = G.source(k,G.Padding{})
      +child = U.code(s,1n,a,xs)
      +p = R.owner(a,xs)
      +v = G.ready(k,p,ls,j)
      +w = G.ready(k,p,v,j)
      +r = A.row(k,xs,j)
      +g = G.ok(k,G.Padding{},p,ls,ys,W.EmptyStack{},j,r)
      +f = R.start(ls,ys)
      +want = response(caller(k,p,ls,j,hit(k,xs,j)),change(k,s,xs,ys,j,d,m))
      %Equal.sym(W.Flow,F.path(W.exec(A.join(src,pad(child)),f,m)),F.path(W.exec(pad(child),g,m)),
        A.bind(src,pad(child),f,g,m,{==},G.go(k,G.Padding{},a,xs,ls,ys,m,j,{==},rec,cursor,inside))) :
        {_ == want : W.Flow}
      choose(H.active(r),v,ys,W.exec(A.ask(k,child),R.start(v,ys),m),m,w,A.reply(k,s,xs,ys,j,d,m),
        A.execute(k,s,a,xs,ys,j,d,v,m,ih,rec,depth,cursor,inside,length),saved,saved)
    case U.Variants{}:
      +k : U.Scan = U.Variants{}
      accepted(k,U.code(s,1n,a,xs),ls,ys,m,G.ready(k,R.owner(a,xs),ls,j),A.reply(k,s,xs,ys,j,d,m),
        A.execute(k,s,a,xs,ys,j,d,ls,m,ih,rec,depth,cursor,inside,length),saved)
    case U.Items{}:
      +k : U.Scan = U.Items{}
      accepted(k,U.code(s,1n,a,xs),ls,ys,m,G.ready(k,R.owner(a,xs),ls,j),A.reply(k,s,xs,ys,j,d,m),
        A.execute(k,s,a,xs,ys,j,d,ls,m,ih,rec,depth,cursor,inside,length),saved)

# On an invalid node the first checked load traps before the query.
def bad(+k: U.Scan,+col: G.Load,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        +j: Nat,+ls: W.Locals,+m: Nat,+t: W.Code,+valid: {G.valid(k,col) == True{} : Bool},
        rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},
        outside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == False{} : Bool}) ->
  {F.path(W.exec(A.join(G.source(k,col),t),W.Run{ls,G.saved(col,R.owner(a,xs)),R.state(ys)},m)) == W.Trap{} : W.Flow}:
  +p = R.owner(a,xs)
  +c = G.source(k,col)
  +v = G.saved(col,p)
  +r = G.ok(k,col,p,ls,ys,v,j,A.row(k,xs,j))
  +o = Nat.cmp(U.wide(k,j),S.rows(xs))
  +f : W.Flow = W.Run{ls,v,R.state(ys)}
  +lhs = F.path(W.exec(A.join(c,t),f,m))
  %Equal.sym(W.Flow,W.Trap{},W.exec(t,W.Trap{},m),J.stop(t,m)) : {lhs == F.path(_) : W.Flow}
  A.bind(c,t,f,W.Trap{},m,A.full(k,col),
    Equal.trans(W.Flow,F.path(W.exec(c,f,m)),G.pick(o,r),W.Trap{},
      G.load(k,col,a,xs,ls,ys,m,j,valid,rec,cursor),G.no(o,r,outside)))

def invalid(+k: U.Scan,+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +j: Nat,+ls: W.Locals,+m: Nat,+rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
            cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},
            outside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == False{} : Bool}) ->
  {F.path(W.exec(test(k,child),R.start(ls,ys),m)) == W.Trap{} : W.Flow}:
  match k:
    case U.Fields{}: bad(U.Fields{},G.Padding{},a,xs,ys,j,ls,m,pad(child),{==},rec,cursor,outside)
    case U.Variants{}:
      +k : U.Scan = U.Variants{}
      +t = A.join(A.launch(child),tail(k))
      %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),rec) :
        {F.path(W.exec(A.join(G.source(k,G.ChildKey{}),t),W.push(_,ls,W.EmptyStack{},R.state(ys)),m)) == W.Trap{} : W.Flow}
      bad(k,G.ChildKey{},a,xs,ys,j,ls,m,t,{==},rec,cursor,outside)
    case U.Items{}:
      +k : U.Scan = U.Items{}
      +t = A.join(A.launch(child),tail(k))
      %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),rec) :
        {F.path(W.exec(A.join(G.source(k,G.ChildKey{}),t),W.push(_,ls,W.EmptyStack{},R.state(ys)),m)) == W.Trap{} : W.Flow}
      bad(k,G.ChildKey{},a,xs,ys,j,ls,m,t,{==},rec,cursor,outside)
