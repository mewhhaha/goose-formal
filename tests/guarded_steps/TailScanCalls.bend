import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeReturn.bend as R
import ./TailScanFlow.bend as L
import ./TailScanPath.bend as P

# The receiver slot and the node pointer stay in the caller. The
# mutable rows are read anew from the selected state at each call.
type Cursor is Data:
  At{abi: R.ABI,nodes: List<&2,List<&2,Nat>>,extra: W.Slot,key: Nat,field: Nat,locals: W.Locals}

def owner(c: Cursor) -> W.Slot:
  match c:
    case At{a,xs,extra,_,_,_}: P.owner(a,xs,extra)

def start(c: Cursor) -> W.Locals:
  match c:
    case At{a,xs,+extra,i,j,ls}: P.registers(P.owner(a,xs,extra),extra,i,j,ls)

def frame(+c: Cursor) -> W.Locals:
  match c:
    case At{+a,+xs,extra,i,+j,ls}: P.ready(a,xs,S.link(True{},j),start(At{a,xs,extra,i,j,ls}))

def row(c: Cursor) -> List<&2,Nat>:
  match c:
    case At{_,xs,_,_,j,_}: S.row_at(xs,S.link(True{},j))

def run(+c: Cursor,body: W.Code,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  P.call(body,owner(c),row(c),frame(c),ys,m)

def result(+c: Cursor,body: W.Code,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  R.bind(R.finish(run(c,body,ys,m)),frame(c))

def returned(c: Cursor,v: W.Slot,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Run{frame(c),W.Push{v,W.EmptyStack{}},R.state(ys)}

def resume(+c: Cursor,body: W.Code,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  W.resume(run(c,body,ys,m),frame(c))

def after(fixed: W.Code,width: W.Code,n: Nat,f: W.Flow,m: Nat) -> W.Flow:
  F.path(P.rest(fixed,width,n,f,m))

def selected(+c: Cursor,+body: W.Code,+ys: List<&2,List<&2,Nat>>,+m: Nat,
             +fixed: W.Code,+width: W.Code,+n: Nat,+f: W.Flow,
             ok: {result(c,body,ys,m) == f : W.Flow}) ->
  {after(fixed,width,n,resume(c,body,ys,m),m) == after(fixed,width,n,f,m) : W.Flow}:
  +u = resume(c,body,ys,m)
  L.then(P.suffix(fixed,width,n),P.reject(fixed,width),P.next(fixed,width),u,f,m,
    Equal.trans(W.Flow,F.path(u),result(c,body,ys,m),f,R.resume(run(c,body,ys,m),frame(c)),ok))

def enter(+c: Cursor,fixed: W.Code,width: W.Code,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  P.active(fixed,width,owner(c),row(c),frame(c),ys,m)

def test(c: Cursor,fixed: W.Code,+width: W.Code,ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  after(fixed,width,28n,resume(c,width,ys,m),m)

def blocked(c: Cursor,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  P.fail(frame(c),ys)

def zero(+c: Cursor,+ys: List<&2,List<&2,Nat>>,w: Nat) -> W.Flow:
  Bool.pick(W.Flow,Nat.is_eq(w,0n),P.back(frame(c),row(c),ys),blocked(c,ys))

# The branch on a false fixed-storage result restores aliases and
# exits. Only its true arm reaches the second argument load.
def refuse(+c: Cursor,+fixed: W.Code,+width: W.Code,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {after(fixed,width,13n,returned(c,W.Flag{False{}},ys),m) == blocked(c,ys) : W.Flow}:
  match c:
    case At{a,xs,extra,i,j,ls}: {==}

def proceed(+c: Cursor,+fixed: W.Code,+width: W.Code,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {after(fixed,width,13n,returned(c,W.Flag{True{}},ys),m) == test(c,fixed,width,ys,m) : W.Flow}:
  match c:
    case At{a,xs,extra,i,j,ls}: {==}

def decide(+c: Cursor,+fixed: W.Code,+width: W.Code,+ys: List<&2,List<&2,Nat>>,+m: Nat,+w: Nat) ->
  {after(fixed,width,28n,returned(c,W.Long{w},ys),m) == zero(c,ys,w) : W.Flow}:
  match c:
    case At{a,xs,extra,i,j,ls}: {==}

# A witness records exactly the selected calls. A rejected fixed row
# has no width premise. On success, width starts in the returned rows.
type Trace is Data:
  FixedTrap{}
  Rejected{fixed_rows: List<&2,List<&2,Nat>>}
  WidthTrap{fixed_rows: List<&2,List<&2,Nat>>}
  Measured{fixed_rows: List<&2,List<&2,Nat>>,value: Nat,width_rows: List<&2,List<&2,Nat>>}

def Evidence(+c: Cursor,+fixed: W.Code,+width: W.Code,+ys: List<&2,List<&2,Nat>>,+m: Nat,t: Trace) -> Type:
  match t:
    case FixedTrap{}: {result(c,fixed,ys,m) == W.Trap{} : W.Flow}
    case Rejected{zs}: {result(c,fixed,ys,m) == returned(c,W.Flag{False{}},zs) : W.Flow}
    case WidthTrap{+zs}:
      {result(c,fixed,ys,m) == returned(c,W.Flag{True{}},zs) : W.Flow} &
      {result(c,width,zs,m) == W.Trap{} : W.Flow}
    case Measured{+zs,w,ws}:
      {result(c,fixed,ys,m) == returned(c,W.Flag{True{}},zs) : W.Flow} &
      {result(c,width,zs,m) == returned(c,W.Long{w},ws) : W.Flow}

def outcome(c: Cursor,t: Trace) -> W.Flow:
  match t:
    case FixedTrap{}: W.Trap{}
    case Rejected{zs}: blocked(c,zs)
    case WidthTrap{zs}: W.Trap{}
    case Measured{zs,w,ws}: zero(c,ws,w)

def yes(+c: Cursor,+fixed: W.Code,+width: W.Code,+ys: List<&2,List<&2,Nat>>,+m: Nat,+zs: List<&2,List<&2,Nat>>,
        ok: {result(c,fixed,ys,m) == returned(c,W.Flag{True{}},zs) : W.Flow}) ->
  {enter(c,fixed,width,ys,m) == test(c,fixed,width,zs,m) : W.Flow}:
  +g = returned(c,W.Flag{True{}},zs)
  Equal.trans(W.Flow,enter(c,fixed,width,ys,m),after(fixed,width,13n,g,m),test(c,fixed,width,zs,m),
    selected(c,fixed,ys,m,fixed,width,13n,g,ok),proceed(c,fixed,width,zs,m))

def execute(+c: Cursor,+fixed: W.Code,+width: W.Code,+ys: List<&2,List<&2,Nat>>,+m: Nat,+t: Trace,
            ok: Evidence(c,fixed,width,ys,m,t)) ->
  {enter(c,fixed,width,ys,m) == outcome(c,t) : W.Flow}:
  match t:
    case FixedTrap{}: selected(c,fixed,ys,m,fixed,width,13n,W.Trap{},ok)
    case Rejected{+zs}:
      +g = returned(c,W.Flag{False{}},zs)
      Equal.trans(W.Flow,enter(c,fixed,width,ys,m),after(fixed,width,13n,g,m),blocked(c,zs),
        selected(c,fixed,ys,m,fixed,width,13n,g,ok),refuse(c,fixed,width,zs,m))
    case WidthTrap{+zs}:
      (first,second) = ok
      Equal.trans(W.Flow,enter(c,fixed,width,ys,m),test(c,fixed,width,zs,m),W.Trap{},
        yes(c,fixed,width,ys,m,zs,first),selected(c,width,zs,m,fixed,width,28n,W.Trap{},second))
    case Measured{+zs,+w,+ws}:
      (first,second) = ok
      +g = returned(c,W.Long{w},ws)
      %Equal.sym(W.Flow,enter(c,fixed,width,ys,m),test(c,fixed,width,zs,m),yes(c,fixed,width,ys,m,zs,first)) :
        {_ == zero(c,ws,w) : W.Flow}
      Equal.trans(W.Flow,test(c,fixed,width,zs,m),after(fixed,width,28n,g,m),zero(c,ws,w),
        selected(c,width,zs,m,fixed,width,28n,g,second),decide(c,fixed,width,ws,m,w))
