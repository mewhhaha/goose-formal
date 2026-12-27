import Base
import ./CodeSplit.bend as A
import ./FlatScanEntry.bend as E
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TailRule.bend as K
import ./Target.bend as T
import ./Wasm.bend as W

# Inspect the same field loop before and after the caller is budgeted.
# The frame body is arbitrary. Both backedges target the next copy.
def scan(code: W.Code) -> W.Code:
  A.block(131n,A.block(15n,A.body(code)))

def direct(xs: K.Rows(),ys: K.Rows(),code: W.Code,+target: W.Immediate,ids: List<&2,W.Immediate>,child: W.Code) -> W.Code:
  W.assisted(W.layered(code,[target],ids,1n+S.rows(ys),1n+S.rows(xs)),target,child)

# Every instruction up to the selected block stays in place. A loop
# on that path would change instruction counts and is disallowed.
def Clear(k: Nat,c: W.Code) -> Type:
  match k c:
    case _ W.Loop{_,_}: Empty
    case 0n _: Unit
    case _ W.End{}: Unit
    case 1n+n W.Step{_,t}: Clear(n,t)
    case 1n+n W.Call{_,_,_,t}: Clear(n,t)
    case 1n+n W.Block{_,t}: Clear(n,t)
    case 1n+n W.If32{_,_,t}: Clear(n,t)
    case 1n+n W.If64{_,_,t}: Clear(n,t)
    case 1n+n W.IfElse{_,_,t}: Clear(n,t)
    case 1n+n W.IfVoid{_,t}: Clear(n,t)

def Same(+k: Nat,+c: W.Code,+n: Nat) -> Type:
  {A.block(k,W.budgeted(c,n,0n,[])) == W.budgeted(A.block(k,c),n,0n,[]) : W.Code}

def select(+k: Nat,+c: W.Code,+n: Nat,clear: Clear(k,c)) -> Same(k,c,n):
  match k c:
    case 0n W.Loop{+b,+t}: Empty.absurd(Same(0n,W.Loop{b,t},n),clear)
    case 0n W.Step{_,_}: {==}
    case 0n W.End{}: {==}
    case 0n W.Block{_,_}: {==}
    case 0n W.Call{_,_,_,_}: {==}
    case 0n W.If32{_,_,_}: {==}
    case 0n W.If64{_,_,_}: {==}
    case 0n W.IfElse{_,_,_}: {==}
    case 0n W.IfVoid{_,_}: {==}
    case 1n+ +i W.Loop{+b,+t}: Empty.absurd(Same(1n+i,W.Loop{b,t},n),clear)
    case 1n+i W.End{}: {==}
    case 1n+i W.Step{_,t}: select(i,t,n,clear)
    case 1n+i W.Call{_,_,_,t}: select(i,t,n,clear)
    case 1n+i W.Block{_,t}: select(i,t,n,clear)
    case 1n+i W.If32{_,_,t}: select(i,t,n,clear)
    case 1n+i W.If64{_,_,t}: select(i,t,n,clear)
    case 1n+i W.IfElse{_,_,t}: select(i,t,n,clear)
    case 1n+i W.IfVoid{_,t}: select(i,t,n,clear)

def Multi(c: W.Code) -> Type:
  match c:
    case W.Loop{+b,_}:
      {W.single_edge(b,0n) == False{} : Bool} & {W.returns(W.budgeted(b,0n,0n,[])) == True{} : Bool}
    case _: Empty

def Copies(+c: W.Code,+n: Nat) -> Type:
  {W.budgeted(c,n,0n,[]) == W.restarts(n,W.budgeted(A.body(c),0n,0n,[])) : W.Code}

def copies(+c: W.Code,+n: Nat,ok: Multi(c)) -> Copies(c,n):
  match c:
    case W.Loop{+b,+t}:
      (two,last) = ok
      +body = W.budgeted(b,0n,0n,[])
      +many = W.restarts(n,body)
      +one : W.Code = W.Block{W.unroll(n,body),W.budgeted(t,n,0n,[])}
      %Equal.sym(Bool,W.single_edge(b,0n),False{},two) :
        {Bool.pick(W.Code,_,one,W.copies(n,body)) == many : W.Code}
      %Equal.sym(Bool,W.returns(body),True{},last) :
        {Bool.pick(W.Code,_,many,W.exhausted()) == many : W.Code}
      {==}
    case W.End{}: Empty.absurd(Copies(W.End{},n),ok)
    case W.Step{i,t}: Empty.absurd(Copies(W.Step{i,t},n),ok)
    case W.Block{b,t}: Empty.absurd(Copies(W.Block{b,t},n),ok)
    case W.Call{i,k,b,t}: Empty.absurd(Copies(W.Call{i,k,b,t},n),ok)
    case W.If32{x,y,t}: Empty.absurd(Copies(W.If32{x,y,t},n),ok)
    case W.If64{x,y,t}: Empty.absurd(Copies(W.If64{x,y,t},n),ok)
    case W.IfElse{x,y,t}: Empty.absurd(Copies(W.IfElse{x,y,t},n),ok)
    case W.IfVoid{x,t}: Empty.absurd(Copies(W.IfVoid{x,t},n),ok)

def project(+c: W.Code,+n: Nat,a: Clear(0n,c),b: Clear(15n,A.body(c)),d: Clear(131n,A.block(15n,A.body(c))),
            valid: Multi(scan(c))) ->
  {scan(W.budgeted(c,n,0n,[])) == W.restarts(n,W.budgeted(A.body(scan(c)),0n,0n,[])) : W.Code}:
  +out = W.restarts(n,W.budgeted(A.body(scan(c)),0n,0n,[]))
  +x = A.body(c)
  +y = A.block(15n,x)
  %Equal.sym(W.Code,A.body(W.budgeted(c,n,0n,[])),W.budgeted(x,n,0n,[]),select(0n,c,n,a)) :
    {A.block(131n,A.block(15n,_)) == out : W.Code}
  %Equal.sym(W.Code,A.block(15n,W.budgeted(x,n,0n,[])),W.budgeted(y,n,0n,[]),select(15n,x,n,b)) :
    {A.block(131n,_) == out : W.Code}
  Equal.trans(W.Code,A.block(131n,W.budgeted(y,n,0n,[])),W.budgeted(scan(c),n,0n,[]),out,
    select(131n,y,n,d),copies(scan(c),n,valid))

# Keep the code opaque when applying the projection to the linked
# caller. Then check each instruction boundary on the concrete quote.
def Bounds(+xs: K.Rows(),+ys: K.Rows(),+code: W.Code,+target: W.Immediate,+ids: List<&2,W.Immediate>,+child: W.Code) -> Type:
  +c = direct(xs,ys,code,target,ids,child)
  {scan(E.attach(xs,ys,code,target,ids,child)) ==
   W.restarts(1n+S.rows(xs),W.budgeted(A.body(scan(c)),0n,0n,[])) : W.Code}

def Sites(+c: W.Code) -> Type:
  Clear(0n,c) & Clear(15n,A.body(c)) & Clear(131n,A.block(15n,A.body(c))) & Multi(scan(c))

def shape(+xs: K.Rows(),+ys: K.Rows(),+code: W.Code,+target: W.Immediate,+ids: List<&2,W.Immediate>,+child: W.Code,
          sites: Sites(direct(xs,ys,code,target,ids,child))) ->
  Bounds(xs,ys,code,target,ids,child):
  (a,b,d,valid) = sites
  project(direct(xs,ys,code,target,ids,child),1n+S.rows(xs),a,b,d,valid)

def actual(+xs: K.Rows(),+ys: K.Rows(),+child: W.Code) ->
  Bounds(xs,ys,T.code(),T.target2816(),T.queries(),child):
  shape(xs,ys,T.code(),T.target2816(),T.queries(),child,(Unit{},Unit{},Unit{},{==},{==}))

# Each block has exactly one successor label for both backedges.
# A jump to that label retains the updated locals and machine state.
def run(n: Nat,b: W.Code,ls: W.Locals,st: W.State,m: Nat,limit: Nat) -> W.Flow:
  F.path(W.limited(W.restarts(n,b),W.Run{ls,W.EmptyStack{},st},m,limit))

def again(+n: Nat,+b: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat,
          +next: W.Locals,+state: W.State,
          step: {F.path(W.limited(b,W.Run{ls,W.EmptyStack{},st},m,limit)) == W.Jump{0n,next,state} : W.Flow}) ->
  {run(1n+n,b,ls,st,m,limit) == run(n,b,next,state,m,limit) : W.Flow}:
  +f = W.limited(b,W.Run{ls,W.EmptyStack{},st},m,limit)
  F.exec_at(W.Loop{W.End{},W.restarts(n,b)},W.leave(f),m,limit,
    W.Run{next,W.EmptyStack{},state},F.leave(f,W.Jump{0n,next,state},step))

# A deeper branch leaves one label and skips all later copies.
def left(+n: Nat,+b: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat,
         +d: Nat,+next: W.Locals,+state: W.State,
         step: {F.path(W.limited(b,W.Run{ls,W.EmptyStack{},st},m,limit)) == W.Jump{1n+d,next,state} : W.Flow}) ->
  {run(1n+n,b,ls,st,m,limit) == W.Jump{d,next,state} : W.Flow}:
  +f = W.limited(b,W.Run{ls,W.EmptyStack{},st},m,limit)
  F.exec_at(W.Loop{W.End{},W.restarts(n,b)},W.leave(f),m,limit,
    W.Jump{d,next,state},F.leave(f,W.Jump{1n+d,next,state},step))

# A branch back on every visit eventually exhausts the copies.
def exhausted(n: Nat,+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat) ->
  {W.limited(W.restarts(n,W.Step{W.Br{0n},W.End{}}),W.Run{ls,W.EmptyStack{},st},m,limit) ==
   W.Trap{} : W.Flow}:
  match n:
    case 0n: {==}
    case 1n+k: exhausted(k,ls,st,m,limit)

# A frame query can reach the self-relative scan. Even an empty
# walk needs the usual signed loop handler at this second level.
def inner() -> W.Code:
  A.block(135n,A.block(15n,A.body(T.cc_self_relative_image_body())))

def ops() -> W.Code:
  A.body(inner())

def cursor(j: Nat) -> W.Locals:
  W.SetAt{4n,W.Full32{j},W.BaseLocals{}}

def empty(+m: Nat,+j: Nat,+st: W.State,
          stop: {Cmp.is_lt(Z.compare32(j,0n)) == True{} : Bool}) ->
  {F.path(W.limited(inner(),W.Run{cursor(j),W.EmptyStack{},st},m,1n)) ==
   W.Jump{0n,W.prefix(9n,cursor(j)),st} : W.Flow}:
  +ls = W.prefix(9n,cursor(j))
  +other = W.machine(~W.nested,A.after(4n,ops()),W.Run{ls,W.EmptyStack{},st},m,0n,0n,0n)
  +f = W.rounds(1n,ops(),W.Jump{0n,cursor(j),st},m)
  %Equal.sym(W.Flow,W.limited(W.End{},f,m,1n),f,F.end_limit(f,m,W.scratch(),1n)) :
    {F.path(_) == W.Jump{0n,ls,st} : W.Flow}
  %Equal.sym(Bool,Cmp.is_lt(Z.compare32(j,0n)),True{},stop) :
    {F.path(W.rounds(0n,ops(),W.Fork{_,W.Jump{1n,ls,st},other},m)) == W.Jump{0n,ls,st} : W.Flow}
  {==}
