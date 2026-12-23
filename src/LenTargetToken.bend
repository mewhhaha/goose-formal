import Base
import ./Semantics.bend as S
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./Query.bend as Q
import ./SelectedFlow.bend as F
import ./TokenLoop.bend as L
import ./TokenCall.bend as C
import ./WindowMachine.bend as M
import ./ArrayPathMachine.bend as P
import ./ArrayPathShape.bend as V
import ./AnswerCall.bend as N
import ./LenTargetWorld.bend as O
import ./LenTargetMachine.bend as E
import ./LenTargetMember.bend as B

# The comparison may fork. Only the path it takes matters to the caller.
def picked(f: W.Flow, +m: Nat, +limit: Nat) -> {B.decided(f,m,limit) == B.decided(F.path(f),m,limit) : S.Value}:
  match f:
    case W.Fork{True{},yes,no}: picked(yes,m,limit)
    case W.Fork{False{},yes,no}: picked(no,m,limit)
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

# The comparison keeps the four arguments and the static image. All its
# other registers are unknown to the caller.
def Kept(+o: O.World, +ls: W.Locals) -> Type:
  {W.get(ls,0n) == O.program(o) : W.Slot} & {W.get(ls,1n) == O.facts(o) : W.Slot} & {W.get(ls,2n) == O.output(o) : W.Slot} &
  {W.get(ls,3n) == W.Long{O.node(o)} : W.Slot} & {W.shared(ls) == O.image(o) : W.Locals}

def Holds(+o: O.World, +v: W.Locals) -> Type:
  {W.get(v,0n) == O.program(o) : W.Slot} & {W.get(v,1n) == O.facts(o) : W.Slot} & {W.get(v,2n) == O.output(o) : W.Slot} &
  {W.get(v,40n) == W.Long{O.node(o)} : W.Slot} & {C.smaller(C.smaller(C.smaller(C.smaller(v)))) == O.image(o) : W.Locals}

def initial(+o: O.World, +m: Nat, +limit: Nat) -> Holds(o,L.base_frame(B.site(o,limit),M.saved(B.context(o,m)))):
  match o:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: ({==},{==},{==},{==},{==})

def kept(+o: O.World, +m: Nat, +limit: Nat, +ls: W.Locals, ok: C.Retained(B.site(o,limit),M.saved(B.context(o,m)),ls)) -> Kept(o,ls):
  +r = B.site(o,limit)
  %Equal.sym(W.Locals,L.retain(r,ls),L.base_frame(r,M.saved(B.context(o,m))),ok) : Holds(o,_)
  initial(o,m,limit)

def onward(f: W.Flow, +m: Nat, +limit: Nat) -> S.Value:
  E.finish(E.run(E.failure(),W.leave(f),m,limit),m,limit)

def drop(n: Nat, code: W.Code) -> W.Code:
  match n code:
    case 1n+k W.Step{_,tail}: drop(k,tail)
    case _ c: c

# The base number is loaded again after the row count.
def node(code: W.Code) -> W.Code:
  match code:
    case W.Step{W.Get{3n},tail}: tail
    case W.Step{_,tail}: node(tail)
    case W.Call{_,_,_,tail}: node(tail)
    case W.If64{_,_,tail}: node(tail)
    case W.IfVoid{_,tail}: node(tail)
    case _: W.End{}

# The call starts after the negated answer has been tested.
def call() -> W.Code:
  drop(2n,B.decision())

def cell(b: Bool, ls: W.Locals) -> W.Locals:
  W.SetAt{5n,W.Flag{b},ls}

def failed(+o: O.World, ls: W.Locals, +m: Nat, +limit: Nat) -> S.Value:
  E.finish(E.run(E.failure(),W.Run{ls,W.EmptyStack{},O.state(o)},m,limit),m,limit)

def called(+o: O.World, ls: W.Locals, +m: Nat, +limit: Nat) -> S.Value:
  onward(E.run(call(),W.Run{ls,W.EmptyStack{},O.state(o)},m,limit),m,limit)

def tested(+o: O.World, +b: Bool, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {B.decided(L.active(B.site(o,limit),C.cell(B.site(o,limit),b,ls)),m,limit) ==
   S.choose(S.bit(Bool.not(b)),failed(o,cell(b,ls),m,limit),called(o,cell(b,ls),m,limit)) : S.Value}:
  match o:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: {==}

# Without a match the function clears the path in the output record.
def cleared(+o: O.World, +ls: W.Locals, +m: Nat, +limit: Nat, v: W.Slot) -> S.Value:
  E.finish(E.run(drop(1n,E.failure()),W.push(v,ls,W.EmptyStack{},O.state(o)),m,limit),m,limit)

def clearing(+o: O.World, +b: Bool, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {failed(o,cell(b,ls),m,limit) == cleared(o,cell(b,ls),m,limit,W.get(ls,2n)) : S.Value}:
  match o:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: {==}

def missed(+o: O.World, +b: Bool, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {cleared(o,cell(b,ls),m,limit,O.output(o)) == O.miss(o) : S.Value}:
  match o:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: {==}

# Each argument is read from a register that the comparison preserved.
def stage(+o: O.World, +ls: W.Locals, +m: Nat, +limit: Nat, n: Nat, stack: W.Stack, v: W.Slot) -> S.Value:
  onward(E.run(drop(n,call()),W.push(v,ls,stack,O.state(o)),m,limit),m,limit)

def one(+o: O.World) -> W.Stack:
  W.Push{O.program(o),W.EmptyStack{}}

def two(+o: O.World) -> W.Stack:
  W.Push{O.facts(o),one(o)}

def three(+o: O.World) -> W.Stack:
  W.Push{O.output(o),two(o)}

def first(+o: O.World, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {called(o,ls,m,limit) == stage(o,ls,m,limit,1n,W.EmptyStack{},W.get(ls,0n)) : S.Value}:
  match o:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: {==}

def second(+o: O.World, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {stage(o,ls,m,limit,1n,W.EmptyStack{},O.program(o)) == stage(o,ls,m,limit,2n,one(o),W.get(ls,1n)) : S.Value}:
  match o:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: {==}

def third(+o: O.World, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {stage(o,ls,m,limit,2n,one(o),O.facts(o)) == stage(o,ls,m,limit,3n,two(o),W.get(ls,2n)) : S.Value}:
  match o:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: {==}

def fourth(+o: O.World, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {stage(o,ls,m,limit,3n,two(o),O.output(o)) == stage(o,ls,m,limit,4n,three(o),W.get(ls,0n)) : S.Value}:
  match o:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: {==}

def arguments(+o: O.World, +ls: W.Locals, +m: Nat, +limit: Nat, p: {W.get(ls,0n) == O.program(o) : W.Slot} & {W.get(ls,0n) == O.program(o) : W.Slot},
              q: {W.get(ls,1n) == O.facts(o) : W.Slot}, r: {W.get(ls,2n) == O.output(o) : W.Slot}) ->
  {called(o,ls,m,limit) == stage(o,ls,m,limit,4n,three(o),O.program(o)) : S.Value}:
  (p1,p2) = p
  +out = stage(o,ls,m,limit,4n,three(o),O.program(o))
  %Equal.sym(S.Value,called(o,ls,m,limit),stage(o,ls,m,limit,1n,W.EmptyStack{},W.get(ls,0n)),first(o,ls,m,limit)) : {_ == out : S.Value}
  %Equal.sym(W.Slot,W.get(ls,0n),O.program(o),p1) : {stage(o,ls,m,limit,1n,W.EmptyStack{},_) == out : S.Value}
  %Equal.sym(S.Value,stage(o,ls,m,limit,1n,W.EmptyStack{},O.program(o)),stage(o,ls,m,limit,2n,one(o),W.get(ls,1n)),second(o,ls,m,limit)) : {_ == out : S.Value}
  %Equal.sym(W.Slot,W.get(ls,1n),O.facts(o),q) : {stage(o,ls,m,limit,2n,one(o),_) == out : S.Value}
  %Equal.sym(S.Value,stage(o,ls,m,limit,2n,one(o),O.facts(o)),stage(o,ls,m,limit,3n,two(o),W.get(ls,2n)),third(o,ls,m,limit)) : {_ == out : S.Value}
  %Equal.sym(W.Slot,W.get(ls,2n),O.output(o),r) : {stage(o,ls,m,limit,3n,two(o),_) == out : S.Value}
  %Equal.sym(S.Value,stage(o,ls,m,limit,3n,two(o),O.output(o)),stage(o,ls,m,limit,4n,three(o),W.get(ls,0n)),fourth(o,ls,m,limit)) : {_ == out : S.Value}
  %Equal.sym(W.Slot,W.get(ls,0n),O.program(o),p2) : {stage(o,ls,m,limit,4n,three(o),_) == out : S.Value}
  {==}

# The row count and the header of the nodes are in registers 12 and 5.
def counted(+o: O.World, ls: W.Locals) -> W.Locals:
  W.SetAt{12n,O.rows(o),W.SetAt{5n,O.head(o),ls}}

def base(+o: O.World, +ls: W.Locals, +m: Nat, +limit: Nat, v: W.Slot) -> S.Value:
  onward(E.run(node(call()),W.push(v,counted(o,ls),three(o),O.state(o)),m,limit),m,limit)

def again(f: W.Flow, v: W.Slot) -> W.Flow:
  match f:
    case W.Run{ls,stack,state}: W.push(v,ls,stack,state)
    case _: W.Trap{}

def address(+o: O.World, +ls: W.Locals, +m: Nat, +limit: Nat, v: W.Slot) -> S.Value:
  row : W.Code = W.Step{W.Get{12n},W.Step{W.Wrap64{},W.End{}}}
  onward(E.run(node(node(call())),again(E.run(row,W.Run{counted(o,ls),three(o),O.state(o)},m,limit),v),m,limit),m,limit)

def child(o: O.World) -> Nat:
  D.wide(O.cell(o,7n))

# The query's own frame starts from the static images of its caller.
def framed(+o: O.World, images: W.Locals) -> W.Locals:
  W.SetAt{0n,O.program(o),W.SetAt{1n,O.facts(o),W.SetAt{2n,O.output(o),W.SetAt{3n,W.Long{child(o)},images}}}}

def entered(+o: O.World, +ls: W.Locals, +m: Nat, +limit: Nat, images: W.Locals) -> S.Value:
  E.returned(E.failure(),P.run(P.code(),W.Run{framed(o,images),W.EmptyStack{},O.state(o)},m,limit),counted(o,ls),m,limit)

def order(+o: O.World) -> Cmp:
  Nat.cmp(O.node(o),S.rows(O.nodes(o)))

def fifth(+o: O.World, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {stage(o,ls,m,limit,4n,three(o),O.program(o)) == base(o,ls,m,limit,W.get(ls,3n)) : S.Value}:
  match o:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: {==}

def sixth(+o: O.World, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {base(o,ls,m,limit,W.Long{O.node(o)}) == S.choose(S.bit(Cmp.is_ge(order(o))),S.Fault{},address(o,ls,m,limit,W.get(ls,3n))) : S.Value}:
  match o:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: {==}

def seventh(+o: O.World, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {address(o,ls,m,limit,W.Long{O.node(o)}) == Q.load(0n,order(o),entered(o,ls,m,limit,W.shared(ls))) : S.Value}:
  match o:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: {==}

def eighth(+o: O.World, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {entered(o,ls,m,limit,O.image(o)) == E.returned(E.failure(),O.flow(o,child(o),m,limit),counted(o,ls),m,limit) : S.Value}:
  match o:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: {==}

# The callee's result does not depend on the caller's temporaries.
def replied(+o: O.World, +ls: W.Locals, +m: Nat, ok: V.Clean(O.path(o,child(o)))) ->
  {E.returned(E.failure(),O.flow(o,child(o),m,1n+S.rows(O.nodes(o))),counted(o,ls),m,1n+S.rows(O.nodes(o))) == O.path(o,child(o)) : S.Value}:
  +f = O.flow(o,child(o),m,1n+S.rows(O.nodes(o)))
  +same = O.answered(o,child(o),m)
  Equal.trans(S.Value,E.returned(E.failure(),f,counted(o,ls),m,1n+S.rows(O.nodes(o))),P.strict(f),O.path(o,child(o)),
    N.answered(N.Member{},f,counted(o,ls),m,1n+S.rows(O.nodes(o)),%Equal.sym(S.Value,P.strict(f),O.path(o,child(o)),same) : V.Clean(_) ok),same)

def loaded(+order: Cmp, +v: S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},Q.load(0n,order,v)) == S.within(Cmp.is_lt(order),v) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def following(+o: O.World, +ls: W.Locals, +m: Nat, ok: V.Clean(O.path(o,child(o))), regs: Kept(o,ls), more: Kept(o,ls)) ->
  {called(o,ls,m,1n+S.rows(O.nodes(o))) == S.within(Cmp.is_lt(order(o)),O.path(o,child(o))) : S.Value}:
  (p0,p1,p2,p3,ps) = regs
  (q0,_,_,q3,_) = more
  +limit : Nat = 1n+S.rows(O.nodes(o))
  +out = S.within(Cmp.is_lt(order(o)),O.path(o,child(o)))
  +row : W.Slot = W.Long{O.node(o)}
  +stop = Cmp.is_ge(order(o))
  +flow = E.returned(E.failure(),O.flow(o,child(o),m,limit),counted(o,ls),m,limit)
  %Equal.sym(S.Value,called(o,ls,m,limit),stage(o,ls,m,limit,4n,three(o),O.program(o)),arguments(o,ls,m,limit,(p0,q0),p1,p2)) : {_ == out : S.Value}
  %Equal.sym(S.Value,stage(o,ls,m,limit,4n,three(o),O.program(o)),base(o,ls,m,limit,W.get(ls,3n)),fifth(o,ls,m,limit)) : {_ == out : S.Value}
  %Equal.sym(W.Slot,W.get(ls,3n),row,p3) : {base(o,ls,m,limit,_) == out : S.Value}
  %Equal.sym(S.Value,base(o,ls,m,limit,row),S.choose(S.bit(stop),S.Fault{},address(o,ls,m,limit,W.get(ls,3n))),sixth(o,ls,m,limit)) : {_ == out : S.Value}
  %Equal.sym(W.Slot,W.get(ls,3n),row,q3) : {S.choose(S.bit(stop),S.Fault{},address(o,ls,m,limit,_)) == out : S.Value}
  %Equal.sym(S.Value,address(o,ls,m,limit,row),Q.load(0n,order(o),entered(o,ls,m,limit,W.shared(ls))),seventh(o,ls,m,limit)) :
    {S.choose(S.bit(stop),S.Fault{},_) == out : S.Value}
  %Equal.sym(W.Locals,W.shared(ls),O.image(o),ps) : {S.choose(S.bit(stop),S.Fault{},Q.load(0n,order(o),entered(o,ls,m,limit,_))) == out : S.Value}
  %Equal.sym(S.Value,entered(o,ls,m,limit,O.image(o)),flow,eighth(o,ls,m,limit)) : {S.choose(S.bit(stop),S.Fault{},Q.load(0n,order(o),_)) == out : S.Value}
  %Equal.sym(S.Value,flow,O.path(o,child(o)),replied(o,ls,m,ok)) : {S.choose(S.bit(stop),S.Fault{},Q.load(0n,order(o),_)) == out : S.Value}
  loaded(order(o),O.path(o,child(o)))
