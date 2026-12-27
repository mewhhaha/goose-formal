import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./FlatScanBudget.bend as B
import ./FlatScanEntry.bend as E
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TailRule.bend as K
import ./Target.bend as T
import ./Wasm.bend as W

# Keep the rest of the caller out of the signed cursor test. Split at
# an instruction boundary even if the body contains nested blocks.
def rebuilt(+k: Nat,+c: W.Code) -> W.Code:
  J.emit(J.prefix(A.take(k,c,W.End{})),A.after(k,c))

def head(+x: J.Item,+a: W.Code,+b: W.Code,same: {a == b : W.Code}) ->
  {J.first(x,a) == J.first(x,b) : W.Code}:
  %same : {J.first(x,a) == J.first(x,_) : W.Code}
  {==}

def restore(+k: Nat,+c: W.Code) -> {rebuilt(k,c) == c : W.Code}:
  match k c:
    case 0n _: {==}
    case 1n+n W.End{}: {==}
    case 1n+ +n W.Step{+i,+t}: head(J.PlainOp{i},rebuilt(n,t),t,restore(n,t))
    case 1n+ +n W.Block{+b,+t}: head(J.EnterBlock{b},rebuilt(n,t),t,restore(n,t))
    case 1n+ +n W.Loop{+b,+t}: head(J.EnterLoop{b},rebuilt(n,t),t,restore(n,t))
    case 1n+ +n W.Call{+i,+a,+b,+t}: head(J.DirectCall{i,a,b},rebuilt(n,t),t,restore(n,t))
    case 1n+ +n W.If32{+a,+b,+t}: head(J.EnterIf32{a,b},rebuilt(n,t),t,restore(n,t))
    case 1n+ +n W.If64{+a,+b,+t}: head(J.EnterIf64{a,b},rebuilt(n,t),t,restore(n,t))
    case 1n+ +n W.IfElse{+a,+b,+t}: head(J.EnterIfElse{a,b},rebuilt(n,t),t,restore(n,t))
    case 1n+ +n W.IfVoid{+a,+t}: head(J.EnterIfVoid{a},rebuilt(n,t),t,restore(n,t))

def gate(t: W.Code) -> W.Code:
  W.Step{W.Get{5n},W.Step{W.False32{},W.Step{W.LtS32{},W.Step{W.BrIf{1n},W.Step{W.Get{0n},t}}}}}

def read(+t: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat,x: W.Slot) -> W.Flow:
  W.limited(A.after(1n,gate(t)),W.push(x,ls,W.EmptyStack{},st),m,limit)

def stopped(+t: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat,+j: Nat,
            cur: {W.get(ls,5n) == W.Full32{j} : W.Slot},
            stop: {Cmp.is_lt(Z.compare32(j,0n)) == True{} : Bool}) ->
  {F.path(W.limited(gate(t),W.Run{ls,W.EmptyStack{},st},m,limit)) == W.Jump{1n,ls,st} : W.Flow}:
  +other = W.limited(A.after(4n,gate(t)),W.Run{ls,W.EmptyStack{},st},m,limit)
  +end : W.Flow = W.Jump{1n,ls,st}
  %Equal.sym(W.Slot,W.get(ls,5n),W.Full32{j},cur) : {F.path(read(t,ls,st,m,limit,_)) == end : W.Flow}
  %Equal.sym(Bool,Cmp.is_lt(Z.compare32(j,0n)),True{},stop) :
    {F.path(W.Fork{_,end,other}) == end : W.Flow}
  {==}

# On a live cursor the selected path starts the field read with
# the input locals and memory. The five-instruction prefix also fixes
# the owner load at the head of the continuation.
def running(+t: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat,+j: Nat,
            cur: {W.get(ls,5n) == W.Full32{j} : W.Slot},
            live: {Cmp.is_lt(Z.compare32(j,0n)) == False{} : Bool}) ->
  {F.path(W.limited(gate(t),W.Run{ls,W.EmptyStack{},st},m,limit)) ==
   F.path(W.limited(A.after(4n,gate(t)),W.Run{ls,W.EmptyStack{},st},m,limit)) : W.Flow}:
  +other = W.limited(A.after(4n,gate(t)),W.Run{ls,W.EmptyStack{},st},m,limit)
  +end : W.Flow = W.Jump{1n,ls,st}
  %Equal.sym(W.Slot,W.get(ls,5n),W.Full32{j},cur) :
    {F.path(read(t,ls,st,m,limit,_)) == F.path(other) : W.Flow}
  %Equal.sym(Bool,Cmp.is_lt(Z.compare32(j,0n)),False{},live) :
    {F.path(W.Fork{_,end,other}) == F.path(other) : W.Flow}
  {==}

def advanced(+body: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat,+j: Nat,
             prefix: {A.take(5n,body,W.End{}) == gate(W.End{}) : W.Code},
             cur: {W.get(ls,5n) == W.Full32{j} : W.Slot},
             live: {Cmp.is_lt(Z.compare32(j,0n)) == False{} : Bool}) ->
  {F.path(W.limited(body,W.Run{ls,W.EmptyStack{},st},m,limit)) ==
   F.path(W.limited(A.after(4n,body),W.Run{ls,W.EmptyStack{},st},m,limit)) : W.Flow}:
  +t = A.after(5n,body)
  +start : W.Flow = W.Run{ls,W.EmptyStack{},st}
  %restore(5n,body) :
    {F.path(W.limited(_,start,m,limit)) == F.path(W.limited(A.after(4n,_),start,m,limit)) : W.Flow}
  %Equal.sym(W.Code,A.take(5n,body,W.End{}),gate(W.End{}),prefix) :
    {F.path(W.limited(J.emit(J.prefix(_),t),start,m,limit)) ==
     F.path(W.limited(A.after(4n,J.emit(J.prefix(_),t)),start,m,limit)) : W.Flow}
  running(t,ls,st,m,limit,j,cur,live)

def ended(+body: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat,+j: Nat,
          prefix: {A.take(5n,body,W.End{}) == gate(W.End{}) : W.Code},
          cur: {W.get(ls,5n) == W.Full32{j} : W.Slot},
          stop: {Cmp.is_lt(Z.compare32(j,0n)) == True{} : Bool}) ->
  {F.path(W.limited(body,W.Run{ls,W.EmptyStack{},st},m,limit)) == W.Jump{1n,ls,st} : W.Flow}:
  +t = A.after(5n,body)
  +start : W.Flow = W.Run{ls,W.EmptyStack{},st}
  +end : W.Flow = W.Jump{1n,ls,st}
  %restore(5n,body) : {F.path(W.limited(_,start,m,limit)) == end : W.Flow}
  %Equal.sym(W.Code,A.take(5n,body,W.End{}),gate(W.End{}),prefix) :
    {F.path(W.limited(J.emit(J.prefix(_),t),start,m,limit)) == end : W.Flow}
  stopped(t,ls,st,m,limit,j,cur,stop)

# With a negative cursor even an arbitrary local stack and state
# pass through the complete linked loop unchanged.
def negative(+n: Nat,+body: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat,+j: Nat,
             prefix: {A.take(5n,body,W.End{}) == gate(W.End{}) : W.Code},
             cur: {W.get(ls,5n) == W.Full32{j} : W.Slot},
             stop: {Cmp.is_lt(Z.compare32(j,0n)) == True{} : Bool}) ->
  {B.run(1n+n,body,ls,st,m,limit) == W.Jump{0n,ls,st} : W.Flow}:
  B.left(n,body,ls,st,m,limit,0n,ls,st,ended(body,ls,st,m,limit,j,prefix,cur,stop))

def ops(xs: K.Rows(),ys: K.Rows(),code: W.Code,target: W.Immediate,ids: List<&2,W.Immediate>,child: W.Code) -> W.Code:
  W.budgeted(A.body(B.scan(B.direct(xs,ys,code,target,ids,child))),0n,0n,[])

def complete(+xs: K.Rows(),+ys: K.Rows(),+code: W.Code,+target: W.Immediate,+ids: List<&2,W.Immediate>,+child: W.Code,
             +ls: W.Locals,+st: W.State,+m: Nat,+j: Nat,
             count: B.Bounds(xs,ys,code,target,ids,child),
             prefix: {A.take(5n,ops(xs,ys,code,target,ids,child),W.End{}) == gate(W.End{}) : W.Code},
             cur: {W.get(ls,5n) == W.Full32{j} : W.Slot},
             stop: {Cmp.is_lt(Z.compare32(j,0n)) == True{} : Bool}) ->
  {F.path(W.limited(B.scan(E.attach(xs,ys,code,target,ids,child)),W.Run{ls,W.EmptyStack{},st},m,1n+S.rows(xs))) ==
   W.Jump{0n,ls,st} : W.Flow}:
  +body = ops(xs,ys,code,target,ids,child)
  +c = B.scan(E.attach(xs,ys,code,target,ids,child))
  +limit : Nat = 1n+S.rows(xs)
  %Equal.sym(W.Code,c,W.restarts(limit,body),count) :
    {F.path(W.limited(_,W.Run{ls,W.EmptyStack{},st},m,limit)) == W.Jump{0n,ls,st} : W.Flow}
  negative(S.rows(xs),body,ls,st,m,limit,j,prefix,cur,stop)

def actual(+xs: K.Rows(),+ys: K.Rows(),+child: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,+j: Nat,
           cur: {W.get(ls,5n) == W.Full32{j} : W.Slot},
           stop: {Cmp.is_lt(Z.compare32(j,0n)) == True{} : Bool}) ->
  {F.path(W.limited(B.scan(E.attach(xs,ys,T.code(),T.target2816(),T.queries(),child)),
     W.Run{ls,W.EmptyStack{},st},m,1n+S.rows(xs))) == W.Jump{0n,ls,st} : W.Flow}:
  complete(xs,ys,T.code(),T.target2816(),T.queries(),child,ls,st,m,j,B.actual(xs,ys,child),{==},cur,stop)
