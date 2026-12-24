import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./Query.bend as Q
import ./IndexKey.bend as K
import ./ArrayPathMachine.bend as P
import ./LenTargetWorld.bend as O
import ./Target.bend as T

# The function is one block with four parts. A negative node leaves the
# first part. The second and third part test for a call and for a member,
# and each ends in a call of the array path query. The last part clears
# the path.
def body(code: W.Code) -> W.Code:
  match code:
    case W.Block{b,_}: b
    case _: W.End{}


def part(+code: W.Code) -> W.Code:
  match code:
    case W.Block{W.Step{W.Get{8n},a},tail}: W.Block{W.Step{W.Get{8n},a},tail}
    case W.Block{_,tail}: part(tail)
    case W.Step{_,tail}: part(tail)
    case W.Call{_,_,_,tail}: part(tail)
    case W.IfVoid{_,tail}: part(tail)
    case W.If64{_,_,tail}: part(tail)
    case _: W.End{}

def next(code: W.Code) -> W.Code:
  match code:
    case W.Block{_,tail}: tail
    case _: W.End{}

def member() -> W.Code:
  next(part(body(T.code())))

def failure() -> W.Code:
  next(member())

def run(+code: W.Code, f: W.Flow, +m: Nat, +limit: Nat) -> W.Flow:
  W.limited_in(code,f,m,limit,W.scratch())

def finish(f: W.Flow, m: Nat, limit: Nat) -> S.Value:
  W.observe_answer(run(next(T.code()),W.leave(f),m,limit))

# What the remaining parts return from the locals ls.
def rest(+o: O.World, ls: W.Locals, +m: Nat, +limit: Nat) -> S.Value:
  finish(run(member(),W.Run{ls,W.EmptyStack{},O.state(o)},m,limit),m,limit)

# A query returns to the caller, which keeps the flag in local 4 and
# leaves two blocks.
def returned(+tail: W.Code, f: W.Flow, y: W.Locals, +m: Nat, +limit: Nat) -> S.Value:
  +set : W.Code = W.Step{W.Set{4n},W.Step{W.Br{1n},W.End{}}}
  finish(run(tail,W.leave(run(set,W.resume(f,y),m,limit)),m,limit),m,limit)

# The registers after the kind and symbol of the node are loaded.
def loaded(+o: O.World) -> W.Locals:
  +h = O.head(o)
  +t = O.rows(o)
  W.SetAt{9n,W.Full32{O.cell(o,11n)},W.SetAt{13n,W.Long{O.node(o)},W.SetAt{12n,t,W.SetAt{9n,h,
    W.SetAt{8n,W.Full32{O.cell(o,2n)},W.SetAt{12n,t,W.SetAt{8n,h,O.locals(o)}}}}}}}

def symbol(+o: O.World, ls: W.Locals) -> W.Locals:
  +h = O.symbol_head(O.program(o))
  W.SetAt{13n,W.Long{D.wide(O.cell(o,11n))},W.SetAt{12n,P.table(h),W.SetAt{10n,h,ls}}}

def argument(+o: O.World, ls: W.Locals) -> W.Locals:
  W.SetAt{13n,W.Long{O.node(o)},W.SetAt{12n,O.rows(o),W.SetAt{10n,O.head(o),ls}}}

def second(+o: O.World, ls: W.Locals) -> W.Locals:
  +h = O.head(o)
  +t = O.rows(o)
  W.SetAt{13n,W.Long{D.wide(O.cell(o,4n))},W.SetAt{14n,W.Long{O.node(o)},W.SetAt{13n,t,W.SetAt{10n,h,W.SetAt{12n,t,W.SetAt{10n,h,ls}}}}}}

# The temporaries differ where the first five tests can fail.
type Spot is Data:
  Shape{}
  Flags{}
  Index{}
  First{}
  Only{}

def left(s: Spot, +o: O.World) -> W.Locals:
  match s:
    case Shape{}: loaded(o)
    case Flags{}: symbol(o,loaded(o))
    case Index{}: symbol(o,symbol(o,loaded(o)))
    case First{}: argument(o,symbol(o,symbol(o,loaded(o))))
    case Only{}: second(o,argument(o,symbol(o,symbol(o,loaded(o)))))

def call(+o: O.World, +hit: S.Value, +kind: S.Value, +plain: S.Value, +other: S.Value, +none: S.Value, +more: S.Value) -> S.Value:
  +xs = O.nodes(o)
  +zs = O.symbols(o)
  +order = Nat.cmp(O.node(o),S.rows(xs))
  +sym = Nat.cmp(D.wide(O.cell(o,11n)),S.rows(zs))
  +arg = D.wide(O.cell(o,4n))
  alone = Q.load(1n,Nat.cmp(arg,S.rows(xs)),S.choose(S.bit(Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,arg,6n),0n)))),more,Q.load(0n,order,hit)))
  first = Q.load(0n,order,S.choose(S.bit(Cmp.is_ge(Z.compare32(O.cell(o,4n),0n))),Q.load(0n,order,alone),none))
  index = Q.load(1n,sym,S.choose(S.bit(Nat.is_eq(O.flag(o,9n),21n)),first,other))
  flags = Q.load(1n,sym,S.choose(S.bit(Bool.not(K.clear(64n,O.flag(o,5n),64n))),index,plain))
  S.choose(S.bit(Nat.is_eq(D.wide(O.cell(o,2n)),20n)),S.choose(S.bit(Cmp.is_ge(Z.compare32(O.cell(o,11n),0n))),flags,kind),kind)

def entry(+o: O.World, +m: Nat, +limit: Nat) ->
  {W.answer_in(T.code(),O.locals(o),m,limit) ==
   S.choose(S.bit(Cmp.is_ge(Z.compare(O.node(o),0n))),Q.load(1n,Nat.cmp(O.node(o),S.rows(O.nodes(o))),Q.load(0n,Nat.cmp(O.node(o),S.rows(O.nodes(o))),
     call(o,returned(member(),O.flow(o,D.wide(O.cell(o,4n)),m,limit),argument(o,left(Only{},o)),m,limit),rest(o,left(Shape{},o),m,limit),rest(o,left(Flags{},o),m,limit),rest(o,left(Index{},o),m,limit),rest(o,left(First{},o),m,limit),rest(o,left(Only{},o),m,limit)))),O.miss(o)) : S.Value}:
  match o:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: {==}
