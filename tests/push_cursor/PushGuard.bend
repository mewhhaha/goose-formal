import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./PushStep.bend as P

# Split the guard just after br_if. Its zero-depth jump leads to
# advance(), normal completion enters the inlined receiver.
def branch() -> W.Code:
  A.block(7n,P.body())

def tests() -> W.Code:
  A.take(10n,branch(),W.End{})

def joined() ->
  {A.take(7n,P.body(),W.Block{A.take(10n,branch(),A.after(10n,branch())),P.advance()}) ==
   P.body() : W.Code}:
  {==}

def active(h: P.ABI,p: W.Slot,st: Nat,call: Nat) -> P.View:
  P.Selected{p,W.Full32{st},W.Full32{call},P.state(h)}

def skipped(h: P.ABI,p: W.Slot,st: Nat) -> P.View:
  P.More{p,W.Full32{st},P.state(h)}

def valid(+c: Cmp,v: P.View) -> P.View:
  Bool.pick(P.View,Cmp.is_ge(c),P.Fault{},Bool.pick(P.View,Cmp.is_lt(c),v,P.Fault{}))

def flag(x: Nat) -> Bool:
  Nat.is_ne(B.masked(64n,x,64n),0n)

def positive(x: Nat) -> Bool:
  Cmp.is_ge(Z.compare32(x,0n))

def machine(start: Bool,+n: Cmp,+r: List<&2,Nat>,+ys: P.Rows(),pass: P.View,+skip: P.View) -> P.View:
  +s = S.cell(r,11n)
  +y = P.row(ys,s)
  +inside = Nat.cmp(S.link(True{},s),S.rows(ys))
  +hit = Bool.pick(P.View,Bool.not(positive(S.cell(r,4n))),skip,pass)
  +index = Bool.pick(P.View,Nat.is_eq(S.cell(y,9n),24n),valid(n,hit),skip)
  +builtin = Bool.pick(P.View,flag(S.cell(y,5n)),valid(n,valid(inside,index)),skip)
  +sym = Bool.pick(P.View,positive(s),valid(n,valid(inside,builtin)),skip)
  +kind = Bool.pick(P.View,Nat.is_eq(S.link(True{},S.cell(r,2n)),20n),valid(n,sym),skip)
  Bool.pick(P.View,start,valid(n,kind),skip)

def check(+h: P.ABI,+xs: P.Rows(),+ys: P.Rows(),+st: Nat,+call: Nat) -> P.View:
  +p = P.owner(h,xs,ys)
  machine(positive(call),Nat.cmp(S.link(True{},call),S.rows(xs)),P.row(xs,call),ys,
    active(h,p,st,call),skipped(h,p,st))

def locals(p: W.Slot,st: Nat,call: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{15n,W.Full32{call},P.regs(p,st,ls)}

def guard(+h: P.ABI,+xs: P.Rows(),+ys: P.Rows(),+st: Nat,+call: Nat,+ls: W.Locals,+m: Nat) ->
  {P.view(W.iteration(tests(),locals(P.owner(h,xs,ys),st,call,ls),P.state(h),m)) ==
   check(h,xs,ys,st,call) : P.View}:
  {==}

# Follow the successful path through the argument copy, up to the block
# with the inlined dereference loop. The alias save reuses the call slot.
def argument() -> W.Code:
  A.take(47n,A.after(10n,branch()),W.End{})

def ready(f: W.Flow) -> P.View:
  match f:
    case W.Fork{b,x,y}: Bool.pick(P.View,b,ready(x),ready(y))
    case W.Trap{}: P.Fault{}
    case W.Run{W.SetAt{15n,W.Flag{False{}},+ls},W.EmptyStack{},s}:
      P.Selected{W.get(ls,16n),W.get(ls,14n),W.get(ls,6n),s}
    case _: P.Bad{}

def copied(+h: P.ABI,+xs: P.Rows(),+ys: P.Rows(),+st: Nat,+call: Nat,+ls: W.Locals,+m: Nat) ->
  {ready(W.iteration(argument(),locals(P.owner(h,xs,ys),st,call,ls),P.state(h),m)) ==
   P.checked(S.link(True{},call),S.rows(xs),
     P.Selected{P.owner(h,xs,ys),W.Full32{st},W.Long{S.link(True{},S.cell(P.row(xs,call),4n))},P.state(h)}) : P.View}:
  {==}

# Run assignment and guard together, stopping inside the guard block
# before its label absorbs the skip. No registers are reset in between.
def prefix() -> W.Code:
  A.take(7n,P.body(),tests())

def decision(+sign: Cmp,+inside: Cmp,kind: Nat,direct: P.View,child: P.View) -> P.View:
  Bool.pick(P.View,Cmp.is_lt(sign),P.Exhausted{},
    valid(inside,Bool.pick(P.View,Bool.not(Nat.is_eq(S.link(True{},kind),37n)),direct,
      Bool.pick(P.View,Cmp.is_lt(inside),child,P.Fault{}))))

def path(+h: P.ABI,+xs: P.Rows(),+ys: P.Rows(),+st: Nat,+ls: W.Locals,+m: Nat) ->
  {P.view(W.iteration(prefix(),P.regs(P.owner(h,xs,ys),st,ls),P.state(h),m)) ==
   decision(Z.compare32(st,0n),Nat.cmp(S.link(True{},st),S.rows(xs)),S.cell(P.row(xs,st),2n),
     check(h,xs,ys,st,st),check(h,xs,ys,st,S.cell(P.row(xs,st),7n))) : P.View}:
  {==}

# Include the receiver, array fill and recursive call site. A callee
# has its own locals. No set or tee in either arm writes st or Program.
def before_next() -> W.Code:
  A.take(8n,P.body(),W.End{})

def cursor() -> {W.sets_local(14n,before_next()) == False{} : Bool}:
  {==}

def program() -> {W.sets_local(0n,before_next()) == False{} : Bool}:
  {==}

# Erase every local that any of those instructions could have assigned.
# The actual backedge still reads the statement, with an arbitrary image
# of scratch bytes. This makes no claim that the recursive call returns.
def erased(+h: P.ABI,+xs: P.Rows(),+ys: P.Rows(),+st: Nat,+ls: W.Locals,+m: Nat) ->
  {P.view(W.iteration(P.advance(),W.forgotten(before_next(),P.regs(P.owner(h,xs,ys),st,ls)),P.state(h),m)) ==
   P.view(W.iteration(P.advance(),P.regs(P.owner(h,xs,ys),st,ls),P.state(h),m)) : P.View}:
  {==}
