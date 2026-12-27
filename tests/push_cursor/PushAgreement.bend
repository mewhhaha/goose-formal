import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./PushGuard.bend as H
import ./PushStep.bend as P
import ./PushSource.bend as R

# Interpret a Boolean source answer at the same two exits as br_if.
def select(test: S.Value,pass: P.View,skip: P.View) -> P.View:
  match test:
    case S.Good{S.Bit{True{}}}: pass
    case S.Good{S.Bit{False{}}}: skip
    case _: P.Fault{}

def last(+builtin: Bool,+push: Bool,+first: Bool,+pass: P.View,+skip: P.View,+p: S.Policy) ->
  {Bool.pick(P.View,builtin,Bool.pick(P.View,push,Bool.pick(P.View,Bool.not(first),skip,pass),skip),skip) ==
   select(R.both(R.both(S.bit(builtin),S.bit(push),p),S.bit(first),p),pass,skip) : P.View}:
  match builtin push first:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

# The symbol can be outside the symbols table. Its reads must fault only
# after the node kind and nonnegative symbol tests have both succeeded.
def flags(ok: Bool,x: Nat,+p: S.Policy) -> S.Value:
  S.binary(S.Ne{},p,S.binary(S.BitAnd{64n},p,S.within(ok,S.word(x)),S.word(64n)),S.word(0n))

def symbol(+kind: Bool,+sym: Bool,+inside: Cmp,+bits: Nat,+index: Nat,+first: Bool,
           +pass: P.View,+skip: P.View,+p: S.Policy) ->
  {Bool.pick(P.View,kind,Bool.pick(P.View,sym,
    H.valid(inside,Bool.pick(P.View,H.flag(bits),H.valid(inside,Bool.pick(P.View,Nat.is_eq(index,24n),
      Bool.pick(P.View,Bool.not(first),skip,pass),skip)),skip)),skip),skip) ==
   select(R.both(R.both(R.both(R.both(S.bit(kind),S.bit(sym),p),
      flags(Cmp.is_lt(inside),bits,p),p),
      S.binary(S.Eq{},p,S.within(Cmp.is_lt(inside),S.word(index)),S.word(24n)),p),S.bit(first),p),
      pass,skip) : P.View}:
  match kind sym inside:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}
    case True{} True{} LT{}: last(H.flag(bits),Nat.is_eq(index,24n),first,pass,skip,p)

def read(ok: Bool,r: List<&2,Nat>,k: Nat) -> S.Value:
  S.within(ok,S.word(S.cell(r,k)))

def source(start: Bool,+valid: Bool,+r: List<&2,Nat>,+ys: P.Rows(),+p: S.Policy) -> S.Value:
  +sym = read(valid,r,11n)
  +mask = S.binary(S.BitAnd{64n},p,R.cell(ys,sym,5n),S.word(64n))
  R.both(R.both(R.both(R.both(R.both(S.bit(start),R.eq(read(valid,r,2n),20n,p),p),R.ge(sym,p),p),
    S.binary(S.Ne{},p,mask,S.word(0n)),p),S.binary(S.Eq{},p,R.cell(ys,sym,9n),S.word(24n)),p),
    R.ge(read(valid,r,4n),p),p)

def node(+start: Bool,+n: Cmp,+r: List<&2,Nat>,+ys: P.Rows(),+pass: P.View,+skip: P.View,+p: S.Policy) ->
  {H.machine(start,n,r,ys,pass,skip) ==
   select(source(start,Cmp.is_lt(n),r,ys,p),pass,skip) : P.View}:
  match start n:
    case False{} _: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}
    case True{} LT{}:
      +s = S.cell(r,11n)
      +y = P.row(ys,s)
      symbol(Nat.is_eq(S.link(True{},S.cell(r,2n)),20n),H.positive(s),Nat.cmp(S.link(True{},s),S.rows(ys)),
        S.cell(y,5n),S.cell(y,9n),H.positive(S.cell(r,4n)),pass,skip,p)

def agrees(+h: P.ABI,+xs: P.Rows(),+ys: P.Rows(),+st: Nat,+call: Nat,+ls: W.Locals,+m: Nat,+p: S.Policy) ->
  {P.view(W.iteration(H.tests(),H.locals(P.owner(h,xs,ys),st,call,ls),P.state(h),m)) ==
   select(R.test(xs,ys,S.word(call),p),H.active(h,P.owner(h,xs,ys),st,call),H.skipped(h,P.owner(h,xs,ys),st)) : P.View}:
  +owner = P.owner(h,xs,ys)
  +pass = H.active(h,owner,st,call)
  +skip = H.skipped(h,owner,st)
  Equal.trans(P.View,P.view(W.iteration(H.tests(),H.locals(owner,st,call,ls),P.state(h),m)),
    H.check(h,xs,ys,st,call),select(R.test(xs,ys,S.word(call),p),pass,skip),H.guard(h,xs,ys,st,call,ls,m),
    node(H.positive(call),Nat.cmp(S.link(True{},call),S.rows(xs)),P.row(xs,call),ys,pass,skip,p))

def assign(value: S.Value,p: W.Slot,s: W.Slot,state: W.State) -> P.View:
  match value:
    case S.Good{S.Word{i}}: P.Selected{p,s,W.Full32{i},state}
    case _: P.Fault{}

def branch(+b: Bool,+keep: P.View,+left: P.View) ->
  {Bool.pick(P.View,Bool.not(b),keep,left) == select(S.bit(b),left,keep) : P.View}:
  match b:
    case False{}: {==}
    case True{}: {==}

# Equality of the actual copy and the checked source choice, including
# termination at a negative cursor and failed reads at a bad index.
def copy_case(+sign: Cmp,+inside: Cmp,+r: List<&2,Nat>,+p: W.Slot,+s: W.Slot,+state: W.State,+mode: S.Policy) ->
  {Bool.pick(P.View,Cmp.is_lt(sign),P.Exhausted{},
    H.valid(inside,Bool.pick(P.View,Bool.not(Nat.is_eq(S.link(True{},S.cell(r,2n)),37n)),
      P.Selected{p,s,s,state},Bool.pick(P.View,Cmp.is_lt(inside),
        P.Selected{p,s,W.Full32{S.cell(r,7n)},state},P.Fault{})))) ==
   select(S.bit(Cmp.is_ge(sign)),select(R.eq(read(Cmp.is_lt(inside),r,2n),37n,mode),
     assign(read(Cmp.is_lt(inside),r,7n),p,s,state),P.Selected{p,s,s,state}),P.Exhausted{}) : P.View}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}
    case EQ{} LT{}: branch(Nat.is_eq(S.link(True{},S.cell(r,2n)),37n),
      P.Selected{p,s,s,state},P.Selected{p,s,W.Full32{S.cell(r,7n)},state})
    case GT{} LT{}: branch(Nat.is_eq(S.link(True{},S.cell(r,2n)),37n),
      P.Selected{p,s,s,state},P.Selected{p,s,W.Full32{S.cell(r,7n)},state})

def choice(+h: P.ABI,+xs: P.Rows(),ys: P.Rows(),+st: Nat,+mode: S.Policy) -> P.View:
  +p = P.owner(h,xs,ys)
  +s = S.word(st)
  select(R.ge(s,mode),select(R.eq(R.cell(xs,s,2n),37n,mode),
    assign(R.cell(xs,s,7n),p,W.Full32{st},P.state(h)),H.active(h,p,st,st)),P.Exhausted{})

def copied(+h: P.ABI,+xs: P.Rows(),+ys: P.Rows(),+st: Nat,+ls: W.Locals,+m: Nat,+mode: S.Policy) ->
  {P.view(W.iteration(P.select(),P.regs(P.owner(h,xs,ys),st,ls),P.state(h),m)) ==
   choice(h,xs,ys,st,mode) : P.View}:
  +p = P.owner(h,xs,ys)
  Equal.trans(P.View,P.view(W.iteration(P.select(),P.regs(p,st,ls),P.state(h),m)),
    P.choose(h,xs,ys,st),choice(h,xs,ys,st,mode),P.copy(h,xs,ys,st,ls,m),
    copy_case(Z.compare32(st,0n),Nat.cmp(S.link(True{},st),S.rows(xs)),P.row(xs,st),p,W.Full32{st},P.state(h),mode))

def resume(next: S.Value,p: W.Slot,state: W.State) -> P.View:
  match next:
    case S.Good{S.Word{i}}: P.More{p,W.Full32{i},state}
    case _: P.Fault{}

def resumed(+c: Cmp,+i: Nat,+p: W.Slot,+state: W.State) ->
  {H.valid(c,P.More{p,W.Full32{i},state}) == resume(S.within(Cmp.is_lt(c),S.word(i)),p,state) : P.View}:
  match c:
    case LT{}: {==}
    case GT{}: {==}
    case EQ{}: {==}

# The arbitrary locals include call. The continuation can observe the
# next statement and all scratch bytes, even after a receiver rejection.
def advanced(+h: P.ABI,+xs: P.Rows(),+ys: P.Rows(),+st: Nat,+ls: W.Locals,+m: Nat) ->
  {P.view(W.iteration(P.advance(),P.regs(P.owner(h,xs,ys),st,ls),P.state(h),m)) ==
   resume(R.cell(xs,S.word(st),6n),P.owner(h,xs,ys),P.state(h)) : P.View}:
  +p = P.owner(h,xs,ys)
  +i = S.link(True{},st)
  +next = S.cell(P.row(xs,st),6n)
  Equal.trans(P.View,P.view(W.iteration(P.advance(),P.regs(p,st,ls),P.state(h),m)),
    P.checked(i,S.rows(xs),P.More{p,W.Full32{next},P.state(h)}),
    resume(R.cell(xs,S.word(st),6n),p,P.state(h)),P.next(h,xs,ys,st,ls,m),
    resumed(Nat.cmp(i,S.rows(xs)),next,p,P.state(h)))

# A successful kind read establishes that the left field is in bounds
# too. Keep the two guard outcomes independent until the kind is known.
def decide(+sign: Cmp,+inside: Cmp,+kind: Nat,+direct: P.View,+child: P.View,+mode: S.Policy) ->
  {H.decision(sign,inside,kind,direct,child) ==
   select(S.bit(Cmp.is_ge(sign)),select(R.eq(S.within(Cmp.is_lt(inside),S.word(kind)),37n,mode),
     child,direct),P.Exhausted{}) : P.View}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}
    case EQ{} LT{}: branch(Nat.is_eq(S.link(True{},kind),37n),direct,child)
    case GT{} LT{}: branch(Nat.is_eq(S.link(True{},kind),37n),direct,child)

def selected(+h: P.ABI,+xs: P.Rows(),+ys: P.Rows(),+st: Nat,+call: Nat,p: S.Policy) -> P.View:
  +owner = P.owner(h,xs,ys)
  select(R.test(xs,ys,S.word(call),p),H.active(h,owner,st,call),H.skipped(h,owner,st))

def tested(+h: P.ABI,+xs: P.Rows(),+ys: P.Rows(),+st: Nat,+call: Nat,+mode: S.Policy) ->
  {H.check(h,xs,ys,st,call) == selected(h,xs,ys,st,call,mode) : P.View}:
  +p = P.owner(h,xs,ys)
  node(H.positive(call),Nat.cmp(S.link(True{},call),S.rows(xs)),P.row(xs,call),ys,
    H.active(h,p,st,call),H.skipped(h,p,st),mode)

def prefix(+h: P.ABI,+xs: P.Rows(),+ys: P.Rows(),+st: Nat,+ls: W.Locals,+m: Nat,+mode: S.Policy) ->
  {P.view(W.iteration(H.prefix(),P.regs(P.owner(h,xs,ys),st,ls),P.state(h),m)) ==
   select(R.ge(S.word(st),mode),select(R.eq(R.cell(xs,S.word(st),2n),37n,mode),
     selected(h,xs,ys,st,S.cell(P.row(xs,st),7n),mode),selected(h,xs,ys,st,st,mode)),P.Exhausted{}) : P.View}:
  +kind = S.cell(P.row(xs,st),2n)
  +call = S.cell(P.row(xs,st),7n)
  +sign = Z.compare32(st,0n)
  +inside = Nat.cmp(S.link(True{},st),S.rows(xs))
  +direct = H.check(h,xs,ys,st,st)
  +child = H.check(h,xs,ys,st,call)
  +run = P.view(W.iteration(H.prefix(),P.regs(P.owner(h,xs,ys),st,ls),P.state(h),m))
  +ok = R.ge(S.word(st),mode)
  +wrap = R.eq(R.cell(xs,S.word(st),2n),37n,mode)
  %tested(h,xs,ys,st,st,mode) :
    {run == select(ok,select(wrap,selected(h,xs,ys,st,call,mode),_),P.Exhausted{}) : P.View}
  %tested(h,xs,ys,st,call,mode) :
    {run == select(ok,select(wrap,_,direct),P.Exhausted{}) : P.View}
  Equal.trans(P.View,run,H.decision(sign,inside,kind,direct,child),
    select(ok,select(wrap,child,direct),P.Exhausted{}),H.path(h,xs,ys,st,ls,m),decide(sign,inside,kind,direct,child,mode))
