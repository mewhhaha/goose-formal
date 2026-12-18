import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Model.bend as M
import ./Wasm.bend as W
import ./Target.bend as Target
import ./Hash.bend as H
import ./Backedge.bend as Edge
import ./Iteration.bend as I
import ./KeyHash.bend as K
import ./KeySource.bend as Src
import ./KeyValue.bend as V
import ./Window.bend as Win
import ./WindowMachine.bend as WM

# The inline hash in token_ident_key walks a subview. The checked
# packed length bounds the loop. The load checks the backing array.
def ops() -> W.Code:
  Edge.body(Target.code())

def finish(f: W.Flow, +m: Nat) -> S.Value:
  widen : W.Code = W.Step{W.Get{9n},W.Step{W.Extend32{},W.Step{W.Set{3n},
    W.Step{W.Get{8n},W.Step{W.RestoreAliases{},W.Step{W.Br{0n},W.End{}}}}}}}
  mask : W.Code = W.Step{W.Get{3n},W.Step{W.Boundary64{False{},31n},
    W.Step{W.And64{},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}}}
  done : W.Code = W.Step{W.Get{7n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  W.observe(W.exec(done,W.leave(W.exec(mask,W.leave(W.exec(widen,W.leave(f),m)),m)),m))

def ready(+a: Win.Range, +p: Nat, i: Nat, h: List<&2,Bool>, +ls: W.Locals) -> W.Locals:
  W.SetAt{10n,WM.base(p,a),W.SetAt{9n,W.Pattern{h},W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,W.Saved{},
    W.SetAt{6n,W.Length{Win.size(a)},W.SetAt{5n,W.Index{i,Win.size(a)},W.SetAt{4n,WM.slot(p,a),
    W.SetAt{3n,W.get(ls,3n),W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,W.get(ls,0n),ls}}}}}}}}}}}

def attempt(a: Win.Range, p: Nat, +m: Nat, i: Nat, h: List<&2,Bool>, ls: W.Locals, n: Nat) -> S.Value:
  finish(I.run(n,ops(),ready(a,p,i,h,ls),m),m)

def pass(+order: Cmp, physical: Bool, h: List<&2,Bool>, next: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.word(B.low(31n,B.value(h))),S.choose(S.bit(physical),
    S.choose(S.bit(Cmp.is_lt(order)),next,S.Fault{}),S.Fault{}))

def one(+a: Win.Range, +i: Nat, h: List<&2,Bool>, next: S.Value) -> S.Value:
  pass(Nat.cmp(i,Win.size(a)),WM.physical(a,i),h,next)

def stop(+a: Win.Range, p: Nat, m: Nat, +i: Nat, +h: List<&2,Bool>, ls: W.Locals) ->
  {attempt(a,p,m,i,h,ls,0n) == one(a,i,h,S.Fault{}) : S.Value}:
  {==}

def after(+a: Win.Range, +p: Nat, m: Nat, +i: Nat, +h: List<&2,Bool>,
          ls: W.Locals, n: Nat, +x: Nat) -> S.Value:
  +new = H.push(32n,H.prime_bits(),h,x)
  regs : W.Locals = W.SetAt{5n,W.Index{1n+i,Win.size(a)},W.SetAt{9n,W.Pattern{new},
    W.SetAt{11n,W.Small{x},ready(a,p,i,h,ls)}}}
  attempt(a,p,m,1n+i,new,regs,n)

def step(+a: Win.Range, +p: Nat, +m: Nat, +i: Nat, +h: List<&2,Bool>,
         +ls: W.Locals, +n: Nat) ->
  {attempt(a,p,m,i,h,ls,1n+n) == one(a,i,h,after(a,p,m,i,h,ls,n,WM.load(a,i))) : S.Value}:
  {==}

def answer(n: Nat, i: Nat, a: Win.Range, h: List<&2,Bool>) -> S.Value:
  S.word(B.low(31n,K.raw(n,i,a,h)))

def advance(+n: Nat, +i: Nat, +a: Win.Range, +h: List<&2,Bool>,
            read: Win.Read(n,i,a), next: @+v:Nat -> S.Value,
            tail: Win.Live(n,1n+i,a) -> {next(Win.byte(a,i)) == answer(1n+n,i,a,h) : S.Value}) ->
  {one(a,i,h,next(WM.load(a,i))) == answer(1n+n,i,a,h) : S.Value}:
  (test,bound,value,live) = read
  +out = answer(1n+n,i,a,h)
  +x = WM.load(a,i)
  %Equal.sym(Cmp,Nat.cmp(i,Win.size(a)),LT{},test) :
    {pass(_,WM.physical(a,i),h,next(x)) == out : S.Value}
  %Equal.sym(Bool,WM.physical(a,i),True{},bound) :
    {pass(LT{},_,h,next(x)) == out : S.Value}
  %Equal.sym(Nat,x,Win.byte(a,i),WM.byte(Win.data(a),Win.address(a,i))) :
    {next(_) == out : S.Value}
  tail(live)

def walk(n: Nat, +i: Nat, +a: Win.Range, +h: List<&2,Bool>, +p: Nat, +m: Nat,
         +ls: W.Locals, live: Win.Live(n,i,a)) ->
  {attempt(a,p,m,i,h,ls,n) == answer(n,i,a,h) : S.Value}:
  match n:
    case 0n:
      %Equal.sym(S.Value,attempt(a,p,m,i,h,ls,0n),one(a,i,h,S.Fault{}),stop(a,p,m,i,h,ls)) :
        {_ == answer(0n,i,a,h) : S.Value}
      %Equal.sym(Cmp,Nat.cmp(i,Win.size(a)),EQ{},WM.done(i,a,live)) :
        {pass(_,WM.physical(a,i),h,S.Fault{}) == answer(0n,i,a,h) : S.Value}
      {==}
    case 1n+ +k:
      +x = Win.byte(a,i)
      +new = H.push(32n,H.prime_bits(),h,x)
      regs : W.Locals = W.SetAt{5n,W.Index{1n+i,Win.size(a)},W.SetAt{9n,W.Pattern{new},
        W.SetAt{11n,W.Small{x},ready(a,p,i,h,ls)}}}
      %Equal.sym(S.Value,attempt(a,p,m,i,h,ls,1n+k),
        one(a,i,h,after(a,p,m,i,h,ls,k,WM.load(a,i))),step(a,p,m,i,h,ls,k)) :
        {_ == answer(1n+k,i,a,h) : S.Value}
      advance(k,i,a,h,Win.read(k,i,a,live),+v => after(a,p,m,i,h,ls,k,v),
        u => walk(k,1n+i,a,new,p,m,regs,u))

def first(+a: Win.Range, +p: Nat, +m: Nat, ls: W.Locals) -> S.Value:
  finish(W.exec(W.End{},I.run(Win.size(a),ops(),ready(a,p,0n,H.seed_bits(),ls),m),m),m)

def run(+a: Win.Range, +p: Nat, +m: Nat, +ls: W.Locals, valid: Win.Valid(a)) ->
  {first(a,p,m,ls) == Src.masked(M.callee0(Win.view(a))) : S.Value}:
  +n = Win.size(a)
  +h = H.seed_bits()
  %Equal.sym(W.Flow,W.exec(W.End{},I.run(n,ops(),ready(a,p,0n,h,ls),m),m),
      I.run(n,ops(),ready(a,p,0n,h,ls),m),I.ended(I.run(n,ops(),ready(a,p,0n,h,ls),m),m)) :
    {finish(_,m) == Src.masked(M.callee0(Win.view(a))) : S.Value}
    Win.again(Nat.is_le(Nat.add(Win.offset(a),Win.size(a)),S.count(Win.data(a))),
      {attempt(a,p,m,0n,h,ls,n) == Src.masked(M.callee0(Win.view(a))) : S.Value},valid,
      u => v => Equal.trans(S.Value,attempt(a,p,m,0n,h,ls,n),answer(n,0n,a,h),
        Src.masked(M.callee0(Win.view(a))),walk(n,0n,a,h,p,m,ls,({==},u)),
        Equal.sym(S.Value,Src.masked(M.callee0(Win.view(a))),answer(n,0n,a,h),V.hash(a,v))))
