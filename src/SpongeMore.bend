import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeRun.bend as R
import ./SpongeText.bend as T
import ./Wasm.bend as W

# A sponge that succeeds with checked numbers gives the same record with
# wrapping numbers, and with more trips for its loops.
def Gives(+v: S.Value, +x: S.Atom) -> Data:
  {v == S.Good{x} : S.Value}

def Kept(+a: S.Value, +b: S.Value, +x: S.Atom) -> Type:
  @e:Gives(a,x) -> Gives(b,x)

def Real(v: S.Value) -> Type:
  match v:
    case S.Fault{}: Empty
    case S.Good{x}: Unit

def faulty(+x: S.Atom, e: Gives(S.Fault{},x)) -> Real(S.Fault{}):
  %Equal.sym(S.Value,S.Fault{},S.Good{x},e) : Real(_)
  Unit{}

def void(-A: Type, none: Empty) -> A:
  match none:

def absurd(-A: Type, +x: S.Atom, e: Gives(S.Fault{},x)) -> A:
  void(A,faulty(x,e))

def guarded(h: Bool, +a: S.Value, +b: S.Value, +x: S.Atom, ih: Kept(a,b,x), e: Gives(S.choose(S.bit(h),a,S.Fault{}),x)) ->
  Gives(S.choose(S.bit(h),b,S.Fault{}),x):
  match h:
    case True{}: ih(e)
    case False{}: absurd(Gives(S.Fault{},x),x,e)

def free(h: Bool, +a: S.Value, +b: S.Value, +x: S.Atom, ih: Kept(a,b,x), e: Gives(S.choose(S.bit(h),a,S.Fault{}),x)) ->
  Gives(b,x):
  match h:
    case True{}: ih(e)
    case False{}: absurd(Gives(b,x),x,e)

def either(h: Bool, +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value, +x: S.Atom, left: Kept(a,b,x), right: Kept(c,d,x),
           e: Gives(S.choose(S.bit(h),a,c),x)) -> Gives(S.choose(S.bit(h),b,d),x):
  match h:
    case True{}: left(e)
    case False{}: right(e)

def tail(k: Nat, +more: Nat, +m: Nat, +xs: List<&2,Nat>, +s: T.Sponge, +at: Nat, +word: Nat, +shift: Nat, +x: S.Atom) ->
  Kept(R.tail(k,S.Exact{},xs,s,at,word,shift),R.tail(Nat.add(k,more),S.Modulo{m},xs,s,at,word,shift),x):
  match k:
    case 0n: e => absurd(Gives(R.tail(more,S.Modulo{m},xs,s,at,word,shift),x),x,e)
    case 1n+ +n:
      +to = S.sum(64n,at,1n)
      +put = R.place(B.low(6n,shift),word,W.byte(xs,at))
      +by = S.sum(64n,shift,8n)
      +a = R.tail(n,S.Exact{},xs,s,to,put,by)
      +b = R.tail(Nat.add(n,more),S.Modulo{m},xs,s,to,put,by)
      +ok = R.fits(S.Exact{},at,1n)
      +end : S.Value = S.Good{T.record(T.feed(s,word))}
      e => either(Cmp.is_lt(Z.compare(at,S.count(xs))),S.choose(S.bit(R.held(xs,at)),S.choose(S.bit(ok),a,S.Fault{}),S.Fault{}),
        S.choose(S.bit(R.held(xs,at)),b,S.Fault{}),end,end,x,
        guarded(R.held(xs,at),S.choose(S.bit(ok),a,S.Fault{}),b,x,free(ok,a,b,x,tail(n,more,m,xs,s,to,put,by,x))),
        d => d,e)

def finish(+t: Nat, +more: Nat, +m: Nat, +xs: List<&2,Nat>, +s: T.Sponge, +at: Nat, +x: S.Atom) ->
  Kept(R.finish(t,S.Exact{},xs,s,at),R.finish(Nat.add(t,more),S.Modulo{m},xs,s,at),x):
  +end : S.Value = S.Good{T.record(s)}
  e => either(Cmp.is_lt(Z.compare(at,S.count(xs))),R.tail(t,S.Exact{},xs,s,at,0n,0n),
    R.tail(Nat.add(t,more),S.Modulo{m},xs,s,at,0n,0n),end,end,x,tail(t,more,m,xs,s,at,0n,0n,x),d => d,e)

def wrap(h: Bool, +a: S.Value) -> S.Value:
  S.choose(S.bit(h),a,S.Fault{})

def every(+h: Bool, +i: Bool, +j: Bool, +k: Bool, +l: Bool, +o: Bool, +p: Bool, +q: Bool, +a: S.Value, +b: S.Value, +x: S.Atom, ih: Kept(a,b,x)) ->
  Kept(wrap(h,wrap(i,wrap(j,wrap(k,wrap(l,wrap(o,wrap(p,wrap(q,a)))))))),wrap(h,wrap(i,wrap(j,wrap(k,wrap(l,wrap(o,wrap(p,wrap(q,b)))))))),x):
  +a7 = wrap(q,a)
  +a6 = wrap(p,a7)
  +a5 = wrap(o,a6)
  +a4 = wrap(l,a5)
  +a3 = wrap(k,a4)
  +a2 = wrap(j,a3)
  +a1 = wrap(i,a2)
  +b7 = wrap(q,b)
  +b6 = wrap(p,b7)
  +b5 = wrap(o,b6)
  +b4 = wrap(l,b5)
  +b3 = wrap(k,b4)
  +b2 = wrap(j,b3)
  +b1 = wrap(i,b2)
  e => guarded(h,a1,b1,x,e1 => guarded(i,a2,b2,x,e2 => guarded(j,a3,b3,x,e3 => guarded(k,a4,b4,x,e4 =>
    guarded(l,a5,b5,x,e5 => guarded(o,a6,b6,x,e6 => guarded(p,a7,b7,x,e7 => guarded(q,a,b,x,ih,e7),e6),e5),e4),e3),e2),e1),e)

def blocks(k: Nat, +t: Nat, +more: Nat, +m: Nat, +xs: List<&2,Nat>, +limit: Nat, +s: T.Sponge, +at: Nat, +x: S.Atom) ->
  Kept(R.blocks(k,t,S.Exact{},xs,limit,s,at),R.blocks(Nat.add(k,more),Nat.add(t,more),S.Modulo{m},xs,limit,s,at),x):
  match k:
    case 0n: e => absurd(Gives(R.blocks(more,Nat.add(t,more),S.Modulo{m},xs,limit,s,at),x),x,e)
    case 1n+ +n:
      +to = S.sum(64n,at,8n)
      +fed = T.feed(s,R.block(xs,at))
      +ok = R.fits(S.Exact{},at,8n)
      +a = R.blocks(n,t,S.Exact{},xs,limit,fed,to)
      +b = R.blocks(Nat.add(n,more),Nat.add(t,more),S.Modulo{m},xs,limit,fed,to)
      e => either(Cmp.is_le(Z.compare(at,limit)),R.every(xs,at,wrap(ok,a)),R.every(xs,at,b),
        R.finish(t,S.Exact{},xs,s,at),R.finish(Nat.add(t,more),S.Modulo{m},xs,s,at),x,
        every(R.held(xs,at),R.held(xs,Nat.add(at,1n)),R.held(xs,Nat.add(at,2n)),R.held(xs,Nat.add(at,3n)),
          R.held(xs,Nat.add(at,4n)),R.held(xs,Nat.add(at,5n)),R.held(xs,Nat.add(at,6n)),R.held(xs,Nat.add(at,7n)),
          wrap(ok,a),b,x,free(ok,a,b,x,blocks(n,t,more,m,xs,limit,fed,to,x))),
        finish(t,more,m,xs,s,at,x),e)

def whole(+t: Nat, +more: Nat, +m: Nat, +xs: List<&2,Nat>, +s: T.Sponge, +x: S.Atom) ->
  Kept(R.whole(t,S.Exact{},xs,s),R.whole(Nat.add(t,more),S.Modulo{m},xs,s),x):
  +n = S.count(xs)
  +lim = S.difference(64n,n,8n)
  free(R.room(S.Exact{},n),R.blocks(t,t,S.Exact{},xs,lim,T.feed(s,n),0n),
    R.blocks(Nat.add(t,more),Nat.add(t,more),S.Modulo{m},xs,lim,T.feed(s,n),0n),x,
    blocks(t,t,more,m,xs,lim,T.feed(s,n),0n,x))
