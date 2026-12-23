import Base
import ./Bits.bend as B
import ./ByteCursor.bend as Y
import ./Semantics.bend as S
import ./SpongeRun.bend as R
import ./Wasm.bend as W

# Eight checked loads joined into one word. Any missing byte is a fault.
def fold(+p: S.Policy, +word: S.Value, +x: S.Value, +shift: S.Value) -> S.Value:
  S.binary(S.BitOr{64n},p,word,S.binary(S.ShiftLeft{64n},p,x,shift))

def eight(+p: S.Policy, +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value,
          +e: S.Value, +f: S.Value, +g: S.Value, +h: S.Value) -> S.Value:
  fold(p,fold(p,fold(p,fold(p,fold(p,fold(p,fold(p,a,b,S.word(8n)),c,S.word(16n)),d,S.word(24n)),
    e,S.word(32n)),f,S.word(40n)),g,S.word(48n)),h,S.word(56n))

def load(+xs: S.Value, +at: S.Value) -> S.Value:
  S.widen_unsigned(S.apply(~S.index,xs,at))

def after(+at: S.Value, +n: Nat) -> S.Value:
  S.apply(~S.endpoint,at,S.word(n))

def block(+p: S.Policy, +xs: S.Value, +at: S.Value) -> S.Value:
  eight(p,load(xs,at),load(xs,after(at,1n)),load(xs,after(at,2n)),load(xs,after(at,3n)),
    load(xs,after(at,4n)),load(xs,after(at,5n)),load(xs,after(at,6n)),load(xs,after(at,7n)))

def byte(held: Bool, +x: Nat) -> S.Value:
  S.choose(S.bit(held),S.word(x),S.Fault{})

def nested(i: Bool, j: Bool, k: Bool, l: Bool, m: Bool, n: Bool, o: Bool, q: Bool, +yes: S.Value) -> S.Value:
  S.choose(S.bit(i),S.choose(S.bit(j),S.choose(S.bit(k),S.choose(S.bit(l),S.choose(S.bit(m),S.choose(S.bit(n),
    S.choose(S.bit(o),S.choose(S.bit(q),yes,S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{})

def joined(+p: S.Policy, +i: Bool, +j: Bool, +k: Bool, +l: Bool, +m: Bool, +n: Bool, +o: Bool, +q: Bool,
           +a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, +g: Nat, +h: Nat) ->
  {eight(p,byte(i,a),byte(j,b),byte(k,c),byte(l,d),byte(m,e),byte(n,f),byte(o,g),byte(q,h)) ==
    nested(i,j,k,l,m,n,o,q,S.word(R.eight(a,b,c,d,e,f,g,h))) : S.Value}:
  match i j k l m n o q:
    case False{} _ _ _ _ _ _ _: {==}
    case True{} False{} _ _ _ _ _ _: {==}
    case True{} True{} False{} _ _ _ _ _: {==}
    case True{} True{} True{} False{} _ _ _ _: {==}
    case True{} True{} True{} True{} False{} _ _ _: {==}
    case True{} True{} True{} True{} True{} False{} _ _: {==}
    case True{} True{} True{} True{} True{} True{} False{} _: {==}
    case True{} True{} True{} True{} True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{} True{} True{} True{} True{}: {==}

def checked(+xs: List<&2,Nat>, +at: Nat) -> {Y.loaded(xs,at) == byte(R.held(xs,at),W.byte(xs,at)) : S.Value}:
  Y.fetched(xs,at)

def gathered(+p: S.Policy, +xs: List<&2,Nat>, +at: Nat) ->
  {block(p,S.view(xs),S.word(at)) == R.every(xs,at,S.word(R.block(xs,at))) : S.Value}:
  +a = at
  +b = Nat.add(at,1n)
  +c = Nat.add(at,2n)
  +d = Nat.add(at,3n)
  +e = Nat.add(at,4n)
  +f = Nat.add(at,5n)
  +g = Nat.add(at,6n)
  +h = Nat.add(at,7n)
  +go = block(p,S.view(xs),S.word(at))
  +x0 = byte(R.held(xs,a),W.byte(xs,a))
  +x1 = byte(R.held(xs,b),W.byte(xs,b))
  +x2 = byte(R.held(xs,c),W.byte(xs,c))
  +x3 = byte(R.held(xs,d),W.byte(xs,d))
  +x4 = byte(R.held(xs,e),W.byte(xs,e))
  +x5 = byte(R.held(xs,f),W.byte(xs,f))
  +x6 = byte(R.held(xs,g),W.byte(xs,g))
  +x7 = byte(R.held(xs,h),W.byte(xs,h))
  %joined(p,R.held(xs,a),R.held(xs,b),R.held(xs,c),R.held(xs,d),R.held(xs,e),R.held(xs,f),R.held(xs,g),R.held(xs,h),
      W.byte(xs,a),W.byte(xs,b),W.byte(xs,c),W.byte(xs,d),W.byte(xs,e),W.byte(xs,f),W.byte(xs,g),W.byte(xs,h)) :
    {go == _ : S.Value}
  %checked(xs,a) : {go == eight(p,_,x1,x2,x3,x4,x5,x6,x7) : S.Value}
  +y0 = Y.loaded(xs,a)
  %checked(xs,b) : {go == eight(p,y0,_,x2,x3,x4,x5,x6,x7) : S.Value}
  +y1 = Y.loaded(xs,b)
  %checked(xs,c) : {go == eight(p,y0,y1,_,x3,x4,x5,x6,x7) : S.Value}
  +y2 = Y.loaded(xs,c)
  %checked(xs,d) : {go == eight(p,y0,y1,y2,_,x4,x5,x6,x7) : S.Value}
  +y3 = Y.loaded(xs,d)
  %checked(xs,e) : {go == eight(p,y0,y1,y2,y3,_,x5,x6,x7) : S.Value}
  +y4 = Y.loaded(xs,e)
  %checked(xs,f) : {go == eight(p,y0,y1,y2,y3,y4,_,x6,x7) : S.Value}
  +y5 = Y.loaded(xs,f)
  %checked(xs,g) : {go == eight(p,y0,y1,y2,y3,y4,y5,_,x7) : S.Value}
  +y6 = Y.loaded(xs,g)
  %checked(xs,h) : {go == eight(p,y0,y1,y2,y3,y4,y5,y6,_) : S.Value}
  {==}
