import Base
import ./LifetimeBranches.bend as J
import ./Bits.bend as B
import ./LifetimeWords.bend as A
import ./Target.bend as T
import ./Capture.bend as C
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Goose.bend as G
import ./CodeSplit.bend as Cut

def result(h: Nat,x: Nat,y: Nat,v: Nat,z: Nat) -> S.Value:
  S.word(A.raw(A.first_prime(),A.second_prime(),h,x,y,
    B.word_or(64n,v,W.shifted_value(z,32n))))


def body() -> W.Code:
  Cut.block(2n,T.code())

def base(+ls: W.Locals, x: Nat, y: Nat) -> W.Locals:
  W.SetAt{4n,W.Long{y},W.SetAt{3n,W.Long{x},W.SetAt{6n,W.Saved{},ls}}}

def save(ls: W.Locals,z: Nat) -> W.Locals:
  W.SetAt{5n,W.Long{z},ls}

def done(f: W.Flow,+m: Nat) -> S.Value:
  W.observe(W.limited_in(Cut.after(3n,T.code()),W.restore(W.EmptyStack{},W.leave(f)),m,10n,W.allowance(T.code())))

def opened(block: W.Code) -> W.Code:
  Cut.swap(2n,T.code(),block)

def suffix() -> W.Code:
  Cut.take(3n,Cut.after(52n,body()),W.Step{W.Get{1n},Cut.after(56n,body())})

def rebuilt() -> W.Code:
  opened(Cut.take(52n,body(),suffix()))

# Reconstruct the original code before reasoning about any split.
def linked() -> {T.code() == rebuilt() : W.Code}:
  {==}

def runs_intro(+block: W.Code,+r: Nat,+f: Nat,+t: Nat,+u: Nat,+v: Nat,+a: Bool,+b: Bool,+c: Bool,+h: Nat,+ptr: Nat,+m: Nat) ->
  {W.run(opened(block),T.inputs(r,f,t,u,v,a,b,c,h,ptr),m) ==
   done(W.limited_in(block,
      W.Run{W.SetAt{6n,W.Saved{},T.inputs(r,f,t,u,v,a,b,c,h,ptr)},
        W.EmptyStack{},W.Plain{W.Saved{}}},m,10n,W.allowance(T.code())),m) : S.Value}:
  {==}

def runs_pack(+tail: W.Code,+r: Nat,+f: Nat,+t: Nat,+u: Nat,+v: Nat,+a: Bool,+b: Bool,+c: Bool,+h: Nat,+ptr: Nat,+m: Nat) ->
  {done(W.limited_in(Cut.take(52n,body(),tail),
      W.Run{W.SetAt{6n,W.Saved{},T.inputs(r,f,t,u,v,a,b,c,h,ptr)},
        W.EmptyStack{},W.Plain{W.Saved{}}},m,10n,W.allowance(T.code())),m) ==
   done(W.limited_in(tail,
      W.Run{save(base(T.inputs(r,f,t,u,v,a,b,c,h,ptr),B.join(32n,r,f),B.join(32n,t,u)),0n),
        W.EmptyStack{},W.Plain{W.Saved{}}},m,10n,W.allowance(T.code())),m) : S.Value}:
  {==}

def rest(+ls: W.Locals,tail: W.Code,+m: Nat) -> S.Value:
  +budget = W.allowance(T.code())
  step = W.limited_in(tail,
    W.Run{ls,W.Push{W.get(ls,1n),W.EmptyStack{}},W.Plain{W.Saved{}}},m,10n,budget)
  done(step,m)

# Execute the rest after zero, one, two or three stores to the flag local.
# Retain overwritten values in the local bindings.
def runs_finish0(+r: Nat,+f: Nat,+t: Nat,+u: Nat,+v: Nat,+a: Bool,+b: Bool,+c: Bool,+h: Nat,+ptr: Nat,+m: Nat,
            +x: Nat,+y: Nat,+z: Nat) ->
  {rest(save(base(T.inputs(r,f,t,u,v,a,b,c,h,ptr),x,y),z),Cut.after(56n,body()),m) ==
   result(h,x,y,v,z) : S.Value}:
  {==}

def runs_finish1(+r: Nat,+f: Nat,+t: Nat,+u: Nat,+v: Nat,+a: Bool,+b: Bool,+c: Bool,+h: Nat,+ptr: Nat,+m: Nat,
            +x: Nat,+y: Nat,+z: Nat) ->
  {rest(save(save(base(T.inputs(r,f,t,u,v,a,b,c,h,ptr),x,y),0n),z),Cut.after(56n,body()),m) ==
   result(h,x,y,v,z) : S.Value}:
  {==}

def runs_finish2(+r: Nat,+f: Nat,+t: Nat,+u: Nat,+v: Nat,+a: Bool,+b: Bool,+c: Bool,+h: Nat,+ptr: Nat,+m: Nat,
            +x: Nat,+y: Nat,+z: Nat,+before0: Nat) ->
  {rest(save(save(save(base(T.inputs(r,f,t,u,v,a,b,c,h,ptr),x,y),0n),before0),z),Cut.after(56n,body()),m) ==
   result(h,x,y,v,z) : S.Value}:
  {==}

def runs_finish3(+r: Nat,+f: Nat,+t: Nat,+u: Nat,+v: Nat,+a: Bool,+b: Bool,+c: Bool,+h: Nat,+ptr: Nat,+m: Nat,
            +x: Nat,+y: Nat,+z: Nat,+before0: Nat,+before1: Nat) ->
  {rest(save(save(save(save(base(T.inputs(r,f,t,u,v,a,b,c,h,ptr),x,y),0n),before0),before1),z),Cut.after(56n,body()),m) ==
   result(h,x,y,v,z) : S.Value}:
  {==}

# Each flag is guarded by a block ending at the following load.
def runs_loaded(+tail: W.Code,+r: Nat,+f: Nat,+t: Nat,+u: Nat,+v: Nat,+a: Bool,+b: Bool,+c: Bool,+h: Nat,+ptr: Nat,+m: Nat,
           +x: Nat,+y: Nat) ->
  {done(W.limited_in(Cut.take(3n,Cut.after(52n,body()),W.Step{W.Get{1n},tail}),
      W.Run{save(base(T.inputs(r,f,t,u,v,a,b,c,h,ptr),x,y),0n),
        W.EmptyStack{},W.Plain{W.Saved{}}},m,10n,W.allowance(T.code())),m) ==
   S.choose(S.bit(Bool.not(a)),
      S.choose(S.bit(Bool.not(b)),
        S.choose(S.bit(Bool.not(c)),
          rest(save(base(T.inputs(r,f,t,u,v,a,b,c,h,ptr),x,y),0n),tail,m),
          rest(save(save(base(T.inputs(r,f,t,u,v,a,b,c,h,ptr),x,y),0n),B.word_or(64n,0n,4n)),tail,m)),
        S.choose(S.bit(Bool.not(c)),
          rest(save(save(base(T.inputs(r,f,t,u,v,a,b,c,h,ptr),x,y),0n),B.word_or(64n,0n,2n)),tail,m),
          rest(save(save(save(base(T.inputs(r,f,t,u,v,a,b,c,h,ptr),x,y),0n),
            B.word_or(64n,0n,2n)),
            B.word_or(64n,B.word_or(64n,0n,2n),4n)),tail,m))),
      S.choose(S.bit(Bool.not(b)),
        S.choose(S.bit(Bool.not(c)),
          rest(save(save(base(T.inputs(r,f,t,u,v,a,b,c,h,ptr),x,y),0n),B.word_or(64n,0n,1n)),tail,m),
          rest(save(save(save(base(T.inputs(r,f,t,u,v,a,b,c,h,ptr),x,y),0n),
            B.word_or(64n,0n,1n)),
            B.word_or(64n,B.word_or(64n,0n,1n),4n)),tail,m)),
        S.choose(S.bit(Bool.not(c)),
          rest(save(save(save(base(T.inputs(r,f,t,u,v,a,b,c,h,ptr),x,y),0n),
            B.word_or(64n,0n,1n)),
            B.word_or(64n,B.word_or(64n,0n,1n),2n)),tail,m),
          rest(save(save(save(save(base(T.inputs(r,f,t,u,v,a,b,c,h,ptr),x,y),0n),
            B.word_or(64n,0n,1n)),
            B.word_or(64n,B.word_or(64n,0n,1n),2n)),
            B.word_or(64n,B.word_or(64n,B.word_or(64n,0n,1n),2n),4n)),tail,m)))) : S.Value}:
  {==}

def source(+r: Nat,+f: Nat,+t: Nat,+u: Nat,+v: Nat,+a: Bool,+b: Bool,+c: Bool,+h: Nat,+m: Nat) ->
  {G.eval(C.tree(), C.inputs(r,f,t,u,v,a,b,c,h),S.Modulo{m}) ==
   S.word(A.raw(A.first_prime(),A.second_prime(),h,B.join(32n,r,f),B.join(32n,t,u),A.last(v,A.flags(a,b,c)))) : S.Value}:
  A.bits(a,b,c,+z => A.work(S.word(h),B.join(32n,r,f),B.join(32n,t,u),v,z))

# Execute the flag blocks before reducing their eight continuations.
def runs_bits(+r: Nat,+f: Nat,+t: Nat,+u: Nat,+v: Nat,+a: Bool,+b: Bool,+c: Bool,+h: Nat,+ptr: Nat,+m: Nat,
         +x: Nat,+y: Nat) ->
  {done(W.limited_in(Cut.take(3n,Cut.after(52n,body()),W.Step{W.Get{1n},Cut.after(56n,body())}),
      W.Run{save(base(T.inputs(r,f,t,u,v,a,b,c,h,ptr),x,y),0n),
        W.EmptyStack{},W.Plain{W.Saved{}}},m,10n,W.allowance(T.code())),m) ==
   result(h,x,y,v,A.flags(a,b,c)) : S.Value}:
  +tail = Cut.after(56n,body())
  +start = save(base(T.inputs(r,f,t,u,v,a,b,c,h,ptr),x,y),0n)
  +exact = B.word_or(64n,0n,1n)
  +read = B.word_or(64n,0n,2n)
  +view = B.word_or(64n,0n,4n)
  +both = B.word_or(64n,exact,2n)
  +one = save(start,exact)
  +two = save(start,read)
  +three = save(one,both)
  +out = done(W.limited_in(Cut.take(3n,Cut.after(52n,body()),W.Step{W.Get{1n},tail}),
      W.Run{start,W.EmptyStack{},W.Plain{W.Saved{}}},m,10n,W.allowance(T.code())),m)
  Equal.trans(S.Value,out,
    S.choose(S.bit(Bool.not(a)),
      S.choose(S.bit(Bool.not(b)),
        S.choose(S.bit(Bool.not(c)),
          rest(start,tail,m),
          rest(save(start,view),tail,m)),
        S.choose(S.bit(Bool.not(c)),
          rest(two,tail,m),
          rest(save(two,B.word_or(64n,read,4n)),tail,m))),
      S.choose(S.bit(Bool.not(b)),
        S.choose(S.bit(Bool.not(c)),
          rest(one,tail,m),
          rest(save(one,B.word_or(64n,exact,4n)),tail,m)),
        S.choose(S.bit(Bool.not(c)),
          rest(three,tail,m),
          rest(save(three,B.word_or(64n,both,4n)),tail,m)))),
    result(h,x,y,v,A.flags(a,b,c)),runs_loaded(tail,r,f,t,u,v,a,b,c,h,ptr,m,x,y),
    J.select(a,b,c,+z => result(h,x,y,v,z),
      rest(start,tail,m),
      rest(save(start,view),tail,m),
      rest(two,tail,m),
      rest(save(two,B.word_or(64n,read,4n)),tail,m),
      rest(one,tail,m),
      rest(save(one,B.word_or(64n,exact,4n)),tail,m),
      rest(three,tail,m),
      rest(save(three,B.word_or(64n,both,4n)),tail,m),
      runs_finish0(r,f,t,u,v,a,b,c,h,ptr,m,x,y,0n),
      runs_finish1(r,f,t,u,v,a,b,c,h,ptr,m,x,y,view),
      runs_finish1(r,f,t,u,v,a,b,c,h,ptr,m,x,y,read),
      runs_finish2(r,f,t,u,v,a,b,c,h,ptr,m,x,y,B.word_or(64n,read,4n),read),
      runs_finish1(r,f,t,u,v,a,b,c,h,ptr,m,x,y,exact),
      runs_finish2(r,f,t,u,v,a,b,c,h,ptr,m,x,y,B.word_or(64n,exact,4n),exact),
      runs_finish2(r,f,t,u,v,a,b,c,h,ptr,m,x,y,both,exact),
      runs_finish3(r,f,t,u,v,a,b,c,h,ptr,m,x,y,B.word_or(64n,both,4n),exact,both)))

def shift(+h: Nat,+x: Nat,+y: Nat,+v: Nat,+z: Nat) ->
  {S.word(A.raw(A.first_prime(),A.second_prime(),h,x,y,A.last(v,z))) == result(h,x,y,v,z) : S.Value}:
  +field = A.last(v,z)
  +loaded = B.word_or(64n,v,W.shifted_value(z,32n))
  same : {loaded == field : Nat} =
    {==}
  %same : {S.word(A.raw(A.first_prime(),A.second_prime(),h,x,y,_)) == result(h,x,y,v,z) : S.Value}
  {==}

def T.execution(r,f,t,u,v,a,b,c,h,ptr,m):
  +r = r
  +f = f
  +t = t
  +u = u
  +v = v
  +a = a
  +b = b
  +c = c
  +h = h
  +ptr = ptr
  +m = m
  +x = B.join(32n,r,f)
  +y = B.join(32n,t,u)
  +locals = T.inputs(r,f,t,u,v,a,b,c,h,ptr)
  +tail = Cut.take(3n,Cut.after(52n,body()),W.Step{W.Get{1n},Cut.after(56n,body())})
  +block = Cut.take(52n,body(),tail)
  +start = done(W.limited_in(block,
      W.Run{W.SetAt{6n,W.Saved{},locals},W.EmptyStack{},W.Plain{W.Saved{}}},m,10n,W.allowance(T.code())),m)
  +next = done(W.limited_in(tail,
    W.Run{save(base(locals,x,y),0n),W.EmptyStack{},W.Plain{W.Saved{}}},m,10n,W.allowance(T.code())),m)
  +end = result(h,x,y,v,A.flags(a,b,c))
  +raw = S.word(A.raw(A.first_prime(),A.second_prime(),h,x,y,A.last(v,A.flags(a,b,c))))
  +answer = G.eval(C.tree(), C.inputs(r,f,t,u,v,a,b,c,h),S.Modulo{m})
  J.bridge(T.code(),opened(block),locals,m,start,next,end,answer,linked(),
    runs_intro(block,r,f,t,u,v,a,b,c,h,ptr,m),runs_pack(tail,r,f,t,u,v,a,b,c,h,ptr,m),
    runs_bits(r,f,t,u,v,a,b,c,h,ptr,m,x,y),
    Equal.trans(S.Value,answer,raw,end,
      source(r,f,t,u,v,a,b,c,h,m),shift(h,x,y,v,A.flags(a,b,c))))
