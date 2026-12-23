import Base
import ./Backedge.bend as Edge
import ./DecimalAgreement.bend as A
import ./DecimalScan.bend as D
import ./DecimalTrip.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

# The caller lends one word of its frame to the reader. Follow the quoted
# caller to that call, then its own block and epilogue.
def region(code: W.Code) -> W.Code:
  match code:
    case W.Step{i,tail}: region(tail)
    case W.IfVoid{a,tail}: region(tail)
    case W.Block{a,b}: W.Block{a,b}
    case _: W.End{}

def inside(code: W.Code) -> W.Code:
  match code:
    case W.Block{a,b}: a
    case _: W.End{}

def last(code: W.Code) -> W.Code:
  match code:
    case W.Block{a,b}: b
    case _: W.End{}

# Address resolution also is a call. It starts with a loop.
def call(code: W.Code) -> W.Code:
  match code:
    case W.Step{i,tail}: call(tail)
    case W.Call{i,arity,W.Block{W.Loop{a,b},c},tail}: call(tail)
    case W.Call{i,arity,callee,tail}: W.Call{i,arity,callee,tail}
    case _: W.End{}

def callee(code: W.Code) -> W.Code:
  match code:
    case W.Call{i,arity,body,tail}: body
    case _: W.End{}

def following(code: W.Code) -> W.Code:
  match code:
    case W.Call{i,arity,body,tail}: tail
    case _: W.End{}

def reader() -> W.Code:
  callee(call(inside(region(T.code()))))

def rest() -> W.Code:
  following(call(inside(region(T.code()))))

def after(code: W.Code) -> W.Code:
  match code:
    case W.Step{i,tail}: after(tail)
    case W.Call{i,arity,callee,tail}: after(tail)
    case W.Block{W.Block{W.Loop{a,b},c},d}: d
    case W.Block{W.Loop{a,b},c}: c
    case W.Block{a,b}: after(a)
    case _: W.End{}

def waiting(+xs: List<&2,Nat>, +ptr: Nat) -> W.Locals:
  W.SetAt{2n,W.Long{0n},W.SetAt{6n,W.Frame{0n},W.SetAt{5n,W.Frame{0n},W.SetAt{5n,W.Frame{8n},
    W.SetAt{4n,W.Frame{0n},W.SetAt{0n,W.DirectSlice{ptr,S.count(xs),xs},
      W.SetAt{0n,W.Packed{ptr,S.count(xs),xs},W.BaseLocals{}}}}}}}}

def finish(f: W.Flow, +xs: List<&2,Nat>, +ptr: Nat, +m: Nat, +limit: Nat) -> S.Value:
  back = W.limited(last(reader()),W.leave(W.limited(after(reader()),W.leave(f),m,limit)),m,limit)
  W.observe(W.limited(last(region(T.code())),
    W.leave(W.limited(rest(),W.resume(back,waiting(xs,ptr)),m,limit)),m,limit))

def attempt(+k: Nat, +xs: List<&2,Nat>, +ptr: Nat, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) -> S.Value:
  +ops = Edge.body(reader())
  finish(W.rounds(k,ops,W.scheduled(k,ops,E.ready(xs,ptr,E.Lent{},start,n,ls),E.holding(E.Lent{},v),m),m),xs,ptr,m,limit)

def checked(n: Nat, ok: Bool) -> S.Value:
  S.Good{S.Pair{S.Word{n},S.Bit{ok}}}

def exits(+len: Nat, +start: Nat, +v: Nat, +n: Nat) -> S.Value:
  E.leaving(start,v,checked(n,Nat.is_eq(v,len)),checked(0n,False{}))

def trip(+xs: List<&2,Nat>, +start: Nat, +v: Nat, +n: Nat, tail: S.Value) -> S.Value:
  +len = S.count(xs)
  E.branch(len,len,W.byte(xs,v),v,n,exits(len,start,v,n),checked(0n,False{}),tail)

def stop(+xs: List<&2,Nat>, +ptr: Nat, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {attempt(0n,xs,ptr,start,v,n,ls,m,limit) == trip(xs,start,v,n,S.Fault{}) : S.Value}:
  {==}

def step(+k: Nat, +xs: List<&2,Nat>, +ptr: Nat, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {attempt(1n+k,xs,ptr,start,v,n,ls,m,limit) == trip(xs,start,v,n,
    attempt(k,xs,ptr,start,E.moved(v),E.grown(n,E.digit(W.byte(xs,v))),E.advance(xs,ptr,E.Lent{},start,v,n,ls),m,limit)) : S.Value}:
  {==}

# Every exit of the trip passes through the caller's final comparison.
def shape(past: Bool, +over: Bool, +held: Bool, low: Bool, high: Bool, safe: Bool, fits: Bool,
          +leave: S.Value, stop: S.Value, tail: S.Value) -> S.Value:
  S.choose(S.bit(past),leave,
    S.choose(S.bit(over),S.Fault{},S.choose(S.bit(held),S.choose(S.bit(low),leave,
      S.choose(S.bit(over),S.Fault{},S.choose(S.bit(held),S.choose(S.bit(high),leave,
        S.choose(S.bit(over),S.Fault{},S.choose(S.bit(held),
          S.choose(S.bit(safe),S.choose(S.bit(fits),tail,stop),S.Fault{}),S.Fault{}))),S.Fault{}))),S.Fault{})))

def spread(+past: Bool, +over: Bool, +held: Bool, +low: Bool, +high: Bool, +safe: Bool, +fits: Bool,
           +p: S.Policy, +len: S.Value, +leave: S.Value, +stop: S.Value, +tail: S.Value) ->
  {D.close(p,len,shape(past,over,held,low,high,safe,fits,leave,stop,tail)) ==
    shape(past,over,held,low,high,safe,fits,D.close(p,len,leave),D.close(p,len,stop),D.close(p,len,tail)) : S.Value}:
  match past over held low high safe fits:
    case True{} _ _ _ _ _ _: {==}
    case False{} True{} _ _ _ _ _: {==}
    case False{} False{} False{} _ _ _ _: {==}
    case False{} False{} True{} True{} _ _ _: {==}
    case False{} False{} True{} False{} True{} _ _: {==}
    case False{} False{} True{} False{} False{} False{} _: {==}
    case False{} False{} True{} False{} False{} True{} True{}: {==}
    case False{} False{} True{} False{} False{} True{} False{}: {==}

def left(+moved: Bool, +n: Nat, +v: Nat, +len: Nat, +m: Nat) ->
  {D.close(S.Modulo{m},S.word(len),S.choose(S.bit(moved),E.out(n,True{},v),E.out(0n,False{},v))) ==
    S.choose(S.bit(moved),checked(n,Nat.is_eq(v,len)),checked(0n,False{})) : S.Value}:
  match moved:
    case True{}: {==}
    case False{}: {==}

def closed(+xs: List<&2,Nat>, +start: Nat, +v: Nat, +n: Nat, +m: Nat, +tail: S.Value) ->
  {trip(xs,start,v,n,D.close(S.Modulo{m},S.word(S.count(xs)),tail)) ==
    D.close(S.Modulo{m},S.word(S.count(xs)),
      E.branch(S.count(xs),S.count(xs),W.byte(xs,v),v,n,A.exits(start,v,n),E.out(0n,False{},v),tail)) : S.Value}:
  +p : S.Policy = S.Modulo{m}
  +len = S.count(xs)
  +b = W.byte(xs,v)
  +q = E.quota(E.digit(b))
  +past = Cmp.is_ge(Z.compare(v,len))
  +safe = S.div_safe(q,10n)
  +fits = Cmp.is_le(Z.compare(n,S.quotient(q,10n)))
  +end = D.close(p,S.word(len),tail)
  %Equal.sym(S.Value,
      D.close(p,S.word(len),shape(past,Nat.is_ge(v,len),Nat.is_lt(v,len),Nat.is_lt(b,48n),Nat.is_gt(b,57n),safe,fits,
        A.exits(start,v,n),E.out(0n,False{},v),tail)),
      shape(past,Nat.is_ge(v,len),Nat.is_lt(v,len),Nat.is_lt(b,48n),Nat.is_gt(b,57n),safe,fits,
        D.close(p,S.word(len),A.exits(start,v,n)),checked(0n,False{}),end),
      spread(past,Nat.is_ge(v,len),Nat.is_lt(v,len),Nat.is_lt(b,48n),Nat.is_gt(b,57n),safe,fits,
        p,S.word(len),A.exits(start,v,n),E.out(0n,False{},v),tail)) :
    {trip(xs,start,v,n,end) == _ : S.Value}
  %Equal.sym(S.Value,D.close(p,S.word(len),A.exits(start,v,n)),exits(len,start,v,n),left(Nat.is_ne(v,start),n,v,len,m)) :
    {trip(xs,start,v,n,end) ==
      shape(past,Nat.is_ge(v,len),Nat.is_lt(v,len),Nat.is_lt(b,48n),Nat.is_gt(b,57n),safe,fits,_,checked(0n,False{}),end) : S.Value}
  {==}

def walk(+k: Nat, +xs: List<&2,Nat>, +ptr: Nat, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {attempt(k,xs,ptr,start,v,n,ls,m,limit) == D.close(S.Modulo{m},S.word(S.count(xs)),
    D.trip(1n+k,S.Modulo{m},S.view(xs),S.word(start),S.word(v),S.word(n))) : S.Value}:
  match k:
    case 0n:
      %A.agree(0n,S.count(xs),xs,start,v,n,m) :
        {attempt(0n,xs,ptr,start,v,n,ls,m,limit) == D.close(S.Modulo{m},S.word(S.count(xs)),_) : S.Value}
      %closed(xs,start,v,n,m,S.Fault{}) : {attempt(0n,xs,ptr,start,v,n,ls,m,limit) == _ : S.Value}
      stop(xs,ptr,start,v,n,ls,m,limit)
    case 1n+ +i:
      +b = W.byte(xs,v)
      +tail = A.next(1n+i,S.view(xs),start,v,n,b,m)
      %A.agree(1n+i,S.count(xs),xs,start,v,n,m) :
        {attempt(1n+i,xs,ptr,start,v,n,ls,m,limit) == D.close(S.Modulo{m},S.word(S.count(xs)),_) : S.Value}
      %closed(xs,start,v,n,m,tail) : {attempt(1n+i,xs,ptr,start,v,n,ls,m,limit) == _ : S.Value}
      %walk(i,xs,ptr,start,E.moved(v),E.grown(n,E.digit(b)),E.advance(xs,ptr,E.Lent{},start,v,n,ls),m,limit) :
        {attempt(1n+i,xs,ptr,start,v,n,ls,m,limit) == trip(xs,start,v,n,_) : S.Value}
      step(i,xs,ptr,start,v,n,ls,m,limit)
