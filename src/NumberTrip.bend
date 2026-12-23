import Base
import ./DecimalAgreement.bend as A
import ./DecimalScan.bend as D
import ./DecimalTrip.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z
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

# The next block of a straight-line part, and the code after it.
def seek(code: W.Code) -> W.Code:
  match code:
    case W.Step{i,tail}: seek(tail)
    case W.IfVoid{a,tail}: seek(tail)
    case W.Call{i,arity,callee,tail}: seek(tail)
    case W.Block{a,b}: W.Block{a,b}
    case _: W.End{}

def past(code: W.Code) -> W.Code:
  last(seek(code))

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

def after(code: W.Code) -> W.Code:
  match code:
    case W.Step{i,tail}: after(tail)
    case W.Call{i,arity,callee,tail}: after(tail)
    case W.Block{W.Block{W.Loop{a,b},c},d}: d
    case W.Block{W.Loop{a,b},c}: c
    case W.Block{a,b}: after(a)
    case _: W.End{}

def checked(n: Nat, ok: Bool) -> S.Value:
  S.Good{S.Pair{S.Word{n},S.Bit{ok}}}

def exits(+len: Nat, +start: Nat, +v: Nat, +n: Nat) -> S.Value:
  E.leaving(start,v,checked(n,Nat.is_eq(v,len)),checked(0n,False{}))

def trip(+len: Nat, +xs: List<&2,Nat>, +start: Nat, +v: Nat, +n: Nat, tail: S.Value) -> S.Value:
  E.branch(len,S.count(xs),W.byte(xs,v),v,n,exits(len,start,v,n),checked(0n,False{}),tail)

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

def closed(+len: Nat, +xs: List<&2,Nat>, +start: Nat, +v: Nat, +n: Nat, +m: Nat, +tail: S.Value) ->
  {trip(len,xs,start,v,n,D.close(S.Modulo{m},S.word(len),tail)) ==
    D.close(S.Modulo{m},S.word(len),
      E.branch(len,S.count(xs),W.byte(xs,v),v,n,A.exits(start,v,n),E.out(0n,False{},v),tail)) : S.Value}:
  +p : S.Policy = S.Modulo{m}
  +b = W.byte(xs,v)
  +q = E.quota(E.digit(b))
  +held = Nat.is_lt(v,S.count(xs))
  +past = Cmp.is_ge(Z.compare(v,len))
  +safe = S.div_safe(q,10n)
  +fits = Cmp.is_le(Z.compare(n,S.quotient(q,10n)))
  +end = D.close(p,S.word(len),tail)
  %Equal.sym(S.Value,
      D.close(p,S.word(len),shape(past,Nat.is_ge(v,len),held,Nat.is_lt(b,48n),Nat.is_gt(b,57n),safe,fits,
        A.exits(start,v,n),E.out(0n,False{},v),tail)),
      shape(past,Nat.is_ge(v,len),held,Nat.is_lt(b,48n),Nat.is_gt(b,57n),safe,fits,
        D.close(p,S.word(len),A.exits(start,v,n)),checked(0n,False{}),end),
      spread(past,Nat.is_ge(v,len),held,Nat.is_lt(b,48n),Nat.is_gt(b,57n),safe,fits,
        p,S.word(len),A.exits(start,v,n),E.out(0n,False{},v),tail)) :
    {trip(len,xs,start,v,n,end) == _ : S.Value}
  %Equal.sym(S.Value,D.close(p,S.word(len),A.exits(start,v,n)),exits(len,start,v,n),left(Nat.is_ne(v,start),n,v,len,m)) :
    {trip(len,xs,start,v,n,end) ==
      shape(past,Nat.is_ge(v,len),held,Nat.is_lt(b,48n),Nat.is_gt(b,57n),safe,fits,_,checked(0n,False{}),end) : S.Value}
  {==}
