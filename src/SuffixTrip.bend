import Base
import ./Bits.bend as B
import ./DecimalAgreement.bend as A
import ./DecimalScan.bend as D
import ./DecimalTrip.bend as E
import ./NumberTrip.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SuffixScan.bend as Scan
import ./Wasm.bend as W

def end(l: Scan.Letter, e: Nat) -> Nat:
  match l:
    case Scan.Absent{}: e
    case _: S.difference(64n,e,1n)

def none() -> S.Value:
  S.Good{S.Pair{S.Word{0n},S.Bit{False{}}}}

# What the caller makes of a number that was read.
def accepted(+l: Scan.Letter, +n: Nat) -> S.Value:
  S.choose(S.bit(Z.fits(Nat.sub(63n,Scan.shift(l)),n)),
    S.Good{S.Pair{S.Word{W.shifted_value(n,Scan.shift(l))},S.Bit{True{}}}},none())

def exits(+l: Scan.Letter, +len: Nat, +v: Nat, +n: Nat) -> S.Value:
  E.leaving(0n,v,S.choose(S.bit(Nat.is_ne(v,len)),none(),accepted(l,n)),none())

def trip(+l: Scan.Letter, +len: Nat, +xs: List<&2,Nat>, +v: Nat, +n: Nat, tail: S.Value) -> S.Value:
  E.branch(len,S.count(xs),W.byte(xs,v),v,n,exits(l,len,v,n),none(),tail)

def judge(+m: Nat, +l: Scan.Letter, r: S.Value) -> S.Value:
  +r = r
  Scan.judge(S.Modulo{m},S.word(Scan.shift(l)),r)

def spread(+m: Nat, +l: Scan.Letter, +past: Bool, +over: Bool, +held: Bool, +low: Bool, +high: Bool, +safe: Bool, +fits: Bool,
           +leave: S.Value, +stop: S.Value, +tail: S.Value) ->
  {judge(m,l,P.shape(past,over,held,low,high,safe,fits,leave,stop,tail)) ==
    P.shape(past,over,held,low,high,safe,fits,judge(m,l,leave),judge(m,l,stop),judge(m,l,tail)) : S.Value}:
  match past over held low high safe fits:
    case True{} _ _ _ _ _ _: {==}
    case False{} True{} _ _ _ _ _: {==}
    case False{} False{} False{} _ _ _ _: {==}
    case False{} False{} True{} True{} _ _ _: {==}
    case False{} False{} True{} False{} True{} _ _: {==}
    case False{} False{} True{} False{} False{} False{} _: {==}
    case False{} False{} True{} False{} False{} True{} True{}: {==}
    case False{} False{} True{} False{} False{} True{} False{}: {==}

def chosen(fits: Bool, +yes: S.Value, +no: S.Value) ->
  {S.choose(S.bit(fits),yes,no) == S.choose(S.bit(Bool.not(fits)),no,yes) : S.Value}:
  match fits:
    case True{}: {==}
    case False{}: {==}

def fitted(+m: Nat, +l: Scan.Letter, +n: Nat) -> {accepted(l,n) == judge(m,l,P.checked(n,True{})) : S.Value}:
  match l:
    case Scan.Absent{}: chosen(Z.fits(63n,n),{S.Good{S.Pair{S.Word{W.shifted_value(n,0n)},S.Bit{True{}}}}:S.Value},none())
    case Scan.Kilo{}: chosen(Z.fits(53n,n),{S.Good{S.Pair{S.Word{W.shifted_value(n,10n)},S.Bit{True{}}}}:S.Value},none())
    case Scan.Mega{}: chosen(Z.fits(43n,n),{S.Good{S.Pair{S.Word{W.shifted_value(n,20n)},S.Bit{True{}}}}:S.Value},none())
    case Scan.Giga{}: chosen(Z.fits(33n,n),{S.Good{S.Pair{S.Word{W.shifted_value(n,30n)},S.Bit{True{}}}}:S.Value},none())
    case Scan.Tera{}: chosen(Z.fits(23n,n),{S.Good{S.Pair{S.Word{W.shifted_value(n,40n)},S.Bit{True{}}}}:S.Value},none())

def failed(+m: Nat, +l: Scan.Letter, +n: Nat) -> {none() == judge(m,l,P.checked(n,False{})) : S.Value}:
  match l:
    case Scan.Absent{}: {==}
    case Scan.Kilo{}: {==}
    case Scan.Mega{}: {==}
    case Scan.Giga{}: {==}
    case Scan.Tera{}: {==}

def verdict(+m: Nat, +l: Scan.Letter, +n: Nat, all: Bool) ->
  {S.choose(S.bit(Bool.not(all)),none(),accepted(l,n)) == judge(m,l,P.checked(n,all)) : S.Value}:
  match all:
    case True{}: fitted(m,l,n)
    case False{}: failed(m,l,n)

def left(+m: Nat, +l: Scan.Letter, +n: Nat, moved: Bool, +all: Bool) ->
  {S.choose(S.bit(moved),S.choose(S.bit(Bool.not(all)),none(),accepted(l,n)),none()) ==
    judge(m,l,S.choose(S.bit(moved),P.checked(n,all),P.checked(0n,False{}))) : S.Value}:
  match moved:
    case True{}: verdict(m,l,n,all)
    case False{}: failed(m,l,0n)

# The caller's view of whatever the reader returns.
def whole(+m: Nat, +l: Scan.Letter, +len: Nat, r: S.Value) -> S.Value:
  +r = r
  judge(m,l,D.close(S.Modulo{m},S.word(len),r))

def closed(+l: Scan.Letter, +len: Nat, +xs: List<&2,Nat>, +v: Nat, +n: Nat, +m: Nat, +tail: S.Value) ->
  {trip(l,len,xs,v,n,whole(m,l,len,tail)) == whole(m,l,len,
      E.branch(len,S.count(xs),W.byte(xs,v),v,n,A.exits(0n,v,n),E.out(0n,False{},v),tail)) : S.Value}:
  +b = W.byte(xs,v)
  +q = E.quota(E.digit(b))
  +past = Cmp.is_ge(Z.compare(v,len))
  +over = Nat.is_ge(v,len)
  +held = Nat.is_lt(v,S.count(xs))
  +low = Nat.is_lt(b,48n)
  +high = Nat.is_gt(b,57n)
  +safe = S.div_safe(q,10n)
  +fits = Cmp.is_le(Z.compare(n,S.quotient(q,10n)))
  +end = D.close(S.Modulo{m},S.word(len),tail)
  +stop = P.checked(0n,False{})
  %P.closed(len,xs,0n,v,n,m,tail) : {trip(l,len,xs,v,n,judge(m,l,end)) == judge(m,l,_) : S.Value}
  %Equal.sym(S.Value,judge(m,l,P.shape(past,over,held,low,high,safe,fits,P.exits(len,0n,v,n),stop,end)),
      P.shape(past,over,held,low,high,safe,fits,judge(m,l,P.exits(len,0n,v,n)),judge(m,l,stop),judge(m,l,end)),
      spread(m,l,past,over,held,low,high,safe,fits,P.exits(len,0n,v,n),stop,end)) :
    {trip(l,len,xs,v,n,judge(m,l,end)) == _ : S.Value}
  %left(m,l,n,Nat.is_ne(v,0n),Nat.is_eq(v,len)) :
    {trip(l,len,xs,v,n,judge(m,l,end)) == P.shape(past,over,held,low,high,safe,fits,_,judge(m,l,stop),judge(m,l,end)) : S.Value}
  %failed(m,l,0n) :
    {trip(l,len,xs,v,n,judge(m,l,end)) == P.shape(past,over,held,low,high,safe,fits,exits(l,len,v,n),_,judge(m,l,end)) : S.Value}
  {==}
