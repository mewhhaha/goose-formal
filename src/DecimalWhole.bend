import Base
import ./Bounds.bend as A
import ./DecimalRun.bend as R
import ./DecimalScan.bend as D
import ./DecimalText.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z

# A caller that requires the reader to take the whole text.
def Reach(+rest: List<&2,Nat>, +at: Nat, +len: Nat) -> Data:
  {Nat.add(S.count(rest),at) == len : Nat}

def Ends(+at: Nat, +len: Nat, +all: Bool) -> Data:
  {Nat.is_eq(at,len) == all : Bool}

# The reader stops at the end only after taking every byte.
def ended(+at: Nat, +len: Nat, link: {at == len : Nat}) -> Ends(at,len,True{}):
  %link : Ends(at,_,True{})
  R.same_start(at)

def apart(k: Nat, at: Nat) -> {Nat.is_eq(at,1n+Nat.add(k,at)) == False{} : Bool}:
  match at:
    case 0n: {==}
    case 1n+ +i:
      +k = k
      %Equal.sym(Nat,Nat.add(k,1n+i),1n+Nat.add(k,i),A.right_succ(k,i)) : {Nat.is_eq(i,_) == False{} : Bool}
      apart(k,i)

def early(+k: Nat, +at: Nat, +len: Nat, link: {1n+Nat.add(k,at) == len : Nat}) -> Ends(at,len,False{}):
  %link : Ends(at,_,False{})
  apart(k,at)

def closed(+n: Nat, +some: Bool, +at: Nat, +len: Nat, +all: Bool, ends: Ends(at,len,all)) ->
  {D.close(S.Exact{},S.word(len),S.Good{T.answer(n,some,at)}) == S.Good{T.result(n,some,all)} : S.Value}:
  match some:
    case False{}: {==}
    case True{}:
      %Equal.sym(Bool,Nat.is_eq(at,len),all,ends) :
        {S.apply(~S.pair,S.word(n),S.bit(_)) == S.Good{T.result(n,True{},all)} : S.Value}
      {==}

def Match(+len: Nat, r: S.Atom, w: S.Atom) -> Type:
  {D.close(S.Exact{},S.word(len),S.Good{r}) == S.Good{w} : S.Value}

def chosen(digit: Bool, high: Bool, +n: Nat, +some: Bool, +at: Nat, +len: Nat, +r: S.Atom, +w: S.Atom,
           ends: Ends(at,len,False{}), more: Match(len,r,w)) ->
  Match(len,Bool.pick(S.Atom,digit,Bool.pick(S.Atom,high,T.answer(0n,False{},at),r),T.answer(n,some,at)),
    Bool.pick(S.Atom,digit,Bool.pick(S.Atom,high,T.result(0n,False{},False{}),w),T.result(n,some,False{}))):
  match digit high:
    case False{} _: closed(n,some,at,len,False{},ends)
    case True{} True{}: {==}
    case True{} False{}: more

def whole(+rest: List<&2,Nat>, +n: Nat, +at: Nat, +some: Bool, +len: Nat, +link: Reach(rest,at,len)) ->
  Match(len,T.number(rest,n,at,some),T.whole(rest,n,some)):
  match rest:
    case Nil{}:
      closed(n,some,at,len,True{},ended(at,len,link))
    case +x <> +t:
      +next = T.append(n,x)
      chosen(T.digit(x),Z.high(63n,next),n,some,at,len,T.number(t,next,1n+at,True{}),T.whole(t,next,True{}),
        early(S.count(t),at,len,link),
        whole(t,next,1n+at,True{},len,
          %Equal.sym(Nat,Nat.add(S.count(t),1n+at),1n+Nat.add(S.count(t),at),A.right_succ(S.count(t),at)) : {_ == len : Nat}
          link))

def read(+xs: List<&2,Nat>, +inside: Bool) ->
  Match(S.count(xs),T.number(Bool.pick(List<&2,Nat>,inside,xs,Nil{}),0n,0n,False{}),
    T.whole(Bool.pick(List<&2,Nat>,inside,xs,Nil{}),0n,False{})):
  match inside:
    case False{}: {==}
    case True{}: whole(xs,0n,0n,False{},S.count(xs),A.right_zero(S.count(xs)))

def exact(+xs: List<&2,Nat>) ->
  {D.close(S.Exact{},S.word(S.count(xs)),D.trip(1n+S.count(xs),S.Exact{},S.view(xs),S.word(0n),S.word(0n),S.word(0n))) ==
    S.Good{T.whole(T.signed(xs),0n,False{})} : S.Value}:
  +n = S.count(xs)
  +z = S.word(0n)
  %Equal.sym(S.Value,D.trip(1n+n,S.Exact{},S.view(xs),z,z,z),S.Good{T.number(T.signed(xs),0n,0n,False{})},R.number(xs,0n,{==})) :
    {D.close(S.Exact{},S.word(n),_) == S.Good{T.whole(T.signed(xs),0n,False{})} : S.Value}
  read(xs,Cmp.is_lt(Z.compare(0n,n)))
