import Base
import ./Bounds.bend as Bounds
import ./CacheFrame.bend as A
import ./HashWords.bend as H
import ./LAWS.bend as L
import ./FieldReads.bend as N
import ./FieldViews.bend as V
import ./FieldWords.bend as M
import ./SelectedFlow.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeCode.bend as O
import ./SpongeWindow.bend as Window
import ./Target.bend as Target
import ./Token.bend as K
import ./TokenWindow.bend as KW
import ./Wasm.bend as W

# The code of the inner block, cut at its checks.
def past_sign() -> W.Code: O.back(4n,N.inner())
def past_size() -> W.Code: O.back(19n,N.inner())
def past_bound() -> W.Code: O.back(36n,N.inner())
def past_text() -> W.Code: O.back(94n,N.inner())
def call() -> W.Code: W.Call{W.Groups{125n,12n},2n,Target.callee1661(),W.End{}}

def cut_sign() -> {O.front(4n,N.inner(),past_sign()) == N.inner() : W.Code}: {==}
def cut_size() -> {O.front(15n,O.back(4n,N.inner()),past_size()) == past_sign() : W.Code}: {==}
def cut_bound() -> {O.front(17n,O.back(19n,N.inner()),past_bound()) == past_size() : W.Code}: {==}
def cut_text() -> {O.front(58n,O.back(36n,N.inner()),past_text()) == past_bound() : W.Code}: {==}
def cut_call() -> {O.front(12n,O.back(94n,N.inner()),call()) == past_text() : W.Code}: {==}

# The bytes of one token, with both of its bounds checked.
def bytes(+e: M.Entry,+y: Nat,+h: H.State,+m: Nat,+l: Nat) -> S.Value:
  +r = N.row(e,y)
  S.within(Nat.is_le(K.stop(r),S.count(N.text(e))),S.within(Nat.is_le(K.start(r),K.stop(r)),V.hashed(h,m,l,L.piece(N.text(e),r))))

def token(+e: M.Entry,+y: Nat,+h: H.State,+m: Nat,+l: Nat) -> S.Value:
  S.within(Nat.is_lt(y,S.rows(N.tokens(e))),bytes(e,y,h,m,l))

def counted(+text: List<&2,Nat>,+r: List<&2,Nat>,hi: Bounds.Truth(Nat.is_le(K.stop(r),S.count(text))),
    lo: Bounds.Truth(Nat.is_le(K.start(r),K.stop(r)))) ->
  {S.count(L.piece(text,r)) == Nat.sub(K.stop(r),K.start(r)) : Nat}:
  Window.sized(K.start(r),Nat.sub(K.stop(r),K.start(r)),text,KW.fit(K.start(r),K.stop(r),S.count(text),(lo,hi)))

def truth(b: Bool,ok: {b == True{} : Bool}) -> Bounds.Truth(b):
  %Equal.sym(Bool,b,True{},ok) : Bounds.Truth(_)
  Unit{}

# The callee starts with the bytes of the token.
def prepared(+e: M.Entry,+r: List<&2,Nat>,+h: H.State,hi: Bounds.Truth(Nat.is_le(K.stop(r),S.count(N.text(e)))),
    +lo: {Nat.is_le(K.start(r),K.stop(r)) == True{} : Bool}) ->
  {V.start(e,K.start(r),L.piece(N.text(e),r),h) == N.joined(e,K.start(r),S.difference(64n,K.stop(r),K.start(r)),h) : W.Flow}:
  %Equal.sym(Nat,S.difference(64n,K.stop(r),K.start(r)),Nat.sub(K.stop(r),K.start(r)),V.exact(K.start(r),K.stop(r),truth(Nat.is_le(K.start(r),K.stop(r)),lo))) :
    {V.start(e,K.start(r),L.piece(N.text(e),r),h) == N.joined(e,K.start(r),_,h) : W.Flow}
  V.opened(e,K.start(r),Nat.sub(K.stop(r),K.start(r)),L.piece(N.text(e),r),h,counted(N.text(e),r,hi,truth(Nat.is_le(K.start(r),K.stop(r)),lo)),{==})

def call_run(+e: M.Entry,+x: Nat,+y: Nat,+t: N.Temps,+h: H.State,+m: Nat,+l: Nat,+u: Nat) -> W.Flow:
  W.limited_in(past_text(),N.waiting(e,N.reading(e,x,y,t),h),m,l,u)

def sum(+r: List<&2,Nat>) -> Nat: Nat.add(K.start(r),S.difference(64n,K.stop(r),K.start(r)))

def invoked(+e: M.Entry,+x: Nat,+y: Nat,+t: N.Temps,+h: H.State,+m: Nat,+l: Nat,+u: Nat,
    +lo: {Nat.is_le(K.start(N.row(e,y)),K.stop(N.row(e,y))) == True{} : Bool}) ->
  {V.view(V.Inner{},call_run(e,x,y,t,h,m,l,u),m,l,u) ==
   S.within(Nat.is_le(sum(N.row(e,y)),S.count(N.text(e))),V.hashed(h,m,l,L.piece(N.text(e),N.row(e,y)))) : S.Value}:
  +r = N.row(e,y)
  +ls = N.reading(e,x,y,t)
  +xs = L.piece(N.text(e),r)
  +out = V.hashed(h,m,l,xs)
  +n = S.count(N.text(e))
  V.check(V.Inner{},call_run(e,x,y,t,h,m,l,u),Nat.is_le(sum(r),n),
    V.returning(W.limited_in(Target.callee1661(),N.joined(e,K.start(r),S.difference(64n,K.stop(r),K.start(r)),h),m,l,u),ls,m,l,u),out,m,l,u,
    %cut_call() : {P.path(W.limited_in(_,N.waiting(e,ls,h),m,l,u)) == Bool.pick(W.Flow,Nat.is_le(sum(r),n),
      P.path(V.returning(W.limited_in(Target.callee1661(),N.joined(e,K.start(r),S.difference(64n,K.stop(r),K.start(r)),h),m,l,u),ls,m,l,u)),W.Trap{}) : W.Flow}
    N.called(e,x,y,t,h,W.Groups{125n,12n},Target.callee1661(),m,l,u),
    fits =>
      %prepared(e,r,h,%V.back(K.start(r),K.stop(r),truth(Nat.is_le(K.start(r),K.stop(r)),lo)) : Bounds.Truth(Nat.is_le(_,n)) fits,lo) :
        {V.view(V.Inner{},V.returning(W.limited_in(Target.callee1661(),_,m,l,u),ls,m,l,u),m,l,u) == out : S.Value}
      V.answered(e,K.start(r),xs,h,ls,m,l,u))

def over(a: Nat,b: Nat) -> {Nat.is_gt(a,b) == Bool.not(Nat.is_le(a,b)) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+k: {==}
    case 1n+n 0n: {==}
    case 1n+n 1n+k: over(n,k)

def under(b: Nat) -> {False{} == Nat.is_gt(0n,b) : Bool}:
  match b:
    case 0n: {==}
    case 1n+k: {==}

def above(a: Nat,+b: Nat) -> {W.greater(a,b) == Bool.not(Nat.is_le(a,b)) : Bool}:
  match a:
    case 0n: %over(0n,b) : {False{} == _ : Bool}
      under(b)
    case 1n+n: over(1n+n,b)

def both(q: Bool,+out: S.Value) ->
  {Bool.pick(S.Value,Bool.or(Bool.not(True{}),Bool.not(q)),S.Fault{},S.within(q,out)) == S.within(q,S.within(True{},out)) : S.Value}:
  match q:
    case True{}: {==}
    case False{}: {==}

def neither(q: Bool,+out: S.Value) ->
  {S.Fault{} == S.within(q,S.within(False{},out)) : S.Value}:
  match q:
    case True{}: {==}
    case False{}: {==}

# The machine asks for the opposite of both bounds, and the end of the
# bytes that it passes on is the second position again.
def kept(p: Bool,+q: Bool,+again: Bool,+out: S.Value,go: {p == True{} : Bool} -> {again == q : Bool}) ->
  {Bool.pick(S.Value,Bool.or(Bool.not(p),Bool.not(q)),S.Fault{},S.within(again,out)) == S.within(q,S.within(p,out)) : S.Value}:
  match p:
    case True{}:
      %Equal.sym(Bool,again,q,go({==})) : {Bool.pick(S.Value,Bool.or(Bool.not(True{}),Bool.not(q)),S.Fault{},S.within(_,out)) == S.within(q,S.within(True{},out)) : S.Value}
      both(q,out)
    case False{}: neither(q,out)
