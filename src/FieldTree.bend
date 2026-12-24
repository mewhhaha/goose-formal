import Base
import ./Bounds.bend as Bounds
import ./CacheFrame.bend as A
import ./HashFrame.bend as F
import ./HashWords.bend as H
import ./LAWS.bend as L
import ./FieldReads.bend as N
import ./FieldViews.bend as V
import ./FieldBytes.bend as C
import ./FieldWords.bend as M
import ./SelectedFlow.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeCode.bend as O
import ./SpongeReply.bend as Reply
import ./SpongeStage.bend as Stage
import ./Token.bend as K
import ./Wasm.bend as W

# Both bounds at once, as the machine tests them.
def refused(+r: List<&2,Nat>,+n: Nat) ->
  {N.outside(r,n) == Bool.or(Bool.not(Nat.is_le(K.start(r),K.stop(r))),Bool.not(Nat.is_le(K.stop(r),n))) : Bool}:
  %C.above(K.start(r),K.stop(r)) : {N.outside(r,n) == Bool.or(_,Bool.not(Nat.is_le(K.stop(r),n))) : Bool}
  %C.above(K.stop(r),n) : {N.outside(r,n) == Bool.or(W.greater(K.start(r),K.stop(r)),_) : Bool}
  {==}

def sorted(p: Bool,+q: Bool,ok: {Bool.or(Bool.not(p),Bool.not(q)) == False{} : Bool}) -> {p == True{} : Bool}:
  match p:
    case True{}: {==}
    case False{}: Equal.sym(Bool,True{},False{},ok)

def ordered(+r: List<&2,Nat>,+n: Nat,ok: {N.outside(r,n) == False{} : Bool}) -> {Nat.is_le(K.start(r),K.stop(r)) == True{} : Bool}:
  +p = Nat.is_le(K.start(r),K.stop(r))
  +q = Nat.is_le(K.stop(r),n)
  sorted(p,q,Equal.trans(Bool,Bool.or(Bool.not(p),Bool.not(q)),N.outside(r,n),False{},
    Equal.sym(Bool,N.outside(r,n),Bool.or(Bool.not(p),Bool.not(q)),refused(r,n)),ok))

def ends(+r: List<&2,Nat>,+n: Nat,lo: {Nat.is_le(K.start(r),K.stop(r)) == True{} : Bool}) ->
  {Nat.is_le(C.sum(r),n) == Nat.is_le(K.stop(r),n) : Bool}:
  %Equal.sym(Nat,C.sum(r),K.stop(r),V.back(K.start(r),K.stop(r),C.truth(Nat.is_le(K.start(r),K.stop(r)),lo))) :
    {Nat.is_le(_,n) == Nat.is_le(K.stop(r),n) : Bool}
  {==}

def bounded(+r: List<&2,Nat>,+n: Nat,+out: S.Value) ->
  {Bool.pick(S.Value,N.outside(r,n),S.Fault{},S.within(Nat.is_le(C.sum(r),n),out)) ==
   S.within(Nat.is_le(K.stop(r),n),S.within(Nat.is_le(K.start(r),K.stop(r)),out)) : S.Value}:
  %Equal.sym(Bool,N.outside(r,n),Bool.or(Bool.not(Nat.is_le(K.start(r),K.stop(r))),Bool.not(Nat.is_le(K.stop(r),n))),refused(r,n)) :
    {Bool.pick(S.Value,_,S.Fault{},S.within(Nat.is_le(C.sum(r),n),out)) ==
     S.within(Nat.is_le(K.stop(r),n),S.within(Nat.is_le(K.start(r),K.stop(r)),out)) : S.Value}
  C.kept(Nat.is_le(K.start(r),K.stop(r)),Nat.is_le(K.stop(r),n),Nat.is_le(C.sum(r),n),out,lo => ends(r,n,lo))

# The token's row is in the table, and its text inside the record's text.
def spanned(+e: M.Entry,+x: Nat,+y: Nat,+t: N.Temps,+h: H.State,+m: Nat,+l: Nat,+u: Nat) ->
  {V.view(V.Inner{},W.limited_in(C.past_bound(),N.at(N.token_table(e,N.inside(e,x,y,t)),h),m,l,u),m,l,u) == C.token(e,y,h,m,l) : S.Value}:
  +r = N.row(e,y)
  +n = S.count(N.text(e))
  +b = N.outside(r,n)
  +on = N.waiting(e,N.reading(e,x,y,t),h)
  +g = W.limited_in(C.past_text(),W.Fork{b,W.Trap{},on},m,l,u)
  +at = N.at(N.token_table(e,N.inside(e,x,y,t)),h)
  +answer = V.hashed(h,m,l,L.piece(N.text(e),r))
  +inner = S.within(Nat.is_le(C.sum(r),n),answer)
  V.check(V.Inner{},W.limited_in(C.past_bound(),at,m,l,u),Nat.is_lt(y,S.rows(N.tokens(e))),g,C.bytes(e,y,h,m,l),m,l,u,
    %C.cut_text() : {P.path(W.limited_in(_,at,m,l,u)) == Bool.pick(W.Flow,Nat.is_lt(y,S.rows(N.tokens(e))),P.path(g),W.Trap{}) : W.Flow}
    N.spanned(e,x,y,t,h,C.past_text(),m,l,u),
    known => Equal.trans(S.Value,V.view(V.Inner{},g,m,l,u),Bool.pick(S.Value,b,S.Fault{},inner),C.bytes(e,y,h,m,l),
      V.refuse(V.Inner{},g,C.past_text(),b,on,inner,m,l,u,{==},
        ok => C.invoked(e,x,y,t,h,m,l,u,ordered(r,n,ok))),
      bounded(r,n,answer)))

def twice(c: Cmp,+out: S.Value) -> {Bool.pick(S.Value,Cmp.is_ge(c),S.Fault{},S.within(Cmp.is_lt(c),out)) == S.within(Cmp.is_lt(c),out) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def fetched(+e: M.Entry,+x: Nat,+y: Nat,+t: N.Temps,+h: H.State,+m: Nat,+l: Nat,+u: Nat) ->
  {V.view(V.Inner{},W.limited_in(C.past_size(),N.at(N.inside(e,x,y,t),h),m,l,u),m,l,u) == C.token(e,y,h,m,l) : S.Value}:
  +c = Nat.cmp(y,S.rows(N.tokens(e)))
  +at = N.at(N.inside(e,x,y,t),h)
  +on = N.at(N.token_table(e,N.inside(e,x,y,t)),h)
  +f = W.limited_in(C.past_size(),at,m,l,u)
  Equal.trans(S.Value,V.view(V.Inner{},f,m,l,u),Bool.pick(S.Value,Cmp.is_ge(c),S.Fault{},C.token(e,y,h,m,l)),C.token(e,y,h,m,l),
    V.refuse(V.Inner{},f,C.past_bound(),Cmp.is_ge(c),on,C.token(e,y,h,m,l),m,l,u,
      %C.cut_bound() : {P.path(W.limited_in(_,at,m,l,u)) == P.path(W.limited_in(C.past_bound(),W.Fork{Cmp.is_ge(c),W.Trap{},on},m,l,u)) : W.Flow}
      N.fetched(e,x,y,t,h,C.past_bound(),m,l,u),
      ok => spanned(e,x,y,t,h,m,l,u)),
    twice(c,C.bytes(e,y,h,m,l)))

# A field without a name keeps the hash of its number.
def read(+e: M.Entry,+y: Nat,+h: H.State,+m: Nat,+l: Nat) -> S.Value:
  Bool.pick(S.Value,Cmp.is_lt(Z.compare(y,0n)),S.Good{H.atom(h)},
    Bool.pick(S.Value,Cmp.is_ge(Z.compare(y,S.rows(N.tokens(e)))),S.Good{H.atom(h)},C.token(e,y,h,m,l)))

def inner(+e: M.Entry,+x: Nat,+y: Nat,+t: N.Temps,+h: H.State,+m: Nat,+l: Nat,+u: Nat) ->
  {V.view(V.Inner{},W.limited_in(N.inner(),N.at(N.inside(e,x,y,t),h),m,l,u),m,l,u) == read(e,y,h,m,l) : S.Value}:
  +ls = N.inside(e,x,y,t)
  +at = N.at(ls,h)
  +past = Cmp.is_ge(Z.compare(y,S.rows(N.tokens(e))))
  V.turn(V.Inner{},W.limited_in(N.inner(),at,m,l,u),C.past_sign(),Cmp.is_lt(Z.compare(y,0n)),ls,h,at,
    Bool.pick(S.Value,past,S.Good{H.atom(h)},C.token(e,y,h,m,l)),m,l,u,
    %C.cut_sign() : {P.path(W.limited_in(_,at,m,l,u)) ==
      P.path(W.limited_in(C.past_sign(),W.Fork{Cmp.is_lt(Z.compare(y,0n)),W.Jump{0n,ls,N.state(h)},at},m,l,u)) : W.Flow}
    N.negative(e,x,y,t,h,C.past_sign(),m,l,u),
    low => V.turn(V.Inner{},W.limited_in(C.past_sign(),at,m,l,u),C.past_size(),past,ls,h,at,C.token(e,y,h,m,l),m,l,u,
      %C.cut_size() : {P.path(W.limited_in(_,at,m,l,u)) ==
        P.path(W.limited_in(C.past_size(),W.Fork{past,W.Jump{0n,ls,N.state(h)},at},m,l,u)) : W.Flow}
      N.beyond(e,x,y,t,h,C.past_size(),m,l,u),
      high => fetched(e,x,y,t,h,m,l,u)))

# The found block: a negative number is followed by the field's name.
def past_number() -> W.Code: O.back(4n,N.found())
def reads() -> W.Code: O.back(39n,N.found())
def cut_number() -> {O.front(4n,N.found(),past_number()) == N.found() : W.Code}: {==}
def cut_node() -> {O.front(35n,O.back(4n,N.found()),reads()) == past_number() : W.Code}: {==}
def cut_reads() -> {W.Block{N.inner(),W.End{}} == reads() : W.Code}: {==}

def flat(+f: W.Flow,+m: Nat,+l: Nat,+u: Nat) ->
  {V.view(V.Found{},W.limited_in(W.End{},W.leave(f),m,l,u),m,l,u) == V.view(V.Inner{},f,m,l,u) : S.Value}:
  %Equal.sym(W.Flow,W.limited_in(W.End{},W.leave(f),m,l,u),W.leave(f),P.end_limit(W.leave(f),m,u,l)) :
    {V.view(V.Found{},_,m,l,u) == V.view(V.Inner{},f,m,l,u) : S.Value}
  {==}

def block(+body: W.Code,+ls: W.Locals,h: H.State,+m: Nat,+l: Nat,+u: Nat) ->
  {V.view(V.Found{},W.limited_in(W.Block{body,W.End{}},N.at(ls,h),m,l,u),m,l,u) ==
   V.view(V.Inner{},W.limited_in(body,N.at(ls,h),m,l,u),m,l,u) : S.Value}:
  match h:
    case H.Hash{+a,+b,+c,+d,+k}:
      +f = W.limited_in(body,N.at(ls,H.Hash{a,b,c,d,k}),m,l,u)
      %flat(f,m,l,u) : {V.view(V.Found{},W.limited_in(W.Block{body,W.End{}},N.at(ls,H.Hash{a,b,c,d,k}),m,l,u),m,l,u) == _ : S.Value}
      {==}

# What the found block leaves, after the number x of the field.
def value(+e: M.Entry,+x: Nat,+h: H.State,+m: Nat,+l: Nat) -> S.Value:
  Bool.pick(S.Value,Cmp.is_ge(Z.compare(x,0n)),S.Good{H.atom(h)},
    S.within(Nat.is_lt(N.id(e),S.rows(N.nodes(e))),read(e,N.named(e),h,m,l)))

def gated(+q: V.Depth,+f: W.Flow,c: Cmp,+g: W.Flow,+out: S.Value,+m: Nat,+l: Nat,+u: Nat,
    ok: {P.path(f) == N.gate(c,P.path(g)) : W.Flow},go: {V.view(q,g,m,l,u) == out : S.Value}) ->
  {V.view(q,f,m,l,u) == S.within(Cmp.is_lt(c),out) : S.Value}:
  match c:
    case LT{}: Equal.trans(S.Value,V.view(q,f,m,l,u),V.view(q,g,m,l,u),out,V.alike(q,f,g,m,l,u,ok),go)
    case EQ{}: V.reach(q,f,W.Trap{},S.Fault{},m,l,u,ok,V.gone(q,m,l,u))
    case GT{}: V.reach(q,f,W.Trap{},S.Fault{},m,l,u,ok,V.gone(q,m,l,u))

def found(+e: M.Entry,+x: Nat,+t: N.Temps,+h: H.State,+m: Nat,+l: Nat,+u: Nat) ->
  {V.view(V.Found{},W.limited_in(N.found(),N.at(N.rest(e,x,t),h),m,l,u),m,l,u) == value(e,x,h,m,l) : S.Value}:
  +ls = N.rest(e,x,t)
  +at = N.at(ls,h)
  +y = N.named(e)
  +c = Nat.cmp(N.id(e),S.rows(N.nodes(e)))
  +g = W.limited_in(reads(),N.at(N.inside(e,x,y,t),h),m,l,u)
  +b = Cmp.is_ge(Z.compare(x,0n))
  V.turn(V.Found{},W.limited_in(N.found(),at,m,l,u),past_number(),b,ls,h,at,S.within(Cmp.is_lt(c),read(e,y,h,m,l)),m,l,u,
    %cut_number() : {P.path(W.limited_in(_,at,m,l,u)) == P.path(W.limited_in(past_number(),W.Fork{b,W.Jump{0n,ls,N.state(h)},at},m,l,u)) : W.Flow}
    N.asked(e,x,t,h,past_number(),m,l,u),
    below => gated(V.Found{},W.limited_in(past_number(),at,m,l,u),c,g,read(e,y,h,m,l),m,l,u,
      %cut_node() : {P.path(W.limited_in(_,at,m,l,u)) == N.gate(c,P.path(g)) : W.Flow}
      N.looked(e,x,t,h,reads(),m,l,u),
      %cut_reads() : {V.view(V.Found{},W.limited_in(_,N.at(N.inside(e,x,y,t),h),m,l,u),m,l,u) == read(e,y,h,m,l) : S.Value}
      Equal.trans(S.Value,V.view(V.Found{},W.limited_in(W.Block{N.inner(),W.End{}},N.at(N.inside(e,x,y,t),h),m,l,u),m,l,u),
        V.view(V.Inner{},W.limited_in(N.inner(),N.at(N.inside(e,x,y,t),h),m,l,u),m,l,u),read(e,y,h,m,l),
        block(N.inner(),N.inside(e,x,y,t),h,m,l,u),inner(e,x,y,t,h,m,l,u))))
