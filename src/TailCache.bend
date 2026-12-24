import Base
import ./Bits.bend as B
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./RegionCache.bend as C
import ./RegionCacheSource.bend as Y
import ./Semantics.bend as S
import ./SizeBounds.bend as L
import ./SizeClass.bend as D
import ./StorageCache.bend as E
import ./TailRule.bend as U
import ./ImageTypeRule.bend as X

# Memo bits 24 and 25 on whole values, for the source and for the model.
def decode(+ys: U.Rows(),+i: Nat,+inside: Bool,+fits: Bool) ->
  {E.get(ys,i,24n,inside,S.within(fits,S.word(B.low(32n,i)))) == S.within(Bool.and(inside,fits),E.encode(U.lookup(ys,i))) : S.Value}:
  match inside fits:
    case True{} True{}:
      +old = B.high(24n,M.bits(ys,i))
      E.unpack(Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(old),B.odd(B.half(old)))
    case True{} False{}: {==}
    case False{} _: {==}

def plain(+p: S.Policy,+ys: U.Rows(),+i: Nat) ->
  {E.get(ys,i,24n,Nat.is_lt(i,S.rows(ys)),S.cast32(p,S.word(i))) ==
   S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),E.encode(U.lookup(ys,i))) : S.Value}:
  +live = Nat.is_lt(i,S.rows(ys))
  +tag = S.cast32(p,S.word(i))
  %Equal.sym(S.Value,tag,S.within(D.valid_key(p,i),S.word(B.low(32n,i))),Y.cast(p,i)) :
    {E.get(ys,i,24n,live,_) == S.within(Bool.and(live,D.valid_key(p,i)),E.encode(U.lookup(ys,i))) : S.Value}
  decode(ys,i,live,D.valid_key(p,i))

def checked(+ys: U.Rows(),+i: Nat,+live: Bool,+small: Bool,+one: {Nat.is_lt(i,S.rows(ys)) == live : Bool},
            +two: {L.small(i) == small : Bool}) ->
  {S.choose(M.valid(live,small),E.get(ys,i,24n,live,S.cast32(S.Exact{},S.word(i))),S.Fault{}) ==
   S.within(Bool.and(live,small),E.encode(U.lookup(ys,i))) : S.Value}:
  match live small:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      +goal = S.within(True{},E.encode(U.lookup(ys,i)))
      %one : {E.get(ys,i,24n,_,S.cast32(S.Exact{},S.word(i))) == goal : S.Value}
      %L.width(i,two) : {E.get(ys,i,24n,Nat.is_lt(i,S.rows(ys)),S.cast32(S.Exact{},S.word(i))) == S.within(_,E.encode(U.lookup(ys,i))) : S.Value}
      %one : {E.get(ys,i,24n,Nat.is_lt(i,S.rows(ys)),S.cast32(S.Exact{},S.word(i))) == S.within(Bool.and(_,D.valid_key(S.Exact{},i)),E.encode(U.lookup(ys,i))) : S.Value}
      plain(S.Exact{},ys,i)

# The checks of the call are part of the rule, so no key has to pass them.
def loaded(+check: U.Mode,+ys: U.Rows(),+i: Nat) ->
  {E.read(U.strict(check),U.policy(check),ys,i,24n) ==
   S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),U.fits(check,i)),E.encode(U.lookup(ys,i))) : S.Value}:
  match check:
    case U.Plain{+p}: plain(p,ys,i)
    case U.Checked{}: checked(ys,i,Nat.is_lt(i,S.rows(ys)),L.small(i),{==},{==})

# The shift stays a variable in every step. A concrete one would make the
# checker unfold its clear mask in unary.
def stored(+ys: U.Rows(),+i: Nat,+k: Nat,+b: Bool) -> U.Rows():
  I.replace(C.prepared(ys,i),i,k,X.code(b))

def finish(+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,+b: Bool,+inside: Bool,
           +ok: {Nat.is_lt(i,S.rows(ys)) == inside : Bool},+small: E.Small(U.strict(check),i)) ->
  {E.allow(U.strict(check),M.valid(inside,L.small(i)),E.allow(U.strict(check),M.valid(inside,L.small(i)),
     I.after(E.allow(U.strict(check),M.valid(inside,L.small(i)),S.within(inside,Y.input(xs,C.prepared(ys,i)))),i,k,X.code(b)))) ==
   S.within(inside,Y.input(xs,stored(ys,i,k,b))) : S.Value}:
  match inside:
    case False{}: E.outside(U.strict(check),L.small(i),i,k,X.code(b))
    case True{}:
      +zs = C.prepared(ys,i)
      +g = M.valid(True{},L.small(i))
      +v = Y.input(xs,zs)
      +w = I.after(v,i,k,X.code(b))
      +goal = Y.input(xs,stored(ys,i,k,b))
      +yes : {Bool.pick(Bool,U.strict(check),True{},True{}) == True{} : Bool} = E.same(U.strict(check))
      %Equal.sym(S.Value,E.allow(U.strict(check),g,v),v,E.permit(U.strict(check),True{},L.small(i),v,yes,small)) :
        {E.allow(U.strict(check),g,E.allow(U.strict(check),g,I.after(_,i,k,X.code(b)))) == goal : S.Value}
      %Equal.sym(S.Value,E.allow(U.strict(check),g,w),w,E.permit(U.strict(check),True{},L.small(i),w,yes,small)) :
        {E.allow(U.strict(check),g,_) == goal : S.Value}
      %Equal.sym(S.Value,E.allow(U.strict(check),g,w),w,E.permit(U.strict(check),True{},L.small(i),w,yes,small)) : {_ == goal : S.Value}
      E.insert(xs,zs,i,k,X.code(b),%Equal.sym(Nat,S.rows(zs),S.rows(ys),I.size(ys,i,B.low(32n,i))) :
        {Nat.is_lt(i,_) == True{} : Bool} ok)

def written(+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,+b: Bool,
            valid: {D.valid_key(U.policy(check),i) == True{} : Bool},small: E.Small(U.strict(check),i)) ->
  {E.checked(U.strict(check),U.policy(check),xs,ys,i,k,X.code(b),M.valid(Nat.is_lt(i,S.rows(ys)),L.small(i))) ==
   S.within(Nat.is_lt(i,S.rows(ys)),Y.input(xs,stored(ys,i,k,b))) : S.Value}:
  +p : S.Policy = U.policy(check)
  +in = Nat.is_lt(i,S.rows(ys))
  +g = M.valid(in,L.small(i))
  %Equal.sym(S.Value,Y.prepare(p,Y.input(xs,ys),i),S.within(in,Y.input(xs,C.prepared(ys,i))),Y.ready(p,xs,ys,i,valid)) :
    {E.allow(U.strict(check),g,E.allow(U.strict(check),g,I.after(E.allow(U.strict(check),g,_),i,k,X.code(b)))) == S.within(in,Y.input(xs,stored(ys,i,k,b))) : S.Value}
  finish(check,xs,ys,i,k,b,in,{==},small)

def saved(+ys: U.Rows(),+i: Nat,+b: Bool) -> {stored(ys,i,24n,b) == U.changed(ys,i,b) : U.Rows()}:
  {==}

def valid(+check: U.Mode,+i: Nat,+ok: {U.fits(check,i) == True{} : Bool}) -> {D.valid_key(U.policy(check),i) == True{} : Bool}:
  match check:
    case U.Plain{+p}: ok
    case U.Checked{}: L.width(i,ok)

def small(+check: U.Mode,+i: Nat,+ok: {U.fits(check,i) == True{} : Bool}) -> E.Small(U.strict(check),i):
  match check:
    case U.Plain{+p}: {==}
    case U.Checked{}: ok

def put(+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+b: Bool,-f: @+k: Nat -> S.Value,
        +ok: {U.fits(check,i) == True{} : Bool},
        call: @+k: Nat -> {f(k) == E.checked(U.strict(check),U.policy(check),xs,ys,i,k,X.code(b),M.valid(Nat.is_lt(i,S.rows(ys)),L.small(i))) : S.Value}) ->
  {f(24n) == S.within(Nat.is_lt(i,S.rows(ys)),Y.input(xs,U.changed(ys,i,b))) : S.Value}:
  %saved(ys,i,b) : {f(24n) == S.within(Nat.is_lt(i,S.rows(ys)),Y.input(xs,_)) : S.Value}
  Equal.trans(S.Value,f(24n),E.checked(U.strict(check),U.policy(check),xs,ys,i,24n,X.code(b),M.valid(Nat.is_lt(i,S.rows(ys)),L.small(i))),
    S.within(Nat.is_lt(i,S.rows(ys)),Y.input(xs,stored(ys,i,24n,b))),call(24n),written(check,xs,ys,i,24n,b,valid(check,i,ok),small(check,i,ok)))
