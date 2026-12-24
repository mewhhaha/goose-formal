import Base
import ./Bits.bend as B
import ./LinkedGuard.bend as H
import ./ImageTypeRule.bend as X
import ./RegionCache.bend as C
import ./RegionCacheSource.bend as Y
import ./Semantics.bend as S
import ./Signed.bend as Q
import ./SizeClass.bend as D
import ./TailAgree.bend as T
import ./TailCount.bend as N
import ./TailRule.bend as U
import ./TailValue.bend as V

# One field of the prefix scan on whole values. The source and the model
# pass their own nested queries, which read the type of the field first.
def Query() -> Type:
  @+r: S.Value -> @+k: S.Value -> S.Value

# The width call and the rest of the loop also see the pair before them.
def Later() -> Type:
  @+q: S.Value -> @+r: S.Value -> @+k: S.Value -> S.Value

def none(w: S.Value) -> S.Value:
  S.binary(S.Ne{},S.Exact{},w,S.word(0n))

def refuse(fixed: Query(),width: Later(),+r: S.Value,+j: S.Value) -> S.Value:
  V.flow(V.flow(fixed(r,j),+q => +w => V.both(S.invert(S.first(q)),w)),+q => +w =>
    S.choose(S.first(q),V.both(S.bit(True{}),w),V.flow(width(q,w,j),+t => +z => V.both(none(S.first(t)),z))))

def hit(fixed: Query(),width: Later(),+r: S.Value,+j: S.Value) -> S.Value:
  S.choose(V.eq(S.binary(S.BitAnd{64n},S.Exact{},V.node(r,j,1n),S.power(19n)),0n),refuse(fixed,width,r,j),V.both(S.bit(False{}),r))

def Fixed(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+j: Nat,+k: Nat,-f: Query()) -> Type:
  {f(Y.input(xs,zs),S.word(j)) == X.value(xs,U.fixed(check,xs,zs,k)) : S.Value}

# The rule reads a width only for its being zero.
def Width(+m: Nat,+check: U.Mode,+xs: U.Rows(),+j: Nat,+k: Nat,-f: Later()) -> Type:
  @+q: S.Value -> @+zs: U.Rows() -> @+ok: {S.rows(zs) == m : Nat} ->
  {V.flow(f(q,Y.input(xs,zs),S.word(j)),+t => +z => V.both(none(S.first(t)),z)) ==
    X.value(xs,U.flip(U.width(check,xs,zs,k))) : S.Value}

def turned(+xs: U.Rows(),+r: X.Reply) ->
  {V.flow(X.value(xs,r),+q => +w => V.both(S.invert(S.first(q)),w)) == X.value(xs,U.flip(r)) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},zs}: {==}
    case X.Flagged{False{},zs}: {==}

def later(+m: Nat,+check: U.Mode,+xs: U.Rows(),+j: Nat,+k: Nat,+r: X.Reply,-width: Later(),+size: N.Count(m,r),more: Width(m,check,xs,j,k,width)) ->
  {V.flow(X.value(xs,U.flip(r)),+q => +w => S.choose(S.first(q),V.both(S.bit(True{}),w),
     V.flow(width(q,w,S.word(j)),+t => +z => V.both(none(S.first(t)),z)))) ==
   X.value(xs,U.flip(U.also(r,+zs => U.width(check,xs,zs,k),U.keep(False{})))) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},zs}: more(T.reply(xs,False{},zs),zs,size)
    case X.Flagged{False{},zs}: {==}

def refused(+m: Nat,+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+ok: {S.rows(zs) == m : Nat},+j: Nat,+k: Nat,-fixed: Query(),-width: Later(),
            one: Fixed(check,xs,zs,j,k,fixed),more: Width(m,check,xs,j,k,width)) ->
  {V.flow(V.flow(fixed(Y.input(xs,zs),S.word(j)),+q => +w => V.both(S.invert(S.first(q)),w)),+q => +w =>
     S.choose(S.first(q),V.both(S.bit(True{}),w),V.flow(width(q,w,S.word(j)),+t => +z => V.both(none(S.first(t)),z)))) ==
   X.value(xs,U.flip(U.item(check,xs,zs,k))) : S.Value}:
  +r = U.fixed(check,xs,zs,k)
  %Equal.sym(S.Value,fixed(Y.input(xs,zs),S.word(j)),X.value(xs,r),one) :
    {V.flow(V.flow(_,+q => +w => V.both(S.invert(S.first(q)),w)),+q => +w =>
       S.choose(S.first(q),V.both(S.bit(True{}),w),V.flow(width(q,w,S.word(j)),+t => +z => V.both(none(S.first(t)),z)))) ==
     X.value(xs,U.flip(U.item(check,xs,zs,k))) : S.Value}
  %Equal.sym(S.Value,V.flow(X.value(xs,r),+q => +w => V.both(S.invert(S.first(q)),w)),X.value(xs,U.flip(r)),turned(xs,r)) :
    {V.flow(_,+q => +w =>
       S.choose(S.first(q),V.both(S.bit(True{}),w),V.flow(width(q,w,S.word(j)),+t => +z => V.both(none(S.first(t)),z)))) ==
     X.value(xs,U.flip(U.item(check,xs,zs,k))) : S.Value}
  later(m,check,xs,j,k,r,width,N.fixed(m,check,xs,k)(zs,ok),more)

def taken(+m: Nat,+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+ok: {S.rows(zs) == m : Nat},+j: Nat,+k: Nat,+active: Bool,-fixed: Query(),-width: Later(),
          one: Fixed(check,xs,zs,j,k,fixed),more: Width(m,check,xs,j,k,width)) ->
  {S.choose(S.bit(active),refuse(fixed,width,Y.input(xs,zs),S.word(j)),T.reply(xs,False{},zs)) ==
   X.value(xs,U.flip(Bool.pick(X.Reply,active,U.item(check,xs,zs,k),X.Flagged{True{},zs}))) : S.Value}:
  match active:
    case False{}: {==}
    case True{}: refused(m,check,xs,zs,ok,j,k,fixed,width,one,more)

def here(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+j: Nat) -> X.Reply:
  +row = S.row_at(xs,j)
  Bool.pick(X.Reply,D.active(row),U.item(check,xs,zs,D.wide(row,10n)),X.Flagged{True{},zs})

def visited(+m: Nat,+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+ok: {S.rows(zs) == m : Nat},+j: Nat,-fixed: Query(),-width: Later(),
            live: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool},
            one: Fixed(check,xs,zs,j,D.wide(S.row_at(xs,j),10n),fixed),more: Width(m,check,xs,j,D.wide(S.row_at(xs,j),10n),width)) ->
  {hit(fixed,width,Y.input(xs,zs),S.word(j)) == X.value(xs,U.flip(here(check,xs,zs,j))) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(xs)),True{},live) :
    {S.choose(V.eq(S.binary(S.BitAnd{64n},S.Exact{},S.within(_,S.word(S.cell(S.row_at(xs,j),1n))),S.power(19n)),0n),
       refuse(fixed,width,Y.input(xs,zs),S.word(j)),V.both(S.bit(False{}),Y.input(xs,zs))) ==
     X.value(xs,U.flip(here(check,xs,zs,j))) : S.Value}
  taken(m,check,xs,zs,ok,j,D.wide(S.row_at(xs,j),10n),D.active(S.row_at(xs,j)),fixed,width,one,more)

# The width of a field in the terms of the rule.
def zeroed(+xs: U.Rows(),+r: C.Reply) ->
  {V.flow(C.value(xs,r),+t => +z => V.both(none(S.first(t)),z)) == X.value(xs,U.flip(U.zero(r))) : S.Value}:
  match r:
    case C.Failed{}: {==}
    case C.Width{0n,zs}: {==}
    case C.Width{1n+w,zs}: {==}

# The class of a record in the terms of the rule.
def weighed(+xs: U.Rows(),+r: D.Reply) ->
  {V.flow(D.value(xs,r),+q => +w => V.both(V.eq(S.first(q),2n),w)) == X.value(xs,U.heavy(r)) : S.Value}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{D.Class0{},zs}: {==}
    case D.Sized{D.Class1{},zs}: {==}
    case D.Sized{D.Class2{},zs}: {==}

# The loop condition reads the cursor twice, as a 32-bit sign and as the
# widened key, and the tail column of the current rows.
def more(+sign: Bool,+live: Bool,+other: Bool) -> S.Value:
  S.choose(S.bit(sign),S.within(live,S.bit(other)),S.bit(False{}))

def apart(+live: Bool,+a: Nat,+b: Nat) ->
  {S.binary(S.Ne{},S.Exact{},S.word(a),S.within(live,S.word(b))) == S.within(live,S.bit(Nat.is_ne(a,b))) : S.Value}:
  match live:
    case True{}: {==}
    case False{}: {==}

def tested(+a: Bool,+v: S.Value) -> {S.binary(S.And{},S.Exact{},S.bit(a),v) == S.choose(S.bit(a),v,S.bit(False{})) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def test(+r: S.Value,+j: S.Value,+i: S.Value) -> S.Value:
  V.and(S.binary(S.SignedGe32{},S.Exact{},j,S.word(0n)),S.binary(S.Ne{},S.Exact{},S.widen32(j),V.cell(r,i,16n)))

def guard(+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+j: Nat) ->
  {test(Y.input(xs,zs),S.word(j),S.word(i)) == more(D.nonnegative(S.link(True{},j)),Nat.is_lt(i,S.rows(zs)),
     Nat.is_ne(S.link(True{},j),S.cell(S.row_at(zs,i),16n))) : S.Value}:
  +k = S.link(True{},j)
  +live = Nat.is_lt(i,S.rows(zs))
  +stop = S.cell(S.row_at(zs,i),16n)
  %Equal.sym(Cmp,Q.compare32(j,0n),Q.compare(k,0n),H.zero(j)) :
    {V.and(S.bit(Cmp.is_ge(_)),S.binary(S.Ne{},S.Exact{},S.word(k),S.within(live,S.word(stop)))) ==
     more(D.nonnegative(k),live,Nat.is_ne(k,stop)) : S.Value}
  %Equal.sym(S.Value,S.binary(S.Ne{},S.Exact{},S.word(k),S.within(live,S.word(stop))),S.within(live,S.bit(Nat.is_ne(k,stop))),apart(live,k,stop)) :
    {V.and(S.bit(D.nonnegative(k)),_) == more(D.nonnegative(k),live,Nat.is_ne(k,stop)) : S.Value}
  tested(D.nonnegative(k),S.within(live,S.bit(Nat.is_ne(k,stop))))

# One turn of the loop. The rest runs only for a field in the table.
def turn(+xs: U.Rows(),+zs: U.Rows(),+sign: Bool,+live: Bool,+other: Bool,+inside: Bool,-body: S.Value,-done: S.Value,-rest: X.Reply,
         stop: {done == X.value(xs,X.Flagged{False{},zs}) : S.Value},
         go: @+ok: {inside == True{} : Bool} -> {body == X.value(xs,U.flip(rest)) : S.Value},
         out: @+no: {inside == False{} : Bool} -> {body == S.Fault{} : S.Value}) ->
  {S.choose(more(sign,live,other),body,done) == X.value(xs,U.flip(Bool.pick(X.Reply,sign,
     Bool.pick(X.Reply,live,Bool.pick(X.Reply,other,Bool.pick(X.Reply,inside,rest,X.Failed{}),X.Flagged{True{},zs}),X.Failed{}),
     X.Flagged{True{},zs}))) : S.Value}:
  match sign live other inside:
    case False{} _ _ _: stop
    case True{} False{} _ _: {==}
    case True{} True{} False{} _: stop
    case True{} True{} True{} True{}: go({==})
    case True{} True{} True{} False{}: out({==})

# The model keeps the answer, the rows and the next cursor of one step.
def step(+pair: S.Value,+j: S.Value,+at: S.Value) -> S.Value:
  S.bind(S.second(pair),+w => V.both(pair,S.choose(S.first(pair),j,V.node(w,at,6n))))

def onward(again: Later()) -> @+v: S.Value -> S.Value:
  +v => S.choose(S.first(S.first(v)),S.first(v),S.bind(S.second(v),+next => S.bind(S.second(S.first(v)),+w => again(v,w,next))))

def body(hit: Query(),again: Later(),+r: S.Value,+j: S.Value) -> S.Value:
  S.chain(S.bind(S.bind(S.widen32(j),+at => S.second(V.both(S.apply(~S.index,S.member(r,4n),at),at))),+at =>
    S.chain(hit(r,at),+pair => step(pair,j,at))),onward(again))

def Rest(+m: Nat,+xs: U.Rows(),+c: Nat,-again: Later(),-next: @+zs: U.Rows() -> X.Reply) -> Type:
  @+zs: U.Rows() -> @+ok: {S.rows(zs) == m : Nat} ->
  {again(V.both(T.reply(xs,False{},zs),S.word(c)),Y.input(xs,zs),S.word(c)) == X.value(xs,U.flip(next(zs))) : S.Value}

def answered(+m: Nat,+xs: U.Rows(),+j: Nat,+k: Nat,+r: X.Reply,+size: N.Count(m,r),-again: Later(),-next: @+zs: U.Rows() -> X.Reply,
             live: {Nat.is_lt(k,S.rows(xs)) == True{} : Bool},go: Rest(m,xs,S.cell(S.row_at(xs,k),6n),again,next)) ->
  {S.chain(S.chain(X.value(xs,U.flip(r)),+pair => step(pair,S.word(j),S.word(k))),onward(again)) ==
   X.value(xs,U.flip(U.also(r,next,U.keep(False{})))) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{False{},zs}: {==}
    case X.Flagged{True{},+zs}:
      %Equal.sym(Bool,Nat.is_lt(k,S.rows(xs)),True{},live) :
        {S.chain(V.both(T.reply(xs,False{},zs),S.within(_,S.word(S.cell(S.row_at(xs,k),6n)))),onward(again)) == X.value(xs,U.flip(next(zs))) : S.Value}
      go(zs,size)

def entered(+m: Nat,+xs: U.Rows(),+zs: U.Rows(),+j: Nat,+r: X.Reply,+size: N.Count(m,r),-hit: Query(),-again: Later(),-next: @+ws: U.Rows() -> X.Reply,
            +live: {Nat.is_lt(S.link(True{},j),S.rows(xs)) == True{} : Bool},
            done: {hit(Y.input(xs,zs),S.word(S.link(True{},j))) == X.value(xs,U.flip(r)) : S.Value},
            go: Rest(m,xs,S.cell(S.row_at(xs,S.link(True{},j)),6n),again,next)) ->
  {body(hit,again,Y.input(xs,zs),S.word(j)) == X.value(xs,U.flip(U.also(r,next,U.keep(False{})))) : S.Value}:
  +k = S.link(True{},j)
  %Equal.sym(Bool,Nat.is_lt(k,S.rows(xs)),True{},live) :
    {S.chain(S.bind(S.second(V.both(S.within(_,S.Good{S.Row{S.row_at(xs,k)}}),S.word(k))),+at =>
      S.chain(hit(Y.input(xs,zs),at),+pair => step(pair,S.word(j),at))),onward(again)) ==
     X.value(xs,U.flip(U.also(r,next,U.keep(False{})))) : S.Value}
  %Equal.sym(S.Value,hit(Y.input(xs,zs),S.word(k)),X.value(xs,U.flip(r)),done) :
    {S.chain(S.chain(_,+pair => step(pair,S.word(j),S.word(k))),onward(again)) ==
     X.value(xs,U.flip(U.also(r,next,U.keep(False{})))) : S.Value}
  answered(m,xs,j,k,r,size,again,next,live,go)

def missing(+xs: U.Rows(),+zs: U.Rows(),+j: Nat,-hit: Query(),-again: Later(),
            gone: {Nat.is_lt(S.link(True{},j),S.rows(xs)) == False{} : Bool}) ->
  {body(hit,again,Y.input(xs,zs),S.word(j)) == S.Fault{} : S.Value}:
  +k = S.link(True{},j)
  %Equal.sym(Bool,Nat.is_lt(k,S.rows(xs)),False{},gone) :
    {S.chain(S.bind(S.second(V.both(S.within(_,S.Good{S.Row{S.row_at(xs,k)}}),S.word(k))),+at =>
      S.chain(hit(Y.input(xs,zs),at),+pair => step(pair,S.word(j),at))),onward(again)) == S.Fault{} : S.Value}
  {==}

def held(+m: Nat,+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+ok: {S.rows(zs) == m : Nat}) -> N.Count(m,here(check,xs,zs,k)):
  +row = S.row_at(xs,k)
  +j = D.wide(row,10n)
  N.pick(m,D.active(row),U.item(check,xs,zs,j),X.Flagged{True{},zs},N.item(m,check,xs,j)(zs,ok),ok)
