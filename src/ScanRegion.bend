import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Bounds.bend as Bounds
import ./Complement.bend as D
import ./ConstantWrap.bend as W
import ./EmissionRoom.bend as E
import ./ListLinks.bend as L
import ./Positive.bend as Plus
import ./ScanFlags.bend as F
import ./ScanPatch.bend as P
import ./Signed.bend as Z
import ./Token.bend as T

# A worker keeps its region answers behind the patches of the same table.
# Without a worker the answer is one byte of the shared memo.
def region(ys: List<&2,List<&2,Nat>>,cap: Nat,len: Nat,over: Bool,worker: Bool) -> S.Atom:
  S.Field{9n,S.Table{ys},S.Field{10n,S.Word{cap},S.Field{12n,S.Word{len},
    S.Field{14n,S.Bit{over},S.Field{15n,S.Bit{worker},S.EmptyRecord{}}}}}}

def memo(xs: List<&2,List<&2,Nat>>) -> S.Atom:
  F.owner(23n,xs)

# Tag eight is the first answer, so the byte is stored with seven added.
def entry(node: Nat,+value: Nat) -> Nat:
  P.packed(Nat.add(7n,value),node)

def written(full: Bool,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+len: Nat,over: Bool,v: Nat) -> S.Atom:
  Bool.pick(S.Atom,full,region(ys,cap,len,True{},True{}),region(S.replaced(ys,at,0n,v),cap,S.sum(64n,len,1n),over,True{}))

def update(worker: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+len: Nat,over: Bool,
           +node: Nat,+value: Nat) -> S.Atom:
  match worker:
    case True{}: S.Pair{memo(xs),written(Nat.is_eq(S.sum(64n,cap,len),S.rows(ys)),ys,cap,S.sum(64n,cap,len),len,over,entry(node,value))}
    case False{}: S.Pair{memo(S.replaced(xs,node,0n,value)),region(ys,cap,len,over,False{})}

def slot(full: Bool,present: Bool,room: Bool,byte: Bool) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.bit(full),S.binary(S.And{},S.Exact{},S.bit(present),
    S.binary(S.And{},S.Exact{},S.bit(room),S.bit(byte))))

def admits(+fit: Bool,+at: Nat,+n: Nat,room: Bool,byte: Bool) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(fit),S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.checked(fit,at),S.word(n)),
    S.binary(S.And{},S.Exact{},S.binary(S.Lt{},S.Exact{},S.checked(fit,at),S.word(n)),
      S.binary(S.And{},S.Exact{},S.bit(room),S.bit(byte)))))

def requires(worker: Bool,xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+len: Nat,node: Nat,value: Nat) -> S.Value:
  S.choose(S.bit(worker),
    admits(S.safe(S.Plus{},63n,cap,len),S.sum(64n,cap,len),S.rows(ys),S.safe(S.Plus{},63n,len,1n),Nat.is_lt(value,256n)),
    S.bit(Nat.is_lt(node,S.rows(xs))))

# The source after the position is known.
def tag(+value: Nat,+policy: S.Policy) -> S.Value:
  W.minus(S.calculate(S.Plus{},False{},policy,S.word(8n),S.word(value)),policy)

def patch(+p: S.Value,+x: S.Atom,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+len: Nat,+over: Bool,+node: Nat,+t: S.Value,
          +policy: S.Policy) -> S.Value:
  S.choose(S.binary(S.Eq{},policy,p,S.length(S.table(ys))),S.Good{S.Pair{x,region(ys,cap,len,True{},True{})}},
    S.chain(S.update(S.apply(~S.revise,S.table(ys),S.apply(~S.pair,p,S.apply(~S.pair,S.word(0n),
      S.binary(S.BitOr{64n},policy,S.binary(S.ShiftLeft{64n},policy,S.word(node),S.word(4n)),t)))),
      S.Good{region(ys,cap,len,over,True{})},9n),+r =>
      S.bind(S.update(S.calculate(S.Plus{},False{},policy,S.member(r,12n),S.word(1n)),r,12n),+q => S.apply(~S.pair,S.Good{x},q))))

def plain(+p: S.Value,+x: S.Atom,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+len: Nat,+over: Bool,+node: Nat,+t: S.Value,
          +policy: S.Policy) -> S.Value:
  S.choose(S.binary(S.Eq{},policy,p,S.length(S.table(ys))),S.Good{S.Pair{x,region(ys,cap,len,True{},True{})}},
    S.chain(S.update(S.apply(~S.revise,S.table(ys),S.apply(~S.pair,p,S.apply(~S.pair,S.word(0n),
      S.binary(S.BitOr{64n},policy,S.binary(S.ShiftLeft{64n},policy,S.word(node),S.word(4n)),t)))),
      S.Good{region(ys,cap,len,over,True{})},9n),+r =>
      S.bind(S.update(S.calculate(S.Plus{},False{},policy,S.word(len),S.word(1n)),r,12n),+q => S.apply(~S.pair,S.Good{x},q))))

# The updated record still holds the count it had before the row store.
def reread(+rows: S.Value,+x: S.Atom,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+len: Nat,+over: Bool,+policy: S.Policy) ->
  {S.chain(S.update(rows,S.Good{region(ys,cap,len,over,True{})},9n),+r =>
      S.bind(S.update(S.calculate(S.Plus{},False{},policy,S.member(r,12n),S.word(1n)),r,12n),+q => S.apply(~S.pair,S.Good{x},q))) ==
    S.chain(S.update(rows,S.Good{region(ys,cap,len,over,True{})},9n),+r =>
      S.bind(S.update(S.calculate(S.Plus{},False{},policy,S.word(len),S.word(1n)),r,12n),+q => S.apply(~S.pair,S.Good{x},q))) : S.Value}:
  match rows:
    case S.Good{v}: {==}
    case S.Fault{}: {==}

def kept_count(+p: S.Value,+x: S.Atom,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+len: Nat,+over: Bool,+node: Nat,+t: S.Value,
               +policy: S.Policy) ->
  {patch(p,x,ys,cap,len,over,node,t,policy) == plain(p,x,ys,cap,len,over,node,t,policy) : S.Value}:
  %reread(S.apply(~S.revise,S.table(ys),S.apply(~S.pair,p,S.apply(~S.pair,S.word(0n),
      S.binary(S.BitOr{64n},policy,S.binary(S.ShiftLeft{64n},policy,S.word(node),S.word(4n)),t)))),x,ys,cap,len,over,policy) :
    {patch(p,x,ys,cap,len,over,node,t,policy) ==
      S.choose(S.binary(S.Eq{},policy,p,S.length(S.table(ys))),S.Good{S.Pair{x,region(ys,cap,len,True{},True{})}},_) : S.Value}
  {==}

def worker(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+len: Nat,+over: Bool,+node: Nat,+value: Nat,
           +policy: S.Policy) -> S.Value:
  S.bind(S.calculate(S.Plus{},False{},policy,S.word(cap),S.word(len)),+p =>
    patch(p,memo(xs),ys,cap,len,over,node,tag(value,policy),policy))

def direct(+xs: List<&2,List<&2,Nat>>,+node: Nat,+value: Nat,+ps: S.Atom) -> S.Value:
  S.chain(S.update(S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(node),S.apply(~S.pair,S.word(0n),S.word(value)))),
    S.Good{memo(xs)},23n),+r => S.apply(~S.pair,r,S.Good{ps}))

def source(on: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+len: Nat,+over: Bool,+node: Nat,
           +value: Nat,+policy: S.Policy) -> S.Value:
  match on:
    case True{}: worker(xs,ys,cap,len,over,node,value,policy)
    case False{}: direct(xs,node,value,region(ys,cap,len,over,False{}))

# A byte cannot overflow either step of the tag. The width of the bound
# stays a variable, so that no step expands it.
def short(+v: Nat,byte: {Nat.is_lt(v,256n) == True{} : Bool}) -> Z.Below(Nat.add(8n,v),Z.weight(9n)):
  E.start(248n,Nat.add(8n,v),512n,Bounds.offset_below(256n,v,256n,E.inside(v,256n,byte)))

def small(+v: Nat,byte: {Nat.is_lt(v,256n) == True{} : Bool}) -> Z.Below(Nat.add(8n,v),Z.weight(63n)):
  %Equal.sym(Nat,63n,Nat.add(54n,9n),{==}) : Z.Below(Nat.add(8n,v),Z.weight(_))
  Plus.widen(54n,9n,Nat.add(8n,v),short(v,byte))

def clear(+k: Nat,+x: Nat,fit: Z.Below(x,Z.weight(k))) -> {Z.high(k,x) == False{} : Bool}:
  E.negated(Z.high(k,x),Equal.trans(Bool,Bool.not(Z.high(k,x)),Nat.is_lt(x,Z.weight(k)),True{},Z.within(k,x),
    E.below(x,Z.weight(k),fit)))

def raised(+v: Nat,byte: {Nat.is_lt(v,256n) == True{} : Bool}) ->
  {S.calculate(S.Plus{},False{},S.Exact{},S.word(8n),S.word(v)) == S.word(Nat.add(8n,v)) : S.Value}:
  Plus.exact(63n,8n,v,D.twice(Nat.add(8n,v),Z.weight(63n),small(v,byte)))

def lowered(+v: Nat,byte: {Nat.is_lt(v,256n) == True{} : Bool}) -> {Z.high(63n,Nat.add(8n,v)) == False{} : Bool}:
  clear(63n,Nat.add(8n,v),small(v,byte))

# Two spellings of one number would make the check compare whole runs.
def under(+y: Nat,+x: Nat,+same: {y == 1n+x : Nat},clear: {Z.high(63n,y) == False{} : Bool}) ->
  {W.minus(S.word(y),S.Exact{}) == S.word(x) : S.Value}:
  below : {Z.high(63n,1n+x) == False{} : Bool} =
    %same : {Z.high(63n,_) == False{} : Bool}
    clear
  %Equal.sym(Nat,y,1n+x,same) : {W.minus(S.word(_),S.Exact{}) == S.word(x) : S.Value}
  W.down(x,below)

def tagged(+v: Nat,+byte: {Nat.is_lt(v,256n) == True{} : Bool}) -> {tag(v,S.Exact{}) == S.word(Nat.add(7n,v)) : S.Value}:
  %Equal.sym(S.Value,S.calculate(S.Plus{},False{},S.Exact{},S.word(8n),S.word(v)),S.word(Nat.add(8n,v)),raised(v,byte)) :
    {W.minus(_,S.Exact{}) == S.word(Nat.add(7n,v)) : S.Value}
  under(Nat.add(8n,v),Nat.add(7n,v),{==},lowered(v,byte))

# One written row, with every decision still open.
def stored(full: Bool,+x: S.Atom,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+len: Nat,+over: Bool,rows: S.Value,+next: S.Value) -> S.Value:
  S.choose(S.bit(full),S.Good{S.Pair{x,region(ys,cap,len,True{},True{})}},
    S.chain(S.update(rows,S.Good{region(ys,cap,len,over,True{})},9n),+r =>
      S.bind(S.update(next,r,12n),+q => S.apply(~S.pair,S.Good{x},q))))

def filled(+full: Bool,+present: Bool,+room: Bool,+byte: Bool,+x: S.Atom,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,
           +len: Nat,+over: Bool,+v: Nat,ok: T.Active(slot(full,present,room,byte))) ->
  {stored(full,x,ys,cap,len,over,S.within(present,S.table(S.replaced(ys,at,0n,v))),S.checked(room,S.sum(64n,len,1n))) ==
    S.Good{S.Pair{x,written(full,ys,cap,at,len,over,v)}} : S.Value}:
  match full present room:
    case True{} _ _: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: match ok:
    case False{} False{} _: match ok:

# Without a free row the tag is not evaluated, so its range is not needed.
def ranged(+full: Bool,+present: Bool,+room: Bool,+byte: Bool,ok: T.Active(slot(full,present,room,byte))) ->
  {Bool.or(full,byte) == True{} : Bool}:
  match full present room byte:
    case True{} _ _ _: {==}
    case False{} True{} True{} True{}: {==}
    case False{} True{} True{} False{}: match ok:
    case False{} True{} False{} _: match ok:
    case False{} False{} _ _: match ok:

def chosen(+full: Bool,+x: S.Atom,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+len: Nat,+over: Bool,+node: Nat,+v: Nat,
           +next: S.Value,some: {Bool.or(full,Nat.is_lt(v,256n)) == True{} : Bool}) ->
  {stored(full,x,ys,cap,len,over,S.apply(~S.revise,S.table(ys),S.apply(~S.pair,S.word(at),S.apply(~S.pair,S.word(0n),
      S.binary(S.BitOr{64n},S.Exact{},S.word(B.low(64n,B.shift(4n,node))),tag(v,S.Exact{}))))),next) ==
    stored(full,x,ys,cap,len,over,S.set_row(ys,at,0n,entry(node,v)),next) : S.Value}:
  match full:
    case True{}: {==}
    case False{}:
      %Equal.sym(S.Value,tag(v,S.Exact{}),S.word(Nat.add(7n,v)),tagged(v,some)) :
        {stored(False{},x,ys,cap,len,over,S.apply(~S.revise,S.table(ys),S.apply(~S.pair,S.word(at),S.apply(~S.pair,S.word(0n),
            S.binary(S.BitOr{64n},S.Exact{},S.word(B.low(64n,B.shift(4n,node))),_)))),next) ==
          stored(False{},x,ys,cap,len,over,S.set_row(ys,at,0n,entry(node,v)),next) : S.Value}
      {==}

def placed(+x: S.Atom,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+len: Nat,+over: Bool,+node: Nat,+v: Nat,
           +ok: {slot(Nat.is_eq(at,S.rows(ys)),Nat.is_lt(at,S.rows(ys)),S.safe(S.Plus{},63n,len,1n),Nat.is_lt(v,256n)) == S.bit(True{}) : S.Value}) ->
  {plain(S.word(at),x,ys,cap,len,over,node,tag(v,S.Exact{}),S.Exact{}) ==
    S.Good{S.Pair{x,written(Nat.is_eq(at,S.rows(ys)),ys,cap,at,len,over,entry(node,v))}} : S.Value}:
  +full = Nat.is_eq(at,S.rows(ys))
  +present = Nat.is_lt(at,S.rows(ys))
  +room = S.safe(S.Plus{},63n,len,1n)
  +byte = Nat.is_lt(v,256n)
  +next = S.checked(room,S.sum(64n,len,1n))
  +out : S.Value = S.Good{S.Pair{x,written(full,ys,cap,at,len,over,entry(node,v))}}
  +raw : S.Value = S.apply(~S.revise,S.table(ys),S.apply(~S.pair,S.word(at),S.apply(~S.pair,S.word(0n),
    S.binary(S.BitOr{64n},S.Exact{},S.word(B.low(64n,B.shift(4n,node))),tag(v,S.Exact{})))))
  %Equal.sym(S.Value,stored(full,x,ys,cap,len,over,raw,next),stored(full,x,ys,cap,len,over,S.set_row(ys,at,0n,entry(node,v)),next),
    chosen(full,x,ys,cap,at,len,over,node,v,next,ranged(full,present,room,byte,T.yes(slot(full,present,room,byte),ok)))) :
    {_ == out : S.Value}
  %Equal.sym(S.Value,S.set_row(ys,at,0n,entry(node,v)),S.within(present,S.table(S.replaced(ys,at,0n,entry(node,v)))),
    L.edit(ys,at,0n,entry(node,v))) : {stored(full,x,ys,cap,len,over,_,next) == out : S.Value}
  filled(full,present,room,byte,x,ys,cap,at,len,over,entry(node,v),T.yes(slot(full,present,room,byte),ok))

def refused(ok: {S.bit(False{}) == S.bit(True{}) : S.Value}) -> Empty:
  E.never(E.holds(False{},ok))

def positioned(+fit: Bool,+x: S.Atom,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+len: Nat,+over: Bool,+node: Nat,+v: Nat,
               +ok: {admits(fit,at,S.rows(ys),S.safe(S.Plus{},63n,len,1n),Nat.is_lt(v,256n)) == S.bit(True{}) : S.Value}) ->
  {S.bind(S.checked(fit,at),+p => patch(p,x,ys,cap,len,over,node,tag(v,S.Exact{}),S.Exact{})) ==
    S.Good{S.Pair{x,written(Nat.is_eq(at,S.rows(ys)),ys,cap,at,len,over,entry(node,v))}} : S.Value}:
  match fit:
    case True{}:
      +t : S.Value = tag(v,S.Exact{})
      %Equal.sym(S.Value,patch(S.word(at),x,ys,cap,len,over,node,t,S.Exact{}),plain(S.word(at),x,ys,cap,len,over,node,t,S.Exact{}),
        kept_count(S.word(at),x,ys,cap,len,over,node,t,S.Exact{})) :
        {_ == S.Good{S.Pair{x,written(Nat.is_eq(at,S.rows(ys)),ys,cap,at,len,over,entry(node,v))}} : S.Value}
      placed(x,ys,cap,at,len,over,node,v,ok)
    case False{}: Empty.absurd({S.Fault{} == S.Good{S.Pair{x,written(Nat.is_eq(at,S.rows(ys)),ys,cap,at,len,over,entry(node,v))}} : S.Value},refused(ok))

def kept(+b: Bool,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+ps: S.Atom) ->
  {S.chain(S.update(S.within(b,S.table(zs)),S.Good{memo(xs)},23n),+r => S.apply(~S.pair,r,S.Good{ps})) ==
    F.edited(b,23n,zs,ps) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def copied(+xs: List<&2,List<&2,Nat>>,+node: Nat,+v: Nat,+ps: S.Atom) ->
  {direct(xs,node,v,ps) == F.edited(Nat.is_lt(node,S.rows(xs)),23n,S.replaced(xs,node,0n,v),ps) : S.Value}:
  +b = Nat.is_lt(node,S.rows(xs))
  +zs = S.replaced(xs,node,0n,v)
  %Equal.sym(S.Value,S.set_row(xs,node,0n,v),S.within(b,S.table(zs)),L.edit(xs,node,0n,v)) :
    {S.chain(S.update(_,S.Good{memo(xs)},23n),+r => S.apply(~S.pair,r,S.Good{ps})) == F.edited(b,23n,zs,ps) : S.Value}
  kept(b,xs,zs,ps)

def correct(+on: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+len: Nat,+over: Bool,+node: Nat,+v: Nat,
            +ok: {requires(on,xs,ys,cap,len,node,v) == S.bit(True{}) : S.Value}) ->
  {source(on,xs,ys,cap,len,over,node,v,S.Exact{}) == S.Good{update(on,xs,ys,cap,len,over,node,v)} : S.Value}:
  match on:
    case True{}: positioned(S.safe(S.Plus{},63n,cap,len),memo(xs),ys,cap,S.sum(64n,cap,len),len,over,node,v,ok)
    case False{}:
      +ps = region(ys,cap,len,over,False{})
      +b = Nat.is_lt(node,S.rows(xs))
      +zs = S.replaced(xs,node,0n,v)
      %Equal.sym(S.Value,direct(xs,node,v,ps),F.edited(b,23n,zs,ps),copied(xs,node,v,ps)) :
        {_ == S.Good{S.Pair{memo(zs),ps}} : S.Value}
      F.present(b,S.Good{S.Pair{memo(zs),ps}},T.yes(S.bit(b),ok))

# Optimized code compares the position with the length twice.
def recorded(+order: Cmp,+x: S.Atom,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+len: Nat,+over: Bool,v: Nat) -> S.Value:
  S.choose(S.bit(Bool.not(Cmp.is_eq(order))),
    S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
      S.choose(S.bit(Cmp.is_lt(order)),
        S.Good{S.Pair{x,region(S.replaced(ys,at,0n,v),cap,S.sum(64n,len,1n),over,True{})}},S.Fault{})),
    S.Good{S.Pair{x,region(ys,cap,len,True{},True{})}})

def low(+value: Nat) -> Nat:
  S.difference(64n,S.sum(64n,8n,value),1n)

def machine(on: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+len: Nat,+over: Bool,+node: Nat,
            +value: Nat) -> S.Value:
  match on:
    case True{}: recorded(Nat.cmp(S.sum(64n,cap,len),S.rows(ys)),memo(xs),ys,cap,S.sum(64n,cap,len),len,over,P.packed(low(value),node))
    case False{}: F.marked(Nat.cmp(node,S.rows(xs)),S.Pair{memo(S.replaced(xs,node,0n,value)),region(ys,cap,len,over,False{})})

def paired(+order: Cmp,+x: S.Atom,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+len: Nat,+over: Bool,+v: Nat) ->
  {recorded(order,x,ys,cap,at,len,over,v) ==
    stored(Cmp.is_eq(order),x,ys,cap,len,over,S.within(Cmp.is_lt(order),S.table(S.replaced(ys,at,0n,v))),S.word(S.sum(64n,len,1n))) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def appended(+x: S.Atom,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+len: Nat,+over: Bool,+v: Nat) ->
  {recorded(Nat.cmp(at,S.rows(ys)),x,ys,cap,at,len,over,v) ==
    stored(Nat.is_eq(at,S.rows(ys)),x,ys,cap,len,over,S.set_row(ys,at,0n,v),S.word(S.sum(64n,len,1n))) : S.Value}:
  +order = Nat.cmp(at,S.rows(ys))
  %Equal.sym(S.Value,S.set_row(ys,at,0n,v),S.within(Nat.is_lt(at,S.rows(ys)),S.table(S.replaced(ys,at,0n,v))),L.edit(ys,at,0n,v)) :
    {recorded(order,x,ys,cap,at,len,over,v) == stored(Nat.is_eq(at,S.rows(ys)),x,ys,cap,len,over,_,S.word(S.sum(64n,len,1n))) : S.Value}
  paired(order,x,ys,cap,at,len,over,v)

def same(+on: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+len: Nat,+over: Bool,+node: Nat,+v: Nat,+m: Nat) ->
  {machine(on,xs,ys,cap,len,over,node,v) == source(on,xs,ys,cap,len,over,node,v,S.Modulo{m}) : S.Value}:
  match on:
    case True{}:
      +at = S.sum(64n,cap,len)
      +t : S.Value = tag(v,S.Modulo{m})
      %Equal.sym(S.Value,patch(S.word(at),memo(xs),ys,cap,len,over,node,t,S.Modulo{m}),plain(S.word(at),memo(xs),ys,cap,len,over,node,t,S.Modulo{m}),
        kept_count(S.word(at),memo(xs),ys,cap,len,over,node,t,S.Modulo{m})) :
        {recorded(Nat.cmp(at,S.rows(ys)),memo(xs),ys,cap,at,len,over,P.packed(low(v),node)) == _ : S.Value}
      appended(memo(xs),ys,cap,at,len,over,P.packed(low(v),node))
    case False{}:
      +ps = region(ys,cap,len,over,False{})
      +zs = S.replaced(xs,node,0n,v)
      %Equal.sym(S.Value,direct(xs,node,v,ps),F.edited(Nat.is_lt(node,S.rows(xs)),23n,zs,ps),copied(xs,node,v,ps)) :
        {F.marked(Nat.cmp(node,S.rows(xs)),S.Pair{memo(zs),ps}) == _ : S.Value}
      F.guarded(Nat.cmp(node,S.rows(xs)),S.Pair{memo(zs),ps})
