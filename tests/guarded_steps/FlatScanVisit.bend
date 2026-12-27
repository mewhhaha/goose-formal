import Base
import ./FlatScanEntry.bend as E
import ./FlatScanField.bend as A
import ./FlatScanFold.bend as F
import ./FlatScanRule.bend as Z
import ./Goose.bend as G
import ./LinkedGuard.bend as L
import ./Semantics.bend as S
import ./Signed.bend as H
import ./SizeClass.bend as D
import ./TailRule.bend as K

# Only the true guard enters the move. Reference paths have a separate
# child contract. No fact about their result is assumed here.
def Observed(source: Bool,xs: K.Rows(),ys: K.Rows(),j: Nat,b: Bool,v: S.Value,r: Z.Route) -> Type:
  match r:
    case Z.EndScan{}: Empty
    case Z.Invalid{}: {v == S.Fault{} : S.Value}
    case Z.Skip{}: {v == F.reply(source,xs,ys,j,b,False{}) : S.Value}
    case Z.Stop{}: {v == F.reply(source,xs,ys,j,b,True{}) : S.Value}
    case Z.Reference{}: Unit

# On a reference field, expose the selected expression and prove the
# field's type index is valid in the table passed to its first query.
def Reached(source: Bool,xs: K.Rows(),ys: K.Rows(),j: Nat,b: Bool,call: S.Value,live: Bool,v: S.Value,r: Z.Route) -> Type:
  match r:
    case Z.Reference{}: {v == call : S.Value} & {live == True{} : Bool}
    case other: Observed(source,xs,ys,j,b,v,other)

def forget(+s: Bool,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,+call: S.Value,+live: Bool,+v: S.Value,+r: Z.Route,
           moved: Reached(s,xs,ys,j,b,call,live,v,r)) ->
  Observed(s,xs,ys,j,b,v,r):
  match r:
    case Z.Reference{}: Unit{}
    case Z.Invalid{}: moved
    case Z.EndScan{}: moved
    case Z.Stop{}: moved
    case Z.Skip{}: moved

def reference(+a: Bool,+b: Bool,+c: Bool) ->
  {A.both(A.both(S.bit(a),S.bit(b)),S.bit(c)) == S.bit(Bool.and(a,Bool.and(b,c))) : S.Value}:
  match a b:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def scalar(+a: Bool,+b: Bool) ->
  {A.both(S.bit(Bool.not(a)),S.bit(Bool.not(b))) == S.bit(Bool.not(Bool.or(a,b))) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def chosen(+s: Bool,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,+ref: Bool,+ok: Bool,+call: S.Value) ->
  Reached(s,xs,ys,j,b,call,True{},S.choose(S.bit(ref),call,S.choose(S.bit(Bool.not(ok)),
    A.answer(s,E.record(xs,ys),S.word(j),b,True{}),A.answer(s,E.record(xs,ys),S.word(j),b,False{}))),
    Bool.pick(Z.Route,ref,Z.Reference{},Bool.pick(Z.Route,ok,Z.Skip{},Z.Stop{}))):
  match s ref ok:
    case True{} True{} _: ({==},{==})
    case False{} True{} _: ({==},{==})
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def classify(+s: Bool,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,+t: List<&2,Nat>,+call: S.Value) ->
  Reached(s,xs,ys,j,b,call,True{},A.select(s,E.record(xs,ys),b,S.word(j),
    S.word(S.cell(t,0n)),S.word(S.cell(t,11n)),S.word(S.cell(t,13n)),call),Z.kind(t)):
  +k = S.cell(t,0n)
  +a = Nat.is_eq(k,7n)
  +x = D.nonnegative(S.cell(t,11n))
  +y = D.nonnegative(S.cell(t,13n))
  +ref = Bool.and(a,Bool.and(x,y))
  +u = Nat.is_eq(k,3n)
  +v = Nat.is_eq(k,2n)
  +ok = Bool.or(u,v)
  +yes = A.answer(s,E.record(xs,ys),S.word(j),b,True{})
  +no = A.answer(s,E.record(xs,ys),S.word(j),b,False{})
  +left = A.ref(S.word(k),S.word(S.cell(t,11n)),S.word(S.cell(t,13n)))
  %Equal.sym(S.Value,left,S.bit(ref),reference(a,x,y)) :
    Reached(s,xs,ys,j,b,call,True{},S.choose(_,call,S.choose(A.bad(S.word(k)),yes,no)),Z.kind(t))
  %Equal.sym(S.Value,A.bad(S.word(k)),S.bit(Bool.not(ok)),scalar(u,v)) :
    Reached(s,xs,ys,j,b,call,True{},S.choose(S.bit(ref),call,S.choose(_,yes,no)),Z.kind(t))
  chosen(s,xs,ys,j,b,ref,ok,call)

def cell(t: List<&2,Nat>,k: Nat,ok: Bool) -> S.Value:
  S.within(ok,S.word(S.cell(t,k)))

def at(t: List<&2,Nat>,k: Nat,ok: Bool) -> S.Value:
  S.second(S.apply(~S.pair,S.within(ok,S.Good{S.Row{t}}),S.word(k)))

def read(+s: Bool,+x: G.Expr,+p: S.Policy,+e: G.Env,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,
         +id: Nat,+next: Nat,+k: Nat,+ok: Bool,same: {Nat.is_lt(k,S.rows(ys)) == ok : Bool}) ->
  Reached(s,xs,ys,next,b,A.branch(s,x,p,e,E.record(xs,ys),j,b,S.word(id),S.word(next),S.word(k)),ok,
    A.loaded(s,x,p,e,E.record(xs,ys),j,b,S.word(id),S.word(next),at(S.row_at(ys,k),k,ok)),
    Bool.pick(Z.Route,ok,Z.kind(S.row_at(ys,k)),Z.Invalid{})):
  match ok:
    case False{}: {==}
    case True{}:
      +t = S.row_at(ys,k)
      +r = E.record(xs,ys)
      +call = A.branch(s,x,p,e,r,j,b,S.word(id),S.word(next),S.word(k))
      %Equal.sym(Bool,Nat.is_lt(k,S.rows(ys)),True{},same) :
        Reached(s,xs,ys,next,b,call,True{},A.select(s,r,b,S.word(next),cell(t,0n,_),cell(t,11n,_),cell(t,13n,_),call),Z.kind(t))
      classify(s,xs,ys,next,b,t,call)

def skipped(+s: Bool,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,+call: S.Value,+live: Bool,+active: Bool,+v: S.Value,+route: Z.Route,
            ok: Reached(s,xs,ys,j,b,call,live,v,route)) ->
  Reached(s,xs,ys,j,b,call,live,S.choose(S.bit(Bool.not(active)),A.answer(s,E.record(xs,ys),S.word(j),b,False{}),v),
    Bool.pick(Z.Route,active,route,Z.Skip{})):
  match s active:
    case True{} True{}: ok
    case False{} True{}: ok
    case True{} False{}: {==}
    case False{} False{}: {==}

def classify_row(+ys: K.Rows(),+row: List<&2,Nat>) -> Z.Route:
  +k = D.wide(row,10n)
  Bool.pick(Z.Route,D.active(row),
    Bool.pick(Z.Route,Nat.is_lt(k,S.rows(ys)),Z.kind(S.row_at(ys,k)),Z.Invalid{}),Z.Skip{})

def live(ys: K.Rows(),row: List<&2,Nat>) -> Bool:
  Nat.is_lt(D.wide(row,10n),S.rows(ys))

def call(s: Bool,x: G.Expr,p: S.Policy,e: G.Env,xs: K.Rows(),ys: K.Rows(),j: Nat,b: Bool,id: Nat,+row: List<&2,Nat>) -> S.Value:
  A.branch(s,x,p,e,E.record(xs,ys),j,b,S.word(id),S.word(S.cell(row,6n)),S.word(D.wide(row,10n)))

def inspect(+s: Bool,+x: G.Expr,+p: S.Policy,+e: G.Env,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,
            +id: Nat,+row: List<&2,Nat>) ->
  Reached(s,xs,ys,S.cell(row,6n),b,call(s,x,p,e,xs,ys,j,b,id,row),live(ys,row),
    A.shifted(s,x,p,e,E.record(xs,ys),j,b,S.word(id),S.word(S.cell(row,6n)),
      S.word(S.cell(row,1n)),S.word(S.cell(row,10n))),classify_row(ys,row)):
  +k = D.wide(row,10n)
  +next = S.cell(row,6n)
  +inside = Nat.is_lt(k,S.rows(ys))
  +r = E.record(xs,ys)
  +route = Bool.pick(Z.Route,inside,Z.kind(S.row_at(ys,k)),Z.Invalid{})
  +v = A.loaded(s,x,p,e,r,j,b,S.word(id),S.word(next),A.take(r,5n,S.word(S.cell(row,10n))))
  skipped(s,xs,ys,next,b,call(s,x,p,e,xs,ys,j,b,id,row),inside,D.active(row),v,route,read(s,x,p,e,xs,ys,j,b,id,next,k,inside,{==}))

def cols(s: Bool,x: G.Expr,p: S.Policy,e: G.Env,r: S.Value,j: Nat,b: Bool,id: Nat,+row: List<&2,Nat>,+ok: Bool) -> S.Value:
  S.bind(cell(row,6n,ok),+next => A.shifted(s,x,p,e,r,j,b,S.word(id),next,cell(row,1n,ok),cell(row,10n,ok)))

def access(+s: Bool,+x: G.Expr,+p: S.Policy,+e: G.Env,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,
           +id: Nat,+ok: Bool,same: {Nat.is_lt(id,S.rows(xs)) == ok : Bool}) ->
  Reached(s,xs,ys,S.cell(S.row_at(xs,id),6n),b,
    call(s,x,p,e,xs,ys,j,b,id,S.row_at(xs,id)),live(ys,S.row_at(xs,id)),
    A.outer(s,x,p,e,E.record(xs,ys),j,b,at(S.row_at(xs,id),id,ok)),
    Bool.pick(Z.Route,ok,classify_row(ys,S.row_at(xs,id)),Z.Invalid{})):
  match ok:
    case False{}: {==}
    case True{}:
      +t = S.row_at(xs,id)
      %Equal.sym(Bool,Nat.is_lt(id,S.rows(xs)),True{},same) :
        Reached(s,xs,ys,S.cell(t,6n),b,call(s,x,p,e,xs,ys,j,b,id,t),live(ys,t),
          cols(s,x,p,e,E.record(xs,ys),j,b,id,t,_),classify_row(ys,t))
      inspect(s,x,p,e,xs,ys,j,b,id,t)

def enter(+xs: K.Rows(),ys: K.Rows(),+j: Nat) -> Z.Route:
  Bool.pick(Z.Route,Nat.is_lt(S.link(True{},j),S.rows(xs)),classify_row(ys,Z.row(xs,j)),Z.Invalid{})

def next(xs: K.Rows(),j: Nat) -> Nat:
  S.cell(Z.row(xs,j),6n)

def gate(+xs: K.Rows(),+ys: K.Rows(),+j: Nat) ->
  {Z.route(xs,ys,j) == Bool.pick(Z.Route,F.test(j),enter(xs,ys,j),Z.EndScan{}) : Z.Route}:
  %L.zero(j) : {Bool.pick(Z.Route,Cmp.is_ge(_),enter(xs,ys,j),Z.EndScan{}) ==
                  Bool.pick(Z.Route,F.test(j),enter(xs,ys,j),Z.EndScan{}) : Z.Route}
  {==}

def reached(+s: Bool,+x: G.Expr,+p: S.Policy,+c: F.Context,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+j: Nat,+b: Bool) ->
  Reached(s,xs,ys,next(xs,j),b,call(s,x,p,F.scope(c,xs,ys,j,b),xs,ys,j,b,S.link(True{},j),Z.row(xs,j)),
    live(ys,Z.row(xs,j)),F.move(s,A.code(x),p,F.scope(c,xs,ys,j,b),xs,ys,i,j,b),enter(xs,ys,j)):
  +e = F.scope(c,xs,ys,j,b)
  +id = S.link(True{},j)
  +r = E.record(xs,ys)
  +v = F.move(s,A.code(x),p,e,xs,ys,i,j,b)
  %Equal.sym(S.Value,v,A.outer(s,x,p,e,r,j,b,A.take(r,4n,S.word(j))),A.expand(s,x,p,c,xs,ys,i,j,b)) :
    Reached(s,xs,ys,next(xs,j),b,call(s,x,p,e,xs,ys,j,b,id,Z.row(xs,j)),live(ys,Z.row(xs,j)),_,enter(xs,ys,j))
  access(s,x,p,e,xs,ys,j,b,id,Nat.is_lt(id,S.rows(xs)),{==})

def visit(+s: Bool,+x: G.Expr,+p: S.Policy,+c: F.Context,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+j: Nat,+b: Bool) ->
  Observed(s,xs,ys,next(xs,j),b,F.move(s,A.code(x),p,F.scope(c,xs,ys,j,b),xs,ys,i,j,b),enter(xs,ys,j)):
  +e = F.scope(c,xs,ys,j,b)
  +ref = call(s,x,p,e,xs,ys,j,b,S.link(True{},j),Z.row(xs,j))
  forget(s,xs,ys,next(xs,j),b,ref,live(ys,Z.row(xs,j)),F.move(s,A.code(x),p,e,xs,ys,i,j,b),enter(xs,ys,j),
    reached(s,x,p,c,xs,ys,i,j,b))
