import Base
import ./Positive.bend as P
import ./Requires.bend as Requires
import ./Capture.bend as C
import ./Each.bend as E
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./TokenWindow.bend as X
import ./Window.bend as V

def program(data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(0n,S.view(data),S.put(3n,S.table(rows),S.blank()))

def shallow(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>) ->
  {Model.fn18832(program(data,rows),S.word(id),S.view(text)) == X.same(data,rows,id,text) : S.Value}:
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,X.token(rows,id))
  %X.select(data,rows,id,text,Model.fn743568(a,b),Model.fn743643(v,b),
    E.shallow(~Model.traverse3,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),a,b),
    E.shallow(~Model.traverse2,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),v,b)) :
    {Model.fn18832(program(data,rows),S.word(id),S.view(text)) == _ : S.Value}
  {==}

def secondary(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +ok: Bool, +i: Nat) ->
  {Model.fn18832(program(data,rows),S.checked(ok,i),S.view(L.coro())) == L.again(data,rows,S.checked(ok,i)) : S.Value}:
  match ok:
    case True{}:
      shallow(data,rows,i,L.coro())
    case False{}:
      {==}

def L.matches(data,rows,id,end,kinds,kind,half):
  +data = data
  +rows = rows
  +id = id
  +end = end
  +kinds = kinds
  +kind = kind
  +half = half
  +look = L.look(S.Exact{},id,end,kinds)
  +value = L.check(kind,half,X.same(data,rows,id,L.keyword()))
  +other = Model.fn18832(program(data,rows),S.checked(S.safe(S.Plus{},63n,id,1n),S.sum(64n,id,1n)),S.view(L.coro()))
  %secondary(data,rows,S.safe(S.Plus{},63n,id,1n),S.sum(64n,id,1n)) :
    {Model.run(data,rows,id,end,kinds,kind,half) == S.predicate(L.ready(value,look,_)) : Maybe<&2,Bool>}
  %shallow(data,rows,id,L.keyword()) :
    {Model.run(data,rows,id,end,kinds,kind,half) == S.predicate(L.ready(L.check(kind,half,_),look,other)) : Maybe<&2,Bool>}
  {==}

def frame(look: S.Value, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) -> G.Env:
  +program = S.put(0n,S.view(data),S.put(3n,S.table(rows),S.blank()))
  +cursor = S.put(1n,S.word(id),S.put(2n,S.word(end),S.put(3n,S.table(kinds),S.put(4n,S.word(kind),S.put(9n,S.bit(half),S.blank())))))
  +xs = S.view(L.keyword())
  +prior : G.Env = G.Bind{4n,look,C.inputs(data,rows,id,end,kinds,kind,half)}
  +caller : G.Env = G.Bind{7n,xs,G.Bind{6n,cursor,G.Bind{5n,program,prior}}}
  caller

def bound(data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, id: Nat, text: List<&2,Nat>, env: G.Env) -> G.Env:
  G.Bind{11n,S.view(text),G.Bind{10n,S.word(id),G.Bind{9n,program(data,rows),env}}}

def deep(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>, +env0: G.Env) -> S.Value:
  +base = bound(data,rows,id,text,env0)
  +r = X.token(rows,id)
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,r)
  S.choose(T.logic(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows)))),
    E.deep(~12n,p,a,b,base),S.seq(r,E.deep(~17n,p,v,b,G.Bind{16n,r,base})))

def opened(p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>, +env0: G.Env) ->
  {G.eval(C.body4(),bound(data,rows,id,text,env0),p) == deep(p,data,rows,id,text,env0) : S.Value}:
  match p:
    case S.Exact{}:
      {==}
    case S.Modulo{m}:
      {==}

def token(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>, +env0: G.Env) ->
  {G.eval(C.body4(),bound(data,rows,id,text,env0),p) == X.same(data,rows,id,text) : S.Value}:
  +base = bound(data,rows,id,text,env0)
  +r = X.token(rows,id)
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,r)
  +env : G.Env = G.Bind{16n,r,base}
  %Equal.sym(S.Value,G.eval(C.body4(),base,p),deep(p,data,rows,id,text,env0),opened(p,data,rows,id,text,env0)) :
    {_ == X.same(data,rows,id,text) : S.Value}
  X.select(data,rows,id,text,E.deep(~12n,p,a,b,base),E.deep(~17n,p,v,b,env),
    E.call(~12n,~(+q => +k => +i => +e => E.proof(~12n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,a,b,base,Unit{}),
    E.call(~17n,~(+q => +k => +i => +e => E.proof(~17n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,v,b,env,
      X.argument(data,Nat.is_lt(id,S.rows(rows)),S.row_at(rows,id))))

def another(+p: S.Policy,+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +pos: S.Value, +i: Nat, +env: G.Env) -> S.Value:
  +budget = bound(data,rows,i,L.coro(),env)
  +actual : G.Env = G.Bind{11n,S.view(L.coro()),G.Bind{10n,pos,G.Bind{9n,program(data,rows),env}}}
  S.seq(pos,G.execute(G.prepare(C.body4(),budget),actual,p))

def second(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +ok: Bool, +i: Nat, +env: G.Env) ->
  {another(p,data,rows,S.checked(ok,i),i,env) == L.again(data,rows,S.checked(ok,i)) : S.Value}:
  match ok:
    case True{}:
      token(p,data,rows,i,L.coro(),env)
    case False{}:
      {==}

def expr(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) -> S.Value:
  L.compare(data,rows,id,kind,half,S.calculate(S.Plus{},False{},p,S.word(id),S.word(1n)),end,kinds)

def exact(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) ->
  {G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),p) == expr(p,data,rows,id,end,kinds,kind,half) : S.Value}:
  match p:
    case S.Exact{}:
      +look = L.look(S.Exact{},id,end,kinds)
      +env : G.Env = G.Bind{4n,look,C.inputs(data,rows,id,end,kinds,kind,half)}
      +pos = S.checked(S.safe(S.Plus{},63n,id,1n),S.sum(64n,id,1n))
      +other = another(S.Exact{},data,rows,pos,S.sum(64n,id,1n),env)
      %second(S.Exact{},data,rows,S.safe(S.Plus{},63n,id,1n),S.sum(64n,id,1n),env) :
        {G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Exact{}) ==
          L.ready(L.check(kind,half,X.same(data,rows,id,L.keyword())),look,_) : S.Value}
      %token(S.Exact{},data,rows,id,L.keyword(),frame(look,data,rows,id,end,kinds,kind,half)) :
        {G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Exact{}) == L.ready(L.check(kind,half,_),look,other) : S.Value}
      {==}
    case S.Modulo{+m}:
      +look = L.look(S.Modulo{m},id,end,kinds)
      +env : G.Env = G.Bind{4n,look,C.inputs(data,rows,id,end,kinds,kind,half)}
      +pos = S.checked(True{},S.sum(64n,id,1n))
      +other = another(S.Modulo{m},data,rows,pos,S.sum(64n,id,1n),env)
      %second(S.Modulo{m},data,rows,True{},S.sum(64n,id,1n),env) :
        {G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Modulo{m}) ==
          L.ready(L.check(kind,half,X.same(data,rows,id,L.keyword())),look,_) : S.Value}
      %token(S.Modulo{m},data,rows,id,L.keyword(),frame(look,data,rows,id,end,kinds,kind,half)) :
        {G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Modulo{m}) == L.ready(L.check(kind,half,_),look,other) : S.Value}
      {==}

def translation(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) ->
  {Model.run(data,rows,id,end,kinds,kind,half) == S.predicate(G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Exact{}),expr(S.Exact{},data,rows,id,end,kinds,kind,half),exact(S.Exact{},data,rows,id,end,kinds,kind,half)) :
    {Model.run(data,rows,id,end,kinds,kind,half) == S.predicate(_) : Maybe<&2,Bool>}
  L.matches(data,rows,id,end,kinds,kind,half)

def both(a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def checked(+lo: Bool, +hi: Bool, +b: S.Value,
            ok: {both(S.choose(S.bit(lo),S.bit(hi),S.bit(False{})),b) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(lo),S.bit(hi),S.bit(False{})) == S.bit(True{}) : S.Value}:
  match lo hi:
    case True{} True{}:
      {==}
    case True{} False{}:
      Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},T.yes(S.bit(False{}),ok))
    case False{} _:
      Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},T.yes(S.bit(False{}),ok))

def first(+neg: Bool, +past: Bool, +inside: Bool, +row: List<&2,Nat>, +size: Nat, +b: S.Value,
          ok: {both(T.contract(neg,past,inside,row,size),b) == S.bit(True{}) : S.Value}) ->
  {T.contract(neg,past,inside,row,size) == S.bit(True{}) : S.Value}:
  match neg past inside:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      checked(Nat.is_le(T.start(row),T.stop(row)),Nat.is_le(T.stop(row),size),b,ok)
    case False{} False{} False{}:
      Empty.absurd({S.Fault{} == S.bit(True{}) : S.Value},T.yes(S.Fault{},ok))

def right(+a: S.Value, +b: S.Value, yes: {a == S.bit(True{}) : S.Value}, ok: {both(a,b) == S.bit(True{}) : S.Value}) ->
  {b == S.bit(True{}) : S.Value}:
  %yes : {both(_,b) == S.bit(True{}) : S.Value}
  ok

def span(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  T.contract(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),Nat.is_lt(id,S.rows(rows)),
    S.row_at(rows,id),S.count(data))

def edge(+v: S.Value, end: Nat, size: Nat) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},v,S.word(end)),
    S.binary(S.Lt{},S.Exact{},v,S.word(size)))

def offset(rows: List<&2,List<&2,Nat>>, pos: S.Value, field: Nat) -> S.Value:
  S.widen32(S.apply(~S.column,S.table(rows),S.apply(~S.pair,pos,S.word(field))))

def valid(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +pos: S.Value) -> S.Value:
  +stop = offset(rows,pos,2n)
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},
    S.binary(S.SignedLt{},S.Exact{},pos,S.word(0n)),S.binary(S.SignedGe{},S.Exact{},pos,S.word(S.rows(rows)))),
    both(S.binary(S.Le{},S.Exact{},offset(rows,pos,1n),stop),S.binary(S.Le{},S.Exact{},stop,S.word(S.count(data)))))

def guards(+ok: Bool,+i: Nat,data: List<&2,Nat>,rows: List<&2,List<&2,Nat>>,end: Nat,size: Nat) -> S.Value:
  +pos = S.checked(ok,i)
  both(S.bit(ok),both(edge(pos,end,size),valid(data,rows,pos)))

def split(+hi: Bool, +lo: Bool, +v: S.Value, ok: {both(T.logic(hi,lo),v) == S.bit(True{}) : S.Value}) ->
  {T.logic(hi,lo) == S.bit(True{}) : S.Value}:
  match hi lo:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},T.yes(S.bit(False{}),ok))

def inside(+i: Nat, +end: Nat, +size: Nat, +v: S.Value,
           ok: {both(edge(S.word(i),end,size),v) == S.bit(True{}) : S.Value}) ->
  {edge(S.word(i),end,size) == S.bit(True{}) : S.Value}:
  split(Cmp.is_ge(Z.compare(i,end)),Nat.is_lt(i,size),v,ok)

def selected(+hi: Bool, +inside: Bool, +v: Nat,
             ok: T.Active(S.choose(S.bit(hi),S.bit(True{}),S.bit(inside)))) ->
  {S.choose(S.bit(hi),S.word(0n),S.within(inside,S.word(v))) == S.word(Bool.pick(Nat,hi,0n,v)) : S.Value}:
  match hi inside:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      match ok:

def next(+i: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>) -> Nat:
  Bool.pick(Nat,Cmp.is_ge(Z.compare(i,end)),0n,S.cell(S.row_at(kinds,i),7n))

def load(+i: Nat,+end: Nat,+kinds: List<&2,List<&2,Nat>>,
         ok: {edge(S.word(i),end,S.rows(kinds)) == S.bit(True{}) : S.Value}) ->
  {L.read(S.word(i),end,kinds) == S.word(next(i,end,kinds)) : S.Value}:
  selected(Cmp.is_ge(Z.compare(i,end)),Nat.is_lt(i,S.rows(kinds)),S.cell(S.row_at(kinds,i),7n),
    T.yes(edge(S.word(i),end,S.rows(kinds)),ok))

def fits(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, ok: {span(data,rows,id) == S.bit(True{}) : S.Value}) ->
  {T.valid(data,rows,id) == True{} : Bool}:
  T.safe(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),Nat.is_lt(id,S.rows(rows)),
    S.row_at(rows,id),S.count(data),ok)

def decides(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+other: Bool) ->
  (&answer:Bool -> {S.predicate(L.either(L.either(L.either(S.bit(a),S.bit(b)),S.bit(c)),
    S.choose(S.bit(d),S.bit(other),S.bit(False{})))) == Some{answer} : Maybe<&2,Bool>}):
  match a b c d:
    case True{} _ _ _:
      (True{},{==})
    case False{} True{} _ _:
      (True{},{==})
    case False{} False{} True{} _:
      (True{},{==})
    case False{} False{} False{} True{}:
      (other,{==})
    case False{} False{} False{} False{}:
      (False{},{==})

def done(+flag: Bool, +v: Nat, +other: Bool) ->
  (&answer:Bool -> {S.predicate(L.ready(S.bit(flag),S.word(v),S.bit(other))) == Some{answer} : Maybe<&2,Bool>}):
  match flag:
    case False{}:
      (False{},{==})
    case True{}:
      decides(Nat.is_eq(v,61n),Nat.is_eq(v,65n),Nat.is_eq(v,62n),Nat.is_eq(v,1n),other)

def identifier(+ok: Bool, +same: Bool, +v: Nat, +other: Bool) ->
  (&answer:Bool -> {S.predicate(L.ready(S.choose(S.bit(ok),S.bit(same),S.bit(False{})),S.word(v),S.bit(other))) == Some{answer} : Maybe<&2,Bool>}):
  match ok:
    case True{}:
      done(same,v,other)
    case False{}:
      done(False{},v,other)

def total(+kind: Nat, +half: Bool, +same: Bool, +v: Nat, +other: Bool) ->
  (&answer:Bool -> {S.predicate(L.ready(L.check(kind,half,S.bit(same)),S.word(v),S.bit(other))) == Some{answer} : Maybe<&2,Bool>}):
  match half:
    case True{}:
      done(False{},v,other)
    case False{}:
      identifier(Nat.is_eq(kind,1n),same,v,other)

def proved(+ok: Bool,+i: Nat,+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool,
           one: {span(data,rows,id) == S.bit(True{}) : S.Value},
           rest: {guards(ok,i,data,rows,end,S.rows(kinds)) == S.bit(True{}) : S.Value}) ->
  (&answer:Bool -> {S.predicate(L.compare(data,rows,id,kind,half,S.checked(ok,i),end,kinds)) == Some{answer} : Maybe<&2,Bool>}):
  match ok:
    case False{}:
      Empty.absurd((&a:Bool -> {S.predicate(L.compare(data,rows,id,kind,half,S.Fault{},end,kinds)) == Some{a} : Maybe<&2,Bool>}),
        T.yes(S.bit(False{}),rest))
    case True{}:
      +rest = rest
      +guard = edge(S.word(i),end,S.rows(kinds))
      +later = span(data,rows,i)
      +yes = inside(i,end,S.rows(kinds),later,rest)
      +two = right(guard,later,yes,rest)
      +next_kind = next(i,end,kinds)
      +same = V.same(X.selected(data,rows,id),V.whole(L.keyword()))
      +other = V.same(X.selected(data,rows,i),V.whole(L.coro()))
      %Equal.sym(S.Value,L.read(S.word(i),end,kinds),S.word(next_kind),load(i,end,kinds,yes)) :
        (&a:Bool -> {S.predicate(L.ready(L.check(kind,half,X.same(data,rows,id,L.keyword())),_,X.same(data,rows,i,L.coro()))) == Some{a} : Maybe<&2,Bool>})
      %Equal.sym(Bool,T.valid(data,rows,id),True{},fits(data,rows,id,one)) :
        (&a:Bool -> {S.predicate(L.ready(L.check(kind,half,S.within(_,S.bit(same))),S.word(next_kind),X.same(data,rows,i,L.coro()))) == Some{a} : Maybe<&2,Bool>})
      %Equal.sym(Bool,T.valid(data,rows,i),True{},fits(data,rows,i,two)) :
        (&a:Bool -> {S.predicate(L.ready(L.check(kind,half,S.bit(same)),S.word(next_kind),S.within(_,S.bit(other)))) == Some{a} : Maybe<&2,Bool>})
      total(kind,half,same,next_kind,other)

def Safety.total(data,rows,id,end,kinds,kind,half,allowed):
  +data = data
  +rows = rows
  +id = id
  +end = end
  +kinds = kinds
  +kind = kind
  +half = half
  +allowed = allowed
  +ok = S.safe(S.Plus{},63n,id,1n)
  +i = S.sum(64n,id,1n)
  +b = guards(ok,i,data,rows,end,S.rows(kinds))
  +yes = first(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),Nat.is_lt(id,S.rows(rows)),
    S.row_at(rows,id),S.count(data),b,allowed)
  %Equal.sym(Maybe<&2,Bool>,Model.run(data,rows,id,end,kinds,kind,half),S.predicate(expr(S.Exact{},data,rows,id,end,kinds,kind,half)),L.matches(data,rows,id,end,kinds,kind,half)) :
    (&answer:Bool -> {_ == Some{answer} : Maybe<&2,Bool>})
  proved(ok,i,data,rows,id,end,kinds,kind,half,yes,right(span(data,rows,id),b,yes,allowed))

# Keep the signed rank symbolic at the witness, since 2^63 cannot
# practically be normalized as a unary numeral.
def initial(+id: Nat, fits: Z.Below(Nat.add(id,1n),Z.weight(63n)),
            span_ok: {span(Nil{},Nil{},id) == S.bit(True{}) : S.Value},
            bounds_ok: {guards(True{},S.sum(64n,id,1n),Nil{},Nil{},0n,0n) == S.bit(True{}) : S.Value}) ->
  {G.eval(Requires.entry(),C.inputs(Nil{},Nil{},id,0n,Nil{},1n,False{}),S.Exact{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(S.Value,span(Nil{},Nil{},id),S.bit(True{}),span_ok) :
    {both(_,guards(S.safe(S.Plus{},63n,id,1n),S.sum(64n,id,1n),Nil{},Nil{},0n,0n)) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,S.safe(S.Plus{},63n,id,1n),True{},P.safe(63n,id,1n,fits)) :
    {guards(_,S.sum(64n,id,1n),Nil{},Nil{},0n,0n) == S.bit(True{}) : S.Value}
  bounds_ok

def Safety.satisfiable():
  (Nil{},Nil{},0n,0n,Nil{},1n,False{},initial(0n,Unit{},{==},{==}))
