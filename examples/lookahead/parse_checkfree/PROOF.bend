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

def L.matches(data,rows,id,end,kinds,kind,half):
  +data = data
  +rows = rows
  +id = id
  +kind = kind
  +half = half
  +end = end
  +kinds = kinds
  +text = L.keyword()
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,X.token(rows,id))
  %X.select(data,rows,id,text,Model.fn743568(a,b),Model.fn743643(v,b),
    E.shallow(~Model.traverse4,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),a,b),
    E.shallow(~Model.traverse3,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),v,b)) :
    {Model.run(data,rows,id,end,kinds,kind,half) == S.predicate(L.ready(L.check(kind,half,_),L.look(S.Exact{},id,end,kinds))) : Maybe<&2,Bool>}
  {==}

def frame(look: S.Value, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) -> G.Env:
  +program = S.put(0n,S.view(data),S.put(3n,S.table(rows),S.blank()))
  +cursor = S.put(1n,S.word(id),S.put(2n,S.word(end),S.put(3n,S.table(kinds),S.put(4n,S.word(kind),S.put(9n,S.bit(half),S.blank())))))
  +xs = S.view(L.keyword())
  +prior : G.Env = G.Bind{4n,look,C.inputs(data,rows,id,end,kinds,kind,half)}
  +caller : G.Env = G.Bind{7n,xs,G.Bind{6n,cursor,G.Bind{5n,program,prior}}}
  G.Bind{11n,xs,G.Bind{10n,S.word(id),G.Bind{9n,program,caller}}}

def deep(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) -> S.Value:
  +base = frame(L.look(p,id,end,kinds),data,rows,id,end,kinds,kind,half)
  +r = X.token(rows,id)
  +a = S.view(Nil{})
  +b = S.view(L.keyword())
  +v = X.take(data,r)
  S.choose(T.logic(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows)))),
    E.deep(~12n,p,a,b,base),S.seq(r,E.deep(~17n,p,v,b,G.Bind{16n,r,base})))

def opened(p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) ->
  {G.eval(C.body4(),frame(L.look(p,id,end,kinds),data,rows,id,end,kinds,kind,half),p) == deep(p,data,rows,id,end,kinds,kind,half) : S.Value}:
  match p:
    case S.Exact{}:
      {==}
    case S.Modulo{m}:
      {==}

def token(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) ->
  {G.eval(C.body4(),frame(L.look(p,id,end,kinds),data,rows,id,end,kinds,kind,half),p) == X.same(data,rows,id,L.keyword()) : S.Value}:
  +base = frame(L.look(p,id,end,kinds),data,rows,id,end,kinds,kind,half)
  +r = X.token(rows,id)
  +a = S.view(Nil{})
  +b = S.view(L.keyword())
  +v = X.take(data,r)
  +env : G.Env = G.Bind{16n,r,base}
  %Equal.sym(S.Value,G.eval(C.body4(),base,p),deep(p,data,rows,id,end,kinds,kind,half),opened(p,data,rows,id,end,kinds,kind,half)) :
    {_ == X.same(data,rows,id,L.keyword()) : S.Value}
  X.select(data,rows,id,L.keyword(),E.deep(~12n,p,a,b,base),E.deep(~17n,p,v,b,env),
    E.call(~12n,~(+q => +k => +i => +e => E.proof(~12n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,a,b,base,Unit{}),
    E.call(~17n,~(+q => +k => +i => +e => E.proof(~17n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,v,b,env,
      X.argument(data,Nat.is_lt(id,S.rows(rows)),S.row_at(rows,id))))

def expr(p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) -> S.Value:
  L.ready(L.check(kind,half,X.same(data,rows,id,L.keyword())),L.look(p,id,end,kinds))

def exact(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) ->
  {G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),p) == expr(p,data,rows,id,end,kinds,kind,half) : S.Value}:
  match p:
    case S.Exact{}:
      %token(S.Exact{},data,rows,id,end,kinds,kind,half) :
        {G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Exact{}) ==
          L.ready(L.check(kind,half,_),L.look(S.Exact{},id,end,kinds)) : S.Value}
      {==}
    case S.Modulo{+m}:
      %token(S.Modulo{m},data,rows,id,end,kinds,kind,half) :
        {G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Modulo{m}) ==
          L.ready(L.check(kind,half,_),L.look(S.Modulo{m},id,end,kinds)) : S.Value}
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

def bounds(+valid: Bool, +idx: Nat, end: Nat, size: Nat) -> S.Value:
  +v = S.checked(valid,idx)
  both(S.bit(valid),S.binary(S.Or{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},v,S.word(end)),
    S.binary(S.Lt{},S.Exact{},v,S.word(size))))

def ahead(+id: Nat, end: Nat, kinds: List<&2,List<&2,Nat>>) -> S.Value:
  bounds(S.safe(S.Plus{},63n,id,1n),S.sum(64n,id,1n),end,S.rows(kinds))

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

def load(+valid: Bool, +i: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>,
         ok: {bounds(valid,i,end,S.rows(kinds)) == S.bit(True{}) : S.Value}) ->
  {L.read(S.checked(valid,i),end,kinds) == S.word(next(i,end,kinds)) : S.Value}:
  match valid:
    case False{}:
      Empty.absurd({S.Fault{} == S.word(next(i,end,kinds)) : S.Value},T.yes(S.bit(False{}),ok))
    case True{}:
      selected(Cmp.is_ge(Z.compare(i,end)),Nat.is_lt(i,S.rows(kinds)),S.cell(S.row_at(kinds,i),7n),
        T.yes(bounds(True{},i,end,S.rows(kinds)),ok))

def done(+flag: Bool, +v: Nat) ->
  (&answer:Bool -> {S.predicate(L.ready(S.bit(flag),S.word(v))) == Some{answer} : Maybe<&2,Bool>}):
  match flag:
    case False{}:
      (False{},{==})
    case True{}:
      (L.accepts(v),
        %Equal.sym(S.Value,L.follows(S.word(v)),S.bit(L.accepts(v)),L.follows_ok(v)) :
          {S.predicate(_) == Some{L.accepts(v)} : Maybe<&2,Bool>}
        {==})

def identifier(+ok: Bool, +same: Bool, +v: Nat) ->
  (&answer:Bool -> {S.predicate(L.ready(S.choose(S.bit(ok),S.bit(same),S.bit(False{})),S.word(v))) == Some{answer} : Maybe<&2,Bool>}):
  match ok:
    case True{}:
      done(same,v)
    case False{}:
      done(False{},v)

def total(+kind: Nat, +half: Bool, +same: Bool, +v: Nat) ->
  (&answer:Bool -> {S.predicate(L.ready(L.check(kind,half,S.bit(same)),S.word(v))) == Some{answer} : Maybe<&2,Bool>}):
  match half:
    case True{}:
      done(False{},v)
    case False{}:
      identifier(Nat.is_eq(kind,1n),same,v)

def Safety.total(data,rows,id,end,kinds,kind,half,allowed):
  +data = data
  +rows = rows
  +id = id
  +end = end
  +kinds = kinds
  +kind = kind
  +half = half
  +allowed = allowed
  +a = span(data,rows,id)
  +b = ahead(id,end,kinds)
  +yes = first(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),Nat.is_lt(id,S.rows(rows)),
    S.row_at(rows,id),S.count(data),b,allowed)
  +word = X.same(data,rows,id,L.keyword())
  +look = L.look(S.Exact{},id,end,kinds)
  +v = next(S.sum(64n,id,1n),end,kinds)
  +same = V.same(X.selected(data,rows,id),V.whole(L.keyword()))
  %Equal.sym(Maybe<&2,Bool>,Model.run(data,rows,id,end,kinds,kind,half),S.predicate(expr(S.Exact{},data,rows,id,end,kinds,kind,half)),L.matches(data,rows,id,end,kinds,kind,half)) :
    (&answer:Bool -> {_ == Some{answer} : Maybe<&2,Bool>})
  %Equal.sym(S.Value,look,S.word(v),load(S.safe(S.Plus{},63n,id,1n),S.sum(64n,id,1n),end,kinds,right(a,b,yes,allowed))) :
    (&answer:Bool -> {S.predicate(L.ready(L.check(kind,half,word),_)) == Some{answer} : Maybe<&2,Bool>})
  %Equal.sym(Bool,T.valid(data,rows,id),True{},
    T.safe(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),Nat.is_lt(id,S.rows(rows)),
      S.row_at(rows,id),S.count(data),yes)) :
    (&answer:Bool -> {S.predicate(L.ready(L.check(kind,half,S.within(_,S.bit(same))),S.word(v))) == Some{answer} : Maybe<&2,Bool>})
  total(kind,half,same,v)

# Keep the signed rank symbolic at the witness, since 2^63 cannot
# practically be normalized as a unary numeral.
def initial(+id: Nat, fits: Z.Below(Nat.add(id,1n),Z.weight(63n)),
            span_ok: {span(Nil{},Nil{},id) == S.bit(True{}) : S.Value},
            bounds_ok: {bounds(True{},S.sum(64n,id,1n),0n,0n) == S.bit(True{}) : S.Value}) ->
  {G.eval(Requires.entry(),C.inputs(Nil{},Nil{},id,0n,Nil{},1n,False{}),S.Exact{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(S.Value,span(Nil{},Nil{},id),S.bit(True{}),span_ok) :
    {both(_,ahead(id,0n,Nil{})) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,S.safe(S.Plus{},63n,id,1n),True{},P.safe(63n,id,1n,fits)) :
    {bounds(_,S.sum(64n,id,1n),0n,0n) == S.bit(True{}) : S.Value}
  bounds_ok

def Safety.satisfiable():
  (Nil{},Nil{},0n,0n,Nil{},1n,False{},initial(0n,Unit{},{==},{==}))
