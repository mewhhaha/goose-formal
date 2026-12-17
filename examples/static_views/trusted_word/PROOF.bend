import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./ParserBounds.bend as P
import ./ParserLiteral.bend as Q
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./TokenWindow.bend as X
import ./Window.bend as V

def combine(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat,
            +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value, +e: S.Value,
            p0: {a == P.query(p,data,rows,id,L.inline_name()) : S.Value},
            p1: {b == P.query(p,data,rows,id,L.checkfree()) : S.Value},
            p2: {c == P.query(p,data,rows,id,L.trusted()) : S.Value},
            p3: {d == P.query(p,data,rows,id,L.deprecated()) : S.Value},
            p4: {e == P.query(p,data,rows,id,L.coro()) : S.Value}) ->
  {L.names(a,b,c,d,e) == L.alternatives(p,data,rows,id) : S.Value}:
  +actual = L.names(a,b,c,d,e)
  %p0 :
    {actual == L.names(_,P.query(p,data,rows,id,L.checkfree()),P.query(p,data,rows,id,L.trusted()),P.query(p,data,rows,id,L.deprecated()),P.query(p,data,rows,id,L.coro())) : S.Value}
  %p1 :
    {actual == L.names(a,_,P.query(p,data,rows,id,L.trusted()),P.query(p,data,rows,id,L.deprecated()),P.query(p,data,rows,id,L.coro())) : S.Value}
  %p2 :
    {actual == L.names(a,b,_,P.query(p,data,rows,id,L.deprecated()),P.query(p,data,rows,id,L.coro())) : S.Value}
  %p3 :
    {actual == L.names(a,b,c,_,P.query(p,data,rows,id,L.coro())) : S.Value}
  %p4 :
    {actual == L.names(a,b,c,d,_) : S.Value}
  {==}

def model(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, text: List<&2,Nat>) -> S.Value:
  Model.callee2(Q.program(data,rows),S.checked(P.safe(id,1n),P.offset(id,1n)),S.view(text))

def L.matches(data,rows,id,end,kinds,kind,half):
  +data = data
  +rows = rows
  +id = id
  +end = end
  +kinds = kinds
  +kind = kind
  +half = half
  +p : S.Policy = S.Exact{}
  +next = P.look(p,id,end,kinds,1n)
  +out = Model.run(data,rows,id,end,kinds,kind,half)
  +word = X.same(data,rows,id,L.trusted())
  +i = P.offset(id,1n)
  +ok = P.safe(id,1n)
  %combine(p,data,rows,id,
    model(data,rows,id,L.inline_name()),model(data,rows,id,L.checkfree()),model(data,rows,id,L.trusted()),
    model(data,rows,id,L.deprecated()),model(data,rows,id,L.coro()),
    Q.surface(data,rows,i,L.inline_name(),ok),Q.surface(data,rows,i,L.checkfree(),ok),
    Q.surface(data,rows,i,L.trusted(),ok),Q.surface(data,rows,i,L.deprecated(),ok),Q.surface(data,rows,i,L.coro(),ok)) :
    {out == S.predicate(L.test(L.check(kind,half,word),L.dispatch(next,_))) : Maybe<&2,Bool>}
  +text = L.names(model(data,rows,id,L.inline_name()),model(data,rows,id,L.checkfree()),
    model(data,rows,id,L.trusted()),model(data,rows,id,L.deprecated()),model(data,rows,id,L.coro()))
  %Q.shallow(data,rows,id,L.trusted()) :
    {out == S.predicate(L.test(L.check(kind,half,_),L.dispatch(next,text))) : Maybe<&2,Bool>}
  {==}

def frame(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) -> G.Env:
  +base = C.inputs(data,rows,id,end,kinds,kind,half)
  cursor = S.put(1n,S.word(id),S.put(2n,S.word(end),S.put(3n,S.table(kinds),
    S.put(4n,S.word(kind),S.put(9n,S.bit(half),S.blank())))))
  G.Bind{4n,S.view(L.trusted()),G.Bind{3n,cursor,G.Bind{2n,Q.program(data,rows),base}}}

def call(+p: S.Policy, data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, +id: Nat, env: G.Env,
         text: List<&2,Nat>) -> S.Value:
  +i = P.offset(id,1n)
  Q.call(p,data,rows,i,S.checked(P.permitted(p,id,1n),i),text,env)

def reads(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +env: G.Env) -> S.Value:
  L.names(call(p,data,rows,id,env,L.inline_name()),call(p,data,rows,id,env,L.checkfree()),
    call(p,data,rows,id,env,L.trusted()),call(p,data,rows,id,env,L.deprecated()),call(p,data,rows,id,env,L.coro()))

def keywords(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +env: G.Env) ->
  {reads(p,data,rows,id,env) == L.alternatives(p,data,rows,id) : S.Value}:
  +i = P.offset(id,1n)
  +ok = P.permitted(p,id,1n)
  combine(p,data,rows,id,
    call(p,data,rows,id,env,L.inline_name()),call(p,data,rows,id,env,L.checkfree()),
    call(p,data,rows,id,env,L.trusted()),call(p,data,rows,id,env,L.deprecated()),call(p,data,rows,id,env,L.coro()),
    Q.target(p,data,rows,i,L.inline_name(),env,ok),Q.target(p,data,rows,i,L.checkfree(),env,ok),
    Q.target(p,data,rows,i,L.trusted(),env,ok),Q.target(p,data,rows,i,L.deprecated(),env,ok),
    Q.target(p,data,rows,i,L.coro(),env,ok))

def evaluated(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) -> S.Value:
  +next = P.look(p,id,end,kinds,1n)
  env : G.Env = G.Bind{20n,next,C.inputs(data,rows,id,end,kinds,kind,half)}
  head = Q.captured(p,data,rows,id,L.trusted(),frame(data,rows,id,end,kinds,kind,half))
  L.test(L.check(kind,half,head),L.dispatch(next,reads(p,data,rows,id,env)))

def opened(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) ->
  {G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),p) ==
   evaluated(p,data,rows,id,end,kinds,kind,half) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) ->
  {G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),p) ==
   L.expression(p,data,rows,id,end,kinds,kind,half) : S.Value}:
  +base = C.inputs(data,rows,id,end,kinds,kind,half)
  +next = P.look(p,id,end,kinds,1n)
  +env : G.Env = G.Bind{20n,next,base}
  +head = X.same(data,rows,id,L.trusted())
  +actual = evaluated(p,data,rows,id,end,kinds,kind,half)
  +goal = L.expression(p,data,rows,id,end,kinds,kind,half)
  %Equal.sym(S.Value,G.eval(C.tree(),base,p),actual,opened(p,data,rows,id,end,kinds,kind,half)) :
    {_ == goal : S.Value}
  %keywords(p,data,rows,id,env) :
    {actual == L.test(L.check(kind,half,head),L.dispatch(next,_)) : S.Value}
  %Q.exact(p,data,rows,id,L.trusted(),frame(data,rows,id,end,kinds,kind,half)) :
    {actual == L.test(L.check(kind,half,_),L.dispatch(next,reads(p,data,rows,id,env))) : S.Value}
  {==}

def translation(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) ->
  {Model.run(data,rows,id,end,kinds,kind,half) ==
   S.predicate(G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Exact{})) : Maybe<&2,Bool>}:
  +base = C.inputs(data,rows,id,end,kinds,kind,half)
  +value = L.expression(S.Exact{},data,rows,id,end,kinds,kind,half)
  %Equal.sym(S.Value,G.eval(C.tree(),base,S.Exact{}),value,source(S.Exact{},data,rows,id,end,kinds,kind,half)) :
    {Model.run(data,rows,id,end,kinds,kind,half) == S.predicate(_) : Maybe<&2,Bool>}
  L.matches(data,rows,id,end,kinds,kind,half)
def requirements(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
                 +kinds: List<&2,List<&2,Nat>>) -> S.Value:
  P.both(P.span(data,rows,id),P.both(P.ahead(id,end,kinds),P.later(data,rows,id)))

def Gates(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
          +kinds: List<&2,List<&2,Nat>>) -> Type:
  {P.span(data,rows,id) == S.bit(True{}) : S.Value} &
  {P.ahead(id,end,kinds) == S.bit(True{}) : S.Value} &
  {P.safe(id,1n) == True{} : Bool} &
  {P.later(data,rows,id) == S.bit(True{}) : S.Value}

def gates(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
          +kinds: List<&2,List<&2,Nat>>, +allowed: {requirements(data,rows,id,end,kinds) == S.bit(True{}) : S.Value}) ->
  Gates(data,rows,id,end,kinds):
  +a = P.span(data,rows,id)
  +b = P.ahead(id,end,kinds)
  +c = P.later(data,rows,id)
  +rest = P.both(b,c)
  +first = P.first(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),Nat.is_lt(id,S.rows(rows)),
    S.row_at(rows,id),S.count(data),rest,allowed)
  +tail = P.right(a,rest,first,allowed)
  +i = P.offset(id,1n)
  +hi = P.limit(P.safe(id,1n),i,end,S.rows(kinds),c,tail)
  +safe = P.permitted_sum(P.safe(id,1n),i,end,S.rows(kinds),c,tail)
  (first,hi,safe,P.right(b,c,hi,tail))

def any(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool) -> Bool:
  Bool.or(Bool.or(Bool.or(Bool.or(a,b),c),d),e)

def selected(+view: V.Range) -> Bool:
  any(V.same(view,V.whole(L.inline_name())),V.same(view,V.whole(L.checkfree())),V.same(view,V.whole(L.trusted())),
    V.same(view,V.whole(L.deprecated())),V.same(view,V.whole(L.coro())))

def tests(+safe: Bool, +ok: Bool, +a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool) ->
  {L.names(S.within(safe,S.within(ok,S.bit(a))),S.within(safe,S.within(ok,S.bit(b))),
           S.within(safe,S.within(ok,S.bit(c))),S.within(safe,S.within(ok,S.bit(d))),
           S.within(safe,S.within(ok,S.bit(e)))) == S.within(safe,S.within(ok,S.bit(any(a,b,c,d,e)))) : S.Value}:
  match safe ok a b c d:
    case False{} _ _ _ _ _: {==}
    case True{} False{} _ _ _ _: {==}
    case True{} True{} True{} _ _ _: {==}
    case True{} True{} False{} True{} _ _: {==}
    case True{} True{} False{} False{} True{} _: {==}
    case True{} True{} False{} False{} False{} True{}: {==}
    case True{} True{} False{} False{} False{} False{}: {==}

def words(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat) ->
  {L.alternatives(p,data,rows,id) == S.within(P.permitted(p,id,1n),
    S.within(T.valid(data,rows,P.offset(id,1n)),S.bit(selected(X.selected(data,rows,P.offset(id,1n)))))) : S.Value}:
  +i = P.offset(id,1n)
  +v = X.selected(data,rows,i)
  tests(P.permitted(p,id,1n),T.valid(data,rows,i),
    V.same(v,V.whole(L.inline_name())),V.same(v,V.whole(L.checkfree())),V.same(v,V.whole(L.trusted())),
    V.same(v,V.whole(L.deprecated())),V.same(v,V.whole(L.coro())))

def later(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat,
          +safe: {P.safe(id,1n) == True{} : Bool}, ok: {P.later(data,rows,id) == S.bit(True{}) : S.Value}) ->
  {L.alternatives(S.Exact{},data,rows,id) == S.bit(selected(X.selected(data,rows,P.offset(id,1n)))) : S.Value}:
  +i = P.offset(id,1n)
  +out = S.bit(selected(X.selected(data,rows,i)))
  +valid = T.valid(data,rows,i)
  %Equal.sym(S.Value,L.alternatives(S.Exact{},data,rows,id),S.within(P.safe(id,1n),S.within(valid,out)),
    words(S.Exact{},data,rows,id)) : {_ == out : S.Value}
  %Equal.sym(Bool,P.safe(id,1n),True{},safe) : {S.within(_,S.within(valid,out)) == out : S.Value}
  %Equal.sym(Bool,valid,True{},P.valid(data,rows,i,%P.open(data,rows,id,safe) : {_ == S.bit(True{}) : S.Value} ok)) :
    {S.within(_,out) == out : S.Value}
  {==}

def admitted(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool) -> Bool:
  Bool.or(any(a,b,c,d,e),f)

def immediate(+v: Nat) -> Bool:
  admitted(Nat.is_eq(v,61n),Nat.is_eq(v,65n),Nat.is_eq(v,62n),Nat.is_eq(v,64n),Nat.is_eq(v,68n),Nat.is_eq(v,63n))

def kinds(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool) ->
  {L.either(L.names(S.bit(a),S.bit(b),S.bit(c),S.bit(d),S.bit(e)),S.bit(f)) == S.bit(admitted(a,b,c,d,e,f)) : S.Value}:
  match a b c d e:
    case True{} _ _ _ _: {==}
    case False{} True{} _ _ _: {==}
    case False{} False{} True{} _ _: {==}
    case False{} False{} False{} True{} _: {==}
    case False{} False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{} False{}: {==}

def cases(+v: Nat) -> {L.immediate(S.word(v)) == S.bit(immediate(v)) : S.Value}:
  kinds(Nat.is_eq(v,61n),Nat.is_eq(v,65n),Nat.is_eq(v,62n),Nat.is_eq(v,64n),Nat.is_eq(v,68n),Nat.is_eq(v,63n))

def decision(+start: Bool, +word: Bool, +direct: Bool, +name: Bool, +other: Bool) ->
  (&answer:Bool ->
    {S.predicate(L.test(P.both(S.bit(start),S.bit(word)),
      S.choose(S.bit(direct),S.bit(True{}),P.both(S.bit(name),S.bit(other))))) == Some{answer} : Maybe<&2,Bool>}):
  match start word direct name:
    case False{} _ _ _: (False{},{==})
    case True{} False{} _ _: (False{},{==})
    case True{} True{} True{} _: (True{},{==})
    case True{} True{} False{} False{}: (False{},{==})
    case True{} True{} False{} True{}: (other,{==})

def total(+kind: Nat, +half: Bool, +word: Bool, +v: Nat, +other: Bool) ->
  (&answer:Bool ->
    {S.predicate(L.test(L.check(kind,half,S.bit(word)),L.dispatch(S.word(v),S.bit(other)))) == Some{answer} : Maybe<&2,Bool>}):
  match half:
    case True{}: (False{},{==})
    case False{}:
      %Equal.sym(S.Value,L.immediate(S.word(v)),S.bit(immediate(v)),cases(v)) :
        (&answer:Bool -> {S.predicate(L.test(L.check(kind,half,S.bit(word)),
          S.choose(_,S.bit(True{}),P.both(S.bit(Nat.is_eq(v,1n)),S.bit(other))))) == Some{answer} : Maybe<&2,Bool>})
      decision(Nat.is_eq(kind,1n),word,immediate(v),Nat.is_eq(v,1n),other)

def verified(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool, proof: Gates(data,rows,id,end,kinds)) ->
  (&answer:Bool -> {Model.run(data,rows,id,end,kinds,kind,half) == Some{answer} : Maybe<&2,Bool>}):
  (first,look,safe,span) = proof
  +p : S.Policy = S.Exact{}
  +i = P.offset(id,1n)
  +a = P.next(i,end,kinds)
  +word = V.same(X.selected(data,rows,id),V.whole(L.trusted()))
  +other = selected(X.selected(data,rows,i))
  +text = L.alternatives(p,data,rows,id)
  +next = P.look(p,id,end,kinds,1n)
  +start = L.check(kind,half,S.bit(word))
  %Equal.sym(Maybe<&2,Bool>,Model.run(data,rows,id,end,kinds,kind,half),
    S.predicate(L.expression(p,data,rows,id,end,kinds,kind,half)),L.matches(data,rows,id,end,kinds,kind,half)) :
    (&answer:Bool -> {_ == Some{answer} : Maybe<&2,Bool>})
  %Equal.sym(S.Value,X.same(data,rows,id,L.trusted()),S.bit(word),P.word(data,rows,id,L.trusted(),first)) :
    (&answer:Bool -> {S.predicate(L.test(L.check(kind,half,_),L.dispatch(next,text))) == Some{answer} : Maybe<&2,Bool>})
  %Equal.sym(S.Value,next,S.word(a),P.load(P.safe(id,1n),i,end,kinds,look)) :
    (&answer:Bool -> {S.predicate(L.test(start,L.dispatch(_,text))) == Some{answer} : Maybe<&2,Bool>})
  %Equal.sym(S.Value,text,S.bit(other),later(data,rows,id,safe,span)) :
    (&answer:Bool -> {S.predicate(L.test(start,L.dispatch(S.word(a),_))) == Some{answer} : Maybe<&2,Bool>})
  total(kind,half,word,a,other)

def Safety.total(data,rows,id,end,kinds,kind,half,allowed):
  +data = data
  +rows = rows
  +id = id
  +end = end
  +kinds = kinds
  +kind = kind
  +half = half
  verified(data,rows,id,end,kinds,kind,half,gates(data,rows,id,end,kinds,allowed))

def Safety.satisfiable():
  (Nil{},Nil{},0n,0n,Nil{},1n,False{},{==})
