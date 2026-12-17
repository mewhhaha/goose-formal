import Base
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
  {Model.callee0(program(data,rows),S.word(id),S.view(text)) == X.same(data,rows,id,text) : S.Value}:
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,X.token(rows,id))
  X.select(data,rows,id,text,
    E.condition(a,b,Model.traverse3(S.span(a),a,b,0n)),E.condition(v,b,Model.traverse2(S.span(v),v,b,0n)),
    E.shallow(~Model.traverse3,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),a,b),
    E.shallow(~Model.traverse2,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),v,b))

def env(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, text: List<&2,Nat>) -> G.Env:
  G.Bind{4n,S.view(text),G.Bind{3n,S.word(id),G.Bind{2n,program(data,rows),C.inputs(data,rows,id)}}}

def captured(p: S.Policy, data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, id: Nat, text: List<&2,Nat>) -> S.Value:
  G.eval(C.body1(),env(data,rows,id,text),p)

def deep(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>) -> S.Value:
  +base = env(data,rows,id,text)
  +r = X.token(rows,id)
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,r)
  S.choose(T.logic(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows)))),
    E.deep(~5n,p,a,b,base),S.seq(r,E.deep(~10n,p,v,b,G.Bind{9n,r,base})))

def opened(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>) ->
  {captured(p,data,rows,id,text) == deep(p,data,rows,id,text) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def exact(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>) ->
  {captured(p,data,rows,id,text) == X.same(data,rows,id,text) : S.Value}:
  +base = env(data,rows,id,text)
  +r = X.token(rows,id)
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,r)
  +inner : G.Env = G.Bind{9n,r,base}
  %Equal.sym(S.Value,captured(p,data,rows,id,text),deep(p,data,rows,id,text),opened(p,data,rows,id,text)) :
    {_ == X.same(data,rows,id,text) : S.Value}
  X.select(data,rows,id,text,E.deep(~5n,p,a,b,base),E.deep(~10n,p,v,b,inner),
    E.call(~5n,~(+q => +k => +i => +e => E.proof(~5n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,a,b,base,Unit{}),
    E.call(~10n,~(+q => +k => +i => +e => E.proof(~10n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,v,b,inner,
      X.argument(data,Nat.is_lt(id,S.rows(rows)),S.row_at(rows,id))))

def any(+p: S.Policy, a: S.Value, b: S.Value, c: S.Value, d: S.Value) -> S.Value:
  S.binary(S.Or{},p,S.binary(S.Or{},p,S.binary(S.Or{},p,a,b),c),d)

def tests(+p: S.Policy, +ok: Bool, +a: Bool, +b: Bool, +c: Bool, +d: Bool) ->
  {any(p,S.within(ok,S.bit(a)),S.within(ok,S.bit(b)),S.within(ok,S.bit(c)),S.within(ok,S.bit(d))) ==
    S.within(ok,S.bit(Bool.or(Bool.or(Bool.or(a,b),c),d))) : S.Value}:
  match ok a b c:
    case False{} _ _ _: {==}
    case True{} True{} _ _: {==}
    case True{} False{} True{} _: {==}
    case True{} False{} False{} True{}: {==}
    case True{} False{} False{} False{}: {==}

def choose(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat,
           +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value,
           pa: {a == X.same(data,rows,id,L.physics()) : S.Value},
           pb: {b == X.same(data,rows,id,L.gfx()) : S.Value},
           pc: {c == X.same(data,rows,id,L.audio()) : S.Value},
           pd: {d == X.same(data,rows,id,L.ui()) : S.Value}) ->
  {any(p,a,b,c,d) == L.answer(data,rows,id) : S.Value}:
  +u = X.same(data,rows,id,L.physics())
  +v = X.same(data,rows,id,L.gfx())
  +w = X.same(data,rows,id,L.audio())
  +z = X.same(data,rows,id,L.ui())
  +answer = L.answer(data,rows,id)
  %Equal.sym(S.Value,a,u,pa) : {any(p,_,b,c,d) == answer : S.Value}
  %Equal.sym(S.Value,b,v,pb) : {any(p,u,_,c,d) == answer : S.Value}
  %Equal.sym(S.Value,c,w,pc) : {any(p,u,v,_,d) == answer : S.Value}
  %Equal.sym(S.Value,d,z,pd) : {any(p,u,v,w,_) == answer : S.Value}
  +part = X.selected(data,rows,id)
  tests(p,T.valid(data,rows,id),V.same(part,V.whole(L.physics())),V.same(part,V.whole(L.gfx())),
    V.same(part,V.whole(L.audio())),V.same(part,V.whole(L.ui())))

def L.names(data,rows,id):
  +data = data
  +rows = rows
  +id = id
  +p = program(data,rows)
  +i = S.word(id)
  %choose(S.Exact{},data,rows,id,
    Model.callee0(p,i,S.view(L.physics())),Model.callee0(p,i,S.view(L.gfx())),
    Model.callee0(p,i,S.view(L.audio())),Model.callee0(p,i,S.view(L.ui())),
    shallow(data,rows,id,L.physics()),shallow(data,rows,id,L.gfx()),
    shallow(data,rows,id,L.audio()),shallow(data,rows,id,L.ui())) :
      {Model.run(data,rows,id) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def source(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat) ->
  {G.eval(C.tree(),C.inputs(data,rows,id),p) == L.answer(data,rows,id) : S.Value}:
  choose(p,data,rows,id,
    captured(p,data,rows,id,L.physics()),captured(p,data,rows,id,L.gfx()),
    captured(p,data,rows,id,L.audio()),captured(p,data,rows,id,L.ui()),
    exact(p,data,rows,id,L.physics()),exact(p,data,rows,id,L.gfx()),
    exact(p,data,rows,id,L.audio()),exact(p,data,rows,id,L.ui()))

def translation(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat) ->
  {Model.run(data,rows,id) == S.predicate(G.eval(C.tree(),C.inputs(data,rows,id),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(data,rows,id),S.Exact{}),L.answer(data,rows,id),
    source(S.Exact{},data,rows,id)) : {Model.run(data,rows,id) == S.predicate(_) : Maybe<&2,Bool>}
  L.names(data,rows,id)

def Safety.total(data,rows,id,ok):
  +data = data
  +rows = rows
  +id = id
  +answer = L.member(X.selected(data,rows,id))
  (answer,
    %Equal.sym(Maybe<&2,Bool>,Model.run(data,rows,id),S.predicate(L.answer(data,rows,id)),
      L.names(data,rows,id)) : {_ == Some{answer} : Maybe<&2,Bool>}
    %Equal.sym(Bool,T.valid(data,rows,id),True{},
      T.safe(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),Nat.is_lt(id,S.rows(rows)),
        S.row_at(rows,id),S.count(data),ok)) : {S.predicate(S.within(_,S.bit(answer))) == Some{answer} : Maybe<&2,Bool>}
    {==})

def Safety.satisfiable():
  (L.ui(),[[0n,0n,2n]],0n,{==})
