import Base
import ./Capture.bend as C
import ./Each.bend as E
import ./Goose.bend as G
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./TokenWindow.bend as X
import ./Window.bend as V

def program(data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(0n,S.view(data),S.put(3n,S.table(rows),S.blank()))

def shallow(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>) ->
  {Model.callee2(program(data,rows),S.word(id),S.view(text)) == X.same(data,rows,id,text) : S.Value}:
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,X.token(rows,id))
  X.select(data,rows,id,text,
    E.condition(a,b,Model.traverse3(S.span(a),a,b,0n)),E.condition(v,b,Model.traverse2(S.span(v),v,b,0n)),
    E.shallow(~Model.traverse3,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),a,b),
    E.shallow(~Model.traverse2,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),v,b))

# parse_kind and parse_word bind different numbers of parameters
# before the shared token_is body. Reading its first index only selects
# the candidate registers. The complete checked body must reduce below.
def binder(expr: G.Expr) -> Nat:
  match expr:
    case G.Block{G.If{G.Binary{S.Or{},G.Binary{S.SignedLt{},G.Name{1n+i},_},_},_,_}}: i
    case _: 0n

def start() -> Nat:
  binder(C.body3())

def empty() -> Nat:
  3n+start()

def live() -> Nat:
  8n+start()

def env(data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, pos: S.Value, text: List<&2,Nat>, old: G.Env) -> G.Env:
  G.Bind{2n+start(),S.view(text),G.Bind{1n+start(),pos,G.Bind{start(),program(data,rows),old}}}

def captured(p: S.Policy, data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, id: Nat, text: List<&2,Nat>, old: G.Env) -> S.Value:
  G.eval(C.body3(),env(data,rows,S.word(id),text,old),p)

def deep(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>, +old: G.Env) -> S.Value:
  +base = env(data,rows,S.word(id),text,old)
  +r = X.token(rows,id)
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,r)
  S.choose(T.logic(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows)))),
    E.deep(~empty(),p,a,b,base),S.seq(r,E.deep(~live(),p,v,b,G.Bind{7n+start(),r,base})))

def opened(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>, +old: G.Env) ->
  {captured(p,data,rows,id,text,old) == deep(p,data,rows,id,text,old) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def exact(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>, +old: G.Env) ->
  {captured(p,data,rows,id,text,old) == X.same(data,rows,id,text) : S.Value}:
  +base = env(data,rows,S.word(id),text,old)
  +r = X.token(rows,id)
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,r)
  +inner : G.Env = G.Bind{7n+start(),r,base}
  %Equal.sym(S.Value,captured(p,data,rows,id,text,old),deep(p,data,rows,id,text,old),opened(p,data,rows,id,text,old)) :
    {_ == X.same(data,rows,id,text) : S.Value}
  X.select(data,rows,id,text,E.deep(~empty(),p,a,b,base),E.deep(~live(),p,v,b,inner),
    E.call(~empty(),~(+q => +k => +i => +e => E.proof(~empty(),q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,a,b,base,Unit{}),
    E.call(~live(),~(+q => +k => +i => +e => E.proof(~live(),q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,v,b,inner,
      X.argument(data,Nat.is_lt(id,S.rows(rows)),S.row_at(rows,id))))

def surface(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>, +ok: Bool) ->
  {Model.callee2(program(data,rows),S.checked(ok,id),S.view(text)) ==
   S.within(ok,X.same(data,rows,id,text)) : S.Value}:
  match ok:
    case True{}: shallow(data,rows,id,text)
    case False{}: {==}

# The IR uses the low word for loop sizing. The actual parameter
# is still checked before executing that expansion under Exact.
def call(p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, id: Nat, +pos: S.Value, +text: List<&2,Nat>,
         +old: G.Env) -> S.Value:
  S.seq(pos,G.execute(G.prepare(C.body3(),env(data,rows,S.word(id),text,old)),env(data,rows,pos,text,old),p))

def target(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>,
           +old: G.Env, +ok: Bool) ->
  {call(p,data,rows,id,S.checked(ok,id),text,old) == S.within(ok,X.same(data,rows,id,text)) : S.Value}:
  match ok:
    case True{}: exact(p,data,rows,id,text,old)
    case False{}: {==}

def guarded(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +pos: S.Value, +text: List<&2,Nat>,
            +old: G.Env, guard: S.Value) -> S.Value:
  raw = G.execute(G.prepare(C.body3(),env(data,rows,S.word(id),text,old)),env(data,rows,pos,text,old),S.Exact{})
  S.seq(pos,S.choose(guard,raw,S.Fault{}))
