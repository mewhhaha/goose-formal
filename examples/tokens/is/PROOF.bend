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

def L.matches(data,rows,id,text):
  +data = data
  +rows = rows
  +id = id
  +text = text
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,X.token(rows,id))
  %X.select(data,rows,id,text,Model.callee0(a,b),Model.callee1(v,b),
    E.shallow(~Model.traverse2,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),a,b),
    E.shallow(~Model.traverse1,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),v,b)) :
    {Model.run(data,rows,id,text) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def deep(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>) -> S.Value:
  +base = C.inputs(data,rows,id,text)
  +r = X.token(rows,id)
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,r)
  S.choose(T.logic(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows)))),
    E.deep(~3n,p,a,b,base),S.seq(r,E.deep(~8n,p,v,b,G.Bind{7n,r,base})))

def opened(p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>) ->
  {G.eval(C.tree(),C.inputs(data,rows,id,text),p) == deep(p,data,rows,id,text) : S.Value}:
  match p:
    case S.Exact{}:
      {==}
    case S.Modulo{m}:
      {==}

def exact(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>) ->
  {G.eval(C.tree(),C.inputs(data,rows,id,text),p) == X.same(data,rows,id,text) : S.Value}:
  +base = C.inputs(data,rows,id,text)
  +r = X.token(rows,id)
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,r)
  +env : G.Env = G.Bind{7n,r,base}
  %Equal.sym(S.Value,G.eval(C.tree(),base,p),deep(p,data,rows,id,text),opened(p,data,rows,id,text)) :
    {_ == X.same(data,rows,id,text) : S.Value}
  X.select(data,rows,id,text,E.deep(~3n,p,a,b,base),E.deep(~8n,p,v,b,env),
    E.call(~3n,~(+q => +k => +i => +e => E.proof(~3n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,a,b,base,Unit{}),
    E.call(~8n,~(+q => +k => +i => +e => E.proof(~8n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,v,b,env,
      X.argument(data,Nat.is_lt(id,S.rows(rows)),S.row_at(rows,id))))

def translation(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>) ->
  {Model.run(data,rows,id,text) == S.predicate(G.eval(C.tree(),C.inputs(data,rows,id,text),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(data,rows,id,text),S.Exact{}),X.same(data,rows,id,text),
    exact(S.Exact{},data,rows,id,text)) : {Model.run(data,rows,id,text) == S.predicate(_) : Maybe<&2,Bool>}
  L.matches(data,rows,id,text)

def Safety.total(data,rows,id,text,ok):
  +data = data
  +rows = rows
  +id = id
  +text = text
  +answer = V.same(X.selected(data,rows,id),V.whole(text))
  (answer,
    %Equal.sym(Maybe<&2,Bool>,Model.run(data,rows,id,text),S.predicate(X.same(data,rows,id,text)),
      L.matches(data,rows,id,text)) : {_ == Some{answer} : Maybe<&2,Bool>}
    %Equal.sym(Bool,T.valid(data,rows,id),True{},
      T.safe(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),Nat.is_lt(id,S.rows(rows)),
        S.row_at(rows,id),S.count(data),ok)) : {S.predicate(S.within(_,S.bit(answer))) == Some{answer} : Maybe<&2,Bool>}
    {==})

def Safety.satisfiable():
  ([111n,107n],[[0n,1n,2n]],0n,[107n],{==})
