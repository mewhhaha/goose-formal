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

def L.matches(data,rows,id,kind,half,text):
  +data = data
  +rows = rows
  +id = id
  +kind = kind
  +half = half
  +text = text
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,X.token(rows,id))
  %X.select(data,rows,id,text,Model.fn743568(a,b),Model.fn743643(v,b),
    E.shallow(~Model.traverse3,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),a,b),
    E.shallow(~Model.traverse2,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),v,b)) :
    {Model.run(data,rows,id,kind,half,text) == S.predicate(L.check(kind,half,_)) : Maybe<&2,Bool>}
  {==}

def frame(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +kind: Nat, +half: Bool, +text: List<&2,Nat>) -> G.Env:
  +program = S.put(0n,S.view(data),S.put(3n,S.table(rows),S.blank()))
  G.Bind{6n,S.view(text),G.Bind{5n,S.word(id),G.Bind{4n,program,C.inputs(data,rows,id,kind,half,text)}}}

def deep(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +kind: Nat, +half: Bool, +text: List<&2,Nat>) -> S.Value:
  +base = frame(data,rows,id,kind,half,text)
  +r = X.token(rows,id)
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,r)
  S.choose(T.logic(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows)))),
    E.deep(~7n,p,a,b,base),S.seq(r,E.deep(~12n,p,v,b,G.Bind{11n,r,base})))

def opened(p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +kind: Nat, +half: Bool, +text: List<&2,Nat>) ->
  {G.eval(C.body2(),frame(data,rows,id,kind,half,text),p) == deep(p,data,rows,id,kind,half,text) : S.Value}:
  match p:
    case S.Exact{}:
      {==}
    case S.Modulo{m}:
      {==}

def token(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +kind: Nat, +half: Bool, +text: List<&2,Nat>) ->
  {G.eval(C.body2(),frame(data,rows,id,kind,half,text),p) == X.same(data,rows,id,text) : S.Value}:
  +base = frame(data,rows,id,kind,half,text)
  +r = X.token(rows,id)
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,r)
  +env : G.Env = G.Bind{11n,r,base}
  %Equal.sym(S.Value,G.eval(C.body2(),base,p),deep(p,data,rows,id,kind,half,text),opened(p,data,rows,id,kind,half,text)) :
    {_ == X.same(data,rows,id,text) : S.Value}
  X.select(data,rows,id,text,E.deep(~7n,p,a,b,base),E.deep(~12n,p,v,b,env),
    E.call(~7n,~(+q => +k => +i => +e => E.proof(~7n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,a,b,base,Unit{}),
    E.call(~12n,~(+q => +k => +i => +e => E.proof(~12n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,v,b,env,
      X.argument(data,Nat.is_lt(id,S.rows(rows)),S.row_at(rows,id))))

def exact(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +kind: Nat, +half: Bool, +text: List<&2,Nat>) ->
  {G.eval(C.tree(),C.inputs(data,rows,id,kind,half,text),p) == L.check(kind,half,X.same(data,rows,id,text)) : S.Value}:
  match p:
    case S.Exact{}:
      %token(S.Exact{},data,rows,id,kind,half,text) :
        {G.eval(C.tree(),C.inputs(data,rows,id,kind,half,text),S.Exact{}) == L.check(kind,half,_) : S.Value}
      {==}
    case S.Modulo{+m}:
      %token(S.Modulo{m},data,rows,id,kind,half,text) :
        {G.eval(C.tree(),C.inputs(data,rows,id,kind,half,text),S.Modulo{m}) == L.check(kind,half,_) : S.Value}
      {==}

def translation(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +kind: Nat, +half: Bool, +text: List<&2,Nat>) ->
  {Model.run(data,rows,id,kind,half,text) == S.predicate(G.eval(C.tree(),C.inputs(data,rows,id,kind,half,text),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(data,rows,id,kind,half,text),S.Exact{}),L.check(kind,half,X.same(data,rows,id,text)),
    exact(S.Exact{},data,rows,id,kind,half,text)) : {Model.run(data,rows,id,kind,half,text) == S.predicate(_) : Maybe<&2,Bool>}
  L.matches(data,rows,id,kind,half,text)

def decide(+ok: Bool, +answer: Bool) ->
  {S.predicate(S.choose(S.bit(ok),S.bit(answer),S.bit(False{}))) == Some{Bool.pick(Bool,ok,answer,False{})} : Maybe<&2,Bool>}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def result(+kind: Nat, +half: Bool, +answer: Bool) ->
  {S.predicate(L.check(kind,half,S.bit(answer))) == Some{Bool.pick(Bool,half,False{},Bool.pick(Bool,Nat.is_eq(kind,1n),answer,False{}))} : Maybe<&2,Bool>}:
  match half:
    case True{}:
      {==}
    case False{}:
      decide(Nat.is_eq(kind,1n),answer)

def Safety.total(data,rows,id,kind,half,text,ok):
  +data = data
  +rows = rows
  +id = id
  +kind = kind
  +half = half
  +text = text
  +answer = V.same(X.selected(data,rows,id),V.whole(text))
  +out = Bool.pick(Bool,half,False{},Bool.pick(Bool,Nat.is_eq(kind,1n),answer,False{}))
  (out,
    %Equal.sym(Maybe<&2,Bool>,Model.run(data,rows,id,kind,half,text),S.predicate(L.check(kind,half,X.same(data,rows,id,text))),
      L.matches(data,rows,id,kind,half,text)) : {_ == Some{out} : Maybe<&2,Bool>}
    %Equal.sym(Bool,T.valid(data,rows,id),True{},
      T.safe(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),Nat.is_lt(id,S.rows(rows)),
        S.row_at(rows,id),S.count(data),ok)) : {S.predicate(L.check(kind,half,S.within(_,S.bit(answer)))) == Some{out} : Maybe<&2,Bool>}
    result(kind,half,answer))

def Safety.satisfiable():
  ([111n,107n],[[0n,1n,2n]],0n,1n,False{},[107n],{==})
