import Base
import ./Bits.bend as B
import ./Contracts.bend as K
import ./LAWS.bend as L
import ./Refine.bend as R
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Capture.bend as C
import ./Each.bend as E
import ./Goose.bend as G
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./TokenWindow.bend as X
import ./Window.bend as V

def program(data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, nodes: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(0n,S.view(data),S.put(3n,S.table(rows),S.put(4n,S.table(nodes),S.blank())))

def shallow(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +nodes: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>) ->
  {Model.callee0(program(data,rows,nodes),S.word(id),S.view(text)) == X.same(data,rows,id,text) : S.Value}:
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,X.token(rows,id))
  X.select(data,rows,id,text,
    E.condition(a,b,Model.traverse3(S.span(a),a,b,0n)),E.condition(v,b,Model.traverse2(S.span(v),v,b,0n)),
    E.shallow(~Model.traverse3,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),a,b),
    E.shallow(~Model.traverse2,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),v,b))

def env(data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, nodes: List<&2,List<&2,Nat>>, pos: S.Value, text: List<&2,Nat>, old: G.Env) -> G.Env:
  G.Bind{5n,S.view(text),G.Bind{4n,pos,G.Bind{3n,program(data,rows,nodes),old}}}

def captured(p: S.Policy, data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, nodes: List<&2,List<&2,Nat>>, id: Nat, text: List<&2,Nat>, old: G.Env) -> S.Value:
  G.eval(C.body1(),env(data,rows,nodes,S.word(id),text,old),p)

def deep(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +nodes: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>, +old: G.Env) -> S.Value:
  +base = env(data,rows,nodes,S.word(id),text,old)
  +r = X.token(rows,id)
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,r)
  S.choose(T.logic(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows)))),
    E.deep(~6n,p,a,b,base),S.seq(r,E.deep(~11n,p,v,b,G.Bind{10n,r,base})))

def opened(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +nodes: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>, +old: G.Env) ->
  {captured(p,data,rows,nodes,id,text,old) == deep(p,data,rows,nodes,id,text,old) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def exact(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +nodes: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>, +old: G.Env) ->
  {captured(p,data,rows,nodes,id,text,old) == X.same(data,rows,id,text) : S.Value}:
  +base = env(data,rows,nodes,S.word(id),text,old)
  +r = X.token(rows,id)
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,r)
  +inner : G.Env = G.Bind{10n,r,base}
  %Equal.sym(S.Value,captured(p,data,rows,nodes,id,text,old),deep(p,data,rows,nodes,id,text,old),opened(p,data,rows,nodes,id,text,old)) :
    {_ == X.same(data,rows,id,text) : S.Value}
  X.select(data,rows,id,text,E.deep(~6n,p,a,b,base),E.deep(~11n,p,v,b,inner),
    E.call(~6n,~(+q => +k => +i => +e => E.proof(~6n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,a,b,base,Unit{}),
    E.call(~11n,~(+q => +k => +i => +e => E.proof(~11n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,v,b,inner,
      X.argument(data,Nat.is_lt(id,S.rows(rows)),S.row_at(rows,id))))

def guard(other: Bool, empty: Bool, aux: Cmp, result: S.Value) -> S.Value:
  S.choose(S.binary(S.Or{},S.Exact{},T.logic(other,empty),S.bit(Cmp.is_ge(aux))),S.word(0n),result)

def branches(+a: Bool, +b: Bool, +c: Cmp, +v: S.Value) ->
  {guard(a,b,c,v) == L.decode(a,b,Cmp.is_lt(c),v) : S.Value}:
  match a b c:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} LT{}: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}

def replace(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +r: List<&2,Nat>,
            +a: S.Value, +b: S.Value, +c: S.Value,
            lhs: {a == X.same(data,rows,L.token(r),L.defaults()) : S.Value},
            mid: {b == X.same(data,rows,L.token(r),L.same()) : S.Value},
            rhs: {c == X.same(data,rows,L.token(r),L.linear()) : S.Value}) ->
  {guard(L.other(r),L.empty(r),Z.compare32(S.cell(r,13n),0n),L.tag(a,b,c)) ==
   L.select(r,L.query(data,rows,L.token(r))) : S.Value}:
  +v = L.tag(a,b,c)
  +id = L.token(r)
  +test = guard(L.other(r),L.empty(r),Z.compare32(S.cell(r,13n),0n),v)
  %lhs : {test == L.select(r,L.tag(_,X.same(data,rows,id,L.same()),X.same(data,rows,id,L.linear()))) : S.Value}
  %mid : {test == L.select(r,L.tag(a,_,X.same(data,rows,id,L.linear()))) : S.Value}
  %rhs : {test == L.select(r,L.tag(a,b,_)) : S.Value}
  branches(L.other(r),L.empty(r),Z.compare32(S.cell(r,13n),0n),v)

def check(+v: S.Value, result: S.Value) -> S.Value:
  S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},
    S.binary(S.Ne{},S.Exact{},S.widen32(S.member(v,2n)),S.word(17n)),
    S.binary(S.SignedLt32{},S.Exact{},S.member(v,4n),S.word(0n))),
    S.binary(S.SignedGe32{},S.Exact{},S.member(v,13n),S.word(0n))),S.word(0n),result)

def model(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +nodes: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  +p = program(data,rows,nodes)
  +id = S.widen32(S.member(v,3n))
  check(v,L.tag(Model.callee0(p,id,S.view(L.defaults())),Model.callee0(p,id,S.view(L.same())),
    Model.callee0(p,id,S.view(L.linear()))))

def guard_row(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +nodes: List<&2,List<&2,Nat>>,
              +inside: Bool, +r: List<&2,Nat>) ->
  {S.bind(S.within(inside,S.Good{S.Row{r}}),+v => model(data,rows,nodes,v)) ==
   S.within(inside,L.select(r,L.query(data,rows,L.token(r)))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +p = program(data,rows,nodes)
      +id = L.token(r)
      replace(data,rows,r,Model.callee0(p,S.word(id),S.view(L.defaults())),
        Model.callee0(p,S.word(id),S.view(L.same())),Model.callee0(p,S.word(id),S.view(L.linear())),
        shallow(data,rows,nodes,id,L.defaults()),shallow(data,rows,nodes,id,L.same()),
        shallow(data,rows,nodes,id,L.linear()))

def L.classify(data,rows,nodes,i):
  +data = data
  +rows = rows
  +nodes = nodes
  +i = i
  %guard_row(data,rows,nodes,Nat.is_lt(i,S.rows(nodes)),S.row_at(nodes,i)) :
    {Model.run(data,rows,nodes,i) == S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.word(0n),_) : S.Value}
  {==}

def suffix(expr: G.Expr) -> G.Expr:
  match expr:
    case G.Block{G.If{_,_,G.Let{_,_,rest}}}: rest
    case _: G.Abort{}

def body(p: S.Policy, tree: G.Expr, +base: G.Env, +v: S.Value) -> S.Value:
  G.eval(suffix(tree),G.Bind{2n,v,base},p)

def comparisons(+p: S.Policy,+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +nodes: List<&2,List<&2,Nat>>,
                +r: List<&2,Nat>, +i: Nat, +text: List<&2,Nat>) -> S.Value:
  old : G.Env = G.Bind{2n,S.Good{S.Row{r}},C.inputs(data,rows,nodes,i)}
  captured(p,data,rows,nodes,L.token(r),text,old)

def open_row(+p: S.Policy,+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +nodes: List<&2,List<&2,Nat>>,
             +r: List<&2,Nat>, +i: Nat) ->
  {body(p,C.tree(),C.inputs(data,rows,nodes,i),S.Good{S.Row{r}}) ==
   guard(L.other(r),L.empty(r),Z.compare32(S.cell(r,13n),0n),
    L.tag(comparisons(p,data,rows,nodes,r,i,L.defaults()),comparisons(p,data,rows,nodes,r,i,L.same()),
          comparisons(p,data,rows,nodes,r,i,L.linear()))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+p: S.Policy,+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +nodes: List<&2,List<&2,Nat>>,
           +inside: Bool, +r: List<&2,Nat>, +i: Nat) ->
  {S.bind(S.within(inside,S.Good{S.Row{r}}),+v => body(p,C.tree(),C.inputs(data,rows,nodes,i),v)) ==
   S.within(inside,L.select(r,L.query(data,rows,L.token(r)))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +old : G.Env = G.Bind{2n,S.Good{S.Row{r}},C.inputs(data,rows,nodes,i)}
      +id = L.token(r)
      %Equal.sym(S.Value,body(p,C.tree(),C.inputs(data,rows,nodes,i),S.Good{S.Row{r}}),
        guard(L.other(r),L.empty(r),Z.compare32(S.cell(r,13n),0n),
          L.tag(captured(p,data,rows,nodes,id,L.defaults(),old),captured(p,data,rows,nodes,id,L.same(),old),
                captured(p,data,rows,nodes,id,L.linear(),old))),open_row(p,data,rows,nodes,r,i)) :
        {_ == L.select(r,L.query(data,rows,id)) : S.Value}
      replace(data,rows,r,captured(p,data,rows,nodes,id,L.defaults(),old),
        captured(p,data,rows,nodes,id,L.same(),old),captured(p,data,rows,nodes,id,L.linear(),old),
        exact(p,data,rows,nodes,id,L.defaults(),old),exact(p,data,rows,nodes,id,L.same(),old),
        exact(p,data,rows,nodes,id,L.linear(),old))

def agree(+p: S.Policy,+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +nodes: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Model.run(data,rows,nodes,i) == G.eval(C.tree(),C.inputs(data,rows,nodes,i),p) : S.Value}:
  +base = C.inputs(data,rows,nodes,i)
  %Equal.sym(S.Value,Model.run(data,rows,nodes,i),L.expansion(data,rows,nodes,i),L.classify(data,rows,nodes,i)) :
    {_ == G.eval(C.tree(),base,p) : S.Value}
  %source(p,data,rows,nodes,Nat.is_lt(i,S.rows(nodes)),S.row_at(nodes,i),i) :
    {S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.word(0n),_) == G.eval(C.tree(),base,p) : S.Value}
  {==}

def translation(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +nodes: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Model.run(data,rows,nodes,i) == G.eval(C.tree(),C.inputs(data,rows,nodes,i),S.Exact{}) : S.Value}:
  agree(S.Exact{},data,rows,nodes,i)

def premise(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: S.Value) -> S.Value:
  +n = S.word(S.rows(rows))
  +lo = S.widen32(S.apply(~S.column,S.table(rows),S.apply(~S.pair,id,S.word(1n))))
  +hi = S.widen32(S.apply(~S.column,S.table(rows),S.apply(~S.pair,id,S.word(2n))))
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},id,S.word(0n)),
    S.binary(S.SignedGe{},S.Exact{},id,n)),S.binary(S.And{},S.Exact{},
    S.binary(S.Le{},S.Exact{},lo,hi),S.binary(S.Le{},S.Exact{},hi,S.word(S.count(data)))))

def pre(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, negative: Bool, +inside: Bool, r: List<&2,Nat>) -> S.Value:
  id = T.field(inside,S.cell(r,3n))
  S.binary(S.Or{},S.Exact{},S.bit(negative),S.binary(S.And{},S.Exact{},S.bit(inside),premise(data,rows,id)))

def Total(+v: S.Value) -> Type:
  &x: S.Atom -> {v == S.Good{x} : S.Value}

def tag_total(+a: Bool,+b: Bool,+c: Bool) ->
  Total(L.tag(S.bit(a),S.bit(b),S.bit(c))):
  match a b c:
    case True{} _ _: (S.Word{1n},{==})
    case False{} True{} _: (S.Word{2n},{==})
    case False{} False{} True{}: (S.Word{3n},{==})
    case False{} False{} False{}: (S.Word{0n},{==})

def token_total(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat,
                ok: {premise(data,rows,S.word(id)) == S.bit(True{}) : S.Value}) ->
  Total(L.query(data,rows,id)):
  +a = X.selected(data,rows,id)
  +x = S.bit(V.same(a,V.whole(L.defaults())))
  +y = S.bit(V.same(a,V.whole(L.same())))
  +z = S.bit(V.same(a,V.whole(L.linear())))
  %Equal.sym(Bool,T.valid(data,rows,id),True{},
    T.safe(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),Nat.is_lt(id,S.rows(rows)),
      S.row_at(rows,id),S.count(data),ok)) : Total(L.tag(S.within(_,x),S.within(_,y),S.within(_,z)))
  tag_total(V.same(a,V.whole(L.defaults())),V.same(a,V.whole(L.same())),V.same(a,V.whole(L.linear())))

def decode_total(+a: Bool,+b: Bool,+c: Bool,+v: S.Value, total: Total(v)) ->
  Total(L.decode(a,b,c,v)):
  match a b c:
    case True{} _ _: (S.Word{0n},{==})
    case False{} True{} _: (S.Word{0n},{==})
    case False{} False{} True{}: total
    case False{} False{} False{}: (S.Word{0n},{==})

def total(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +negative: Bool, +inside: Bool, +r: List<&2,Nat>,
          ok: {pre(data,rows,negative,inside,r) == S.bit(True{}) : S.Value}) ->
  Total(L.dispatch(negative,inside,r,L.query(data,rows,L.token(r)))):
  match negative inside:
    case True{} _: (S.Word{0n},{==})
    case False{} False{}:
      Empty.absurd(Total(S.Fault{}),T.yes(S.bit(False{}),ok))
    case False{} True{}:
      decode_total(L.other(r),L.empty(r),L.free(r),L.query(data,rows,L.token(r)),token_total(data,rows,L.token(r),ok))

def Safety.total(data,rows,nodes,i,ok):
  +data = data
  +rows = rows
  +nodes = nodes
  +i = i
  %Equal.sym(S.Value,Model.run(data,rows,nodes,i),L.expansion(data,rows,nodes,i),L.classify(data,rows,nodes,i)) :
    Total(_)
  total(data,rows,Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(nodes)),S.row_at(nodes,i),ok)

def Safety.satisfiable():
  ([115n,97n,109n,101n],[[0n,0n,4n]],[[0n,0n,17n,0n,0n]],0n,{==})

def guarded(+v: S.Value, x: S.Value, y: S.Value, z: S.Value) -> S.Value:
  L.tag(S.choose(v,x,S.Fault{}),S.choose(v,y,S.Fault{}),S.choose(v,z,S.Fault{}))

def enforce(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +nodes: List<&2,List<&2,Nat>>,
            +negative: Bool, +inside: Bool, +r: List<&2,Nat>, +i: Nat,
            ok: {pre(data,rows,negative,inside,r) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(negative),S.word(0n),S.bind(S.within(inside,S.Good{S.Row{r}}),
    +v => body(S.Exact{},K.enforce(C.tree(),Requires.rules()),C.inputs(data,rows,nodes,i),v))) ==
   S.choose(S.bit(negative),S.word(0n),S.bind(S.within(inside,S.Good{S.Row{r}}),
    +v => body(S.Exact{},C.tree(),C.inputs(data,rows,nodes,i),v))) : S.Value}:
  match negative inside:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}:
      +old : G.Env = G.Bind{2n,S.Good{S.Row{r}},C.inputs(data,rows,nodes,i)}
      +id = L.token(r)
      +x = captured(S.Exact{},data,rows,nodes,id,L.defaults(),old)
      +y = captured(S.Exact{},data,rows,nodes,id,L.same(),old)
      +z = captured(S.Exact{},data,rows,nodes,id,L.linear(),old)
      +v : S.Value = S.Good{S.Row{r}}
      %Equal.sym(S.Value,premise(data,rows,S.word(id)),S.bit(True{}),ok) :
        {check(v,guarded(_,x,y,z)) == check(v,L.tag(x,y,z)) : S.Value}
      {==}

def Safety.calls(data,rows,nodes,i,ok):
  +data = data
  +rows = rows
  +nodes = nodes
  +i = i
  enforce(data,rows,nodes,Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(nodes)),S.row_at(nodes,i),i,ok)
