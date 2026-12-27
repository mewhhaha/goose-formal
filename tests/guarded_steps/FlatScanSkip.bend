import Base
import ./Capture.bend as C
import ./FlatScanEntry.bend as E
import ./FlatScanMemoSource.bend as Q
import ./FlatScanSize.bend as Z
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailRule.bend as K

def body(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) -> G.Expr:
  Q.rest(E.rest(G.prepare(C.tree(),C.inputs(xs,ys,id))))

# Extract only the branch. The frame equality below checks each slot
# number and the exact guard before execution uses this expression.
def scan(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{_,_,G.Let{_,_,G.Let{_,_,G.Let{_,_,G.Let{_,G.Share{G.If{_,x,_}},_}}}}}: x
    case _: G.Abort{}

# This is the actual final call, after the scan or its skipped arm.
def suffix(code: G.Expr) -> G.Expr:
  G.Let{6n,G.First{G.Name{196n}},
    G.Let{0n,G.Call{10n,G.Let{65n,G.Name{0n},G.Let{66n,G.Name{1n},
      G.Let{67n,G.Integer{6n},G.Let{68n,G.Name{6n},code}}}}},
      G.Return{G.Pair{G.Name{6n},G.Name{0n}}}}}

def rest(x: G.Expr,code: G.Expr) -> G.Expr:
  G.Let{0n,G.Second{G.Name{28n}},
    G.Let{196n,G.Share{G.If{G.First{G.Name{28n}},x,G.Pair{G.Name{6n},G.Name{0n}}}},
      G.Let{0n,G.Second{G.Name{196n}},suffix(code)}}}

def frame(size: G.Expr,next: G.Expr) -> G.Expr:
  G.Let{6n,G.Boolean{False{}},G.Let{29n,G.Name{0n},G.Let{28n,G.Share{size},next}}}

def prepared(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  {body(xs,ys,id) == frame(Z.site(xs,ys,id),rest(scan(body(xs,ys,id)),C.body10())) : G.Expr}:
  {==}

def no(xs: K.Rows(),ys: K.Rows()) -> S.Value:
  X.value(xs,X.Flagged{False{},ys})

def entry(+xs: K.Rows(),+ys: K.Rows(),id: Nat) -> G.Env:
  G.Bind{5n,S.word(0n),C.inputs(xs,ys,id)}

def save(+xs: K.Rows(),+zs: K.Rows(),id: Nat) -> S.Value:
  E.save(S.word64(id),no(xs,zs))

def done(v: S.Value) -> S.Value:
  S.chain(v,+r => S.apply(~S.pair,S.bit(False{}),r))

def args(xs: K.Rows(),zs: K.Rows(),i: Nat,env: G.Env) -> G.Env:
  G.Bind{68n,S.bit(False{}),G.Bind{67n,S.word(6n),G.Bind{66n,S.word(i),G.Bind{65n,E.record(xs,zs),env}}}}

def current(+xs: K.Rows(),ys: K.Rows(),+zs: K.Rows(),id: Nat) -> G.Env:
  +pair = no(xs,zs)
  +r = E.record(xs,zs)
  G.Bind{6n,S.bit(False{}),G.Bind{0n,r,G.Bind{196n,pair,G.Bind{0n,r,G.Bind{28n,pair,Z.base(xs,ys,id)}}}}}

def call(+xs: K.Rows(),+zs: K.Rows(),+i: Nat,+env: G.Env) ->
  {G.execute(C.body10(),args(xs,zs,i,env),S.Exact{}) ==
   M.callee6(E.record(xs,zs),S.word(i),S.word(6n),S.bit(False{})) : S.Value}:
  {==}

def after(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+x: G.Expr,+code: G.Expr) ->
  {G.execute(rest(x,code),G.Bind{28n,no(xs,zs),Z.base(xs,ys,id)},S.Exact{}) ==
    done(G.execute(code,args(xs,zs,S.bits64(id),current(xs,ys,zs,id)),S.Exact{})) : S.Value}:
  {==}

def test(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+x: G.Expr) ->
  {G.execute(rest(x,C.body10()),G.Bind{28n,no(xs,zs),Z.base(xs,ys,id)},S.Exact{}) == save(xs,zs,id) : S.Value}:
  +i = S.bits64(id)
  +env = current(xs,ys,zs,id)
  +value = G.execute(C.body10(),args(xs,zs,i,env),S.Exact{})
  +entry : G.Env = G.Bind{28n,no(xs,zs),Z.base(xs,ys,id)}
  +model = M.callee6(E.record(xs,zs),S.word(i),S.word(6n),S.bit(False{}))
  %Equal.sym(S.Value,G.execute(rest(x,C.body10()),entry,S.Exact{}),done(value),after(xs,ys,zs,id,x,C.body10())) :
    {_ == save(xs,zs,id) : S.Value}
  %Equal.sym(S.Value,value,model,call(xs,zs,i,env)) : {done(_) == save(xs,zs,id) : S.Value}
  {==}

# Keep the tail abstract while entering the shared size binding.
def use_size(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+size: G.Expr,+next: G.Expr,+answer: S.Value,
             ok: {G.execute(size,Z.base(xs,ys,id),S.Exact{}) == no(xs,zs) : S.Value},
             go: {G.execute(next,G.Bind{28n,no(xs,zs),Z.base(xs,ys,id)},S.Exact{}) == answer : S.Value}) ->
  {G.execute(frame(size,next),entry(xs,ys,id),S.Exact{}) == answer : S.Value}:
  +env = Z.base(xs,ys,id)
  %Equal.sym(S.Value,G.execute(size,env,S.Exact{}),no(xs,zs),ok) :
    {S.chain(_,+v => G.execute(next,G.Bind{28n,v,env},S.Exact{})) == answer : S.Value}
  go

def source(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+size: G.Expr,+x: G.Expr,
           ok: {G.execute(size,Z.base(xs,ys,id),S.Exact{}) == no(xs,zs) : S.Value}) ->
  {G.execute(frame(size,rest(x,C.body10())),entry(xs,ys,id),S.Exact{}) == save(xs,zs,id) : S.Value}:
  use_size(xs,ys,zs,id,size,rest(x,C.body10()),save(xs,zs,id),ok,test(xs,ys,zs,id,x))

def generated(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,
              ok: {E.size(E.record(xs,ys),S.word64(id)) == no(xs,zs) : S.Value}) ->
  {E.miss(E.record(xs,ys),S.word64(id)) == save(xs,zs,id) : S.Value}:
  +r = E.record(xs,ys)
  +i = S.word64(id)
  %Equal.sym(S.Value,E.size(r,i),no(xs,zs),ok) :
    {S.chain(_,+pair => S.bind(S.second(pair),+s => E.save(i,
       S.choose(S.first(pair),E.walk(r,s,i),S.apply(~S.pair,S.bit(False{}),s))))) == save(xs,zs,id) : S.Value}
  {==}

# Relate the assembled caller to its actual continuation before
# executing the size query. The scan remains arbitrary when skipped.
def before(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+right: G.Expr,+value: S.Value,+p: S.Policy,+text: G.Expr,
           shape: {Q.rest(E.rest(G.prepare(text,C.inputs(xs,ys,id)))) == right : G.Expr},
           proof: {G.execute(right,entry(xs,ys,id),p) == value : S.Value}) ->
  {Q.miss(xs,ys,id,p,text) == value : S.Value}:
  +input = C.inputs(xs,ys,id)
  +env : G.Env = G.Bind{5n,S.word(0n),input}
  +raw = Q.rest(E.rest(G.prepare(text,input)))
  %Equal.sym(G.Expr,raw,right,shape) : {G.execute(_,env,p) == value : S.Value}
  %Equal.sym(G.Env,env,entry(xs,ys,id),{==}) : {G.execute(right,_,p) == value : S.Value}
  proof

def missing(+xs: K.Rows(),+ys: K.Rows(),+out: S.Value,+miss: S.Value,
            ok: {out == Q.answer(xs,ys,None{},miss) : S.Value}) -> {out == miss : S.Value}:
  ok

def returned(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,
             ok: {E.size(E.record(xs,ys),S.word64(id)) == no(xs,zs) : S.Value}) ->
  {G.execute(Z.site(xs,ys,id),Z.base(xs,ys,id),S.Exact{}) == no(xs,zs) : S.Value}:
  +test = G.execute(Z.site(xs,ys,id),Z.base(xs,ys,id),S.Exact{})
  +value = E.size(E.record(xs,ys),S.word64(id))
  Equal.trans(S.Value,test,value,no(xs,zs),Equal.sym(S.Value,value,test,Z.agreement(xs,ys,id)),ok)

def agree(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,
          +ok: {E.size(E.record(xs,ys),S.word64(id)) == no(xs,zs) : S.Value}) ->
  {E.miss(E.record(xs,ys),S.word64(id)) == Q.miss(xs,ys,id,S.Exact{},C.tree()) : S.Value}:
  +model = E.miss(E.record(xs,ys),S.word64(id))
  +actual = Q.miss(xs,ys,id,S.Exact{},C.tree())
  +goal = save(xs,zs,id)
  +size = Z.site(xs,ys,id)
  +x = scan(body(xs,ys,id))
  +next = frame(size,rest(x,C.body10()))
  Equal.trans(S.Value,model,goal,actual,generated(xs,ys,zs,id,ok),
    Equal.sym(S.Value,actual,goal,before(xs,ys,id,next,goal,S.Exact{},C.tree(),prepared(xs,ys,id),
      source(xs,ys,zs,id,size,x,returned(xs,ys,zs,id,ok)))))

# If the size decision returns false, publish into the table it returned.
# It may contain newly cached answers from the recursive size query.
def skipped(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,
            +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
            +inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
            +fits: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
            +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
            +skip: {E.size(E.record(xs,ys),S.word64(id)) == no(xs,zs) : S.Value}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +model = E.miss(E.record(xs,ys),S.word64(id))
  +source = Q.miss(xs,ys,id,S.Exact{},C.tree())
  +value = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  %Equal.sym(S.Value,M.run(xs,ys,id),model,
    missing(xs,ys,M.run(xs,ys,id),model,Q.model(xs,ys,id,None{},valid,inside,fits,miss))) : {_ == value : S.Value}
  %Equal.sym(S.Value,value,source,
    missing(xs,ys,value,source,Q.captured(xs,ys,id,S.Exact{},None{},valid,inside,fits,miss))) : {model == _ : S.Value}
  agree(xs,ys,zs,id,skip)

def kind(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
         inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         other: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == False{} : Bool}) ->
  {S.binary(S.Eq{},S.Exact{},E.field(E.record(xs,ys),5n,S.word(i),0n),S.word(8n)) == S.bit(False{}) : S.Value}:
  +k = S.cell(S.row_at(ys,i),0n)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {S.binary(S.Eq{},S.Exact{},S.within(_,S.word(k)),S.word(8n)) == S.bit(False{}) : S.Value}
  %other : {S.bit(Nat.is_eq(k,8n)) == S.bit(_) : S.Value}
  {==}

def bypass(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,
           inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
           other: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == False{} : Bool}) ->
  {E.size(E.record(xs,ys),S.word64(id)) == no(xs,ys) : S.Value}:
  +r = E.record(xs,ys)
  +i = S.word64(id)
  +test = S.binary(S.Eq{},S.Exact{},E.field(r,5n,i,0n),S.word(8n))
  +query = S.chain(M.callee1(r,i),+v => S.bind(S.second(v),+s =>
    S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},S.first(v),S.word(1n)),s)))
  %Equal.sym(S.Value,test,S.bit(False{}),kind(xs,ys,S.bits64(id),inside,other)) :
    {S.choose(_,query,no(xs,ys)) == no(xs,ys) : S.Value}
  {==}
